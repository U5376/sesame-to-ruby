import atexit
import bisect
import configparser
import ctypes
import gc
import io
import queue
import struct
import weakref
import zlib
import json
import os
import posixpath  # 性能优于pathlib且强制正斜杠
import re
import shutil
import subprocess
import sys
import tempfile
import threading
import time
import zipfile
from urllib.parse import unquote
from concurrent.futures import ThreadPoolExecutor, as_completed
from pathlib import Path
from collections import OrderedDict, namedtuple
import tkinter as tk
from tkinter import ttk, font as tkfont, messagebox, colorchooser, simpledialog
import lxml.html
from bs4 import BeautifulSoup, NavigableString
from loguru import logger
from tkinterdnd2 import DND_FILES
from reader_view import (build_reader_view, disp_to_src_span,
                         InlineBox, LayoutEngine, StyleMetrics, src_to_disp_span)

try:  # wintypes 仅Windows可用; 非Windows下置None, 由各Win32函数自身的try/except兜底
    from ctypes import wintypes
except (ImportError, AttributeError):
    wintypes = None

# ===== 搜索框历史项删除: 全局只绑一次 <Delete>/<Button-3>, 按指针命中分发到已登记的搜索框 =====
# (旧写法每个预览窗各加2条全局绑定且关窗不注销: 绑定累积 + 闭包一直持有ClassList实例致内存不释放)
_HIST_DEL_TARGETS = {}  # id(combo) -> (combo, weakref(ClassList))
_HIST_DEL_BOUND = [False]


def _hist_del_install(widget):
    """安装全局按键分发(每个Tk解释器一次)"""
    if _HIST_DEL_BOUND[0]: return
    _HIST_DEL_BOUND[0] = True

    def dispatch(px, py):
        """按鼠标坐标/删除键分发到命中的历史下拉项"""
        for key, (combo, ref) in list(_HIST_DEL_TARGETS.items()):
            owner = ref()
            try:
                if owner is None or not combo.winfo_exists():
                    _HIST_DEL_TARGETS.pop(key, None); continue
            except Exception:
                _HIST_DEL_TARGETS.pop(key, None); continue
            try:
                if owner._hist_del_at(combo, int(px), int(py)): return "break"
            except Exception:
                pass

    try: owner_w = widget._root()  # 绑到Tk根: 预览窗销毁时不会连同已注册命令一起删除
    except Exception: owner_w = widget
    cb = owner_w.register(dispatch)
    for seq in ("<Button-3>", "<Delete>"):
        widget.tk.call('bind', 'all', seq, f'+ [{cb} %X %Y]')  # %X/%Y=根坐标, 与弹层几何直接比


def _float_pin_set(win, flags, key, on, btn=None):
    """浮窗「固定/置顶」统一实现: 写状态 + 切 -topmost + 同步按钮配色(含Tcl异常兜底) flags=状态字典(state 或局部 {"on": bool}); btn=None 用于建窗时只应用状态不切按钮"""
    on = bool(on)
    flags[key] = on
    _win_set_topmost(win, on)
    if btn is not None:
        try:
            btn.config(bg=("#0078D4" if on else "#F0F0F0"), fg=("white" if on else "#555555"))
            btn._base_bg, btn._base_fg = btn.cget('bg'), btn.cget('fg')  # 与_hover_btn共用悬停恢复基准
        except Exception: pass
    return on


def _float_pin_toggle(win, flags, key, btn=None):
    """切换浮窗固定/置顶态, 返回切换后的状态"""
    return _float_pin_set(win, flags, key, not flags.get(key), btn)


def _win_set_style(win, style):
    """还原/设置窗口Win32样式(停靠用overrideredirect去掉了WS_THICKFRAME, 脱离后要还原)"""
    try:
        fr = win.wm_frame()
        hwnd = int(fr, 16) if str(fr).startswith('0x') else int(fr)
        ctypes.windll.user32.SetWindowLongW(hwnd, -16, style)
        ctypes.windll.user32.SetWindowPos(hwnd, 0, 0, 0, 0, 0, 0x1 | 0x2 | 0x4 | 0x20)
    except Exception: pass


def _win_get_style(win):
    """取窗口Win32样式位(GetWindowLongW), 失败返回None"""
    try:
        fr = win.wm_frame()
        hwnd = int(fr, 16) if str(fr).startswith('0x') else int(fr)
        return ctypes.windll.user32.GetWindowLongW(hwnd, -16)
    except Exception: return None


def _win_is_topmost_hwnd(hwnd):
    """Win32: 该HWND是否带WS_EX_TOPMOST(0x8)"""
    try:
        return bool(ctypes.windll.user32.GetWindowLongW(hwnd, -20) & 0x8)
    except Exception: return False


def _win_is_topmost(win):
    """窗口当前是否真的在置顶层: 读Win32的WS_EX_TOPMOST位(不看Tk缓存, 重建HWND后Tk缓存会说谎)"""
    try:
        if win is None or not win.winfo_exists(): return False
        fr = win.wm_frame(); hwnd = int(fr, 16) if str(fr).startswith('0x') else int(fr)
        return _win_is_topmost_hwnd(hwnd)
    except Exception: return False


def _win_set_topmost(win, topmost):
    """置顶/取消置顶统一入口: 走Tk的-topmost属性(真正改写WS_EX_TOPMOST); 绕过Tk直改该位会被Tk旧值写回, 已是目标态时直接返回避免反复SetWindowPos闪烁"""
    try:
        if win is None or not win.winfo_exists(): return
        topmost = bool(topmost)
        try: _tk = bool(int(win.attributes('-topmost')))
        except Exception: _tk = None
        if _tk == topmost and _win_is_topmost(win) == topmost: return
        win.attributes('-topmost', topmost)
    except Exception: pass


def _win_get_owner(win):
    """Win32: 取GWLP_HWNDPARENT(所有者窗口句柄); 0=无owner, None=读取失败"""
    try:
        u = ctypes.windll.user32
        fr = win.wm_frame(); hwnd = int(fr, 16) if str(fr).startswith('0x') else int(fr)
        fn = getattr(u, 'GetWindowLongPtrW', None) or u.GetWindowLongW
        fn.restype = ctypes.c_void_p
        return int(fn(ctypes.c_void_p(hwnd), -8) or 0)
    except Exception: return None


def _win_set_owner(win, owner, topmost=False):
    """Win32: 把win挂为owner的所有者窗口(GWLP_HWNDPARENT), 消除WS_POPUP常驻置顶; topmost=True保留WS_EX_TOPMOST; owner未变则不重写(避免z序重排闪烁)"""
    try:
        fr = win.wm_frame(); hwnd = int(fr, 16) if str(fr).startswith('0x') else int(fr)
        if owner is None: oh = 0
        else:
            fr2 = owner.wm_frame(); oh = int(fr2, 16) if str(fr2).startswith('0x') else int(fr2)
        if _win_get_owner(win) != oh:
            ctypes.windll.user32.SetWindowLongPtrW(hwnd, -8, oh)  # GWLP_HWNDPARENT=-8
        _win_set_topmost(win, topmost)  # 置顶态统一走Tk属性(与Tk内部状态同步, 避免被后续读取覆盖)
    except Exception: pass


def _win_set_taskbar(win, topmost=False):
    """Win32: 让overrideredirect窗口进任务栏/Alt+Tab(加WS_EX_APPWINDOW、去TOOLWINDOW、清owner); 样式已就位时不重复改样式/发FRAMECHANGED; 需在deiconify前调用"""
    try:
        u = ctypes.windll.user32
        fr = win.wm_frame(); hwnd = int(fr, 16) if str(fr).startswith('0x') else int(fr)
        ex = u.GetWindowLongW(hwnd, -20)  # GWL_EXSTYLE
        need = (ex & 0x40000) == 0 or (ex & 0x80) or (_win_get_owner(win) not in (0, None))
        if need:
            ex = (ex | 0x40000) & ~0x80       # WS_EX_APPWINDOW(0x40000) | ~WS_EX_TOOLWINDOW(0x80)
            u.SetWindowLongW(hwnd, -20, ex)
            u.SetWindowLongPtrW(hwnd, -8, 0)  # GWLP_HWNDPARENT=0: 解除owner(owner窗口不进任务栏)
            u.SetWindowPos(hwnd, 0, 0, 0, 0, 0, 0x1 | 0x2 | 0x4 | 0x20)  # NOSIZE|NOMOVE|NOZORDER|FRAMECHANGED
        _win_set_topmost(win, topmost)  # 置顶态统一走Tk属性(与Tk内部状态同步, 避免被后续读取覆盖)
        _win_square_corners(win)        # 四角保持直角(见下)
    except Exception: pass


def _win_square_corners(win):
    """Win32: 顶层窗口压成直角(以Win10为准)。

    Win10的DWM不给普通顶层窗口加圆角, 窗口本身就是直角, 无需处理;
    圆角是Win11(内部版本>=22000)才有的行为, 只有那里需要关掉
    DWMWA_WINDOW_CORNER_PREFERENCE(=33, DWMWCP_DONOTROUND)。先判版本, Win10直接返回
    """
    try:
        if sys.getwindowsversion().build < 22000: return  # Win10及更早: 窗口本来就是直角
        fr = win.wm_frame(); hwnd = int(fr, 16) if str(fr).startswith('0x') else int(fr)
        pref = ctypes.c_int(1)  # DWMWCP_DONOTROUND: 1=直角 2=圆角 3=小圆角
        ctypes.windll.dwmapi.DwmSetWindowAttribute(
            ctypes.c_void_p(hwnd), ctypes.c_uint(33),  # DWMWA_WINDOW_CORNER_PREFERENCE=33
            ctypes.byref(pref), ctypes.c_uint(ctypes.sizeof(pref)))
    except Exception: pass


def _win_place_below(win, ref):
    """Win32: 把win放到ref正下方(不改尺寸/位置/焦点), 用于阅读区停靠时主窗让位; ref置顶或win已置顶时不动, 避免被系统连带提/摘置顶位"""
    try:
        u = ctypes.windll.user32
        u.SetWindowPos.argtypes = [wintypes.HWND, wintypes.HWND, ctypes.c_int, ctypes.c_int,
                                   ctypes.c_int, ctypes.c_int, ctypes.c_uint]
        if ref is None or not ref.winfo_exists(): return
        fr = win.wm_frame(); hwnd = int(fr, 16) if str(fr).startswith('0x') else int(fr)
        fr2 = ref.wm_frame(); rh = int(fr2, 16) if str(fr2).startswith('0x') else int(fr2)
        if hwnd == rh: return
        if _win_is_topmost_hwnd(rh) or _win_is_topmost_hwnd(hwnd): return
        u.SetWindowPos(wintypes.HWND(hwnd), wintypes.HWND(rh), 0, 0, 0, 0,
                       0x1 | 0x2 | 0x10)  # NOSIZE|NOMOVE|NOACTIVATE
    except Exception: pass


def _win_raise_above(win, ref):
    """Win32: 把win放到ref正上方仅紧邻一层(停靠窗重建HWND后会掉到预览窗下); ref置顶时不动, 避免被系统连带提成置顶窗"""
    try:
        u = ctypes.windll.user32
        u.SetWindowPos.argtypes = [wintypes.HWND, wintypes.HWND, ctypes.c_int, ctypes.c_int,
                                   ctypes.c_int, ctypes.c_int, ctypes.c_uint]
        if ref is None or not ref.winfo_exists(): return
        fr = win.wm_frame(); hwnd = int(fr, 16) if str(fr).startswith('0x') else int(fr)
        fr2 = ref.wm_frame(); rh = int(fr2, 16) if str(fr2).startswith('0x') else int(fr2)
        if hwnd == rh: return
        if _win_is_topmost_hwnd(rh) or _win_is_topmost_hwnd(hwnd): return  # 不跨带: 跨带必被系统改写置顶位
        prev = u.GetWindow(rh, 3)  # GW_HWNDPREV: ref正上方的窗口
        anchor = prev if (prev and not _win_is_topmost_hwnd(prev)) else 0  # 0=HWND_TOP: 落在普通带最前
        u.SetWindowPos(wintypes.HWND(hwnd), wintypes.HWND(anchor), 0, 0, 0, 0,
                       0x1 | 0x2 | 0x10)  # NOSIZE|NOMOVE|NOACTIVATE
    except Exception: pass


def _win_is_above(win, ref):
    """Win32: win 当前是否在 ref 之上(从ref沿GW_HWNDPREV逐层往上找, 上限60层); 不可用时返回False"""
    try:
        u = ctypes.windll.user32
        fr = win.wm_frame(); h = int(fr, 16) if str(fr).startswith('0x') else int(fr)
        fr2 = ref.wm_frame(); rh = int(fr2, 16) if str(fr2).startswith('0x') else int(fr2)
        if h == rh: return True
        cur, n = rh, 0
        while cur and n < 60:
            cur = u.GetWindow(cur, 3)  # GW_HWNDPREV
            if not cur: return False
            if cur == h: return True
            n += 1
    except Exception: pass
    return False


def _win_ensure_above(win, ref):
    """仅做"纠偏": win 已经不在 ref 之上时才补放回 ref 正上方。 每次点击都无条件搬一次会把刚被系统前置的窗口又按回去(表现为"点了窗口反而跑到别的窗口后面")"""
    try:
        if _win_is_above(win, ref): return
    except Exception: pass
    _win_raise_above(win, ref)


def _win_raise_group(owner, *members):
    """Win32: 把 owner 与它的 owner 子窗整组提到普通带最前(不抢焦点)。
    点击停靠子窗时系统只激活它自己: 子窗被提到最前, owner 却还留在别的窗口之下,
    表现为"点了窗口却没盖过那个窗口"。这里先提 owner(子窗被系统连带跟上),
    再把子窗逐一插回紧贴 owner 正上方, 整组一起越到其他窗口前面"""
    try:
        if owner is None or not owner.winfo_exists(): return
        u = ctypes.windll.user32
        u.SetWindowPos.argtypes = [wintypes.HWND, wintypes.HWND, ctypes.c_int, ctypes.c_int,
                                   ctypes.c_int, ctypes.c_int, ctypes.c_uint]
        fr = owner.wm_frame(); oh = int(fr, 16) if str(fr).startswith('0x') else int(fr)
        if _win_is_topmost_hwnd(oh): return  # 置顶组: 层级由置顶按钮决定(见_apply_z_order)
        u.SetWindowPos(wintypes.HWND(oh), wintypes.HWND(0), 0, 0, 0, 0,
                       0x1 | 0x2 | 0x10)  # HWND_TOP|NOSIZE|NOMOVE|NOACTIVATE
        for m in members:
            if m is not None: _win_raise_above(m, owner)
    except Exception: pass


def _win_raise_top(win):
    """Win32: 把已置顶窗口提到置顶层最前(不抢焦点); 配合WS_EX_TOPMOST使用, 解决点了置顶按钮却没到最前"""
    try:
        u = ctypes.windll.user32
        u.SetWindowPos.argtypes = [wintypes.HWND, wintypes.HWND, ctypes.c_int, ctypes.c_int,
                                   ctypes.c_int, ctypes.c_int, ctypes.c_uint]
        if win is None or not win.winfo_exists(): return
        fr = win.wm_frame(); hwnd = int(fr, 16) if str(fr).startswith('0x') else int(fr)
        u.SetWindowPos(wintypes.HWND(hwnd), wintypes.HWND(-1), 0, 0, 0, 0,
                       0x1 | 0x2 | 0x10)  # NOSIZE|NOMOVE|NOACTIVATE, HWND_TOPMOST
    except Exception: pass


def _win_activate(win):
    """Win32: 显式激活窗口并提到最前(SetForegroundWindow+BringWindowToTop); 供overrideredirect/挂owner窗口的点击回调使用"""
    try:
        if win is None or not win.winfo_exists(): return
        fr = win.wm_frame(); hwnd = int(fr, 16) if str(fr).startswith('0x') else int(fr)
        u = ctypes.windll.user32
        u.BringWindowToTop(ctypes.c_void_p(hwnd))
        u.SetForegroundWindow(ctypes.c_void_p(hwnd))
    except Exception: pass


def _cancel_pending_afters(widget):
    """销毁控件树前取消其未触发的after定时器: Tk的destroy只删命令不取消定时器, 悬空脚本在命令名复用时会误调到新回调"""
    if widget is None: return
    try:
        names = set()
        stack = [widget]
        while stack:
            w = stack.pop()
            cmds = getattr(w, '_tclCommands', None)
            if cmds: names.update(cmds)
            try: stack.extend(w.winfo_children())
            except Exception: pass
        if not names: return
        tk_ = widget.tk
        for aid in tk_.splitlist(tk_.call('after', 'info')):
            try:
                if tk_.splitlist(tk_.call('after', 'info', aid))[0] in names:
                    tk_.call('after', 'cancel', aid)
            except Exception: pass
    except Exception: pass


def _clear_tcl_commands(widget):
    """递归注销控件树的Tcl命令登记并置空: 命令名由id复用产生重名, 重复deletecommand会中断destroy留下僵尸窗口"""
    if widget is None: return
    for child in list(getattr(widget, 'children', {}).values()):
        _clear_tcl_commands(child)
    cmds = getattr(widget, '_tclCommands', None)
    if not cmds: return
    tk_ = widget.tk
    for name in list(cmds):
        try: tk_.deletecommand(name)
        except Exception: pass
    widget._tclCommands = None


def _safe_destroy(widget):
    """关闭控件树: 先取消待触发的after(命令注销后再触发会报invalid command name), 再注销Tcl命令登记, 最后destroy; 极端情况兜底Tcl级destroy, 保证窗口必被销毁"""
    if widget is None: return
    try:
        if not widget.winfo_exists(): return
    except Exception: return
    _cancel_pending_afters(widget)
    _clear_tcl_commands(widget)
    try:
        widget.destroy()
    except Exception:
        try: widget.tk.call('destroy', widget._w)
        except Exception: pass


_IMG_CONV_EXE = (Path(sys.executable).resolve().parent if getattr(sys, 'frozen', False)
                 else Path(__file__).resolve().parent) / "image_converter.exe"

# 局部记忆日志: 键 -> (中文名, 缺省值, 取值格式化器)。只记录表内字段, 忽略窗口几何等无关项。
# 格式化器 'list' 按词条增删描述, 其余可调用对象把原始配置值转成可读文本。
_LOC_MEM_FIELDS = {
    'class_list_docked': ('主窗形态', '0', lambda v: '停靠' if v == '1' else '弹出'),
    'search_cfg_editor': ('词条弹窗尺寸', '', None),
    'text_terms': ('正文词条', '', 'list'),
    'style_terms': ('样式词条', '', 'list'),
    'style_history': ('样式历史', '', 'list'),
    'tag_terms': ('备选标签', '', 'list'),
    'search_history': ('搜索历史', '', 'list'),
    'replace_history': ('替换历史', '', 'list'),
    'replace_mode': ('替换模式', '0', lambda v: '开' if v == '1' else '关'),
    'global_match': ('全局匹配', '0', lambda v: '开' if v == '1' else '关'),
    'toc_mode': ('目录形态', 'collapsed', None),
    'image_scope': ('图片范围', 'global', lambda v: '章内' if v == 'chapter' else '全书'),
    'toc_anchor': ('锚点跳转', '0', lambda v: '开' if v == '1' else '关'),
    'reader_mode': ('阅读模式', '0', lambda v: '开' if v == '1' else '关'),
    'theme': ('阅读主题', 'light', None),
    'size': ('字号', '12', None),
    'font': ('字体', '宋体', None),
    'layout': ('阅读窗形态', 'float', None),
    'img_ratio': ('图高比', '0.8', None),
    'pinned': ('置顶', '', lambda v: '未设置' if v == '' else ('开' if v == '1' else '关')),
}


def _local_mem_changes(old, new, read_terms):
    """返回局部记忆相对磁盘旧值的变更描述列表(只列表内实际变化的字段)。"""
    def _list_desc(ov, nv):
        """列表字段增量描述: 新增/移除词条; 集合不变仅顺序变则报置顶词。"""
        o, n = read_terms(ov or ''), read_terms(nv or '')
        added, removed = [t for t in n if t not in o], [t for t in o if t not in n]
        if not added and not removed:
            tail = n[-1] if n and (not o or o[-1] != n[-1]) else ''
            return f"置顶「{tail[:16]}」({len(n)}条)" if tail else f"顺序更新({len(n)}条)"
        def _brief(items):
            s = '、'.join(t[:16] for t in items[:2])
            return s + (f'等{len(items)}条' if len(items) > 2 else '')
        return ' '.join(([f"新增 {_brief(added)}"] if added else [])
                        + ([f"移除 {_brief(removed)}"] if removed else []))
    out = []
    for key, (label, default, fmt) in _LOC_MEM_FIELDS.items():
        ov, nv = old.get(key, default), new.get(key)
        if ov == nv: continue
        if fmt == 'list':
            desc = _list_desc(ov, nv)
        else:
            show = fmt or (lambda v: str(v) if v is not None else '无')
            desc = f"{show(ov)}→{show(nv)}"
        out.append(f"{label}: {desc}")
    return out


def _img_head_dims(head):
    """从图片文件头取原始宽高(只读头部, 不解码整图); 认不出的格式返回None。 用途: 判断行内小图(gaiji字形/脚注图标)要不要按1.3em规格渲染, 不必先解码整张图。"""
    try:
        if head[:8] == b'\x89PNG\r\n\x1a\n' and len(head) >= 24:
            return struct.unpack('>II', head[16:24])
        if head[:6] in (b'GIF87a', b'GIF89a') and len(head) >= 10:
            return struct.unpack('<HH', head[6:10])
        if head[:2] == b'BM' and len(head) >= 26:
            w, h = struct.unpack('<ii', head[18:26])
            return (abs(w), abs(h))
        if head[:4] == b'RIFF' and head[8:12] == b'WEBP' and len(head) >= 30:
            tag = head[12:16]
            if tag == b'VP8X':
                return (int.from_bytes(head[24:27], 'little') + 1,
                        int.from_bytes(head[27:30], 'little') + 1)
            if tag == b'VP8L':
                v = int.from_bytes(head[21:25], 'little')
                return ((v & 0x3FFF) + 1, ((v >> 14) & 0x3FFF) + 1)
            if tag == b'VP8 ':
                return (int.from_bytes(head[26:28], 'little') & 0x3FFF,
                        int.from_bytes(head[28:30], 'little') & 0x3FFF)
        if head[:2] == b'\xff\xd8':  # JPEG: 找SOFn段(帧头里有宽高)
            i, n = 2, len(head)
            while i + 9 <= n:
                if head[i] != 0xFF:
                    i += 1
                    continue
                mk = head[i + 1]
                if mk == 0xFF:
                    i += 1
                    continue
                if mk == 0x01 or 0xD0 <= mk <= 0xD8:
                    i += 2
                    continue
                seg = struct.unpack('>H', head[i + 2:i + 4])[0]
                if 0xC0 <= mk <= 0xCF and mk not in (0xC4, 0xC8, 0xCC):
                    h = struct.unpack('>H', head[i + 5:i + 7])[0]
                    w = struct.unpack('>H', head[i + 7:i + 9])[0]
                    return (w, h)
                if seg < 2:
                    break
                i += 2 + seg
    except Exception:
        return None
    return None


def _img_head_alpha(head):
    """读图片文件头判断是否含透明像素(不解码整图); 认不出的格式按不透明处理"""
    # gaiji字形多是透明底深色图: 深色主题下按背景色合成会变白底方块, 故单独按"墨迹"渲染(亮度转alpha+主题字色)
    try:
        if head[:8] == b'\x89PNG\r\n\x1a\n':
            if len(head) >= 26 and head[25] in (4, 6):  # IHDR颜色类型: 灰度+alpha / RGBA
                return True
            i = 8  # 调色板图的透明色在tRNS块里; 块名是ASCII, 顺序解析不会误命中压缩数据
            while i + 8 <= len(head):
                ln = int.from_bytes(head[i:i + 4], 'big')
                typ = head[i + 4:i + 8]
                if typ == b'tRNS':
                    return True
                if typ in (b'IDAT', b'IEND'):
                    return False
                i += 12 + ln
            return False
        if head[:6] in (b'GIF87a', b'GIF89a'):
            j = head.find(b'\x21\xf9\x04')  # 图形控制扩展: 第4字节bit0=透明色标志
            return bool(j >= 0 and len(head) > j + 3 and head[j + 3] & 0x01)
        if head[:4] == b'RIFF' and head[8:12] == b'WEBP':
            if head[12:16] == b'VP8X' and len(head) >= 21:
                return bool(head[20] & 0x10)  # ALPH标志
            if head[12:16] == b'VP8L' and len(head) >= 25:
                return bool(head[24] & 0x10)
        return False
    except Exception:
        return False


_INV255 = bytes(255 - i for i in range(256))  # 亮度取反查表: alpha = 255 - 亮度


def _ppm_box_avg(arr, w, h, tw, th):
    """单通道字节数组盒式缩小(先横向按行求和再纵向累加): 每源像素只读一次, 比逐像素多重循环快数倍。用于透明底gaiji"先算透明度再缩小"(反过来会把细笔画洗白)。"""
    xs = [(i * w // tw, max(i * w // tw + 1, (i + 1) * w // tw)) for i in range(tw)]
    ys = [(i * h // th, max(i * h // th + 1, (i + 1) * h // th)) for i in range(th)]
    hx = bytearray(tw * h)
    mv = memoryview(arr)
    for y in range(h):
        base = y * w
        ob = y * tw
        for tx in range(tw):
            x0, x1 = xs[tx]
            hx[ob + tx] = sum(mv[base + x0:base + x1]) // (x1 - x0)
    out = bytearray(tw * th)
    for ty in range(th):
        y0, y1 = ys[ty]
        ob = ty * tw
        for tx in range(tw):
            s = 0
            for yy in range(y0, y1):
                s += hx[yy * tw + tx]
            out[ob + tx] = s // (y1 - y0)
    return out


class _ImgCache:
    """同一EPUB跨ClassList实例共享的图片解码缓存(PhotoImage仍每窗独立, 这里只存Tk无关字节)"""
    __slots__ = ('ppm', 'failed', 'warned', 'warm', 'dims', 'alpha', 'lock', 'stamp')

    def __init__(self, stamp):
        """初始化共享图片缓存的各容器(ppm/failed/warned/warm/dims/alpha)"""
        self.ppm = OrderedDict()
        self.failed = {}
        self.warned = set()
        self.warm = set()
        self.dims = {}
        self.alpha = {}
        self.lock = threading.RLock()
        self.stamp = stamp


# =============================================================================
# 阅读区画布渲染(Canvas 自绘)
# 正文/注音/图片全是 Canvas item, 整个阅读区只有 1 个 HWND:
#   旧方案用 tk.Text + 每条注音内嵌 Frame/Label(每条注音 3 个 HWND),
#   正文与注音分属两个渲染器, 内嵌窗口位置要等 Tk idle 回调后才算 -> 首帧必然错位。
# 这里配套 reader_view.py 的排版引擎使用。
# =============================================================================


def build_styles(base, bold=None, rt=None, italic=None, bold_italic=None, rt_bold=None,
                 headings=None, latin=None):
    """用tkfont.Font组装排版引擎需要的样式度量(base/bold/rt/italic/bold_italic/rt_bold
    + 标题 h1-h6), 缺省样式跟随正文; latin 是西文变体(样式名->字体), 缺省不区分西文"""
    bold = bold or base
    rt = rt or base
    italic = italic or base
    bold_italic = bold_italic or bold
    rt_bold = rt_bold or rt

    def mk(font):
        """由单个tkfont.Font组装一份StyleMetrics(量宽/上高/下高/行高)"""
        return StyleMetrics(measure=lambda t, f=font: f.measure(t),
                            ascent=font.metrics('ascent'),
                            descent=font.metrics('descent'),
                            linespace=font.metrics('linespace'))

    out = {'base': mk(base), 'bold': mk(bold), 'rt': mk(rt),
           'italic': mk(italic), 'bold_italic': mk(bold_italic),
           'rt_bold': mk(rt_bold)}
    # 标题样式: 字号随级别递减(字体对象由调用方按级别生成, 这里只做度量包装)
    for name, font in (headings or {}).items():
        if font is not None:
            out[name] = mk(font)
    # 西文变体(latin/latin_bold/latin_h1...): 只包度量, 排版层按词块换用
    for name, font in (latin or {}).items():
        if font is not None:
            out[name] = mk(font)
    return out


_LATIN_STYLE_KEYS = ('latin', 'latin_bold', 'latin_italic', 'latin_bold_italic')


def reader_latin_map(fonts):
    """样式名 -> 西文样式名映射; fonts 里没有西文变体时返回空表(西文继续用正文字体)。"""
    if not fonts or 'latin' not in fonts:
        return {}
    m = {'base': 'latin', 'bold': 'latin_bold',
         'italic': 'latin_italic', 'bold_italic': 'latin_bold_italic'}
    for lv in range(1, 7):
        if 'latin_h%d' % lv in fonts:
            m['h%d' % lv] = 'latin_h%d' % lv
    return m


# 字体/样式度量跨阅读窗复用: 宽度缓存挂在 StyleMetrics 上, 复用同一份度量对象才能让
# 第二次开窗省掉"逐字量宽"的冷启动开销(Windows Tk 单次 font measure ~0.2ms, 万字章节约 200ms+)
_FONT_CACHE: dict = {}
_STYLE_CACHE: dict = {}
# 标题样式名(h1-h6): 字体按级别递减, 都按粗体渲染(注音也要跟粗体)
_HEADING_FONT_NAMES = frozenset('h%d' % _i for _i in range(1, 7))

# 西文用独立字体族: 中文字体的拉丁字形多按等宽设计, 且 hinting 面向汉字栅格。
# 衬线中文体配衬线西文, 其余配无衬线西文。
_TOC_HL_BG = '#FFD8CB'  # 目录跳转锚点行底色(与h1-h6标题黄底区分)
_LATIN_SERIF = ('Cambria', 'Georgia', 'Times New Roman')
_LATIN_SANS = ('Segoe UI', 'Arial')
_SERIF_CJK = ('宋', '楷', '仿', '明朝', 'Mincho', 'Song', 'Serif')


def _latin_families(fam):
    """按中文字体名返回优先使用的西文字体候选。"""
    f = str(fam or '')
    return _LATIN_SERIF if any(k in f for k in _SERIF_CJK) else _LATIN_SANS
_latin_fam_cache: dict = {}   # (解释器, 中文字体族) -> 西文字体族


def _is_bold_style(name):
    """判断字体样式是否按粗体渲染(粗体/粗斜体/标题h1-h6/西文粗体)。"""
    return bool(name) and (name.startswith(('bold', 'latin_bold'))
                           or name in _HEADING_FONT_NAMES)


def shared_font(anchor, family, size, weight='normal', slant='roman'):
    """按(解释器, 字体, 字号, 字重, 字形倾斜)复用 tkfont.Font 对象。"""
    try:
        key = (id(anchor.tk), str(family), int(size), str(weight), str(slant))
    except Exception:
        return tkfont.Font(family=family, size=int(size), weight=weight, slant=slant)
    f = _FONT_CACHE.get(key)
    if f is None:
        try:
            f = tkfont.Font(root=anchor, family=family, size=int(size),
                            weight=weight, slant=slant)
        except Exception:
            return tkfont.Font(family=family, size=int(size), weight=weight, slant=slant)
        _FONT_CACHE[key] = f
    return f


def shared_styles(fonts):
    """按字体身份复用样式度量(含宽度缓存), 避免每次开阅读窗都重新量宽。"""
    _base_keys = ('base', 'bold', 'rt', 'italic', 'bold_italic', 'rt_bold')
    base = {k: fonts[k] for k in _base_keys if k in fonts}
    latin = {k: v for k, v in fonts.items()
             if (k in _LATIN_STYLE_KEYS or k.startswith('latin_h')) and v is not None}
    heads = {k: v for k, v in fonts.items()
             if k not in _base_keys and k not in latin and v is not None}
    try:
        key = tuple((k, id(v)) for k, v in sorted(fonts.items()) if v is not None)
    except Exception:
        return build_styles(headings=heads, latin=latin, **base)
    st = _STYLE_CACHE.get(key)
    if st is None:
        st = build_styles(headings=heads, latin=latin, **base)
        _STYLE_CACHE[key] = st
    return st


# 傍点圆点用独立字体渲染: 字号只跟排版层给的直径走, 与正文/注音字号完全解耦。
# Segoe UI 的 U+2022 在 21pt 时着墨正好 7x7 px(与原先 4x4 超采样位图的直径一致), 边缘由 GDI
# 抗锯齿; 文字 item 比重绘时逐点做 alpha 合成的位图便宜约一倍, 也不受正文字体拉丁字形走形影响
_DOT_FAMILY = 'Segoe UI'
_DOT_CHAR = '\u2022'
# 直径 -> (字号, 圆心相对 anchor='s' 锚点的上抬量): 字体 hinting 把着墨量化到整像素, 只能查表
# 表值由 GDI 截图实测各字号的着墨尺寸/位置得到(U+2022 在 11pt/14pt/17pt/21pt 分别着墨 4/5/6/7 px)
_DOT_SIZE_TABLE = {3: (9, 7.0), 4: (11, 9.5), 5: (14, 11.0), 6: (17, 13.5),
                   7: (21, 16.0), 8: (23, 18.5), 9: (26, 21.0), 10: (29, 22.5),
                   11: (32, 25.5), 12: (35, 27.0)}


class ReaderTheme:
    """阅读区配色。"""

    def __init__(self, bg='#FFFFFF', fg='#222222', rt_fg='#666666',
                 sel_bg='#B5D3F0', img_bg='#FFFFFF', cur_bg='#DDEBFF',
                 img_cur_bg='#FFF2A8'):
        """保存阅读区配色(bg/fg/注音色/选区色/图片底色/游标色)"""
        self.bg = bg
        self.fg = fg
        self.rt_fg = rt_fg
        self.sel_bg = sel_bg
        self.img_bg = img_bg
        self.cur_bg = cur_bg
        self.img_cur_bg = img_cur_bg


class FlatScrollbar(tk.Frame):
    """阅读窗专用扁平滚动条: 不画轨道, 滑块只在鼠标悬停/拖动时出现。

    ttk.Scrollbar 走系统原生绘制, 深色主题下仍是一条亮色(和深色阅读区割裂), 且宽度/箭头不受控;
    这里自绘: 只保留阅读窗用到的接口(set/pack/pack_forget/winfo_reqwidth/apply_theme),
    画布 yscrollcommand 回调的 set(first, last) 直接驱动滑块。轨道底色取阅读区同色, 平时整条隐形。"""

    WIDTH = 15

    def __init__(self, master, command=None, **kw):
        """建一条竖向扁平滚动条(command 为画布的 yview)。"""
        super().__init__(master, bd=0, highlightthickness=0, width=self.WIDTH, **kw)
        self._cmd = command
        self._first, self._last = 0.0, 1.0
        self._drag = None       # (按下时的y, 按下时的first), 拖动滑块用
        self._hover = False
        self.enabled = True     # 翻页模式停用: 只占位不绘制不响应鼠标
        self._colors = ('#FFFFFF', '#C8C8C8', '#9E9E9E')  # (底色=阅读区, 滑块, 拖动滑块)
        self.pack_propagate(False)
        self.cv = tk.Canvas(self, width=self.WIDTH, height=60, bg=self._colors[0], bd=0,
                            highlightthickness=0, takefocus=0)
        self.cv.pack(fill="both", expand=True)
        self.cv.bind("<Configure>", lambda e: self._draw())
        self.cv.bind("<Enter>", self._on_enter)
        self.cv.bind("<Leave>", self._on_leave)
        self.cv.bind("<ButtonPress-1>", self._on_press)
        self.cv.bind("<B1-Motion>", self._on_move)
        self.cv.bind("<ButtonRelease-1>", self._on_release)

    def apply_theme(self, theme):
        """按阅读主题换配色(底色与阅读区同色, 深色下不会留一条亮条)。"""
        self._colors = (('#1E1E1E', '#4A4A4A', '#6E6E6E') if theme == 'dark'
                        else ('#FFFFFF', '#C8C8C8', '#9E9E9E'))
        try:
            self.config(bg=self._colors[0])
            self.cv.config(bg=self._colors[0])
        except tk.TclError: pass
        self._draw()

    def set_enabled(self, on):
        """启用/停用(翻页模式停用): 停用时整条隐形, 不绘制也不响应鼠标, 但仍在原位占宽。"""
        self.enabled = bool(on)
        if not self.enabled:
            self._hover = False
            self._drag = None
        self._draw()

    def set(self, first, last):
        """yscrollcommand 回调: 记录可视比例并重画滑块(整篇可见时不画滑块)。"""
        try:
            self._first, self._last = float(first), float(last)
        except (TypeError, ValueError):
            return
        self._draw()

    def _span(self):
        """返回可视比例, 取 1.0 表示整篇都可见(不需要滑块)。"""
        return max(0.0, min(1.0, self._last - self._first))

    def _thumb(self):
        """滑块几何: (上端, 下端), 整篇可见时返回 None。滑块最小 24px, 便于按住拖动。"""
        span = self._span()
        if span >= 0.999:
            return None
        h = max(1, self.cv.winfo_height())
        th = max(24, int(round(span * h)))
        th = min(th, h)
        top = int(round(self._first * h))
        return max(0, min(top, h - th)), max(0, min(top, h - th)) + th

    def _draw(self):
        """重画滑块: 轨道不画(底色与阅读区一致, 整条隐形), 滑块只在悬停/拖动时出现。"""
        try:
            w = max(1, self.cv.winfo_width())
            h = max(1, self.cv.winfo_height())
        except tk.TclError:
            return
        self.cv.delete("all")
        if not self.enabled or not (self._hover or self._drag):
            return  # 停用(翻页模式)或鼠标不在滚动条上: 不留任何痕迹
        box = self._thumb()
        if box is None:
            return
        _, thumb, hot = self._colors
        y0, y1 = box
        self.cv.create_rectangle(2, y0, w - 2, y1, fill=hot if self._drag else thumb, outline="")

    def _on_enter(self, _e=None):
        """鼠标进入: 滑块出现。"""
        if not self.enabled:
            return
        self._hover = True
        self._draw()

    def _on_leave(self, _e=None):
        """鼠标离开: 滑块消失(拖动中即使移出也保持显示)。"""
        self._hover = False
        self._draw()

    def _on_press(self, e):
        """按下: 落在滑块上则开始拖动, 落在轨道上则把滑块中心跳到点击处。"""
        if not self.enabled:
            return
        box = self._thumb()
        if box is None or self._cmd is None:
            return
        y0, y1 = box
        if y0 <= e.y <= y1:
            self._drag = (e.y, self._first)
        else:
            h = max(1, self.cv.winfo_height())
            span = self._span()
            self._cmd('moveto', max(0.0, min(1.0 - span, (e.y / h) - span / 2.0)))
        self._draw()

    def _on_move(self, e):
        """拖动滑块: 按位移比例移动可视区间。"""
        if not self.enabled or not self._drag or self._cmd is None:
            return
        y0, f0 = self._drag
        h = max(1, self.cv.winfo_height())
        span = self._span()
        self._cmd('moveto', max(0.0, min(1.0 - span, f0 + (e.y - y0) / h)))
        self._draw()

    def _on_release(self, _e=None):
        """松开: 结束拖动。"""
        self._drag = None
        self._draw()


class CanvasReader:
    """把 reader_view 的内容画到 Canvas 上, 并提供选区/命中/滚动。"""

    # item 分组标签: 换主题时按组改颜色, 不用逐 item 记
    TAG_BASE = 'rbase'
    TAG_RT = 'rrt'
    TAG_RULE = 'rrule'
    TAG_IMG = 'rimg'
    TAG_PH = 'rph'
    TAG_SEL = 'rsel'
    TAG_CUR = 'rcur'
    TAG_IMGCUR = 'rimgcur'
    TAG_DECO = 'rdeco'   # 下划线/删除线
    TAG_EMPH = 'remph'   # 傍点(字上方重点)
    TAG_ARROW = 'rarrow'  # 翻页模式下的左右渐隐箭头

    def __init__(self, canvas, engine: LayoutEngine, theme: ReaderTheme,
                 fonts: dict, ruby_gap: float = 1.0, pad_x: float = 14.0,
                 pad_y: float = 14.0):
        """绑定画布/排版引擎/主题/字体与边距, 初始化选区游标等交互状态"""
        self.canvas = canvas
        self.engine = engine
        self.theme = theme
        self.fonts = fonts              # {'base':Font,'bold':Font,'rt':Font,'italic':...,'bold_italic':...}
        self.ruby_gap = ruby_gap
        self.pad_x = pad_x
        self.pad_y = pad_y
        self.line_spacing = 1.0         # 行距倍数(1.0=默认, 可调)

        self.text = ''
        self.boxes = []
        self.style_ranges = []
        self.deco = []                  # [(start, end, 'underline'/'strike')] 装饰区间
        self.emph = []                  # [(start, end)] 傍点区间
        self.layout = None
        self._layout_text = None        # 当前版面对应的显示文本(对象同一性): 判断"版面属于旧章"用
        self.layout_final = False       # 版面是否已整版排完(分块排版中途为False, 不能据此定位)
        self.width = 0
        self.page_mode = False          # 翻页模式(整页翻动 + 页码显示)
        self.page_scope = 'chapter'     # 翻页范围: 'chapter'=章内(本章html区间) / 'global'=全书
        self.page_boundary = None       # 翻页越界回调(返回True表示已由外部跨文件翻页处理)
        self.page_listener = None       # 页码变化回调(工具栏显示"当前页/总页数")
        self._wheel_acc = 0             # 翻页模式下的滚轮累计量(达到阈值才翻页)
        self._edge_press = None         # 边缘热区按下待定: (按下时刻, 步进, x, y); 只有短按(不拖不按久)才翻页
        self._arrow_ids = {'left': [], 'right': []}   # 左右翻页箭头的 item id
        self._arrow_alpha = {'left': 0.0, 'right': 0.0}   # 箭头当前透明度(0=隐藏)
        self._arrow_target = {'left': 0.0, 'right': 0.0}  # 箭头透明度目标(缓动用)
        self._arrow_job = None          # 箭头缓动的 after 任务 id

        self._drawn = {}                # 行号 -> item id 列表
        self._span_key = None           # 装饰/傍点区间按行索引的缓存键
        self._deco_by_line = {}
        self._emph_by_line = {}
        self._sel = None                # (start, end) 显示偏移
        self._cursor = None             # 同步游标偏移
        self._img_cur = None            # 临时高亮的图片偏移
        self._anchor = None             # 拖拽锚点
        self._drag = False
        self._prog_token = 0            # 分块排版令牌: 新一次重排作废未跑完的旧生成器
        self._image_at = {}             # 偏移 -> 图片记录
        self._dot_glyphs = {}           # 直径 -> (字体, 上抬量) 傍点字形参数(Segoe UI 不可用时为 None)
        self._dot_families = None       # 本解释器可用字体族集合(首次取傍点字形时查一次)
        self._map_retry = 0             # 画布未映射时 repaint 的重试计数(几何就绪后补画)
        # 画布映射前 winfo_height() 恒为 1, 但首屏行数/可见范围可以按"预期画布高度"先算:
        # 窗口 alpha=0 尚未显形时就把首屏 item 建好, 显形那一刻直接出字, 不必等映射后再补画
        self.view_h = 0
        self._canvas_h = 0              # 本次 repaint 采用的高度(映射前取 view_h 预期值)
        self.scrollbar = None           # 可选: 外部滚动条(用于转发 yscrollcommand)
        self._region_cache = None       # 上次设置的 scrollregion(值未变就不重设, 避免翻页闪帧)
        # 注: 图片开窗即解码, 不用按需回调

        canvas.config(bg=theme.bg, highlightthickness=0, bd=0)

    # ---------- 内容 ----------
    def set_content(self, text: str, boxes, style_ranges=(), images=None, do_relayout=True,
                    deco=(), emph=(), scroll_to=None):
        """text: 显示文本; boxes: InlineBox 列表; images: {offset: {'photo','w','h','src'}}
        style_ranges: [(start, end, 样式名)] 字体样式; deco: 下划线/删除线区间; emph: 傍点区间
        do_relayout=False 时交给调用方分块排版(边排边显示)
        scroll_to: 首帧直接画在该显示偏移处(跳转用: 省掉"先画页首再重画目标"的第二次整屏绘制)"""
        self.text = text
        self.boxes = list(boxes)
        self.style_ranges = list(style_ranges)
        self.deco = list(deco or ())
        self.emph = list(emph or ())
        self._image_at = dict(images or {})
        self._sel = None
        self._cursor = None
        self._img_cur = None
        self._anchor = None
        self._sync_image_boxes()
        if do_relayout:
            self.relayout(scroll_to=scroll_to)

    def apply_layout(self, layout, incremental=False, update_region=True, scroll_to=None):
        """用给定排版结果刷新画布; incremental=True复用已画行只补画新行, update_region=False时整篇排完再刷scrollregion(避免每块整屏重绘)
        scroll_to: 绘制前先把视口停在目标偏移: 跳转时只画目标那一屏, 不先画页首再重画(冷字形重绘一次 ~60~120ms)"""
        self.layout = layout
        self._layout_text = self.text
        if update_region:
            # 页模式下滚动区域要够到"末页页首+页高": 否则末页内容不满一屏时
            # yview 会贴底, 视口顶落在上一页某行中间 -> 行被裁断
            self._sync_page_region()
        if scroll_to is not None:
            self._scroll_before_paint(scroll_to)
        if not incremental:
            self._clear_items()
        self.repaint()
        self._paint_overlays()
        self.notify_page()

    def _scroll_before_paint(self, offset):
        """绘制前把视口停在目标偏移(与 reveal_offset 同口径: 目标落在视口上部 1/3)。

        落点必须与 reveal_offset 完全一致: 否则画完再调 reveal_offset 会判定"不在舒适区"再滚一次,
        等于白画一屏。与 _goto_page 的区别: 不预先画目标页 —— 调用方紧接着就会 repaint。"""
        if not self.layout or self.layout.total_height <= 0:
            return
        try:
            y = self.layout.offset_y(offset)
        except Exception:
            return
        if self.page_mode:
            tops = self._page_tops()
            if not tops:
                return
            page = min(len(tops) - 1, max(0, self._page_of_y(y)))
            frac = max(0.0, min(1.0, tops[page] / max(1.0, self._page_region_height())))
        else:
            h = self.page_height() or 400.0
            frac = max(0.0, min(1.0, (y - h / 3.0) / max(1.0, self._page_region_height())))
        try:
            self.canvas.yview_moveto(min(1.0, frac))
        except tk.TclError:
            pass

    def set_images(self, images, on_layout_ready=None):
        """图片异步解码完成后补进来; 尺寸变了要重排(影响断行), 否则只重画那一行"""
        # on_layout_ready: 版面最终就绪(重排跑完或无需重排)时回调, 供调用方刷新版面缓存
        # 返回 True=已绘制(或已重排); False=版面还没建好(调用方稍后补绘一次)
        changed = False
        for off, rec in (images or {}).items():
            self._image_at[off] = rec
            w = float(rec.get('w') or 0)
            h = float(rec.get('h') or 0)
            for b in self.boxes:
                if b.kind == 'image' and b.offset == off:
                    if abs(b.width - w) > 0.5 or abs(b.height - h) > 0.5:
                        b.width = w
                        b.height = h
                        changed = True
                    break
        if changed:
            self.relayout_progressive(on_layout_ready)
            return True
        if self.layout is None:
            return False
        handled = False
        for off in (images or {}):
            li = self.layout.line_of_offset(off)
            if li >= 0:
                # 视口内的行立即重画; 视口外的行只更新记录(滚入时按新图绘制) 不建离屏 item
                if li in self._drawn:
                    self._repaint_line(li)
                handled = True
        if on_layout_ready is not None:
            if not self.layout_final:
                # 分块排版中途的版面只含前半部分: 不能当最终版面回调给调用方定位/缓存,
                # 让调用方稍后补绘一次, 等 relayout_progressive 排完再回调
                return False
            on_layout_ready(self.layout)
        return handled

    def clear_images(self, relayout=True):
        """清掉图片(切章/关窗时调用)。"""
        self._image_at.clear()
        for b in self.boxes:
            if b.kind == 'image':
                b.width = 0.0
                b.height = 0.0
        if relayout and self.layout is not None:
            self.relayout()

    def _sync_image_boxes(self):
        """图片盒子的尺寸跟随图片记录(占位图/真图)。"""
        for b in self.boxes:
            if b.kind != 'image':
                continue
            rec = self._image_at.get(b.offset)
            if rec:
                b.width = float(rec.get('w') or 0)
                b.height = float(rec.get('h') or 0)

    # ---------- 排版 ----------
    def _resolve_width(self, width=None):
        """解析排版宽度: 显式宽度 > 上次有效宽度 > 画布实测 > 600"""
        # 画布未映射时 winfo_width() 返回1, 按1px排会排成"每行一个字"(大章节白排几万行); 沿用上次有效宽度也让图片解码触发的重排与正文同宽(不来回抖)
        try:
            w = float(width or 0)
        except (TypeError, ValueError):
            w = 0.0
        if w <= 1:
            try:
                w = float(self.width or 0)
            except (TypeError, ValueError):
                w = 0.0
        if w <= 1:
            try:
                w = float(self.canvas.winfo_width() or 0)
            except tk.TclError:
                w = 0.0
        if w <= 1:
            w = 600.0
        return w

    def relayout(self, width=None, scroll_to=None):
        """按当前宽度整版重排并重画(同步一次性完成); scroll_to=首帧直接画在该显示偏移处"""
        self.width = self._resolve_width(width)
        # 注音盒子的宽度是按旧字体量出来的: 重排前清掉, 让引擎用当前字体重量
        for b in self.boxes:
            if b.kind == 'ruby':
                b.base_width = b.rt_width = b.rt_height = 0.0
                b.width = 0.0
        self.layout = self.engine.layout(
            self.text, boxes=self.boxes, style_ranges=self.style_ranges,
            width=self.width, default_style='base', rt_style='rt',
            ruby_gap=self.ruby_gap, pad_x=self.pad_x, pad_y=self.pad_y,
            line_spacing=self.line_spacing, emph_ranges=self.emph)
        self.layout_final = True
        self._region_cache = None      # 版面重排: 滚动区域要按新总高重算
        self.apply_layout(self.layout, scroll_to=scroll_to)

    def _screen_lines(self, lines):
        """首屏要排够多少行: 按画布实测高度和实测行高算(未映射时按 800px 估)。 多留 8 行余量: 首屏略多排几行, 避免首帧只显示半屏。"""
        try:
            h = float(self.canvas.winfo_height() or 0)
        except tk.TclError:
            h = 0.0
        if h <= 1:
            h = float(self.view_h or 0)
        if h <= 1:
            h = 800.0
        lh = 0.0
        for ln in lines[:6]:
            lh = max(lh, float(getattr(ln, 'bottom', 0.0) - getattr(ln, 'top', 0.0)))
        if lh <= 0:
            lh = 24.0
        return int(h / lh) + 8

    def relayout_progressive(self, on_layout_ready=None, width=None):
        """分块重排边排边让出事件循环; 首次排版排够一屏即整屏画出, 已有版面时保持旧版面到新排版就绪; on_layout_ready回调最终版面"""
        self.width = self._resolve_width(width)
        w_start = self.width  # 本链路排版宽度: 被新排版取代转后台收尾时用它merge(当前self.width可能已是新章的)
        self._prog_token += 1
        token = self._prog_token
        self.layout_final = False  # 分块期间版面只含前半部分, 定位必须等最终版面
        # 首屏提前画: 没有版面, 或画布上挂的还是旧内容(切章后 layout.text 不是当前 text)。
        # 切章时旧版面显示的是上一章 —— "保持旧版面到新排版就绪"只会让新章内容等整章排完才出现
        # (大章数秒), 快速连切时中间章节永远出不来; 这种情况必须首屏排够立即换画。
        first = (self.layout is None or not getattr(self.layout, 'lines', None)
                 or self._layout_text is not self.text)
        try:
            gen = self.engine.layout_iter(
                self.text, boxes=self.boxes, style_ranges=self.style_ranges,
                width=self.width, default_style='base', rt_style='rt',
                ruby_gap=self.ruby_gap, pad_x=self.pad_x, pad_y=self.pad_y,
                line_spacing=self.line_spacing, emph_ranges=self.emph)
        except Exception:
            self.relayout()
            if on_layout_ready is not None:
                on_layout_ready(self.layout)
            return
        lines = []
        shown = False
        done = False
        _dbg = os.environ.get('READER_PROF')
        # 首屏画完到窗口真正映射之间的这段时间, 后台排版先让路(见 step 里的说明)
        _map_deadline = [0.0]

        def _paint(incremental=False):
            """把累计行合并成版面并上屏(incremental=只补画新增行)"""
            nonlocal shown
            lay = self.engine.merge(list(lines), self.width, pad_x=self.pad_x)
            self.apply_layout(lay, incremental=incremental)
            if not shown:
                _map_deadline[0] = time.perf_counter() + 2.0
            shown = True

        def _pump():
            """取下一段累计行。返回 False 表示排版已结束(版面已换好)"""
            nonlocal lines, done
            try:
                lines = next(gen)  # 生成器每段yield累计行表(同一list对象), 必须保留引用
            except StopIteration:
                _paint(incremental=shown)
                self.layout_final = True  # 整版排完: 之后才允许据此定位
                if on_layout_ready is not None:
                    on_layout_ready(self.layout)
                done = True
                return False
            except Exception:
                self.relayout()
                if on_layout_ready is not None:
                    on_layout_ready(self.layout)
                done = True
                return False
            return True

        if first:
            # 首屏一口气排够再画: 分块 yield 每取一段都要过一趟事件循环(实测 ~30ms/趟,
            # 首屏要十几趟才够一屏 = ~700ms 才出字); 首屏的行直接同步排出来,
            # 首帧只等排版本身。300ms 兜底: 超长/异常版面不至于卡死主线程
            _deadline = time.perf_counter() + 0.30
            _dbg = os.environ.get('READER_PROF')
            while len(lines) < self._screen_lines(lines):
                if not _pump():
                    return
                if time.perf_counter() >= _deadline:
                    if _dbg:
                        print('[prog] sync break deadline lines=%d screen=%d' % (
                            len(lines), self._screen_lines(lines)))
                    break
            if _dbg:
                print('[prog] sync paint lines=%d screen=%d abs=%.0f' % (
                    len(lines), self._screen_lines(lines), time.perf_counter() * 1e3))
            _paint()

        def _bg_finish(gen_bg, lines_bg, w_bg, cb_bg):
            """被新排版取代的旧生成器转后台无绘制跑完并入版面缓存。

            整版排版尚未完成时若发生切章, 旧链路会被令牌作废; 若直接丢弃则版面永远排不完、
            永远进不了缓存, 切回时只能整章重排。这里不再上屏(画布已属于新章), 只把剩余块排完,
            排完后回调(_fin)把整版版面写入缓存; 回调里的定位落地对旧章是空操作
            (_reader_layout_ready 校验 cview.layout is ent[0] 不成立)。"""
            done_bg = [False]

            def _step():
                if done_bg[0]:
                    return
                try:
                    if not self.canvas.winfo_exists():
                        return
                except tk.TclError:
                    return
                try:
                    lines_bg = next(gen_bg)
                except StopIteration:
                    done_bg[0] = True
                    try:
                        lay = self.engine.merge(list(lines_bg), w_bg, pad_x=self.pad_x)
                    except Exception:
                        return
                    if cb_bg is not None:
                        cb_bg(lay)
                    return
                except Exception:
                    done_bg[0] = True
                    return
                try:
                    self.canvas.after(3, _step)
                except tk.TclError:
                    pass

            self.canvas.after(3, _step)

        def step():
            """分块排版一步: 取下一段行, 够一屏先整屏画出, 再用after让出事件循环"""
            nonlocal lines, shown
            if token != self._prog_token:
                # 已被更新的重排取代: 旧生成器转后台跑完入缓存(不再上屏), 不再直接丢弃
                if not done:
                    _bg_finish(gen, lines, w_start, on_layout_ready)
                return
            if done:
                return
            # 首屏已画好但窗口还没映射: 后台排版先让路。排版块单块可达数百ms(冷字形/字体回退),
            # 这些块会把 Tk 的映射事件往后推同样久 —— 首屏可见时间就被拖长了。
            # 窗口一旦映射立即继续(通常只等十几ms); 2s 兜底防止窗口始终不显示时排版停摆
            if first and shown and time.perf_counter() < _map_deadline[0]:
                try:
                    if not self.canvas.winfo_ismapped():
                        self.canvas.after(16, step)
                        return
                except tk.TclError:
                    return
            _tp0 = time.perf_counter()
            if not _pump():
                return
            if os.environ.get('READER_PROF'):
                print('[prog] step lines=%d %.0fms' % (
                    len(lines), (time.perf_counter() - _tp0) * 1e3))
            if first and not shown and len(lines) >= self._screen_lines(lines):
                # 够一屏了: 先按当前累计行换版面并整屏画一次, 文字一次出现
                _tp1 = time.perf_counter()
                _paint()
                if os.environ.get('READER_PROF'):
                    print('[prog] first-paint %.0fms lines=%d screen=%d' % (
                        (time.perf_counter() - _tp1) * 1e3, len(lines),
                        self._screen_lines(lines)))
            try:
                # 必须用非0延时: after(0) 会形成"就绪定时器"链, Tcl 事件循环在定时器耗尽前
                # 不会执行 idle 重绘, 结果所有分块在同一趟事件派发里跑完 —— 窗口仍要等全量排完
                # 才出第一帧(表现为"全量绘制才显示")。给 2ms 空档让 Tk 先处理输入/重绘
                self.canvas.after(2, step)
            except tk.TclError:
                pass

        step()

    def set_theme(self, theme: ReaderTheme):
        """换配色: 不重排只按标签批量改item颜色; 必须按item类型分组打标签, 混用会让itemconfigure报unknown option"""
        self.theme = theme
        for fn in (lambda: self.canvas.config(bg=theme.bg),
                   lambda: self.canvas.itemconfigure(self.TAG_BASE, fill=theme.fg),
                   lambda: self.canvas.itemconfigure(self.TAG_RT, fill=theme.rt_fg),
                   lambda: self.canvas.itemconfigure(self.TAG_RULE, fill=theme.rt_fg),
                   lambda: self.canvas.itemconfigure(self.TAG_DECO, fill=theme.fg),
                   lambda: self.canvas.itemconfigure(self.TAG_PH, fill=theme.img_bg)):
            try:
                fn()
            except tk.TclError:
                pass
        # 傍点用文字 item 画(颜色走 fill): 换色后重画屏上的傍点行即可
        if self.layout and self.emph:
            self._span_index()
            for _li in list(self._emph_by_line):
                self._repaint_line(_li)
        try:
            self.canvas.delete(self.TAG_ARROW)  # 底色变了: 旧箭头 item 的混色作废, 删掉重建
        except tk.TclError:
            pass
        self._arrow_ids = {'left': [], 'right': []}
        self._paint_overlays()

    # ---------- 绘制(虚拟化) ----------
    def _visible_lines(self):
        """返回当前需要绘制的行号区间(闭区间)。页模式只画当前页的行, 下一页首行不会露进视口。"""
        if not self.layout:
            return (0, -1)
        h = self._canvas_h or self.canvas.winfo_height() or 400
        if self.page_mode:
            r = self._page_line_range(self._page_index())
            if r is not None:
                return r
        top = self.canvas.canvasy(0)
        bottom = self.canvas.canvasy(h)
        return self.layout.visible_range(top, bottom)

    def _warm_gens(self, lo, hi):
        """按样式收集视口内字符, 返回预热生成器列表(实验用)。"""
        if not self.layout:
            return []
        per = {}
        for li in range(lo, hi + 1):
            for cell in self.layout.lines[li].cells:
                if cell.kind == 'text' and cell.text:
                    per.setdefault(cell.style, []).append(cell.text)
                elif cell.kind == 'box' and cell.box is not None:
                    b = cell.box
                    if b.kind == 'ruby':
                        if b.base_text:
                            per.setdefault('base', []).append(b.base_text)
                        if b.rt_text:
                            per.setdefault('rt', []).append(b.rt_text)
        gens = []
        for style, parts in per.items():
            st = style if style in self.engine.styles else 'base'
            gens.append(self.engine.warm_tk_iter(st, ''.join(parts)))
        return gens

    def repaint(self):
        """把视口内的行画出来, 把视口外的行 item 删掉。"""
        if not self.layout:
            return
        if os.environ.get('READER_PROF'):
            try:
                print(f'[prof]     repaint enter abs={time.perf_counter()*1000:.0f} '
                      f'h={self.canvas.winfo_height()} retry={self._map_retry}')
            except tk.TclError:
                pass
        # 画布尚未映射/布局(高度<=1)时 visible_range 为空, 直接画会一行都不出且之后无人再触发;
        # 短促重试等几何就绪(上限50次≈1s, 防止窗口长期不显示时空转)。
        # 已知预期画布高度(view_h)时, 未映射也先按预期高度把首屏 item 建好: 窗口显形那一刻
        # Tk 直接按显示列表渲染, 不必等映射后补画(实测映射到画布拿到真实高度之间 ~130ms 空白)
        try:
            h = self.canvas.winfo_height()
        except tk.TclError:
            return
        if h <= 1:
            if self._map_retry >= 50:
                return
            self._map_retry += 1
            self._canvas_h = self.view_h if self.view_h > 1 else 0
            try:
                self.canvas.after(20, self.repaint)   # 映射后再补一次(预期高度可能与真实高度不同)
            except tk.TclError:
                return
            if self._canvas_h <= 1:
                return
        else:
            self._canvas_h = 0
            self._map_retry = 0
        lo, hi = self._visible_lines()
        if hi < lo:
            return
        for li in list(self._drawn.keys()):
            if li < lo or li > hi:
                self._unpaint_line(li)
        # 一趟画完整屏: 中间不 yield, 文字"整屏一次出现"(分行续画会让正文一行行长出来)
        _t = time.perf_counter() if os.environ.get('READER_PROF') else 0
        _cpu0 = time.thread_time() if _t else 0
        _pc0 = time.process_time() if _t else 0
        if os.environ.get('READER_WARM'):
            _tw = time.perf_counter()
            _nw = 0
            if os.environ.get('READER_WARM') == 'draw':
                # 用离屏画布真画一遍(真画才会光栅化字形; measure 只查 advance 不焐热字形缓存)
                tmp = tk.Canvas(self.canvas.master, width=1, height=1)
                saved = self.canvas
                self.canvas = tmp
                try:
                    for li in range(lo, hi + 1):
                        self._paint_line(li)
                        _nw += 1
                finally:
                    self.canvas = saved
                    for ids in self._drawn.values():
                        for i in ids:
                            try: tmp.delete(i)
                            except tk.TclError: pass
                    self._drawn.clear()
                    tmp.destroy()
            else:
                for gen in self._warm_gens(lo, hi):
                    for _ in gen:
                        _nw += 1
            print(f'[prof]     warm {(time.perf_counter()-_tw)*1000:.0f}ms steps={_nw}')
        _n = 0
        if os.environ.get('READER_MICRO3'):
            import sys as _sys, traceback as _tb, threading as _th
            frames = _sys._current_frames()
            for t in _th.enumerate():
                if t.name == 'MainThread':
                    continue
                f = frames.get(t.ident)
                st = ''.join(_tb.format_stack(f)[-4:]) if f else '?'
                if 'work_queue.get(block=True)' in st or 'wait(' in st:
                    continue
                print(f'[prof]     BUSY {t.name}\n{st}')
        if os.environ.get('READER_MICRO2'):
            # 定位: 同一行同一串, 冷画 -> measure 一次 -> 再画, 看 measure 是否焐热了 create_text 的代价
            s = ''.join(c.text for c in self.layout.lines[lo].cells if c.kind == 'text')
            st = self.engine.styles['base']
            tmp = tk.Canvas(self.canvas.master, width=1, height=1)
            for i in range(2):
                _ta = time.perf_counter()
                tmp.create_text(0, 0, text=s, anchor='sw', font=self.fonts['base'])
                print(f'[prof]     cold-draw#{i} chars={len(s)} {(time.perf_counter()-_ta)*1000:.1f}ms')
            _ta = time.perf_counter()
            st.measure(s)
            print(f'[prof]     measure {(time.perf_counter()-_ta)*1000:.1f}ms')
            for i in range(2):
                _ta = time.perf_counter()
                tmp.create_text(0, 0, text=s, anchor='sw', font=self.fonts['base'])
                print(f'[prof]     warm-draw#{i} chars={len(s)} {(time.perf_counter()-_ta)*1000:.1f}ms')
            tmp.destroy()
        if os.environ.get('READER_MICRO6'):
            # 逐字定位: 首屏文本按字拆开逐个 create_text, 打印慢字(>1ms)
            _txt = ''
            for _li in range(lo, hi + 1):
                for _c in self.layout.lines[_li].cells:
                    if _c.kind == 'text':
                        _txt += _c.text
            tmp = tk.Canvas(self.canvas.master, width=1, height=1)
            _seen = set()
            _pw0 = time.perf_counter()
            _pc0 = time.process_time()
            for _ch in _txt:
                if _ch in _seen:
                    continue
                _seen.add(_ch)
                _ta = time.perf_counter()
                tmp.create_text(0, 0, text=_ch, anchor='sw', font=self.fonts['base'])
                _d = (time.perf_counter() - _ta) * 1e3
                if _d > 1:
                    print(f'[prof]     micro6 {_ch!r} U+{ord(_ch):04X} {_d:.1f}ms')
            print(f'[prof]     micro6 done unique={len(_seen)} wall={(time.perf_counter()-_pw0)*1000:.0f}ms '
                  f'pcpu={(time.process_time()-_pc0)*1000:.0f}ms')
            tmp.destroy()
        if os.environ.get('READER_MICRO5'):
            # 对照实验: 同样的画布环境, 换成一串"生僻但宋体一定有字形"的汉字, 看首次绘制是否同样慢
            _base = ''.join(chr(c) for c in range(0x4E00, 0x4E00 + 800))
            tmp = tk.Canvas(self.canvas.master, width=1, height=1)
            _ta = time.perf_counter()
            for _k in range(34):
                tmp.create_text(0, _k * 20, text=_base[_k * 14:_k * 14 + 14],
                                anchor='sw', font=self.fonts['base'])
            print(f'[prof]     micro5 ideograph 34 lines {(time.perf_counter()-_ta)*1000:.0f}ms')
            _ta = time.perf_counter()
            for _k in range(34):
                tmp.create_text(0, _k * 20, text=_base[400 + _k * 14:400 + _k * 14 + 14],
                                anchor='sw', font=self.fonts['base'])
            print(f'[prof]     micro5 ideograph#2 {(time.perf_counter()-_ta)*1000:.0f}ms')
            tmp.destroy()
        if os.environ.get('READER_MICRO'):
            import threading
            print('[prof]     threads', [t.name for t in threading.enumerate()])
            _tk = self.canvas.tk
            _ta = time.perf_counter()
            for _ in range(200):
                _tk.call('set', '_mb', '1')
            print(f'[prof]     tcl-set 200 {(time.perf_counter()-_ta)*1000:.0f}ms')
            tmp = tk.Canvas(self.canvas.master, width=1, height=1)
            _ta = time.perf_counter()
            for _ in range(200):
                tmp.create_rectangle(0, 0, 0, 0)
            print(f'[prof]     rect 200 {(time.perf_counter()-_ta)*1000:.0f}ms')
            _ta = time.perf_counter()
            for _ in range(200):
                tmp.create_text(0, 0, text='测试文字', anchor='sw', font=self.fonts['base'])
            print(f'[prof]     text 200 {(time.perf_counter()-_ta)*1000:.0f}ms')
            tmp.destroy()
        for li in range(lo, hi + 1):
            if li not in self._drawn:
                if os.environ.get('READER_PROF3'):
                    _tl = time.perf_counter()
                    self._paint_line(li)
                    _lt = ''.join(c.text for c in self.layout.lines[li].cells if c.kind == 'text')
                    print(f'[prof]       line {li} {(time.perf_counter()-_tl)*1000:.1f}ms {_lt[:40]!r}')
                else:
                    self._paint_line(li)
                _n += 1
        self._canvas_h = 0
        if _t:
            print(f'[prof]     repaint lines={lo}..{hi} painted={_n} '
                  f'items={sum(len(self._drawn[k]) for k in range(lo, hi + 1) if k in self._drawn)} '
                  f'chars={sum(len(c.text) for k in range(lo, hi + 1) if k in self._drawn for c in self.layout.lines[k].cells if c.kind == "text")} '
                  f'wall={(time.perf_counter()-_t)*1000:.0f}ms cpu={(time.thread_time()-_cpu0)*1000:.0f}ms '
                  f'pcpu={(time.process_time()-_pc0)*1000:.0f}ms '
                  f'abs={time.perf_counter()*1000:.0f} '
                  f'map={self.canvas.winfo_ismapped()} '
                  f'wh={self.canvas.winfo_width()}x{self.canvas.winfo_height()} '
                  f'tl={self.canvas.winfo_toplevel()} '
                  f'alpha={self.canvas.winfo_toplevel().attributes("-alpha")} '
                  f'ovr={self.canvas.winfo_toplevel().overrideredirect()}')
            if os.environ.get('READER_PROF2'):
                # 第二趟: 同样的行再画一次。若快 -> 首趟慢是字体/字形缓存冷; 若同样慢 -> 结构性开销
                self._clear_items()
                _t2 = time.perf_counter()
                for li in range(lo, hi + 1):
                    self._paint_line(li)
                print(f'[prof]     repaint#2 {(time.perf_counter()-_t2)*1000:.0f}ms')

    def _clear_items(self):
        """删除全部已绘制的行item并清空绘制记录"""
        for li in list(self._drawn.keys()):
            self._unpaint_line(li)
        self._drawn.clear()

    def _unpaint_line(self, li):
        """删除指定行的canvas item并移除绘制记录"""
        ids = self._drawn.pop(li, None)
        if not ids:
            return
        try:
            self.canvas.delete(*ids)
        except tk.TclError:
            pass

    def _repaint_line(self, li):
        """重画已在屏上的某一行(视口外的行滚入时再画)"""
        if li not in self._drawn:  # 视口外的行没有 item 可更新: 滚入时按最新记录绘制
            return
        self._unpaint_line(li)
        self._paint_line(li)

    def _paint_line(self, li):
        """整行一次画完: 连续同样式文本合并成一个item, 不拆字块"""
        # 排版层按词/字切分是为精确命中, 绘制层合并回整段(否则一行中文几十个item); Tk绘制成本在字形光栅化, 拆块只多付item开销与回调往返
        if not self.layout or li < 0 or li >= len(self.layout.lines):
            return
        line = self.layout.lines[li]
        ids = []
        buf = []            # [(cell.x, cell.text)]
        buf_style = None
        base_font = self.fonts['base']

        def _flush():
            """把缓冲区里同样式文本合并成一个canvas text item"""
            nonlocal buf, buf_style
            if not buf:
                return
            x = buf[0][0]
            s = ''.join(t for _, t in buf)
            st = buf_style
            buf = []
            buf_style = None
            try:
                _t0 = time.perf_counter()
                # Tk 的 anchor='sw' 把字体框底边放在 y(而不是基线): y 要加下伸高度,
                # 文字框才是 [baseline-ascent, baseline+descent], 与 cell.top/bottom 重合,
                # 选区/游标/搜索高亮的矩形才会正好包住字形(否则文字贴在高亮框左上)
                m = self.engine.styles.get(st) if st else None
                dy = float(m.descent) if m is not None else float(self.engine.styles['base'].descent)
                ids.append(self.canvas.create_text(
                    x, line.baseline + dy, text=s, anchor='sw',
                    fill=self.theme.fg, font=self.fonts.get(st, base_font),
                    tags=(self.TAG_BASE,)))
                if os.environ.get('READER_PROF4'):
                    _d = (time.perf_counter() - _t0) * 1e3
                    if _d > 4:
                        print(f'[prof]         flush {_d:.1f}ms style={st} {s[:40]!r}')
            except tk.TclError:
                pass

        for cell in line.cells:
            if cell.kind == 'text':
                t = cell.text
                if not t:
                    continue
                if buf_style is not None and cell.style != buf_style and buf:
                    _flush()
                buf_style = cell.style
                buf.append((cell.x, t))
                continue
            if buf:
                _flush()
            try:
                if cell.kind == 'box':
                    b = cell.box
                    if b is None:
                        continue
                    if b.kind == 'ruby':
                        base_x = cell.x + (cell.width - b.base_width) / 2.0
                        rt_x = cell.x + (cell.width - b.rt_width) / 2.0
                        # 底字跟随所在位置的字体样式(标题里的注音底字也要粗体), 注音跟随底字的粗体状态
                        st_name = self._style_name_at(cell.start)
                        b_font = self.fonts.get(st_name, base_font)
                        r_font = (self.fonts['rt_bold'] if _is_bold_style(st_name)
                                  else self.fonts['rt'])
                        # 同正文: anchor='sw' 的 y 是字体框底, 基线要加下伸高度
                        b_m = self.engine.styles.get(st_name) or self.engine.styles['base']
                        rt_m = self.engine.styles.get('rt_bold' if _is_bold_style(st_name) else 'rt',
                                                     self.engine.styles['rt'])
                        if b.base_text:
                            ids.append(self.canvas.create_text(
                                base_x, line.baseline + float(b_m.descent),
                                text=b.base_text, anchor='sw',
                                fill=self.theme.fg, font=b_font,
                                tags=(self.TAG_BASE,)))
                        if b.rt_text:
                            ids.append(self.canvas.create_text(
                                rt_x, cell.rt_baseline + float(rt_m.descent),
                                text=b.rt_text, anchor='sw',
                                fill=self.theme.rt_fg, font=r_font,
                                tags=(self.TAG_RT,)))
                    elif b.kind == 'hr':
                        # 分隔线: 按行高居中画一条横线(换主题时按 TAG_RULE 改颜色)
                        cy = (cell.top + cell.bottom) / 2.0
                        ids.append(self.canvas.create_line(
                            cell.x, cy, cell.x + cell.width, cy,
                            fill=self.theme.rt_fg, width=1,
                            tags=(self.TAG_RULE,)))
                    else:
                        rec = self._image_at.get(cell.start)
                        photo = rec.get('photo') if rec else None
                        if photo is None:
                            ids.append(self.canvas.create_rectangle(
                                cell.x, cell.top, cell.x + cell.width, cell.bottom,
                                fill=self.theme.img_bg, outline='',
                                tags=(self.TAG_PH,)))
                        else:
                            cy = (cell.top + cell.bottom) / 2.0
                            ids.append(self.canvas.create_image(
                                cell.x, cy, image=photo, anchor='w',
                                tags=(self.TAG_IMG,)))
            except tk.TclError:
                continue
        if buf:
            _flush()
        if self.deco or self.emph:
            self._paint_spans(line, li, ids)
        self._drawn[li] = ids

    def _style_name_at(self, offset):
        """返回该显示偏移处的字体样式名(缺省 base)。"""
        for (a, b, name) in self.style_ranges:
            if a <= offset < b:
                return name if name in self.fonts else 'base'
        return 'base'

    def _span_index(self):
        """按行索引装饰/傍点区间(版面或区间表变化时重建, 绘制时不再逐行扫全表)。"""
        key = (id(self.layout), tuple(self.deco), tuple(self.emph))
        if getattr(self, '_span_key', None) == key:
            return
        self._span_key = key
        self._deco_by_line = {}
        self._emph_by_line = {}
        if self.layout is None:
            return
        last = len(self.layout.lines) - 1
        for ranges, dst in ((self.deco, self._deco_by_line),
                            (self.emph, self._emph_by_line)):
            for r in ranges:
                a, b = int(r[0]), int(r[1])
                if b <= a:
                    continue
                li0 = self.layout.line_of_offset(a)
                li1 = self.layout.line_of_offset(b - 1)
                if li0 < 0 or li1 < 0:
                    continue
                for li in range(max(0, li0), min(last, li1) + 1):
                    dst.setdefault(li, []).append(r)

    def _cell_xs(self, cell):
        """cell 内每个字符边界的 x 坐标(按该样式字符宽度累加, 与排版量宽一致)。"""
        st = cell.style if cell.style in self.engine.styles else 'base'
        m = self.engine.styles[st]
        xs = [cell.x]
        x = cell.x
        for ch in cell.text:
            w = m.char_w.get(ch)
            if w is None:
                w = float(m.measure(ch))
                m.char_w[ch] = w
            x += w
            xs.append(x)
        return xs

    def _dot_glyph(self, diameter):
        """取(并缓存)本窗的傍点字形参数 (字体, 上抬量); Segoe UI 不可用返回 None(退回 create_oval)。"""
        d = int(round(diameter))
        if d in self._dot_glyphs:
            return self._dot_glyphs[d]
        glyph = None
        try:
            if self._dot_families is None:
                self._dot_families = set(tkfont.families(self.canvas))
            if _DOT_FAMILY in self._dot_families:
                size, lift = _DOT_SIZE_TABLE.get(d, (0, 0.0))
                if not size:  # 表外直径(超大字号)按比例外推
                    size = max(6, int(round(d * 3.0)))
                    lift = size * 0.78
                glyph = (shared_font(self.canvas, _DOT_FAMILY, size), float(lift))
        except (tk.TclError, ValueError):
            glyph = None
        self._dot_glyphs[d] = glyph
        return glyph

    def _paint_spans(self, line, li, ids):
        """画行内装饰(下划线/删除线)与傍点(字上方标重点)。"""
        self._span_index()
        deco = self._deco_by_line.get(li) if self._deco_by_line else None
        emph = self._emph_by_line.get(li) if self._emph_by_line else None
        if not deco and not emph:
            return
        base_m = self.engine.styles['base']
        fg = self.theme.fg
        # 傍点圆心由排版层给出(与注音带同层): 有注音的行点与注音同一高度, 没有注音的行也落在同一高度
        dot_y = line.emph_y
        dot_d = int(round(line.emph_r * 2.0))
        glyph = self._dot_glyph(dot_d) if dot_y >= 0 else None
        for cell in line.cells:
            if cell.kind != 'text' or not cell.text:
                continue
            c0, c1 = cell.start, cell.end
            xs = None
            if deco:
                for r in deco:
                    a, b = int(r[0]), int(r[1])
                    if b <= c0 or a >= c1:
                        continue
                    xs = xs or self._cell_xs(cell)
                    x0 = xs[max(0, a - c0)]
                    x1 = xs[min(len(xs) - 1, b - c0)]
                    if x1 - x0 < 1.0:
                        continue
                    if r[2] == 'strike':
                        y = line.baseline - base_m.ascent * 0.32
                    else:
                        y = line.baseline + 2.0
                    try:
                        ids.append(self.canvas.create_line(
                            x0, y, x1, y, fill=fg, width=1, tags=(self.TAG_DECO,)))
                    except tk.TclError:
                        pass
            if emph and dot_y >= 0:
                ri = max(2, dot_d // 2)
                for r in emph:
                    a, b = int(r[0]), int(r[1])
                    if b <= c0 or a >= c1:
                        continue
                    xs = xs or self._cell_xs(cell)
                    for k in range(max(a, c0), min(b, c1)):
                        if cell.text[k - c0].isspace():
                            continue
                        cx = int(round((xs[k - c0] + xs[k - c0 + 1]) / 2.0))
                        cy = int(round(dot_y))
                        try:
                            if glyph is not None:
                                # 独立字体(Segoe UI)按直径换字号: 字号与正文/注音无关, 边缘由 GDI 抗锯齿
                                font, lift = glyph
                                ids.append(self.canvas.create_text(
                                    cx, cy + lift, text=_DOT_CHAR, anchor='s',
                                    font=font, fill=fg, tags=(self.TAG_EMPH,)))
                            else:
                                ids.append(self.canvas.create_oval(
                                    cx - ri, cy - ri, cx + ri, cy + ri,
                                    fill=fg, outline='', tags=(self.TAG_EMPH,)))
                        except tk.TclError:
                            pass

    # ---------- 选区 / 游标 / 高亮 ----------
    def selection(self):
        """返回当前选区(起止偏移)或None"""
        return self._sel

    def set_selection(self, start, end):
        """设置选区(自动排序起止), 清游标并重画高亮层"""
        if start is None or end is None:
            self._sel = None
        else:
            s, e = sorted((int(start), int(end)))
            self._sel = (s, e) if e > s else None
        self._cursor = None
        self._paint_overlays()
        return self._sel

    def set_cursor(self, offset):
        """同步游标(源码驱动时在阅读窗标出对应位置)。"""
        self._cursor = int(offset) if offset is not None else None
        self._sel = None
        self._paint_overlays()

    def clear_cursor(self):
        """清除游标高亮并重画覆盖层"""
        self._cursor = None
        self._paint_overlays()

    def highlight_image(self, offset):
        """临时高亮某张图(对应旧的 reader_img_cur 标签)。"""
        self._img_cur = int(offset) if offset is not None else None
        self._paint_overlays()

    def _paint_overlays(self):
        """重画选区/游标/图片高亮(矩形放在文字下层)。"""
        for tag in (self.TAG_SEL, self.TAG_CUR, self.TAG_IMGCUR):
            try:
                self.canvas.delete(tag)
            except tk.TclError:
                pass
        if not self.layout:
            return
        if self._sel:
            for (x, y, w, h) in self.layout.rects_for_range(self._sel[0], self._sel[1]):
                try:
                    self.canvas.create_rectangle(x, y, x + w, y + h, fill=self.theme.sel_bg,
                                                 outline='', tags=(self.TAG_SEL,))
                except tk.TclError:
                    continue
        if self._cursor is not None:
            for (x, y, w, h) in self.layout.rects_for_range(self._cursor, self._cursor + 1):
                try:
                    self.canvas.create_rectangle(x, y, x + w, y + h, fill=self.theme.cur_bg,
                                                 outline='', tags=(self.TAG_CUR,))
                except tk.TclError:
                    continue
        if self._img_cur is not None:
            cell = self._image_cell(self._img_cur)
            if cell is not None:
                try:
                    self.canvas.create_rectangle(cell.x, cell.top,
                                                 cell.x + cell.width, cell.bottom,
                                                 fill=self.theme.img_cur_bg, outline='',
                                                 tags=(self.TAG_IMGCUR,))
                except tk.TclError:
                    pass
        for tag in (self.TAG_SEL, self.TAG_CUR, self.TAG_IMGCUR):
            try:
                self.canvas.tag_lower(tag)
            except tk.TclError:
                pass
        self.paint_page_arrows()  # repaint 清空过 item: 翻页箭头要随之重建/复位

    def _image_cell(self, offset):
        """按偏移找所在行的图片cell(供图片高亮/定位)"""
        if not self.layout:
            return None
        li = self.layout.line_of_offset(offset)
        if li < 0:
            return None
        for cell in self.layout.lines[li].cells:
            if cell.kind == 'box' and cell.box is not None and cell.box.kind == 'image' \
                    and cell.start == offset:
                return cell
        return None

    # ---------- 命中 ----------
    def hit(self, x, y):
        """控件坐标(视口相对)→(显示偏移, 命中cell); 必须减去canvasy(0)换算, 否则一滚动点击就整体错位"""
        if not self.layout:
            return (0, None)
        try:
            cx = self.canvas.canvasx(x)
            cy = self.canvas.canvasy(y)
        except tk.TclError:
            cx, cy = x, y
        off = self.layout.offset_at(cx, cy)
        cell = self.layout.cell_at(cx, cy)
        return (off, cell)

    # ---------- 交互 ----------
    def on_press(self, x, y):
        """按下: 命中偏移设为选区锚点并清空选区"""
        if not self.layout:
            return None
        off, cell = self.hit(x, y)
        self._anchor = off
        self._drag = False
        self.set_selection(off, off)
        return (off, cell)

    def on_drag(self, x, y):
        """拖拽: 用锚点到当前命中点更新选区"""
        if not self.layout or self._anchor is None:
            return None
        off, cell = self.hit(x, y)
        self._drag = True
        self.set_selection(self._anchor, off)
        return (off, cell)

    def on_release(self, x, y):
        """松开: 用 按下点->松开点 定稿选区, 不依赖拖拽途中是否收到Motion事件 (Motion丢失或被别的绑定吞掉时, 只靠Motion累积会让选区退回单字符)"""
        off, cell = self.hit(x, y) if self.layout else (0, None)
        if self.layout and self._anchor is not None and off is not None:
            self.set_selection(self._anchor, off)
        self._anchor = None
        return (off, cell)

    def cancel_press(self):
        """放弃本次按下: 撤掉锚点与空选区(边缘短按翻页时用, 不让它留下一个光标/单字选区)。"""
        self._anchor = None
        self._drag = False
        self.set_selection(None, None)

    # ---------- 滚动 ----------
    def _page_step(self, n):
        """翻页模式下前进n页: 越界时先交给外部跨文件翻页(章内/全书), 处理不了才夹到首末页。"""
        total = self._page_count()
        if total <= 0:
            return
        tgt = self._page_index() + n
        if tgt < 0 or tgt >= total:
            if self.page_boundary is not None:
                try:
                    if self.page_boundary(-1 if tgt < 0 else 1):
                        return
                except Exception:
                    pass
            tgt = min(total - 1, max(0, tgt))
        self._goto_page(tgt)
        self.notify_page()

    def scroll_lines(self, n):
        """按行滚动画布(翻页模式下整页翻动)"""
        if self.page_mode:
            self._page_step(n)
            return
        try:
            self.canvas.yview_scroll(n, 'units')
        except tk.TclError:
            pass
        self.notify_page()

    def scroll_pages(self, n):
        """按页滚动画布(翻页模式下按整页对齐)"""
        if self.page_mode:
            self._page_step(n)
            return
        try:
            self.canvas.yview_scroll(n, 'pages')
        except tk.TclError:
            pass
        self.notify_page()

    def page_hot_zone(self, width=None):
        """翻页热区宽度: 画布宽的 10%, 夹在 40~72px(窄条只贴边, 中间正文区完全不参与翻页)。"""
        w = float(width or 0)
        if w <= 1:
            try:
                w = float(self.canvas.winfo_width() or 0)
            except tk.TclError:
                w = 0.0
        if w <= 1:
            return 0.0
        return max(40.0, min(72.0, w * 0.10))

    def page_click_step(self, x, width=None):
        """翻页模式下按横坐标判定翻页方向: 左侧窄热区-1, 右侧窄热区+1, 其余区域0(不翻页)。

        热区收窄到 40~72px 边缘条: 原先左右各 25% 会把正文的大半行都变成"翻页按钮",
        与拖拽选区/点击同步冲突; 窄条 + 渐隐箭头提示(悬停才浮出), 正文区照常选字。
        非翻页模式恒返回0(点击照常做选区/源码同步)。"""
        if not self.page_mode:
            return 0
        w = float(width or 0)
        if w <= 1:
            try:
                w = float(self.canvas.winfo_width() or 0)
            except tk.TclError:
                w = 0.0
        if w <= 1:
            return 0
        zone = self.page_hot_zone(w)
        if zone <= 0:
            return 0
        if x <= zone:
            return -1
        if x >= w - zone:
            return 1
        return 0

    def _arrow_color(self, alpha):
        """把箭头颜色从画布底色渐变到前景色(Canvas 无 alpha, 用颜色混合模拟渐隐)。"""
        try:
            a = max(0.0, min(1.0, float(alpha)))
            bg = str(self.theme.bg).lstrip('#')
            fg = str(self.theme.fg).lstrip('#')
            if len(bg) < 6 or len(fg) < 6:
                return self.theme.fg
            r1, g1, b1 = int(bg[0:2], 16), int(bg[2:4], 16), int(bg[4:6], 16)
            r2, g2, b2 = int(fg[0:2], 16), int(fg[2:4], 16), int(fg[4:6], 16)
            return '#%02X%02X%02X' % (int(r1 + (r2 - r1) * a),
                                      int(g1 + (g2 - g1) * a),
                                      int(b1 + (b2 - b1) * a))
        except Exception:
            return self.theme.fg

    def paint_page_arrows(self):
        """绘制/更新左右翻页箭头: 垂直居中于视口, 横向居中于热区, 按透明度混色(0=隐藏)。"""
        if not self.page_mode:
            for side in ('left', 'right'):
                for i in self._arrow_ids.get(side, ()):
                    try:
                        self.canvas.delete(i)
                    except tk.TclError:
                        pass
                self._arrow_ids[side] = []
            return
        try:
            w = float(self.canvas.winfo_width() or 0)
            h = float(self.canvas.winfo_height() or self.view_h or 0)
            top = float(self.canvas.canvasy(0))
        except tk.TclError:
            return
        if w <= 1 or h <= 1:
            return
        zone = self.page_hot_zone(w)
        if zone <= 0:
            return
        cy = top + h / 2.0
        r = max(6.0, min(13.0, zone / 3.0))
        for side in ('left', 'right'):
            cx = zone / 2.0 if side == 'left' else w - zone / 2.0
            if side == 'left':
                pts = (cx + r, cy - r, cx + r, cy + r, cx - r, cy)
            else:
                pts = (cx - r, cy - r, cx - r, cy + r, cx + r, cy)
            a = self._arrow_alpha.get(side, 0.0)
            state = 'normal' if a > 0.02 else 'hidden'
            fill = self._arrow_color(a)
            ids = self._arrow_ids.get(side) or []
            if ids:
                try:
                    self.canvas.coords(ids[0], *pts)
                    self.canvas.itemconfigure(ids[0], fill=fill, state=state)
                    continue
                except tk.TclError:
                    ids = []
            try:
                self._arrow_ids[side] = [self.canvas.create_polygon(
                    *pts, fill=fill, outline='', state=state, tags=(self.TAG_ARROW,))]
            except tk.TclError:
                self._arrow_ids[side] = []

    def _animate_arrows(self, targets):
        """箭头透明度缓动到目标值: 每 16ms 逼近 35%, 约 6 步到位(渐隐/渐显)。"""
        for side, tgt in targets.items():
            self._arrow_target[side] = max(0.0, min(1.0, float(tgt)))
        if self._arrow_job is not None:
            return

        def _tick():
            """推进一帧箭头透明度。"""
            self._arrow_job = None
            moving = False
            for side in ('left', 'right'):
                cur = self._arrow_alpha.get(side, 0.0)
                tgt = self._arrow_target.get(side, 0.0)
                d = tgt - cur
                if abs(d) <= 0.02:
                    self._arrow_alpha[side] = tgt
                else:
                    self._arrow_alpha[side] = cur + d * 0.35
                    moving = True
            self.paint_page_arrows()
            if moving:
                try:
                    self._arrow_job = self.canvas.after(16, _tick)
                except tk.TclError:
                    self._arrow_job = None
        _tick()

    def update_page_arrows(self, x):
        """鼠标横向位置 → 淡入/淡出左右箭头; x=None(离开画布)时两侧都淡出。"""
        if not self.page_mode:
            if self._arrow_alpha.get('left') or self._arrow_alpha.get('right'):
                self._animate_arrows({'left': 0.0, 'right': 0.0})
            return
        if x is None:
            try:
                self.canvas.config(cursor='')
            except tk.TclError:
                pass
            self._animate_arrows({'left': 0.0, 'right': 0.0})
            return
        try:
            w = float(self.canvas.winfo_width() or 0)
        except tk.TclError:
            return
        zone = self.page_hot_zone(w)
        if zone <= 0:
            return
        in_zone = (x <= zone or x >= w - zone)
        try:
            self.canvas.config(cursor='hand2' if in_zone else '')
        except tk.TclError:
            pass
        if x <= zone:
            self._animate_arrows({'left': 0.5, 'right': 0.0})
        elif x >= w - zone:
            self._animate_arrows({'left': 0.0, 'right': 0.5})
        else:
            self._animate_arrows({'left': 0.0, 'right': 0.0})

    def wheel_lines(self, n):
        """滚轮滚动: 连续模式逐行滚, 翻页模式累计到阈值才翻页(一格滚轮翻整屏太跳)。"""
        if not self.page_mode:
            self.scroll_lines(n)
            return
        self._wheel_acc += n
        if abs(self._wheel_acc) < 2:
            self.notify_page()
            return
        step = 1 if self._wheel_acc > 0 else -1
        self._wheel_acc = 0
        self._page_step(step)

    # ---------- 翻页模式 / 页码 ----------
    def page_height(self):
        """单页高度(取画布可视高度; 未映射时用预期高度)。"""
        try:
            h = float(self.canvas.winfo_height() or 0)
        except tk.TclError:
            h = 0.0
        if h <= 1:
            h = float(self.view_h or self._canvas_h or 0)
        return h

    def _page_count(self):
        """总页数(按行顶切页: 页首对齐行顶, 行/注音不会被页边界切断); 版面/高度未就绪返回0。"""
        return len(self._page_tops())

    def _page_tops(self):
        """页首滚动位置表(按当前画布高度按行切页, 页边界留安全余量)。"""
        if not self.layout or self.layout.total_height <= 0:
            return []
        h = self.page_height()
        if h <= 1:
            return []
        try:
            return self.layout.page_tops(h, self.pad_y)
        except Exception:
            return []

    def _page_region_height(self):
        """滚动区域高度: 页模式需够到末页页首+页高, 保证每页都能精确贴顶(末页不贴底裁行);
        非页模式在末尾留一个 pad, 滚到底时末行字形也不会贴视口底被裁。"""
        if not self.layout:
            return 0.0
        total = float(self.layout.total_height)
        if self.page_mode:
            tops = self._page_tops()
            if tops:
                total = max(total, tops[-1] + self.page_height())
        else:
            total += self.pad_y
        return total

    def _sync_page_region(self):
        """按当前模式刷新滚动区域(页模式放大到末页贴顶所需高度)。
        值未变则跳过: 重设 scrollregion 会让 Tk 重算视口, 翻页时每次都设会闪一帧。"""
        if not self.layout:
            return
        region = (0, 0, self.width, self._page_region_height())
        if getattr(self, '_region_cache', None) == region:
            return
        try:
            self.canvas.configure(scrollregion=region)
            self._region_cache = region
        except tk.TclError:
            pass

    def _page_line_range(self, page):
        """第 page 页的行下标闭区间(lo, hi); 版面/高度未就绪返回 None。"""
        if not self.layout or self.layout.total_height <= 0:
            return None
        h = self.page_height()
        if h <= 1:
            return None
        try:
            ranges = self.layout.page_line_ranges(h, self.pad_y)
        except Exception:
            return None
        if not ranges:
            return None
        page = min(len(ranges) - 1, max(0, int(page)))
        i0, i1 = ranges[page]
        return (i0, max(i0, i1 - 1))

    def _prepaint_page(self, page):
        """滚动到目标页之前先把该页的行画好: 滚动那一刻视口内已有内容, 不会闪一帧空白。
        画布 item 用的是绝对坐标, 与当前视口无关, 因此可以先画后滚。"""
        r = self._page_line_range(page)
        if r is None:
            return
        lo, hi = r
        for li in range(lo, hi + 1):
            if li not in self._drawn:
                self._paint_line(li)

    def _page_index(self):
        """当前页下标(从0起)。"""
        tops = self._page_tops()
        if not tops:
            return 0
        try:
            top = float(self.canvas.canvasy(0))
        except tk.TclError:
            top = 0.0
        top = max(0.0, top)
        # 视口顶已到末页页首(末页内容不满一屏时贴底): 判为末页, 避免页码来回跳
        if top >= tops[-1] - 1.0:
            return len(tops) - 1
        return max(0, min(len(tops) - 1, bisect.bisect_right(tops, top + 2.0) - 1))

    def _goto_page(self, page):
        """滚到第 page 页(0起)的页首(页首行顶上方留 pad, 不贴边)。"""
        if not self.layout:
            return
        self._sync_page_region()
        tops = self._page_tops()
        if not tops:
            return
        page = min(len(tops) - 1, max(0, int(page)))
        self._prepaint_page(page)   # 先画后滚: 滚动瞬间视口内已有内容, 不闪空白帧
        region = max(1.0, self._page_region_height())
        frac = max(0.0, min(1.0, tops[page] / region))
        try:
            self.canvas.yview_moveto(frac)
        except tk.TclError:
            pass

    def _page_of_y(self, y):
        """画布 y 坐标所在页下标(与页首表同口径)。"""
        if not self.layout:
            return 0
        h = self.page_height()
        if h <= 1:
            return 0
        try:
            return self.layout.page_of_y(float(y), h, self.pad_y)
        except Exception:
            return 0

    def _snap_page_if_misaligned(self):
        """页模式: 滚动位置偏离页首(如拖动滚动条)时拉回当前页页首, 避免页边界裁断。"""
        if not self.page_mode or not self.layout:
            return
        tops = self._page_tops()
        if not tops:
            return
        try:
            top = float(self.canvas.canvasy(0))
        except tk.TclError:
            return
        idx = self._page_index()
        if abs(top - tops[idx]) <= 1.0:
            return
        self._goto_page(idx)

    def page_info(self):
        """返回(当前页, 总页数); 版面未就绪或高度未知时返回(0, 0)。"""
        total = self._page_count()
        if total <= 0:
            return (0, 0)
        return (min(total, self._page_index() + 1), total)

    def snap_page(self):
        """把滚动位置对齐到当前页的页首(翻页模式下避免停在半页)。"""
        if self._page_count() <= 0:
            return
        self._goto_page(self._page_index())

    def set_page_mode(self, on, scope=None):
        """切换翻页模式(整页翻动, 滚动条与页码同步); scope='chapter'/'global' 决定越界后翻到哪。"""
        self.page_mode = bool(on)
        if scope in ('chapter', 'global'):
            self.page_scope = scope
        self._wheel_acc = 0
        self._sync_page_region()
        if self.page_mode:
            self.snap_page()
        else:
            self._arrow_alpha = {'left': 0.0, 'right': 0.0}
            self._arrow_target = {'left': 0.0, 'right': 0.0}
            try:
                self.canvas.config(cursor='')
            except tk.TclError:
                pass
        self.paint_page_arrows()
        self.notify_page()

    def notify_page(self):
        """通知外部页码变化(工具栏显示"当前页/总页数")。"""
        if self.page_listener is None:
            return
        try:
            self.page_listener(self.page_info())
        except Exception:
            pass

    def scroll_to_offset(self, offset, bias=0.1, top_pad=None):
        """把某个显示偏移滚到视口顶部附近(bias: 目标行上方预留的视口高度比例;
        top_pad: 目标行顶再往下的像素让位, 用来和翻页模式的页首留白对齐)。"""
        if not self.layout or self.layout.total_height <= 0:
            return
        if self.page_mode:
            # 页模式只能整页停靠: 直接翻到目标所在页的页首
            self._goto_page(self._page_of_y(self.layout.offset_y(offset)))
            return
        y = self.layout.offset_y(offset) - float(top_pad or 0.0)
        h = self.canvas.winfo_height() or 400
        frac = max(0.0, (y - h * bias) / max(1.0, self._page_region_height()))
        try:
            self.canvas.yview_moveto(min(1.0, frac))
        except tk.TclError:
            pass

    def see_offset(self, offset):
        """最小滚动: 让该偏移刚好进入视口(对应 Text 的 see)。"""
        if not self.layout or self.layout.total_height <= 0:
            return
        if self.page_mode:
            y = self.layout.offset_y(offset)
            h = self.page_height()
            top = self.canvas.canvasy(0)
            if not (top - 1 <= y <= top + h - 20):
                self._goto_page(self._page_of_y(y))
            return
        h = self.canvas.winfo_height() or 400
        y = self.layout.offset_y(offset)
        top = self.canvas.canvasy(0)
        bottom = top + h
        if y < top:
            self.scroll_to_offset(offset)
        elif y > bottom - 20:
            try:
                frac = max(0.0, (y - h + 20) / max(1.0, self._page_region_height()))
                self.canvas.yview_moveto(min(1.0, frac))
            except tk.TclError:
                pass

    def reveal_offset(self, offset, end=None):
        """同步跳转定位: 目标已在视口舒适区就不滚动, 否则让它落到视口上部约 1/3 处。

        与 see_offset 的区别: see_offset 只保证"贴边可见", 目标会停在视口底边,
        读的时候看不到后文; 同步跳转是"我要读这一段", 需要留出下文。
        end 给定时按区间处理: 区间能整段放进视口就居中, 放不下就按起点定位。
        """
        if not self.layout or self.layout.total_height <= 0:
            return
        if self.page_mode:
            # 页模式只能整页停靠: 目标不在当前页的舒适区就翻到它所在的页首
            y = self.layout.offset_y(offset)
            h = self.page_height()
            top = self.canvas.canvasy(0)
            margin = min(72, h // 5)
            if top + margin <= y <= top + h - margin:
                return
            self._goto_page(self._page_of_y(y))
            return
        try:
            h = self.canvas.winfo_height() or 400
            top = self.canvas.canvasy(0)
            y = self.layout.offset_y(offset)
            span_h = 0.0
            if end is not None and end > offset:
                span_h = max(0.0, self.layout.offset_y(end) - y)
            margin = min(72, h // 5)  # 上下留白: 贴着边也算没进舒适区
            if span_h > 0 and span_h <= h - 2 * margin:
                if top + margin <= y and y + span_h <= top + h - margin:
                    return
                target_top = y - (h - span_h) / 2.0
            else:
                if top + margin <= y <= top + h - margin:
                    return
                target_top = y - h / 3.0
            frac = max(0.0, min(1.0, target_top / max(1.0, self._page_region_height())))
            self.canvas.yview_moveto(frac)
        except tk.TclError:
            pass

    def top_offset(self):
        """视口顶部对应的显示偏移。

        翻页模式下页首上方还留了一段 pad, 视口顶会落进上一页末行的下沿里, 按"包含视口顶的行"取
        偏移会取到上一页末行: 切模式时用它恢复位置就会一路往回退。页模式下改取当前页首行的偏移。

        连续滚动模式恢复位置时同样在行顶上方留了 pad(与页模式页首留白一致, 切模式文字不跳),
        因此按 canvasy(0)+pad 定位行, 否则取到 pad 区间里那一行, 与页模式的页首行错开一行。"""
        if not self.layout:
            return 0
        if self.page_mode:
            r = self._page_line_range(self._page_index())
            if r is not None:
                return self.layout.lines[r[0]].start
        pad = float(self.pad_y or 0.0)
        li = self.layout.line_index_at_y(self.canvas.canvasy(0) + pad + 1.0)
        return self.layout.lines[li].start if li >= 0 else 0

    def on_yscroll(self, first, last):
        """Canvas yscrollcommand 回调: 转发给滚动条, 并在滚动后补画视口内的行。"""
        if self.scrollbar is not None:
            try:
                self.scrollbar.set(first, last)
            except tk.TclError:
                pass
        if self.page_mode and (self._arrow_alpha.get('left') or self._arrow_alpha.get('right')):
            self.paint_page_arrows()  # 箭头按视口垂直居中: 翻页后要跟着视口走
        self.notify_page()
        if self.page_mode:
            try:
                self.canvas.after_idle(self._snap_page_if_misaligned)  # 拖动滚动条后拉回页首
            except tk.TclError:
                pass
        try:
            self.canvas.after_idle(self.repaint)
        except tk.TclError:
            pass


class ClassList:
    """EPUB样式收集分析主类: 文件树/类表/搜索/预览窗/阅读窗与保存写回"""
    ColorTerm = namedtuple('ColorTerm', 'color pattern raw name_only role exclude', defaults=(False, None, False))
    _IMG_EXTRACT_LOCK = threading.Lock()  # 进程级: 多个ClassList实例共用同一解压目录时只做一次全量解压
    _IMG_EXTRACT_DONE = set()  # 进程内完成集合 替代.full_extracted标记文件
    _IMG_CACHES = {}  # epub绝对路径 -> _ImgCache
    _IMG_CACHES_LOCK = threading.Lock()
    _IMG_CACHES_MAX = 4  # 最多保留4本EPUB的缓存 防无限增长

    @staticmethod
    def _get_img_cache(epub_path):
        """取该EPUB的进程级缓存; realpath+normcase去重, mtime_ns+size变化自动换新缓存"""
        key = os.path.normcase(os.path.realpath(str(epub_path)))
        try:
            st = os.stat(key)
            stamp = (getattr(st, 'st_mtime_ns', int(st.st_mtime * 1e9)), st.st_size)
        except Exception:
            stamp = (0, 0)
        with ClassList._IMG_CACHES_LOCK:
            cache = ClassList._IMG_CACHES.get(key)
            if cache is None or cache.stamp != stamp:
                cache = _ImgCache(stamp)
                ClassList._IMG_CACHES[key] = cache
                while len(ClassList._IMG_CACHES) > ClassList._IMG_CACHES_MAX:
                    old = next((k for k in ClassList._IMG_CACHES if k != key), None)
                    if old is None: break
                    ClassList._IMG_CACHES.pop(old, None)
            return cache

    @staticmethod
    def _copy_ppm_to_clipboard(ppm):
        """把P6(PPM)位图写入Windows剪贴板(CF_DIB 32bpp BGRA), 返回(ok, 提示) 不依赖Pillow/win32clipboard: 仅ctypes调user32/kernel32; 非Windows直接返回失败"""
        if os.name != "nt":
            return False, "当前系统不支持复制图片"
        try:
            parts = ppm.split(b"\n", 3)
            if len(parts) < 4 or not parts[0].startswith(b"P6"):
                return False, "图片数据无效"
            w, h = map(int, parts[1].split())
            rgb = parts[3]
            if w <= 0 or h <= 0 or len(rgb) < w * h * 3:
                return False, "图片数据不完整"
            stride = w * 4
            size = 40 + stride * h
            # BITMAPINFOHEADER: 32bpp BI_RGB, 自下而上扫描行
            hdr = struct.pack("<IiiHHIIiiII", 40, w, h, 1, 32, 0, stride * h, 0, 0, 0, 0)
            buf = bytearray(hdr)
            src = memoryview(rgb)[:w * h * 3]
            opaque = b"\xff" * w
            for y in range(h - 1, -1, -1):
                row = src[y * w * 3:(y + 1) * w * 3]
                out = bytearray(stride)
                out[0::4] = row[2::3]  # R→B
                out[1::4] = row[1::3]
                out[2::4] = row[0::3]  # B→R
                out[3::4] = opaque
                buf += out
            u32, k32 = ctypes.windll.user32, ctypes.windll.kernel32
            u32.OpenClipboard.argtypes = (wintypes.HWND,); u32.OpenClipboard.restype = wintypes.BOOL
            u32.EmptyClipboard.argtypes = (); u32.EmptyClipboard.restype = wintypes.BOOL
            u32.CloseClipboard.argtypes = (); u32.CloseClipboard.restype = wintypes.BOOL
            u32.SetClipboardData.argtypes = (wintypes.UINT, wintypes.HANDLE); u32.SetClipboardData.restype = wintypes.HANDLE
            k32.GlobalAlloc.argtypes = (wintypes.UINT, ctypes.c_size_t); k32.GlobalAlloc.restype = wintypes.HANDLE
            k32.GlobalLock.argtypes = (wintypes.HANDLE,); k32.GlobalLock.restype = ctypes.c_void_p
            k32.GlobalUnlock.argtypes = (wintypes.HANDLE,); k32.GlobalUnlock.restype = wintypes.BOOL
            k32.GlobalFree.argtypes = (wintypes.HANDLE,); k32.GlobalFree.restype = wintypes.HANDLE
            if not u32.OpenClipboard(None):
                return False, "无法打开剪贴板(可能被其他程序占用)"
            try:
                u32.EmptyClipboard()
                hmem = k32.GlobalAlloc(0x0002, size)  # GMEM_MOVEABLE
                if not hmem:
                    return False, "剪贴板内存不足"
                ptr = k32.GlobalLock(hmem)
                if not ptr:
                    k32.GlobalFree(hmem); return False, "剪贴板内存锁定失败"
                try:
                    ctypes.memmove(ptr, bytes(buf), size)
                finally:
                    k32.GlobalUnlock(hmem)
                # SetClipboardData成功后内存归系统所有, 不能GlobalFree
                if not u32.SetClipboardData(8, hmem):  # CF_DIB
                    k32.GlobalFree(hmem)
                    return False, "写入剪贴板失败"
            finally:
                u32.CloseClipboard()
            return True, f"{w}x{h}"
        except Exception as e:
            logger.warning(f"复制图片到剪贴板失败: {e}")
            return False, str(e)

    def __init__(self, root, epub_path, get_temp, set_temp, append_temp, workers_cfg='Auto',
                 win_size=None, text_search_terms=None, style_filter_terms=None,
                 config_file=None, text_search_history=None, style_filter_history=None,
                 tag_menu_terms=None, replace_history=None, search_state=None,
                 reader_settings=None):
        """保存主程序注入的配置与共享状态, 初始化各类数据容器与图片缓存"""
        self.root, self.epub_path = root, epub_path
        self.get_temp_style_content, self.set_temp_style_content, self.append_temp_style_content = get_temp, set_temp, append_temp
        self.workers_cfg = workers_cfg
        self.win_size = win_size
        # 下拉词条为内存记忆 落盘仅在对话框保存或首次注入默认词条时(经save_search_box_only局部写)
        self.text_search_terms = text_search_terms if text_search_terms is not None else []
        self.style_filter_terms = style_filter_terms if style_filter_terms is not None else []
        # 历史由主程序持有 跨ClassList实例共享; 关class窗口时经save_search_box_only局部落盘(各上限10条)
        self.text_search_history = text_search_history if text_search_history is not None else []
        self.style_filter_history = style_filter_history if style_filter_history is not None else []
        self.replace_history = replace_history if replace_history is not None else []  # 替换框独立历史
        # 搜索状态记忆: 替换模式开关 + 全局匹配勾选 (与主程序共享同一dict 勾选变化即时回传 供同会话重开与关窗落盘)
        self._persist_search_state = (
            search_state if search_state is not None else
            {'replace_mode': False, 'global_match': False, 'toc_mode': 'collapsed',
             'chapter_only': False, 'toc_anchor': False})
        # 阅读模式设置由主程序持有共享dict 改主题/字号即时回传 关主窗随AppSettings一并落盘
        self._reader_settings = reader_settings if reader_settings is not None else {'reader_mode': False, 'theme': 'light', 'size': 12, 'font': '宋体',
                                                                                     'layout': 'float', 'spacing': 1.0, 'img_ratio': 0.8}
        self._reader_settings.setdefault('reader_mode', False)
        self._reader_settings.setdefault('theme', 'light')
        self._reader_settings.setdefault('size', 12)
        self._reader_settings.setdefault('font', '宋体')
        self._reader_settings.setdefault('layout', 'float')
        self._reader_settings.setdefault('spacing', 1.0)
        self._reader_settings.setdefault('img_ratio', 0.8)  # 阅读窗图片高度占阅读窗高度的比例
        self._reader_settings.setdefault('page_mode', 'off')  # 翻页模式: 'off'/'chapter'(章内)/'global'(全书)
        # 'pinned' 不预置: 键缺失表示从未手动切换过 → 弹窗态默认置顶, 停靠态默认不置顶;
        # 一旦点过置顶按钮就写入共享值, 两种形态与重开都按这次选择(不再强制点亮)
        # 关窗对比基线: 历史/状态相对本次打开无实际变化时关窗不写文件(载入的既有历史不算变化)
        self._hist_state_snapshot = (list(self.text_search_history), list(self.replace_history), dict(self._persist_search_state))
        self._reader_state_snapshot = dict(self._reader_settings)
        self._dock_state_snapshot = self.win_size._states.get('class_list_docked')  # 主窗形态关窗基线: 没变就不写盘
        # 双击标签快速换种的备选标签列表(JSON持久化于[ClassListState].tag_terms) 默认h3/p/span
        self.tag_menu_terms = list(tag_menu_terms) if tag_menu_terms else ['h3', 'p', 'span']
        self.config_file = config_file
        self.ensure_default_terms()  # 无[ClassListState]段时注入默认 opacity 词条并落盘
        self._search_boxes, self._style_boxes, self._replace_boxes = [], [], []  # 存活的搜索/筛选/替换下拉框引用 用于词条变更后刷新
        self.style_data, self.samples_data, self.counts_data, self.img_counts = {}, {}, {}, {}
        self.cats = {k: set() for k in ['Class列表', 'Span列表', '图片Class列表', '非P标签列表', '非P、img、body标签列表']}
        self.all_items_refs, self.n_map, self.st = [], {"": ""}, {"#0": False, "count": False}
        self.preview_window = self.details_window = None
        self._preview_ctxs = []  # 已打开的预览窗上下文(默认复用最近存活窗 右键可强制新开)
        self._toc_float_wins = []  # 独立浮窗目录窗口(层级: 始终在预览窗/主窗之上, 后弹出在上)
        self._preview_on_terms_changed = []  # 所有预览窗的词条刷新回调(多窗都要同步)
        self._after_ids = []
        self._running = True
        self.modified_files = {}
        # 图片解码缓存按EPUB进程级共享: 重开class列表直接命中; PhotoImage仍每窗独立
        self._img_cache = ClassList._get_img_cache(self.epub_path)
        self._ppm_cache = self._img_cache.ppm
        self._ppm_failed = self._img_cache.failed  # 失败负缓存 key→原因: 重开也不反复重试/刷日志
        self._ppm_warned = self._img_cache.warned
        self._ppm_pending = set()
        self._ppm_waiters = {}
        self._ppm_done = []  # 后台解码完成待UI线程执行的重绘回调 (禁止后台直接触Tk)
        self._ppm_drain = {}  # 宿主窗口 -> 轮询链是否在跑 (防止解码回调堆在队列里没人执行)
        self._ppm_lock = self._img_cache.lock  # 共享缓存锁; pending/waiters仍本实例私有
        self._decode_pool = ThreadPoolExecutor(max_workers=2)  # 首图/切图按需解码 与批量预热池分离
        self._warm_pool = ThreadPoolExecutor(max_workers=max(2, min(8, (os.cpu_count() or 4) - 1)))  # 全实例共享: 预览窗反复开关不再各自泄漏线程
        self._img_warm_shared = self._img_cache.warm
        self._warm_specs_shared = set()  # 预热规格按窗建: 上次关窗中断的预热不会被误判已完成
        self._img_dims_shared = self._img_cache.dims
        self._img_alpha_shared = self._img_cache.alpha  # 图片是否含透明像素(只读文件头判定)
        self._img_mode_mem = "fitwin"  # 图片浮窗 适配窗口/100% 显示模式记忆(仅内存 不写配置 重启回默认)
        # 目录锚点跳转开关(局部记忆, 随[ClassListState].toc_anchor落盘, 默认关)
        self._toc_anchor_mem = bool(self._persist_search_state.get('toc_anchor', False))
        self._toc_anchor_btns = []  # 各目录面板的「锚点」按钮(停靠/弹出共存时状态同步)
        self._meta_cache = {}  # OPF/spine/封面/阅读序等只读元数据缓存 由_epub_cache_sig自动失效
        self._dragging = False # 拖入拖出 互斥锁
        self.sesame_root = Path(tempfile.gettempdir(), "sesame_cache"); self.sesame_root.mkdir(parents=True, exist_ok=True)
        self.show_class_list()
        # GC调频: 重分配密集(切章解析/排版/染色/照片构造)时默认阈值(700,10,10)下 gen2 全代回收每~7s一次
        # 全代回收停顿较明显。放宽阈值降低全代回收频率;
        # 启动期对象 freeze 进永生代, gen2 不再扫描它们, 停顿进一步缩短。代价: 周期性垃圾多留几MB。
        try:
            gc.set_threshold(2000, 50, 100)
            gc.freeze()
        except Exception:
            pass

    def _refresh_preview_files(self, paths, skip_win=None):
        """只刷新当前正文正好是变更文件的预览窗(OPF/NCX/NAV调整后不必手动重开) skip_win: 编辑源预览窗自己已处理时跳过 避免重载目录清掉撤销栈"""
        paths = set(paths or ())
        if not paths: return
        for ctx in list(getattr(self, "_preview_ctxs", [])):
            try:
                if ctx["win"] is not skip_win and ctx["win"].winfo_exists(): ctx["refresh"](paths)
            except Exception as ex:
                logger.debug(f"预览刷新跳过: {ex}")

    def _epub_img_dir(self):
        """唯一全量图片解压入口: 预览面板/文件树外部打开共用 只解压一次"""
        mtime = os.path.getmtime(self.epub_path) if os.path.exists(self.epub_path) else 0
        td = self.sesame_root / f"epub_img_{abs(hash(self.epub_path))}_{time.strftime('%y%m%d_%H%M%S', time.localtime(mtime))}"
        if td in ClassList._IMG_EXTRACT_DONE and td.exists(): return td
        with ClassList._IMG_EXTRACT_LOCK:
            if td not in ClassList._IMG_EXTRACT_DONE or not td.exists():
                try:
                    td.mkdir(parents=True, exist_ok=True)
                    with zipfile.ZipFile(self.epub_path, 'r') as z:
                        for x in z.namelist():
                            if not x.lower().endswith(('.png', '.jpg', '.jpeg', '.gif', '.bmp', '.webp')): continue
                            if x in self.modified_files and self.modified_files[x] is None: continue
                            (td / Path(x).name).write_bytes(self.modified_files.get(x) or z.read(x))
                    ClassList._IMG_EXTRACT_DONE.add(td)
                    atexit.register(lambda d=td: shutil.rmtree(d, ignore_errors=True))
                except Exception as ex:
                    logger.warning(f"图片批量解压失败: {self.epub_path} - {ex}")
        return td

    def _epub_cache_sig(self):
        """元数据缓存签名: epub路径+mtime+modified_files内容CRC(含None删除标记) 用于spine/封面/阅读序等只读解析结果跨预览窗复用 保存(mtime变)/编辑(CRC变)自动失效"""
        try: mtime = os.path.getmtime(self.epub_path)
        except Exception: mtime = 0
        mods = tuple(sorted((k, None if v is None else (zlib.crc32(v) & 0xffffffff)) for k, v in self.modified_files.items()))
        return (self.epub_path, mtime, mods)

    def _zip_names(self, z):
        """当前EPUB文件名集合(按缓存签名复用): 避免每次判断存在性都调namelist重建O(F)列表"""
        sig = self._epub_cache_sig()
        hit = self._meta_cache.get("names")
        if hit and hit[0] == sig: return hit[1]
        names = frozenset(z.namelist())
        self._meta_cache["names"] = (sig, names)
        return names

    @staticmethod
    def _add_clear_btn(combo, on_clear=None):
        """在Combobox下拉箭头左侧叠加×按钮快速清空; 用×而非✕/✖: 后者主字体缺字形, 首次绘制回退查找会卡100ms+"""
        # 从ttk样式取Combobox真实底色 融入背景消除色差 取不到则回退白色
        bg = ttk.Style().lookup("TCombobox", "fieldbackground") or "#ffffff"
        btn = tk.Button(combo, text="×", relief="flat", bd=0, overrelief="flat", takefocus=0,
                        bg=bg, activebackground=bg, cursor="hand2", highlightthickness=0,
                        command=lambda: (combo.set(""), on_clear() if on_clear else None))
        btn.place(relx=1.0, rely=0.5, x=-36, y=-7, width=15, height=14)

    @staticmethod
    def _bind_edit_menu(widget):
        """为Entry/Combobox绑定右键编辑菜单(剪切/复制/黏贴/删除/全选)"""
        # 补Windows下缺失的右键菜单: 用event_generate触发<<Cut>>/<<Copy>>/<<Paste>>/<<Clear>>/<<SelectAll>>虚拟事件, 复用Entry类绑定
        menu = tk.Menu(widget, tearoff=0)
        def on_post(e):
            """右键弹出剪切/复制/黏贴/删除/全选菜单(无选中时禁用相关项)"""
            try: widget.focus_set()
            except tk.TclError: pass
            try: has_sel = bool(widget.selection_present())
            except Exception: has_sel = False
            menu.delete(0, "end")
            st = "normal" if has_sel else "disabled"
            menu.add_command(label="剪切", command=lambda: widget.event_generate("<<Cut>>"), state=st)
            menu.add_command(label="复制", command=lambda: widget.event_generate("<<Copy>>"), state=st)
            menu.add_command(label="黏贴", command=lambda: widget.event_generate("<<Paste>>"))
            menu.add_command(label="删除", command=lambda: widget.event_generate("<<Clear>>"), state=st)
            menu.add_separator()
            menu.add_command(label="全选", command=lambda: widget.event_generate("<<SelectAll>>"))
            menu.post(e.x_root, e.y_root)
        widget.bind("<Button-3>", on_post)
        return widget

    # 下拉列表中分隔固定词条与临时(历史)词条的横线 选中时会被识别并跳过
    _SEP_LINE = "─" * 24

    # 词条与替换串分隔符: ~>在正则里均为普通字符, 正文里极少自然出现; 不用[]避免字符类歧义
    _TERM_REPL_SEP = '~>'
    # 合法色号: #RGB / #RRGGBB 十六进制
    _HEX_COLOR_RE = r'#(?:[0-9a-fA-F]{3}|[0-9a-fA-F]{6})'
    # 默认 opacity 灰字颜色词条(无[ClassListState]段时注入) 复用既有 opacity 匹配正则
    _DEFAULT_OPACITY_TERM = r'[#7E7A7A] (?i)<(p|span|div|h[1-6])\b[^>]*\bstyle=[\'"][^\'"]*opacity:\s*0?\.\d+[^>]*>[\s\S]*?</\1>'
    @staticmethod
    def _is_valid_color(color):
        """色号合法性: #RGB/#RRGGBB 十六进制"""
        return bool(re.fullmatch(ClassList._HEX_COLOR_RE, color))

    @staticmethod
    def _color_tag_name(color, role=None):
        """由色号与角色(fg/bg)生成唯一tag名 避免与sel/m/cur冲突"""
        return "color_" + (role or '') + color.lstrip('#')

    @staticmethod
    def _split_term_repl(term):
        """词条 → (搜索正则, 替换串): 仅首个~>分隔, 无~>或替换为空时替换串返回空"""
        text = term or ''
        q, sep, r = text.partition(ClassList._TERM_REPL_SEP)
        return (q, r) if sep else (text, '')

    @staticmethod
    def _join_term_repl(q, r):
        """搜索正则+替换串 → 存储词条: 替换为空时不写分隔符(兼容旧配置)"""
        q, r = q or '', r or ''
        return q + (ClassList._TERM_REPL_SEP + r if r else '')

    @staticmethod
    def _parse_color_term(term_text, default_color="#7E7A7A"):
        """解析[-fg/bg@色号]正则词条; 非法色号或空规则返回None"""
        # -纯标色不入下拉; fg前景/bg背景(缺省按上下文); @仅匹配类名; [色号]须为合法#hex或[@](名匹配默认色), 否则视为普通正则(如字符类[0-9])
        # 空格规则: 色号前行首空白视为缩进; ]后直接进入正则本体(空格有效, 不吞分隔)
        term_text = ClassList._split_term_repl(term_text)[0]  # 替换串不参与色号/正则解析
        m = re.match(r'^\s*(?:\[(-)?(fg|bg)?(@?)([^\]]*)\])?(.*)$', term_text, re.IGNORECASE)
        if not m or not m[5]: return None
        exclude, role, name_only, color_raw, rule = m.groups()
        if color_raw is None: return None  # 无[色号]前缀 普通词条
        if not (ClassList._is_valid_color(color_raw) or (name_only and color_raw == '')): return None  # 内容非合法色号(如字符类[0-9])
        color = color_raw if ClassList._is_valid_color(color_raw) else default_color
        try: pattern = re.compile(rule)
        except re.error: pattern = re.compile(re.escape(rule))
        return ClassList.ColorTerm(color, pattern, rule, bool(name_only), (role or '').lower() or None, bool(exclude))

    @staticmethod
    def write_terms(items):
        """词条列表 -> JSON字符串(配置存储用)"""
        return json.dumps(list(items), ensure_ascii=False)

    @staticmethod
    def read_terms(raw):
        """JSON字符串 -> 词条列表 非法/空值返回空列表"""
        if not raw or not raw.strip(): return []
        try:
            v = json.loads(raw.strip())
            if isinstance(v, list): return [str(x) for x in v if x != '']
        except Exception:
            pass
        return []

    @staticmethod
    def _bind_multiline_paste(w, on_change=None):
        """跨行粘贴转义(Combobox/Text通用): 实际换行符自动转义为\\n成单行(同Sigil); Text按住Shift粘贴保留多行原样(每行一条词条); on_change: 粘贴后额外回调(如触发搜索)"""
        is_text = isinstance(w, tk.Text)
        def _paste(e):
            """跨行粘贴转义为\\n单行; Text按住Shift保留多行原样"""
            if is_text and e.state & 0x0001: return  # Shift按住: 保留多行原样
            try: raw = w.clipboard_get()
            except tk.TclError: return
            if '\n' not in raw and '\r' not in raw: return  # 无跨行 走默认粘贴
            norm = re.sub(r'\r\n|\r|\n', r'\\n', raw)
            try: w.delete("sel.first", "sel.last")  # 选区替换
            except tk.TclError: pass
            w.insert("insert", norm)  # Combobox/Text 的 "insert" 索引通用 插入后光标自动后移
            if is_text: w.see("insert")
            if on_change: on_change()
            return "break"
        w.bind("<<Paste>>", _paste)

    @staticmethod
    def _dropdown_term(term):
        """下拉显示用: 去掉[色号]前缀仅留正则; 纯标色词条(色号前带-)返回None不入下拉 (不strip词条本体 保留正则首尾空格; 色号前行首空白视为缩进)"""
        q, r = ClassList._split_term_repl(term)
        if not q.strip().startswith('['): return term  # 非色号词条原样返回(保留下拉里的~>替换串)
        ct = ClassList._parse_color_term(q)
        if ct is None: return term  # 非色号词条(如正则字符类[0-9]) 原样返回
        if ct.exclude: return None  # 纯标色 不入下拉
        return ClassList._join_term_repl(ct.raw, r)  # 去色号前缀但保留~>替换串

    def _combo_values(self, fixed_terms, history):
        """下拉词条: 自定义词条(去色号前缀,排除纯标色) + 分隔横线 + 历史(新的在上 内部按旧→新存 显示时反转)"""
        fixed = [t for t in (self._dropdown_term(x) for x in fixed_terms) if t]
        slots = max(0, 20 - len(fixed))
        hist = [h for h in history if h not in fixed][-slots:] if slots else []
        sep = [self._SEP_LINE] if fixed and hist else []
        return (fixed + sep + hist[::-1])[:20]

    def _record_history(self, q, history, fixed=()):
        """记录历史(去重 内部追加末尾 下拉显示反转置顶 上限10条 内存+关窗落盘); 固定词条(下拉词条)不重复入历史"""
        if not q or q in fixed: return
        if q in history: history.remove(q)
        history.append(q)
        if len(history) > 10: del history[:-10]
        self._refresh_search_boxes()

    def _bind_sep_combo(self, combo, parent, boxes_list, on_select=None, on_clear=None):
        """为组合框绑定分隔横线处理: 选中横线还原输入, 其余调on_select; 自动注册清空按钮与销毁清理"""
        prev = [""]
        def on_sel(_e):
            """选中分隔横线时还原上次输入, 否则回调on_select"""
            v = combo.get()
            if v == self._SEP_LINE:
                combo.set(prev[0]); return
            prev[0] = v
            if on_select: on_select()
        combo.bind("<<ComboboxSelected>>", on_sel)
        combo.bind("<KeyRelease>", lambda e: prev.__setitem__(0, combo.get()), add="+")
        boxes_list.append(combo)
        self._add_clear_btn(combo, on_clear)
        parent.bind("<Destroy>", lambda e: boxes_list.remove(combo) if combo in boxes_list else None, add="+")

    def _bind_history_delete(self, combo):
        """给搜索框自动历史加删除: 指针悬停按Del或右键该项; 固定词条/分隔线不可删"""
        # 保留ttk原生下拉(性能/键盘/手感不变), 选中历史仍走原<<ComboboxSelected>>正常跳转
        # 全局绑定只装一次(见模块级_hist_del_install), 关窗摘除登记, 不随预览窗数量累积
        _hist_del_install(combo)
        _HIST_DEL_TARGETS[id(combo)] = (combo, weakref.ref(self))
        combo.bind("<Destroy>", lambda e: _HIST_DEL_TARGETS.pop(id(combo), None), add="+")

    def _hist_del_at(self, combo, px, py):
        """指针命中该搜索框已展开下拉的历史项则删除; 固定词条/分隔线不删, 返回是否处理"""
        # 弹层Listbox由Tcl内部创建(Tkinter未登记), 只能走路径+winfo几何; 失败一律静默(功能失效不崩)
        try:
            pw = combo.tk.call('::ttk::combobox::PopdownWindow', str(combo))
            if not int(combo.tk.call('winfo', 'ismapped', pw)): return False
            kids = combo.tk.call('winfo', 'children', pw)
            if not kids: return False
            inner = combo.tk.call('winfo', 'children', kids[0])
            lp = next((p for p in inner if str(p).endswith('.l')), None)
            if not lp: return False
            lx, ly = int(combo.tk.call('winfo', 'rootx', lp)), int(combo.tk.call('winfo', 'rooty', lp))
            if not (lx <= px < lx + int(combo.tk.call('winfo', 'width', lp))
                    and ly <= py < ly + int(combo.tk.call('winfo', 'height', lp))): return False
            i = int(combo.tk.call(lp, 'index', f'@0,{py - ly}'))
            vals = list(combo.cget('values'))
            if not (0 <= i < len(vals)): return False
            v = vals[i]
            if not v or v == self._SEP_LINE: return False
            if combo in getattr(self, '_replace_boxes', []):
                history, fixed = self.replace_history, set()
            else:
                history = self.text_search_history
                fixed = {t for t in (self._dropdown_term(x) for x in self.text_search_terms) if t}
            if v in fixed or v not in history: return False
            history.remove(v)
            if combo in getattr(self, '_replace_boxes', []): self._refresh_replace_boxes()
            else: self._refresh_search_boxes()
            try: combo.tk.call(lp, 'delete', i)  # 已展开的弹层同步删行: 否则要重开下拉才看到变化
            except Exception: pass
            return True
        except Exception:
            return False

    def _invalidate_file_order(self):
        """文件树结构变化(增/删/移动)后作废文件全序缓存: 预览窗的章内范围/目录跟随依赖它"""
        self._file_order_cache = None
        self._file_rank_cache = None

    def _refresh_search_boxes(self):
        """刷新所有存活搜索/筛选下拉框的词条"""
        for boxes, terms in ((self._search_boxes, self._combo_values(self.text_search_terms, self.text_search_history)),
                             (self._style_boxes, self._combo_values(self.style_filter_terms, self.style_filter_history))):
            for w in boxes[:]:
                try:
                    if w.winfo_exists(): w["values"] = terms
                    else: boxes.remove(w)
                except tk.TclError:
                    boxes.remove(w)

    def _refresh_replace_boxes(self):
        """刷新所有存活替换输入框的独立历史下拉(新的在上)"""
        for w in self._replace_boxes[:]:
            try:
                if w.winfo_exists(): w["values"] = self.replace_history[::-1]
                else: self._replace_boxes.remove(w)
            except tk.TclError:
                self._replace_boxes.remove(w)

    def save_search_box_only(self):
        """局部保存: 仅更新[ClassListState]/[ReaderSettings]段与search_cfg_editor窗口尺寸"""
        if not self.config_file: return
        try:
            raw = self.config_file.read_text('utf-8')
            pre, sep, rules = raw.partition('[RegexRules]')  # 正则段由regex_manager管理 原样切出
            cfg = configparser.ConfigParser(interpolation=None)
            cfg.read_string(pre)
            old = {s: dict(cfg[s]) for s in ('WinSize', 'ClassListState', 'ReaderSettings') if s in cfg}  # 落盘前旧值 供日志diff
            if 'WinSize' not in cfg: cfg.add_section('WinSize')
            # 主窗停靠形态随局部保存落盘: 关闭时已按实际形态修正内存值, 重开不再读磁盘旧值
            cfg['WinSize']['class_list_docked'] = '1' if self.win_size._states.get('class_list_docked') == '1' else '0'
            if geom := self.win_size._states.get('search_cfg_editor'):
                cfg['WinSize']['search_cfg_editor'] = geom
            _ps = getattr(self, '_persist_search_state', {})
            cfg['ClassListState'] = {'text_terms': self.write_terms(self.text_search_terms),
                                     'style_terms': self.write_terms(self.style_filter_terms),
                                     'style_history': self.write_terms(getattr(self, 'style_filter_history', [])[-10:]),
                                     'tag_terms': self.write_terms(getattr(self, 'tag_menu_terms', None) or ['h3', 'p', 'span']),
                                     'search_history': self.write_terms(getattr(self, 'text_search_history', [])[-10:]),
                                     'replace_history': self.write_terms(getattr(self, 'replace_history', [])[-10:]),
                                     'replace_mode': '1' if _ps.get('replace_mode') else '0',
                                     'global_match': '1' if _ps.get('global_match') else '0',
                                     'toc_mode': _ps.get('toc_mode') or 'collapsed',
                                     'image_scope': 'chapter' if _ps.get('chapter_only') else 'global',
                                     'toc_anchor': '1' if _ps.get('toc_anchor') else '0'}
            _rs = getattr(self, '_reader_settings', {})
            _pv = _rs.get('pinned')  # 缺失(从未切换)= '' 空值, 载入时据此恢复"未设置"状态(弹窗态默认置顶)
            cfg['ReaderSettings'] = {'reader_mode': '1' if _rs.get('reader_mode') else '0',
                                     'theme': _rs.get('theme') or 'light',
                                     'size': str(int(_rs.get('size') or 12)),
                                     'font': _rs.get('font') or '宋体',
                                     'layout': _rs.get('layout') if _rs.get('layout') in ('float', 'docked') else 'float',
                                     'img_ratio': f"{float(_rs.get('img_ratio', 0.8) or 0.8):g}",
                                     'pinned': '' if _pv is None else ('1' if _pv else '0')}
            with io.StringIO() as buf:
                cfg.write(buf)
                out = buf.getvalue().strip()
            if sep:
                # rules 是从 '[RegexRules]' 之后原样切出的尾段。旧写法整段保留后写文件又统一补 '\n',
                # 导致每做一次局部保存尾部就多一个空行(实测44次保存=44空行)。
                # 规范化段边界: 丢掉段首分隔换行和历史累积的段尾空行, 段内规则间空行原样保留 → 重复保存幂等
                out += '\n\n[RegexRules]\n' + '\n'.join(rules.lstrip('\n').splitlines()).rstrip()
            self.config_file.write_text(out + '\n', encoding='utf-8')
            flat_old = {k: v for sec in old.values() for k, v in sec.items()}
            flat_new = {k: v for sec in ('WinSize', 'ClassListState', 'ReaderSettings') for k, v in cfg[sec].items()}
            changes = _local_mem_changes(flat_old, flat_new, self.read_terms)
            logger.info(f"局部记忆已保存: {self.config_file} | " + ("; ".join(changes) if changes else "无变更"))
        except Exception as e: logger.error(f"保存搜索词条失败: {e}")

    def save_history_state_only(self):
        """关class窗口局部保存: 仅当搜索/替换历史或全局匹配/替换模式状态相对本次打开时有变化才写文件 无变化静默跳过"""
        ps = self._persist_search_state
        base_h, base_r, base_s = self._hist_state_snapshot
        rs = getattr(self, '_reader_settings', {})
        if (self.text_search_history == base_h and self.replace_history == base_r
                and ps.get('replace_mode') == base_s.get('replace_mode') and ps.get('global_match') == base_s.get('global_match')
                and ps.get('toc_mode') == base_s.get('toc_mode')
                and ps.get('chapter_only') == base_s.get('chapter_only')
                and ps.get('toc_anchor') == base_s.get('toc_anchor')
                # 双向比较: pinned 未设置(键缺失)→点过置顶(新增键)也算变化, 只遍历快照键会漏掉这种新增
                and dict(rs) == dict(getattr(self, '_reader_state_snapshot', {}))
                # 主窗停靠形态变化(手动停/弹, 或阅读窗让位后按弹出态关闭)也要落盘
                and self.win_size._states.get('class_list_docked') == getattr(self, '_dock_state_snapshot', None)):
            return
        self.save_search_box_only()

    def ensure_default_terms(self):
        """无[ClassListState]段时默认写入 opacity 灰字颜色词条"""
        if not self.config_file: return
        try:
            if '[ClassListState]' in self.config_file.read_text('utf-8'): return  # 已有段不注入
        except Exception: return
        if not any(ClassList._split_term_repl(t)[0] == self._DEFAULT_OPACITY_TERM for t in self.text_search_terms):
            self.text_search_terms.append(self._DEFAULT_OPACITY_TERM)
        self.save_search_box_only()

    _sash_cache = {}  # 分割栏位置内存记忆(跨实例 不落盘)
    def edit_search_cfg(self):
        """自定义搜索: 手动编辑正文搜索与样式筛选的下拉词条(保存写入当前配置)"""
        parent = getattr(self, '_cw', self.root)
        d = tk.Toplevel(parent)
        d.title("搜索备选词条与颜色标记"); d.transient(parent)
        if self.win_size:
            rec = self.win_size.setup(d, "search_cfg_editor", f"380x420+{self.root.winfo_x()+80}+{self.root.winfo_y()+80}", mode='cascade')
            d.bind('<Configure>', rec, add='+')
        d.protocol("WM_DELETE_WINDOW", d.destroy); d.focus_force()
        d.minsize(340, 220)  # 保底尺寸 防止记录的窗口几何过小压没按钮区
        # 先pack底部按钮区(side="bottom") 再pack文本框 保证任意窗口尺寸下按钮始终可见
        row = ttk.Frame(d); row.pack(side="bottom", fill="x", padx=8, pady=(0, 8))
        def read_terms(t):
            """读取文本框每行一个词条(保留词条内空格, 去重去空行)"""
            return list(dict.fromkeys(l for l in t.get("1.0", "end").splitlines() if l.strip()))  # 保留首尾空格(词条空格有效) 仅滤空行
        def save_entries():
            """保存三类词条并刷新下拉/重标类表/局部落盘后关闭弹窗"""
            self.text_search_terms[:] = read_terms(text_search_box)
            self.style_filter_terms[:] = read_terms(style_filter_box)
            self.tag_menu_terms[:] = [l.strip() for l in tag_menu_box.get("1.0", "end").splitlines() if l.strip()] or ['h3', 'p', 'span']
            self._refresh_search_boxes()
            self.save_search_box_only()  # 局部保存: 仅[ClassListState]段与search_cfg_editor 不影响其他
            if cbs := list(getattr(self, '_preview_on_terms_changed', [])):
                for cb in cbs: cb()  # 所有存活预览窗: 重标类表 + 预览正文失效重渲染
            elif cb := getattr(self, '_paint_tree_colors', None): cb()  # 无预览窗: 直接重标类表颜色(修复需重开窗口才生效)
            d.destroy()
        ttk.Button(row, text="保存", width=5, command=save_entries).pack(side="right")
        ttk.Button(row, text="关闭", width=5, command=d.destroy).pack(side="right", padx=(0, 5))
        pw_cfg = ttk.PanedWindow(d, orient="vertical"); pw_cfg.pack(fill="both", expand=True, padx=8, pady=(8, 4))
        f1 = ttk.Frame(pw_cfg); pw_cfg.add(f1, weight=1)
        ttk.Label(f1, text="正文搜索词条(每行一条; ~>后为替换串, 如 <rt>~><rb>; [fg/bg#色号]前景/背景,缺省时前景;[-色号]纯标色不入下拉;双击色号改色)").pack(side="top", anchor="w")
        text_search_box = tk.Text(f1, font=('Consolas', 10), undo=True, height=6)
        sb1 = ttk.Scrollbar(f1, command=text_search_box.yview); sb1.pack(side="right", fill="y")
        text_search_box.config(yscrollcommand=sb1.set); text_search_box.pack(fill="both", expand=True)
        text_search_box.insert("1.0", "\n".join(self.text_search_terms))
        self._bind_multiline_paste(text_search_box)  # 跨行粘贴自动转义\n (Shift粘贴保留多行)
        f2 = ttk.Frame(pw_cfg); pw_cfg.add(f2, weight=1)
        ttk.Label(f2, text="样式筛选词条(每行一条;[@色号]仅匹配类名,缺省时背景色;[-色号]纯标色不入下拉)").pack(side="top", anchor="w")
        style_filter_box = tk.Text(f2, font=('Consolas', 10), undo=True, height=6)
        sb2 = ttk.Scrollbar(f2, command=style_filter_box.yview); sb2.pack(side="right", fill="y")
        style_filter_box.config(yscrollcommand=sb2.set); style_filter_box.pack(fill="both", expand=True)
        style_filter_box.insert("1.0", "\n".join(self.style_filter_terms))
        self._bind_multiline_paste(style_filter_box)  # 跨行粘贴自动转义\n (Shift粘贴保留多行)
        f3 = ttk.Frame(pw_cfg); pw_cfg.add(f3, weight=1)
        ttk.Label(f3, text=(
            "双击/右键标签弹窗词条(每行一条, 多列): [列头]条目 指定所在列(如 [换种]h3); "
            "h3 换种; h3- 换种并清空属性; "
            "div class=\"a b\" 换种+替换class; "
            "div +class=\"a b\" 换种+追加class; "
            "class=\"a b\" 仅替换class; style=\"x:y\" 仅替换style; "
            "+cls / +color:red 追加(自动识别); "
            "<hr/> <br/> 选中标签时插在闭标签后否则光标处; --- 列内分隔横线"
        )).pack(side="top", anchor="w")
        tag_menu_box = tk.Text(f3, font=('Consolas', 10), undo=True, height=4)
        sb3 = ttk.Scrollbar(f3, command=tag_menu_box.yview); sb3.pack(side="right", fill="y")
        tag_menu_box.config(yscrollcommand=sb3.set); tag_menu_box.pack(fill="both", expand=True)
        tag_menu_box.insert("1.0", "\n".join(self.tag_menu_terms))
        self._bind_multiline_paste(tag_menu_box)  # 跨行粘贴自动转义\n (Shift粘贴保留多行)
        if _sash := ClassList._sash_cache.get('search_cfg'):
            d.after(100, lambda: pw_cfg.sashpos(0, int(_sash)))
        pw_cfg.bind('<ButtonRelease-1>', lambda e: ClassList._sash_cache.update({'search_cfg': str(pw_cfg.sashpos(0))}) if pw_cfg.winfo_exists() else None)
        # 色号标签按前景/背景渲染实际效果 双击弹调色板替换颜色
        _CRE = re.compile(r'^\[(-)?(fg|bg)?(@?)(#(?:[0-9a-fA-F]{3}|[0-9a-fA-F]{6}))?\]', re.IGNORECASE | re.MULTILINE)
        def hl_color_tags(tb, default_role='fg'):
            # 先清旧区间防残留(tag定义可复用)
            """按[色号]前缀给文本框内词条着色(前景/背景按role)"""
            for tag in tb.tag_names():
                if tag.startswith('cfg_color_'):
                    tb.tag_remove(tag, '1.0', 'end')
            body = tb.get('1.0', 'end-1c')
            for m in _CRE.finditer(body):
                role = (m.group(2) or '').lower() or default_role
                hex_c = (m.group(4) or '').upper()  # 无色号时空串: 仅占位标签供双击命中不渲染颜色
                tag = f'cfg_color_{role}_{hex_c}'
                if hex_c:  # 有效色号才配置颜色; 空[]/[fg]等仅加标签供双击触发调色板
                    if role == 'bg':
                        tb.tag_configure(tag, background=hex_c)
                    else:  # fg
                        tb.tag_configure(tag, foreground=hex_c)
                tb.tag_add(tag, f'1.0 + {m.start()} chars', f'1.0 + {m.end()} chars')
        def on_color_dblclick(tb, e, default_role='fg'):
            """双击色号标签弹调色板并把新色号写回文本"""
            idx = tb.index(f'@{e.x},{e.y}')
            hit = [t for t in tb.tag_names(idx) if t.startswith('cfg_color_')]
            if not hit: return
            ranges = tb.tag_ranges(hit[0])
            for i in range(0, len(ranges), 2):
                if tb.compare(ranges[i], '<=', idx) and tb.compare(idx, '<', ranges[i+1]):
                    m = _CRE.match(tb.get(ranges[i], ranges[i+1]))
                    if not m: break
                    prev = m.group(4)  # 已有色号(无色号时为None)
                    _, hex_c = colorchooser.askcolor(parent=d, initialcolor=prev) if prev else colorchooser.askcolor(parent=d)
                    if hex_c:
                        new = f'[{m.group(1) or ""}{m.group(2) or ""}{m.group(3) or ""}{hex_c.upper()}]'
                        tb.delete(ranges[i], ranges[i+1]); tb.insert(ranges[i], new); hl_color_tags(tb, default_role)
                    break
        # 正文搜索框缺省前景色 样式筛选框缺省背景色(与各自实际渲染一致)
        for tb, dr in ((text_search_box, 'fg'), (style_filter_box, 'bg')):
            hl_color_tags(tb, dr)
            tb.bind('<Double-1>', lambda e, _tb=tb, _dr=dr: on_color_dblclick(_tb, e, _dr))
            tb.bind('<KeyRelease>', lambda e, _tb=tb, _dr=dr: hl_color_tags(_tb, _dr))

    def show_class_list(self):
        """构建并显示class列表主窗口(文件树/类表/搜索/预览入口)"""
        cw = tk.Toplevel(self.root)
        self._cw = cw  # 供自定义搜索对话框等定位父窗口
        cw.title("html内样式收集分析")
        _closing = {'on': False}  # 本实例开始关闭: 预览窗遗留回调一律空转(预览窗不随class窗销毁)
        def on_class_list_close():
            """关窗清理: 停运行、摘历史登记、取消定时器、递归解绑Destroy回调"""
            if not cw.winfo_exists() or _closing['on']: return  # 防重复关闭/悬空回调
            _closing['on'] = True
            self._running = False
            # 显式摘除历史删除登记: 下面会递归unbind('<Destroy>') 注销回调不再触发, 否则全局表会持有已销毁combobox
            for _combo in (list(getattr(self, '_search_boxes', [])) + list(getattr(self, '_replace_boxes', []))
                           + list(getattr(self, '_style_boxes', []))):
                _HIST_DEL_TARGETS.pop(id(_combo), None)
            for _ctx in list(getattr(self, '_preview_ctxs', [])):  # 主线程先释放各预览窗Tk图片
                try:
                    if cb := _ctx.get('cleanup'): cb()
                except Exception: pass
            # 只取消最新一个链式定时器(run_step每1ms重排,任意时刻仅一个存活,旧id无需逐个取消)
            if getattr(self, '_after_id', None):
                try:
                    cw.after_cancel(self._after_id)
                except Exception:
                    logger.warning("after_cancel 失败(窗口可能已销毁)")
                self._after_id = None
            [cw.after_cancel(aid) for aid in self._after_ids]  # 兜底取消旧列表遗留
            self._after_ids.clear()
            # 兜底取消所有未触发的after定时器(destroy只删命令不取消定时器，悬空定时器会误炸其它回调)
            try:
                for _aid in cw.tk.splitlist(cw.tk.call('after', 'info')):
                    try: cw.after_cancel(_aid)
                    except Exception: pass
            except Exception:
                logger.warning("after info 定时器清理失败")
            # 递归解绑所有深层子组件的 Destroy 事件，彻底阻断 TkinterDnD2 的异常 lambda 回调
            def unbind_destroy_recursive(widget):
                """递归解绑子组件的<Destroy>回调(阻断TkinterDnD异常lambda)"""
                for child in widget.winfo_children():
                    child.unbind('<Destroy>')
                    unbind_destroy_recursive(child)
            unbind_destroy_recursive(cw)
            try:
                cw.unbind('<Destroy>')
            except Exception:
                logger.warning("cw.unbind('<Destroy>') 失败")
            # 防销毁报"can't delete Tcl command"先清空全部_tclCommands让Misc.destroy跳过重复删除
            _clear_tcl_commands(cw)
            # 摘掉本实例在预览窗/阅读窗上遗留的绑定与定时器: 预览窗不随class窗销毁,
            # 不解绑会在关闭→重开后拿已销毁的cw触发_set_dock/_show_reader(偶发卡死的交互路径)
            try:
                if _cleanup := getattr(self, '_reader_cleanup', None): _cleanup()
            except Exception: pass
            self._reader_cleanup = None  # 不留给下次打开的实例(其自身会在开预览时重新登记)
            _pw = _dock.get('win')
            for _seq, _cid in (list(zip(('<Configure>', '<Map>'), _dock.get('max_ids') or []))
                               + list(zip(('<Map>', '<Unmap>'), _dock.get('layer_ids') or []))
                               + [('<Configure>', _dock.get('cid')), ('<Destroy>', _dock.get('destroy_cid'))]):
                try:
                    if _pw is not None and _pw.winfo_exists() and _cid is not None: _pw.unbind(_seq, _cid)
                except Exception: pass
            _dock.update({'max_ids': [], 'layer_ids': [], 'cid': None, 'destroy_cid': None})
            # 按关闭瞬间的实际形态修正记忆: 阅读窗停靠/预览最大化造成的"临时弹出", 关闭时呈现的就是弹出框,
            # 不清掉则重开会自动停靠→自动开预览→自动开停靠阅读窗
            self.win_size._states['class_list_docked'] = '1' if _dock["on"] else '0'
            self.save_history_state_only()  # 关窗局部保存: 历史/阅读设置/主窗形态有变化才写没变化静默跳过
            # 线程池回收: 反复开关class列表时不再累积非守护线程(否则线程卡在等待/资源耗尽表现为无响应)
            for _pool in (getattr(self, '_decode_pool', None), getattr(self, '_warm_pool', None)):
                try:
                    if _pool is not None: _pool.shutdown(wait=False)
                except Exception as ex:
                    logger.debug(f"线程池关闭跳过: {ex}")
            try:
                with self._ppm_lock:
                    self._ppm_pending.clear(); self._ppm_waiters.clear(); self._ppm_done.clear()
                    # _ppm_cache是EPUB级共享缓存, 无改动关窗保留; 有内存改动则清掉 防下次打开命中旧图/旧失败
                    if self.modified_files:
                        self._ppm_cache.clear(); self._ppm_failed.clear(); self._ppm_warned.clear()
                        self._img_warm_shared.clear(); self._img_dims_shared.clear()
            except Exception: pass
            clean_old_epub_cache()  # 关闭时清理旧缓存
            for _lst in ('_search_boxes', '_style_boxes', '_replace_boxes', '_preview_ctxs',
                         '_preview_on_terms_changed', '_toc_float_wins'):
                try: getattr(self, _lst, []).clear()  # 断开对本窗已销毁控件的引用 防反复开关累积
                except Exception: pass
            # 逐个销毁子组件容错TclError: tkdnd已删widget的Tcl命令, Tkinter再删报错中断destroy致僵尸窗口, 故逐个销毁再兜底destroy主窗
            for c in list(cw.children.values()):
                try: c.destroy()
                except tk.TclError: pass
            try:
                cw.destroy()
            except tk.TclError as e:
                logger.warning(f"主窗口销毁告警(可忽略): {e}")
        cw.protocol("WM_DELETE_WINDOW", on_class_list_close)
        # ===== 停靠: 点"文件列表"→贴靠预览窗右侧(无标题栏,随预览窗移动/缩放), 状态随[WinSize]落盘 =====
        _dock = {"on": str(self.win_size._states.get('class_list_docked') or '0') == '1',
                 "win": None, "cid": None, "geom": None, "w": 600, "reserved": 0,
                 "style": _win_get_style(cw)}  # 原始窗口样式: 脱离停靠后还原系统边框
        # 阅读窗停靠占用标记(深层阅读窗代码更新, _set_dock/_place_docked 同层读取):
        # active=阅读窗正占用预览窗右缘; main_geom=让位前主窗独立形态的几何(关闭阅读窗后恢复用);
        # win=停靠态阅读窗本身(阅读窗建/销毁时同步, 供外层贴合/置顶逻辑取用; 阅读窗变量是预览函数的局部变量, 外层看不到)
        _reader_dock = {"active": False, "main_geom": None, "win": None, "owner": None,
                        "float": None, "float_pin": False}  # float=弹出态阅读浮窗, float_pin=其置顶态(同样跨作用域共享)

        rec = self.win_size.setup(cw, "class_list_main", f"600x480+{self.root.winfo_x()+30}+{self.root.winfo_y()+30}", mode='cascade')
        _main_rec = {'after': None}
        def _rec_main_geom(e=None):
            """主窗几何落盘: 停靠中的形态不写; 阅读窗停靠占用右缘期间(让位/弹出形态)也不写, 避免让位期间的临时位置覆盖记忆坐标。防抖回调在触发时刻再校验一次"""
            if _dock["on"] or _reader_dock.get('active'): return
            if _main_rec['after'] is not None:
                try: cw.after_cancel(_main_rec['after'])
                except Exception: pass
            def _do():
                """防抖结束后把主窗几何写入[WinSize]记忆(停靠/让位期间跳过)"""
                _main_rec['after'] = None
                if _dock["on"] or _reader_dock.get('active'): return
                try:
                    g = cw.geometry()
                except Exception: return
                if self.win_size: self.win_size._states['class_list_main'] = g
            _main_rec['after'] = cw.after(500, _do)
        cw.bind('<Configure>', _rec_main_geom, add='+')  # 停靠中的几何不覆盖记忆
        # 经典PanedWindow: ttk主题分隔条固定5px且改不动; 这里用2px但底色取主题面板色,
        # 分隔条视觉上完全消失(不再有深灰线条突出到工具栏), 2px仍可拖动
        try: _pane_bg = ttk.Style().lookup('TFrame', 'background') or '#F0F0F0'
        except Exception: _pane_bg = '#F0F0F0'
        pw = tk.PanedWindow(cw, orient="horizontal", sashwidth=2, sashrelief="flat", bg=_pane_bg, bd=0)
        pw.pack(fill="both", expand=True)

        # 独立窗口维持原样(系统标题栏+边框, 列表边框保留)

        # 左侧文件树
        lf, rf = ttk.Frame(pw, width=150), ttk.Frame(pw, width=330)
        # 与原版 weight 1/0 同语义: 右栏宽度固定(默认≈306), 左栏吸收窗口多余宽度
        pw.add(lf, stretch="always", minsize=180); pw.add(rf, stretch="never", minsize=200)
        def _restore_class_sash(n=0):
            """恢复左右分栏位置(落盘值→会话值→默认比例, 未布局时退避重试)"""
            try:  # 经典PanedWindow用sash_place(索引, x, y), 没有ttk的sashpos
                w = pw.winfo_width()
                if w <= 1 and n < 20:  # 尚未完成布局: 退避重试, 否则比例会算成0(落回minsize)
                    cw.after(50, lambda: _restore_class_sash(n + 1)); return
                # 优先[WinSize]落盘值(跨进程), 其次本次会话内存值; 都没有才用默认比例:
                # 按源码截图逐像素实测(分界相对client左缘324, client宽597)取 54.3%: 600宽下 324/274
                saved = int(self.win_size._states.get('class_main_sash') or
                            ClassList._sash_cache.get('class_main') or 0)
                pw.sash_place(0, saved if saved > 100 else max(180, int(w * 0.543)), 0)
            except Exception: pass
        cw.after(100, _restore_class_sash)
        def _save_class_sash(_e=None):
            """拖动分隔条后记住分栏位置(会话内存+随主程序落盘)"""
            try:
                x = str(pw.sash_coord(0)[0])
                ClassList._sash_cache['class_main'] = x
                self.win_size._states['class_main_sash'] = x  # 随[WinSize]段落盘(主程序保存时写config)
            except Exception: pass
        pw.bind('<ButtonRelease-1>', _save_class_sash, add='+')
        
        # 顶部工具栏
        lf_top = ttk.Frame(lf); lf_top.pack(fill="x", padx=3, pady=4)
        try: _lbl_fg = ttk.Style().lookup('TLabel', 'foreground') or '#000000'
        except Exception: _lbl_fg = '#000000'
        lbl_files = tk.Label(lf_top, text="文件列表", bg=_pane_bg, fg=_lbl_fg, cursor="")
        lbl_files.pack(side="left")
        # 主窗口置顶入口: 与词条弹窗按钮同款浅灰平按钮(复用统一的置顶函数);
        # 用Label而非Button: Button自带内边距会让文字比"文件列表"低/高, Label同font/无pady可对齐
        main_pin = {"on": False}
        main_pin_btn = tk.Label(lf_top, text="置顶", bg="#F0F0F0", fg="#555555", padx=4, cursor="hand2")
        def _toggle_main_pin(_e=None):
            """置顶: 主窗自身独立切换, 点亮即提到最前(与代码窗/阅读区的置顶互不牵连, 可自由切换谁在前)"""
            _float_pin_toggle(cw, main_pin, "on", main_pin_btn)
            _apply_top_pair()
            _apply_z_order('main')  # 点亮→提到置顶层最前; 熄灭→停靠形态下带内纠偏回预览窗之上
        main_pin_btn.bind("<Button-1>", _toggle_main_pin)
        main_pin_btn.pack(side="left", padx=(3, 0))
        def _main_activate(_e=None):
            """主窗被点击/激活: 点亮置顶时提到置顶层最前。
            停靠形态下主窗是预览窗的owner子窗: 系统只激活它自己, 预览窗仍留在别的窗口之下,
            表现为"点了主窗却没盖过那个窗口" —— 显式把整组(预览窗+主窗+阅读区)一起提上去"""
            if _dock.get('on') and _dock.get('win') is not None:
                _ow = _dock['win']
                # 阅读区只在确实挂在这个预览窗下时才一起搬, 否则会把别组的停靠阅读区拽过来
                _rw = _reader_dock.get('win') if _reader_dock.get('owner') is _ow else None
                _win_raise_group(_ow, cw, _rw)
            _apply_z_order('main')
        # 点击主窗: 只有主窗自身点亮置顶时才提到置顶层最前(点亮即提级的自然延伸, 可随时点回前面);
        # 未点亮置顶时由系统正常前置, 这里只把停靠整组一起带到该窗口之上(不会越过置顶的阅读区)
        for _seq in ("<Button-1>", "<FocusIn>"):
            cw.bind(_seq, _main_activate, add="+")
        # 停靠开关: 悬停变蓝提示可点, 点击切换停靠(停靠后窗口内容/状态不变, 只是贴到预览窗右侧)
        lbl_files.bind('<Enter>', lambda _e: lbl_files.config(fg="#0066CC", cursor="hand2"))
        lbl_files.bind('<Leave>', lambda _e: lbl_files.config(fg=_lbl_fg, cursor=""))
        lbl_files.bind('<Button-1>', lambda _e: _set_dock(not _dock["on"]))

        def _dock_target():
            """当前可用预览窗(最新一个存活窗)"""
            self._preview_ctxs[:] = [c for c in self._preview_ctxs if c.get("win") is not None and c["win"].winfo_exists()]
            return self._preview_ctxs[-1]["win"] if self._preview_ctxs else None

        def _first_spine_file():
            """spine顺序第一个html/xhtml(停靠时无预览窗则用它开预览)"""
            try:
                with zipfile.ZipFile(self.epub_path, 'r') as z:
                    spine, _navs = get_opf_spine_order(z)
                files = [f for f in spine if f.lower().endswith(('.xhtml', '.html', '.htm'))]
                return min(files, key=lambda f: spine[f]) if files else None
            except Exception: return None

        def _hwnd(win):
            """预览窗的Windows窗口句柄(取外框矩形用; 非Windows/失败返回None)"""
            try:
                fr = win.wm_frame()
                return int(fr, 16) if str(fr).startswith('0x') else int(fr)
            except Exception: return None

        _dock_geo = {"w": 0, "h": 0, "rt": 1, "tp": 0, "bh": 0}  # 相对客户区的偏差(右侧/顶部/高度), 按预览窗尺寸缓存

        def _refresh_dock_geo(w):
            """量一次外框与客户区的差值并缓存: 拖动时每帧只做算术, 不再逐帧调DWM/winfo(那是跟手慢的主因)"""
            try:
                hwnd = _hwnd(w)
                r = wintypes.RECT()
                got = False
                if hwnd and hasattr(ctypes, "windll"):
                    got = ctypes.windll.dwmapi.DwmGetWindowAttribute(
                        hwnd, 9, ctypes.byref(r), ctypes.sizeof(r)) == 0  # 9=DWMWA_EXTENDED_FRAME_BOUNDS 可见边界
                if not got:
                    ctypes.windll.user32.GetWindowRect(hwnd, ctypes.byref(r))
                _dock_geo.update(w=w.winfo_width(), h=w.winfo_height(),
                                 rt=r.right - (w.winfo_rootx() + w.winfo_width()),
                                 tp=r.top - w.winfo_rooty(),
                                 bh=(r.bottom - r.top) - w.winfo_height())
            except Exception:
                _dock_geo.update(w=w.winfo_width(), h=w.winfo_height(), rt=1, tp=0, bh=0)

        def _place_docked(_e=None):
            """贴到预览窗右侧可见边界: 顶对齐标题栏、底对齐可见窗框(客户区对齐会上下各差一截)"""
            if _closing['on'] or not cw.winfo_exists(): return
            w = _dock["win"]
            if not (_dock["on"] and w is not None and w.winfo_exists()): return
            # 绑在 Toplevel 上的 <Configure> 会收到其所有子控件的事件: 只认预览窗自身的几何变化,
            # 否则首屏布局期间子控件密集事件会把这个贴合回调打成数百次空转(同 _on_reader_follow)
            if _e is not None and _e.widget is not w: return
            try:
                ww, wh = w.winfo_width(), w.winfo_height()
                if ww <= 1 or wh <= 1: return
                if (ww, wh) != (_dock_geo["w"], _dock_geo["h"]):  # 尺寸变了才重量一次外框偏差
                    _refresh_dock_geo(w)
                # 水平从客户区右缘再右移1px: DWM可见边界比客户区宽1px, 压不足会残留一条分割线
                # reserved: 阅读窗贴在同位置时主窗整体右移, 让阅读窗占据预览窗右缘(两者并列不重叠)
                _rsv = int(_dock.get("reserved") or 0) if _dock.get("reserved_for") == str(w) else 0
                x = w.winfo_rootx() + ww + _rsv
                y = w.winfo_rooty() + _dock_geo["tp"]
                h = wh + _dock_geo["bh"]  # 底边与预览窗外框对齐(多压1px会低一像素)
                dw = max(300, _dock['w'])
                # 不再夹回屏内: 停靠窗要跟着预览窗走, 预览窗拖出屏幕时允许一起超出(夹回去会盖住预览窗)
                # 这里只算位置: 层级由_apply_z_order统一维护, 跟随回调不再动z序(否则会互相覆盖)
                if (cw.winfo_rootx(), cw.winfo_rooty(), cw.winfo_width(), cw.winfo_height()) != (x, y, dw, h):
                    cw.geometry(f"{dw}x{h}+{x}+{y}")
            except Exception: pass

        def _preview_maxed(w):
            """预览窗是否已最大化/贴满屏(不再用拼屏模拟, 只用来切换主窗口形态)"""
            try:
                if w.state() == 'zoomed': return True
                return w.winfo_width() >= w.winfo_screenwidth() - 8 and w.winfo_rootx() <= 8
            except Exception: return False

        def _on_preview_max(_e=None, w=None):
            """预览窗最大化: 主窗口脱离停靠恢复独立形态; 缩回: 若之前是停靠态则自动回停靠。 置顶状态不动: 完全沿用内存里主窗口的置顶记忆"""
            if _closing['on'] or not cw.winfo_exists(): return
            w = w or _dock["win"]
            if w is None or not w.winfo_exists(): return
            try: maxed = _preview_maxed(w)
            except Exception: return
            if maxed and _dock["on"]:
                _dock["was_docked"] = True           # 记住"最大化前是停靠态"
                _set_dock(False, keep_state=True)    # 独立形态, 但记忆仍是1
            elif not maxed and _dock.get("was_docked") and not _dock["on"] \
                    and int(_dock.get("reader_suspend_count", 0)) == 0:
                _dock["was_docked"] = False
                _set_dock(True)                      # 缩回后自动停靠(之前没停靠过不会进这里; 阅读窗占位时不抢)

        def _grp_top():
            """整组置顶态: 预览窗+停靠主窗+停靠阅读区按点亮关系一起置顶"""
            # 阅读区"停靠且自身点亮置顶"或主窗按钮点亮且主窗为停靠形态 → 整组置顶; 主窗为弹出形态或阅读区为浮窗时只管自己, 不把预览窗整体拉成置顶
            docked = bool(_dock.get("on") and _dock.get("win") is not None)
            _rw = _reader_dock.get('win')  # 仅停靠阅读区会登记(浮窗阅读区不在此列)
            try: r_alive = _rw is not None and bool(_rw.winfo_exists())
            except Exception: r_alive = False
            rpin = bool(r_alive and self._reader_settings.get('pinned'))
            return rpin or (bool(main_pin.get("on")) and docked)

        def _apply_top_pair():
            """置顶跟按钮走: 主窗按自身按钮; 停靠时主窗+预览窗整组一起置顶"""
            # 阅读区停靠且点亮置顶时, 阅读区+预览窗同属整组(阅读区是预览窗owner, 置顶位必须一致); 各窗口置顶互不强制压层, 谁点亮谁在最前, 可自由切换前后
            on = bool(main_pin.get("on"))
            _rw = _reader_dock.get('win')
            try: _r_alive = _rw is not None and bool(_rw.winfo_exists())
            except Exception: _r_alive = False
            docked = bool(_dock.get("on") and _dock.get("win") is not None)
            eff = _grp_top()  # 代码区整组置顶: 停靠形态下主窗按钮代表整组, 阅读区按钮代表阅读区+代码区
            # 主窗只看自己的按钮: 阅读区停靠置顶时主窗不跟着置顶, 点主窗只是普通激活(不会越过置顶的阅读区);
            # 想主窗在前就点主窗"置顶"按钮, 两者自由切换
            _win_set_topmost(cw, on)
            for c in self._preview_ctxs:
                w = c.get("win")
                if w is None: continue
                try:
                    if w.winfo_exists(): _win_set_topmost(w, eff)
                except Exception: pass
            for x in getattr(self, "_toc_float_wins", []):  # 浮窗目录跟随置顶(主窗自身置顶时也跟随)
                try:
                    if x.winfo_exists(): _win_set_topmost(x, on or eff)
                except Exception: pass
            # 停靠态下cw是overrideredirect的WS_POPUP: Tk的-topmost属性对该窗口不可靠,
            # 直接用_win_set_owner同步WS_EX_TOPMOST位(挂owner+清/置topmost) 确保置顶按钮生效。
            # 置顶位只跟主窗自己的按钮: 不能让cw跟着整组置顶(那会让主窗进入置顶层, 点一下就越到置顶的阅读区前面)
            if docked:
                _win_set_owner(cw, _dock["win"], topmost=on)
            # 阅读区停靠时同属"代码区整体": 整组一起置顶(自身置顶态独立保留)
            if _r_alive:
                _ow = _reader_dock.get('owner')  # 阅读窗停靠时贴靠的预览窗即其所有者(主窗可能已脱离停靠)
                try: _ow = _ow if (_ow is not None and _ow.winfo_exists()) else None
                except Exception: _ow = None
                if _ow is None: _ow = _dock.get("win")
                if _ow is not None: _win_set_owner(_rw, _ow, topmost=eff)
            # 不再在末尾重排层级: 置顶位改完由系统自己处理z序, 主动插队反而会被owner隐式规则还原(闪一下又退回)

        def _apply_z_order(front=None):
            """层级唯一入口, 只在置顶按钮切换时调用; 绝不主动搬动预览/阅读/停靠窗的相对z序(owner子窗会被系统隐式规则还原)"""
            if _closing['on']: return
            def _ok(w):
                """窗口存在性判断(异常一律视为不存在)"""
                try: return w is not None and bool(w.winfo_exists())
                except Exception: return False
            if front == 'main':
                if bool(main_pin.get('on')) and _win_is_topmost(cw): _win_raise_top(cw)
                elif _dock.get('on') and _dock.get('win') is not None and _ok(_dock.get('win')):
                    _win_ensure_above(cw, _dock['win'])  # 未点亮: 只在同一置顶带内纠偏"停靠窗掉到预览窗之下"
                return
            # 'reader'(默认): 阅读窗刚点亮置顶 → 提到置顶层最前
            rw = _reader_dock.get('win') if _ok(_reader_dock.get('win')) else _reader_dock.get('float')
            if not _ok(rw): return
            on = (bool(self._reader_settings.get('pinned')) if rw is _reader_dock.get('win')
                  else bool(_reader_dock.get('float_pin')))
            if on and _win_is_topmost(rw):
                _win_raise_top(rw)
            elif rw is _reader_dock.get('win') and _reader_dock.get('owner') is not None:
                _win_ensure_above(rw, _reader_dock['owner'])  # 未点亮: 带内纠偏"停靠阅读区掉到预览窗之下"

        def _sync_reader_layer(_e=None, w=None):
            """停靠阅读区跟随预览窗层级: 预览窗被点击/激活/重新映射时, 把阅读区重新并回预览窗所在的层。
            阅读区是预览窗的owner子窗, 层级必须与整组一致(置顶位相同), 否则会独立停在最前、压住别的窗口。
            只做幂等纠偏: owner未变不重写(不引发z序重排闪烁), 置顶位已一致时不再下发"""
            if _closing['on'] or not cw.winfo_exists(): return
            # <Map> 会从窗口内所有子控件冒泡上来: 只认预览窗自身的事件, 避免首屏布局期被调用数百次
            if _e is not None and _e.type == 'Map' and _e.widget is not w: return
            fw = _reader_dock.get('win')
            try:
                if w is None or not w.winfo_exists(): return
                if fw is None or not fw.winfo_exists(): return
                _ow = _reader_dock.get('owner')
                if _ow is None or not _ow.winfo_exists(): _ow = w
                if _ow is not w: return  # 点的是另一个预览窗: 与这组无关, 层级交给系统正常前置
                t = _grp_top()
                _win_set_owner(fw, _ow, topmost=t)  # owner/置顶位与整组对齐(幂等)
                _win_set_topmost(_ow, t)  # 整组同步: 阅读区点亮置顶时预览窗必须同带, 否则只有阅读区在最前
                if not t: _win_ensure_above(fw, _ow)  # 未置顶: 掉到预览窗之下才补回正上方(已在上方则不动)
            except Exception: pass

        def _sync_layer(_e=None, w=None, activate=False):
            """停靠跟随: 预览窗最小化/还原时停靠窗一起收起/显示, 并幂等补挂owner"""
            # 绝不改z序/置顶位: 点击窗口由系统正常前置, 层级只由置顶按钮决定
            if _closing['on'] or not cw.winfo_exists(): return
            w = w or _dock["win"]
            if not (_dock["on"] and w is not None and w.winfo_exists()): return
            try: st = w.state()
            except Exception: return
            try:
                if st == "iconic":
                    cw.withdraw()
                elif st == "normal":
                    if cw.state() != "normal":
                        cw.deiconify()
                        _win_set_owner(cw, w, topmost=bool(main_pin.get('on')))  # 重新映射后补挂owner(幂等, 不重复改写)
                    if activate: _win_activate(w)  # 从最小化恢复才需要显式激活(点击本身已激活)
            except Exception: pass

        _dock_bottom = {"bar": None, "left": None}

        def _set_dock_bottom_bar(show):
            """停靠态覆盖条: 底边1px通长压住列表/滚动条自身边框; 左缘1px压住主窗自身左边框(靠回停靠时那条边框会残留成黑线)"""
            if show:
                if _dock_bottom["bar"] is None:
                    bar = tk.Frame(cw, bg="#8C8C8C", bd=0, highlightthickness=0)
                    bar.place(x=0, rely=1.0, y=-1, relwidth=1.0, height=1)
                    _dock_bottom["bar"] = bar
                if _dock_bottom["left"] is None:
                    lb = tk.Frame(cw, bg=_pane_bg, bd=0, highlightthickness=0)
                    # 只覆盖中间段: 上下各让出1px(上边框/底部覆盖条), 否则左上/左下角会冒出窗底色像素点
                    lb.place(x=0, y=1, width=1, relheight=1.0, height=-2)
                    lb.lift()
                    _dock_bottom["left"] = lb
            else:
                for _k in ("bar", "left"):
                    if _dock_bottom[_k] is not None:
                        try: _dock_bottom[_k].destroy()
                        except Exception: pass
                        _dock_bottom[_k] = None

        def _reader_dock_active():
            """阅读窗是否正以停靠形态占用预览窗右缘(占用时主窗不能再停靠到同一位置)"""
            return bool(_reader_dock.get('active'))

        def _set_dock(on, keep_state=False, below=None):
            """切换停靠: on=True贴预览窗右侧(必要时用spine首个文件开预览), off=False恢复独立窗口; keep_state仅解除停靠不改记忆; below=脱离后压在目标窗之下"""
            on = bool(on)
            if _closing['on'] or not cw.winfo_exists(): return  # 关闭中的残留回调不得重建/切形态
            if on and not _dock["on"] and _reader_dock_active():
                # 阅读窗正占用预览窗右缘: 此时再让主窗停靠会与阅读窗完全重叠(不便操作) → 禁止停靠,
                # 主窗保持独立窗口形态(可自行拖动摆放); 顺手把主窗提到最前, 让"停靠被拒"这件事可见
                try: cw.lift()
                except Exception: pass
                return
            if on == _dock["on"] and (not on or _dock["win"] is not None): return
            _dock["on"] = on
            if not keep_state: self.win_size._states['class_list_docked'] = '1' if on else '0'
            if on:
                win = _dock_target()
                if win is None:  # 无预览窗: 按spine首个html打开
                    first = _first_spine_file()
                    iid = self.n_map.get(first) if first else None
                    if iid and ftree.exists(iid):
                        ftree.selection_set(iid); ftree.see(iid); cw.update_idletasks()
                    try: preview_file()
                    except Exception: pass
                    win = _dock_target()
                if win is None:  # 仍没有(无html): 放弃停靠
                    _dock["on"] = False; self.win_size._states['class_list_docked'] = '0'; return
                if not _dock["on"]:
                    # 预览创建过程中停靠被撤销(如预览窗被关): 不能继续走overrideredirect(True),
                    # 否则主窗会变成无标题栏且状态卡死
                    return
                _dock["win"] = win
                # 回贴(阅读窗让位结束后自动停靠)时沿用"让位前"的独立几何: Windows 上 wm geometry 异步生效,
                # 刚 restore 完立刻读 cw.geometry() 可能还是旧的(让位后的)坐标, 会把错误坐标记成停靠几何
                _rg = _dock.pop('resume_geom', None)
                _dock["geom"], _dock["w"] = (_rg or cw.geometry()), max(300, cw.winfo_width())
                if int(_dock.get('reader_suspend_count', 0)) == 0:
                    self.win_size._states['reader_sash'] = str(_dock["w"])  # 主窗停靠宽度=阅读窗停靠宽度
                _tp = bool(main_pin.get("on"))
                show_after = cw.state() != 'withdrawn'  # 预览最小化时停靠窗被收起: 保持隐藏, 不擅自显示
                # 与阅读窗同一套: 先隐藏, 所有形态/样式/几何改动都在隐藏态完成, 最后一次deiconify出最终帧。
                # 不再冻结/重扫整棵HWND树, 也不再靠一堆after补丁修中间帧(那是主窗卡顿的主因)
                try: cw.withdraw()
                except Exception: pass
                try:
                    # overrideredirect前先同步Tk内部-topmost属性: 防止重建窗口时Tk从缓存恢复-topmost=True
                    _win_set_topmost(cw, _tp)
                    try: cw.overrideredirect(True)  # 去掉标题栏彻底贴靠
                    except Exception: pass
                    # 监视预览窗最大化/还原: 只切主窗口形态(可能立刻触发脱离停靠, 内部会自行恢复显示, 无副作用)
                    _dock["max_ids"] = [win.bind(seq, lambda e, w=win: _on_preview_max(e, w), add='+')
                                        for seq in ('<Configure>', '<Map>')]
                    _on_preview_max(None, win)  # 若预览窗此刻已最大化, 立即脱离停靠
                    if not _dock["on"]: return
                    # 无标题栏后加1px边框(窗底色透出): 否则贴靠时与其他窗口边界难分辨
                    # 左缘不留边框: 左边紧贴预览窗 两侧边框会叠在一起显得很粗
                    try:
                        if "bg" not in _dock: _dock["bg"] = cw.cget("bg")
                        cw.configure(bg="#8C8C8C")  # 边框色
                        # 上/右1px走窗底色; 底部不留padding(否则和列表自身边框叠成2px),
                        # 另用1px覆盖条通长压住列表/滚动条下缘, 全宽保持1px
                        pw.pack_configure(padx=(0, 1), pady=(1, 0))
                    except Exception: pass
                    _set_dock_bottom_bar(True)
                    if main_pin.get("on"): _win_set_topmost(win, True)  # 按钮已是置顶态时同步给预览窗
                    _place_docked()
                finally:
                    if show_after:
                        try: cw.deiconify()
                        except Exception: pass
                        # 预览窗此刻最大化时上面的_on_preview_max已触发脱离: 不能再把独立主窗挂回预览窗
                        if _dock["on"]:
                            # Tk首次映射overrideredirect窗口会重建HWND: 建窗时挂的owner/topmost/几何全丢,
                            # 按新HWND再落一次(同阅读窗_mount_reader_dock: 首帧即最终形态, 无分步重排)
                            _win_set_owner(cw, win, topmost=_tp)  # 内含置顶位同步(幂等)
                            # 只保证"停靠窗紧贴预览窗正上方", 不把整组提到普通带最前:
                            # 停靠不该让这一组越过正在使用的其他窗口
                            _win_ensure_above(cw, win)
                            _place_docked()
                # owner在HWND重建后仍可能被系统清掉: 两次轻量重试(只改样式位, 不重绘/不改几何)
                def _relayer_dock(w=win, t=_tp):
                    """让停靠中的主窗保持在预览窗之上(窗口重建后重新提层)。
                    延迟重试只做"掉到预览窗之下才补回": 这120/300ms里主窗可能已被点起,
                    无条件搬层会把它按回去(表现为"点了窗口反而跑到别的窗口后面")"""
                    if not (_dock["on"] and _dock["win"] is w): return
                    _win_set_owner(cw, w, topmost=t)
                    _win_ensure_above(cw, w)  # 新HWND掉到预览窗之下才补回(紧贴正上方的落位在_set_dock里一次到位)
                    _place_docked()  # 层级操作会作废待生效几何: 重发一次定位(幂等, 位置未变时不发请求)
                cw.after(120, _relayer_dock)
                cw.after(300, _relayer_dock)
                _dock["cid"] = win.bind('<Configure>', _place_docked, add='+')  # 即时贴合(与拖动手感一致)
                def _close_with_preview(e=None, w=win):
                    """停靠态下预览窗被关 → 一并关闭class主窗口; 未停靠时预览窗独立关闭(主窗口保留)"""
                    if not (_dock["on"] and _dock["win"] is w): return
                    _dock["win"] = None; _dock["cid"] = None  # 窗口已随预览窗销毁, 无需解绑
                    try: on_class_list_close()
                    except Exception: pass
                _dock["destroy_cid"] = win.bind('<Destroy>', lambda e, f=_close_with_preview: f() if e.widget is win else None, add='+')
                # 同层显示: 预览窗最小化 → 停靠窗收起; 还原 → 一起显示。
                # 不做任何层级重排/置顶同步: 点哪个窗口由系统正常前置, 层级只由置顶按钮决定
                _dock["layer_ids"] = [win.bind('<Map>', lambda e, w=win: _sync_layer(e, w, True), add='+'),
                                      win.bind('<Unmap>', lambda e, w=win: _sync_layer(e, w), add='+')]
            else:
                win, _, g = _dock["win"], _dock["cid"], _dock["geom"]
                if below is not None and _reader_dock.get('main_geom'):
                    g = _reader_dock.get('main_geom') or g  # 让位恢复: 优先用让位前记下的独立形态几何
                _dock["win"] = None; _dock["cid"] = None
                # 弹出态: 解绑"随预览窗一并关闭"回调。它有独立 funcid, 不影响预览窗上的最大化监视,
                # 但能确保独立主窗不会被随后销毁的预览窗连带关掉(停靠态才需要这条绑定)
                if win is not None and _dock.get('destroy_cid'):
                    try: win.unbind('<Destroy>', _dock['destroy_cid'])
                    except Exception: pass
                _dock['destroy_cid'] = None
                _tp = bool(main_pin.get("on"))
                # 几何必须在overrideredirect(False)之前落位: 重建后的wrapper直接继承旧窗口位置,
                # 之后补设的geometry会被重建过程吞掉(实测: 位置请求失效, 窗口停在停靠坐标)
                if g:
                    try: cw.geometry(g)
                    except Exception: pass
                # 与停靠同款: 先隐藏再切形态, 恢复边框/内边距/几何/样式全在隐藏态完成,
                # 最后一次deiconify出最终帧(不再冻结整棵HWND树, 也不再5次压层重试)
                try: cw.withdraw()
                except Exception: pass
                try:
                    try: cw.overrideredirect(False)
                    except Exception: pass
                    # 不解绑预览窗上的监视回调: _place_docked/_sync_layer 内部都有 _dock["on"] 判断, 脱离后空转无害;
                    # 这里 unbind 会把最大化监视一起清掉(Tk同序列多绑定), 导致缩回后无法自动停靠
                    _dock["layer_ids"] = []
                    _set_dock_bottom_bar(False)
                    _win_set_owner(cw, None, topmost=_tp)  # 脱离停靠: 解除所有者关系(独立窗口回到普通z序)
                    try:  # 独立窗口恢复原样: 原底色与无内边距(列表边框不再额外叠加)
                        cw.configure(bg=_dock.get("bg") or cw.cget("bg"))
                        pw.pack_configure(padx=0, pady=0)
                    except Exception: pass
                    if g: cw.geometry(g)  # 恢复停靠前的独立窗口几何(让位时即"内存记忆"的坐标)
                finally:
                    # 一次显示: 新HWND上把样式/几何/层级落定后再出最终帧
                    try: cw.deiconify()
                    except Exception: pass
                    def _restore_style(t=_tp, b=below, gg=g):
                        """恢复主窗无边框样式并把主窗重新挂回预览窗之上。"""
                        _win_set_style(cw, (_win_get_style(cw) or 0) | 0x00040000 | 0x00C00000)
                        _win_set_owner(cw, None, topmost=t)  # 内部会把cw提到最上层
                        if gg: cw.geometry(gg)  # 重建HWND可能吞掉几何: 显示后再落一次
                        if b is not None and not t: _win_place_below(cw, b)  # 让位: 压回预览窗之下(主窗置顶时不压层)
                    _restore_style()
                    if below is None: cw.lift()
                _apply_top_pair()  # 预览窗/整组置顶回到各自按钮的真实状态: 主窗弹出形态不再牵连预览窗
                # 轻量补丁: 只补样式位(不再动owner/置顶/层级: 那会在80ms后把主窗重新抬到预览窗之上)
                cw.after(120, lambda: _win_set_style(cw, (_win_get_style(cw) or 0) | 0x00040000 | 0x00C00000))
                if below is not None and not _tp:
                    cw.after(120, lambda b=below: _win_place_below(cw, b))  # 让位: 一次补压层即可
        
        def save_changes():
            """把modified_files写回EPUB(未改条目原样复制, None表示删除)"""
            if not self.modified_files: return messagebox.showinfo("保存", "没有检测到任何更改。", parent=cw)
            try:
                logger.info(f"保存EPUB，共 {len(self.modified_files)} 个项被修改或删除。")
                tmp_fd, tmp_path = tempfile.mkstemp(suffix=".epub"); os.close(tmp_fd)
                with zipfile.ZipFile(self.epub_path, "r") as z_in, zipfile.ZipFile(tmp_path, "w", compression=zipfile.ZIP_DEFLATED) as z_out:
                    # 写入原包中未被修改的文件
                    [z_out.writestr(item.filename, z_in.read(item.filename)) for item in z_in.infolist() if item.filename not in self.modified_files]
                    # 写入内存中新增或修改的文件内容（包括_sync_opf生成的opf字节流），content为None则代表删除
                    [z_out.writestr(path, content) for path, content in self.modified_files.items() if content is not None]
                shutil.move(tmp_path, self.epub_path); self.modified_files.clear()
                logger.success("修改已成功保存至epub。"); messagebox.showinfo("保存", "修改已成功保存至EPUB。", parent=cw)
            except Exception as e: 
                logger.exception(f"保存epub失败: {e}"); messagebox.showerror("保存失败", str(e), parent=cw)
        
        ttk.Button(lf_top, text="保存", width=5, command=save_changes).pack(side="right")
        ttk.Button(lf_top, text="词条/标色", width=8, command=self.edit_search_cfg).pack(side="right", padx=(0, 4))
        lf_tree_frame = ttk.Frame(lf); lf_tree_frame.pack(fill="both", expand=True, pady=(2, 0))  # 左/下无留白, 树与滚动条贴边
        # 添加一个隐藏列用于右对齐显示图片计数，设置 width 并禁止拉伸
        ftree = ttk.Treeview(lf_tree_frame, show="tree", selectmode="extended", columns=("img_count",))
        f_vsb = ttk.Scrollbar(lf_tree_frame, command=ftree.yview); f_vsb.pack(side="right", fill="y")
        ftree.config(yscrollcommand=f_vsb.set)
        ftree.pack(side="left", fill="both", expand=True)
        ftree.column("img_count", width=30, anchor="center", stretch=False)

        # 文件树右键菜单: 图片只有删除/复制(双击仍由系统关联程序打开), 其他文件保留打开/调整位置
        _IMG_EXTS = ('.png', '.jpg', '.jpeg', '.gif', '.bmp', '.webp')

        def _delete_selected():
            """删除文件树选中项: 同步OPF剔除引用并标记为删除"""
            sel = ftree.selection()
            if not sel or not messagebox.askyesno("确认", f"确认删除选中的 {len(sel)} 个项目?", parent=cw): return
            paths = [ftree.item(i, "tags")[0] for i in sel]
            _sync_opf([p for p in paths if not p.endswith('/')])  # 局部函数 同步OPF引用删除
            for i, p in zip(sel, paths):
                self.modified_files[p] = None; ftree.delete(i)
            self._invalidate_file_order()

        # 右键复制: 多选时逐条换行拼接 目录条目以/结尾取Path().name为空 则原样复制
        def _copy_paths(transform, tip):
            """把选中路径按transform转换后逐行复制到剪贴板"""
            paths = [ftree.item(i, "tags")[0] for i in ftree.selection()]
            out = [transform(p) or p for p in paths]
            if out:
                self.root.clipboard_clear(); self.root.clipboard_append('\r\n'.join(out))
                logger.info(f"{tip}: 复制了 {len(out)} 项")

        def _open_img_popup(p):
            """用最近预览窗的图片浮窗打开该图: detached模式(独立清单/序号 不写侧栏同步状态); 默认不链接"""
            ctxs = [c for c in self._preview_ctxs if c.get("win") is not None and c["win"].winfo_exists()
                    and "open_img_float" in c]
            if not ctxs:  # 没有预览窗: 按spine首个html开一个 再取ctx
                first = _first_spine_file()
                iid = self.n_map.get(first) if first else None
                if iid and ftree.exists(iid):
                    ftree.selection_set(iid); ftree.see(iid); cw.update_idletasks()
                try: preview_file()
                except Exception: pass
                ctxs = [c for c in self._preview_ctxs if c.get("win") is not None and c["win"].winfo_exists()
                        and "open_img_float" in c]
            if not ctxs:
                return messagebox.showwarning("图片预览", "无法打开预览窗", parent=cw)
            try:
                fw = ctxs[-1]["open_img_float"](p)
                pv = ctxs[-1]["win"]
                pv.lift()
                if fw is not None:
                    # 停靠窗(overrideredirect)在Windows层级里压普通窗口, 普通lift抬不上去:
                    # 短暂置顶150ms确保弹窗在预览窗/主窗口之上, 随后恢复正常层级(不持续置顶)
                    fw.attributes('-topmost', True); fw.lift(); fw.focus_set()
                    cw.after(150, lambda: fw.attributes('-topmost', False) if fw.winfo_exists() else None)
            except Exception as ex:
                logger.exception(f"图片弹窗打开失败: {ex}")
                messagebox.showerror("图片预览", str(ex), parent=cw)

        def _ftree_menu_post(e):
            """文件树右键菜单: 打开/删除/复制文件名/调整位置"""
            iid = ftree.identify_row(e.y)
            if not iid: return
            if iid not in ftree.selection(): ftree.selection_set(iid)
            p = (ftree.item(iid, "tags") or ("",))[0]
            m = tk.Menu(ftree, tearoff=0)
            if p.lower().endswith(_IMG_EXTS):
                m.add_command(label="用图片预览弹窗打开", command=lambda: _open_img_popup(p))  # 独立弹窗 默认不链接
            else:
                m.add_command(label="打开新窗口", command=lambda: preview_file(None, force_new=True))  # 默认双击复用 右键可强制新开
                m.add_separator()
            m.add_command(label="删除文件", command=_delete_selected)
            m.add_separator()
            m.add_command(label="复制文件名", command=lambda: _copy_paths(lambda q: os.path.splitext(os.path.basename(q))[0], "文件名(不含后缀)"))
            m.add_command(label="复制含后缀文件名", command=lambda: _copy_paths(lambda q: os.path.basename(q), "文件名"))
            m.add_command(label="复制完整路径", command=lambda: _copy_paths(lambda q: q, "完整路径"))
            if not p.lower().endswith(_IMG_EXTS):
                m.add_separator(); m.add_command(label="调整位置", command=lambda: _reorder_ui())
            try: m.tk_popup(e.x_root, e.y_root)
            finally: m.grab_release()
        ftree.bind("<Button-3>", _ftree_menu_post)

        _blank_drag = {"on": False, "px": 0, "py": 0, "gx": 0, "gy": 0}
        def _drag_preview_by_blank(e):
            """停靠态: 按住文件树空白/工具栏空白拖动 → 拖的是预览窗(整组一起移动); 条目/按钮保持原行为"""
            if not (_dock["on"] and _dock["win"] is not None and _dock["win"].winfo_exists()): return None
            wgt = str(e.widget)
            if wgt == str(ftree):  # 树上: 仅空白处(无行/非表头)
                try:
                    if ftree.identify_row(e.y): return None
                    if ftree.identify_region(e.x, e.y) in ("heading", "separator"): return None
                except Exception: return None
            elif wgt != str(lf_top):  # 工具栏空白(e.widget=lf_top本体); 点在按钮/标签上不拦截
                return None
            w = _dock["win"]
            try:
                g = w.geometry()  # "WxH+X+Y": 记窗口外框位置(客户端坐标会差边框)
                m = re.match(r"\d+x\d+\+(-?\d+)\+(-?\d+)", g)
                gx, gy = (int(m.group(1)), int(m.group(2))) if m else (w.winfo_x(), w.winfo_y())
                _blank_drag.update(on=True, px=e.x_root, py=e.y_root, gx=gx, gy=gy)
                return "break"  # 吞掉空白处点击(不改变选中)
            except Exception:
                return None
        def _drag_preview_move(e):
            """按住空白拖动时移动停靠预览窗"""
            if not _blank_drag["on"]: return None
            w = _dock["win"]
            if w is None or not w.winfo_exists():
                _blank_drag["on"] = False; return None
            try:
                w.geometry(f"+{_blank_drag['gx'] + e.x_root - _blank_drag['px']}"
                           f"+{_blank_drag['gy'] + e.y_root - _blank_drag['py']}")
            except Exception: pass
            return "break"
        def _drag_preview_end(_e):
            """结束空白拖动"""
            if not _blank_drag["on"]: return None
            _blank_drag["on"] = False
            return "break"
        for _w in (ftree, lf_top):
            _w.bind("<Button-1>", _drag_preview_by_blank, add="+")
            _w.bind("<B1-Motion>", _drag_preview_move, add="+")
            _w.bind("<ButtonRelease-1>", _drag_preview_end, add="+")

        # 拖入导入的文件注册进OPF: html追加manifest+spine(阅读顺序末尾) 其他媒体仅manifest(无匹配类型跳过) 覆盖场景(href已存在)跳过
        def _opf_register_files(new_paths):
            """拖入文件注册进OPF: html加manifest+spine, 其他媒体仅manifest"""
            try:
                with zipfile.ZipFile(self.epub_path, 'r') as z:
                    opf_p = (BeautifulSoup(z.read("META-INF/container.xml"), "xml").find("rootfile") or {}).get("full-path")
                    if not opf_p: return
                    opf_dir = posixpath.dirname(opf_p)
                    soup = BeautifulSoup(self.modified_files.get(opf_p) or z.read(opf_p), "xml")
                mimes = {'.xhtml': 'application/xhtml+xml', '.html': 'application/xhtml+xml', '.htm': 'application/xhtml+xml',
                         '.css': 'text/css', '.png': 'image/png', '.jpg': 'image/jpeg', '.jpeg': 'image/jpeg',
                         '.gif': 'image/gif', '.svg': 'image/svg+xml', '.webp': 'image/webp', '.bmp': 'image/bmp'}
                used_ids = {it.get('id') for it in soup.find_all('item')}
                man, spine = soup.find('manifest'), soup.find('spine')
                reg = 0
                for p in new_paths:
                    href = posixpath.relpath(p, opf_dir).replace("\\", "/") if opf_dir else p
                    if any(it.get('href') == href for it in soup.find_all('item')): continue
                    mt = mimes.get(posixpath.splitext(p)[1].lower())
                    if not mt or man is None or spine is None: continue
                    n = 1
                    while f"import{n}" in used_ids: n += 1
                    used_ids.add(f"import{n}")
                    it = soup.new_tag('item'); it['id'] = f"import{n}"; it['href'] = href; it['media-type'] = mt
                    man.append(it); man.append(soup.new_string('\n'))
                    if mt == 'application/xhtml+xml':
                        ref = soup.new_tag('itemref'); ref['idref'] = f"import{n}"
                        spine.append(ref); spine.append(soup.new_string('\n'))
                    reg += 1
                if reg:
                    self.modified_files[opf_p] = soup.encode(formatter="minimal")
                    self._refresh_preview_files([opf_p] + list(new_paths))  # 当前预览若在OPF/新增文件 立即刷新
                    logger.info(f"OPF已注册 {reg} 个新文件(manifest+spine): {opf_p}")
            except Exception as ex:
                logger.exception(f"OPF注册失败: {ex}")
        self._opf_register_files = _opf_register_files  # 供导入流程与测试驱动

        # 右键"调整位置": 调整选中html在spine(阅读顺序)中的位置 移到目标html上方/下方 并同步移动文件树条目
        def _spine_move(p, tgt, pos):
            """调整选中html在spine中的位置(移到目标上/下方)并同步OPF"""
            try:
                with zipfile.ZipFile(self.epub_path, 'r') as z:
                    opf_p = (BeautifulSoup(z.read("META-INF/container.xml"), "xml").find("rootfile") or {}).get("full-path")
                    if not opf_p: return messagebox.showerror("调整位置", "未找到OPF", parent=cw)
                    opf_dir = posixpath.dirname(opf_p)
                    soup = BeautifulSoup(self.modified_files.get(opf_p) or z.read(opf_p), "xml")
                man, spine = soup.find('manifest'), soup.find('spine')
                def _ensure(fp):
                    """manifest/spine中定位该文件的item/itemref 缺失则自动添加(manifest按后缀推media-type spine追加末尾)"""
                    href = posixpath.relpath(fp, opf_dir).replace("\\", "/") if opf_dir else fp
                    it = next((it for it in soup.find_all('item') if it.get('href') == href), None)
                    if it is None:
                        used = {i.get('id') for i in soup.find_all('item')}
                        ext = posixpath.splitext(fp)[1].lower()
                        mt = {'.xhtml': 'application/xhtml+xml', '.html': 'application/xhtml+xml',
                              '.htm': 'application/xhtml+xml'}.get(ext, 'application/octet-stream')
                        n = 1
                        while f"import{n}" in used: n += 1
                        it = soup.new_tag('item'); it['id'] = f"import{n}"; it['href'] = href; it['media-type'] = mt
                        man.append(it); man.append(soup.new_string('\n'))
                    ref = next((r for r in soup.find_all('itemref') if r.get('idref') == it['id']), None)
                    if ref is None and spine is not None:
                        ref = soup.new_tag('itemref'); ref['idref'] = it['id']
                        spine.append(ref); spine.append(soup.new_string('\n'))
                    return it, ref
                it_p, ref_p = _ensure(p)
                it_t, ref_t = _ensure(tgt)
                ref_p.extract(); it_p.extract()  # manifest与spine双移动: item与itemref同侧对齐
                nl = soup.new_string('\n')
                if pos == 'above':
                    ref_t.insert_before(ref_p); ref_t.insert_before(nl)
                    it_t.insert_before(it_p); it_t.insert_before(nl)
                else:
                    ref_t.insert_after(ref_p); ref_t.insert_after(nl)
                    it_t.insert_after(it_p); it_t.insert_after(nl)
                self.modified_files[opf_p] = soup.encode(formatter="minimal")  # sig含modified_filesCRC spine缓存自动失效
                self._refresh_preview_files([opf_p])  # 当前预览停在OPF时立即显示新顺序 不必手动重开
                cur_iid, tgt_iid = self.n_map.get(p), self.n_map.get(tgt)  # 文件树条目同步移动
                if cur_iid and tgt_iid and ftree.exists(cur_iid) and ftree.exists(tgt_iid):
                    parent = ftree.parent(tgt_iid)
                    ch = list(ftree.get_children(parent))
                    tp = ch.index(tgt_iid)
                    if cur_iid in ch and ch.index(cur_iid) < tp: tp -= 1  # cur先移除 目标位置前移
                    ftree.move(cur_iid, parent, tp + (0 if pos == 'above' else 1))
                    self._invalidate_file_order()  # 阅读序变了: 文件全序缓存作废
                logger.info(f"spine调整: {p} → {pos} {tgt}")
            except Exception as ex:
                logger.exception(f"调整位置失败: {ex}")
                messagebox.showerror("调整位置", str(ex), parent=cw)

        def _reorder_ui():
            """调整位置对话框: 选目标文件与上方/下方后调用_spine_move"""
            sel = ftree.selection()
            p = ftree.item(sel[0], "tags")[0] if sel else ""
            if not p.lower().endswith(('.xhtml', '.html')):
                return messagebox.showwarning("调整位置", "请选中一个html文件", parent=cw)
            with zipfile.ZipFile(self.epub_path, 'r') as z:
                spine, _navs = get_opf_spine_order(z)
            # p未在spine/manifest(拖入未注册等)不拦截: _spine_move会自动注册
            order = sorted(spine, key=lambda f: spine[f])
            if p in spine:
                i = order.index(p)
                default = order[i - 1] if i > 0 else (order[1] if len(order) > 1 else p)  # 默认目标: spine中最近的前面的一个html(首个时取后一个)
            else:
                default = order[0] if order else p  # 未注册文件: 默认锚到spine首个 由_spine_move自动注册并移位
            dlg = tk.Toplevel(cw); dlg.title("调整位置"); dlg.transient(cw); dlg.grab_set()
            frm = ttk.Frame(dlg); frm.pack(fill="both", expand=True, padx=10, pady=10)
            frm.columnconfigure(1, weight=1)
            ttk.Label(frm, text="调整文件:").grid(row=0, column=0, sticky="w")
            ttk.Label(frm, text=os.path.basename(p)).grid(row=0, column=1, sticky="w")
            ttk.Label(frm, text="目标文件:").grid(row=1, column=0, sticky="w")
            cb = ttk.Combobox(frm, values=order, state="readonly", width=50)
            cb.grid(row=1, column=1, sticky="ew", pady=3); cb.set(default)
            ttk.Label(frm, text="插入位置:").grid(row=2, column=0, sticky="w")
            pos_cb = ttk.Combobox(frm, values=("上方", "下方"), state="readonly", width=6)
            pos_cb.grid(row=2, column=1, sticky="w", pady=3); pos_cb.set("上方")
            def _ok(_e=None):
                """校验目标文件后关闭对话框并执行移动"""
                tgt = cb.get()
                if not tgt or tgt == p:
                    return messagebox.showwarning("调整位置", "请选择不同的目标文件", parent=dlg)
                pos = 'above' if pos_cb.get() == "上方" else 'below'
                dlg.destroy(); _spine_move(p, tgt, pos)
            btns = ttk.Frame(frm); btns.grid(row=3, column=0, columnspan=2, sticky="e", pady=(6, 0))
            ttk.Button(btns, text="确定", command=_ok).pack(side="left", padx=2)
            ttk.Button(btns, text="取消", command=dlg.destroy).pack(side="left")
            dlg.bind("<Return>", _ok)
            # 弹窗完整落在屏幕内: 请求尺寸测量后夹取坐标 避免主窗靠边时右/下越界
            dlg.update_idletasks()
            dw = max(dlg.winfo_width(), dlg.winfo_reqwidth()); dh = max(dlg.winfo_height(), dlg.winfo_reqheight())
            sw, sh = dlg.winfo_screenwidth(), dlg.winfo_screenheight()
            dx = min(max(0, cw.winfo_rootx() + 200), max(0, sw - dw - 30))
            dy = min(max(0, cw.winfo_rooty() + 150), max(0, sh - dh - 30))
            dlg.geometry(f"+{dx}+{dy}")

        if DND_FILES:
            # 拖入处理函数：识别目标目录、集成覆盖确认与动态统计
            def drop_handler(event):
                """文件树拖入文件的放置处理: 解析拖入路径并导入。"""
                if self._dragging: return "break"
                try:
                    raw = re.findall(r"\{(.*?)\}|\S+", event.data) if "{" in event.data else event.data.split()
                    paths = [p for f in raw if (p := Path(f.strip('{} "'))) and p.is_file()]
                    if not paths: return messagebox.showwarning("提示", f"数据无效: {event.data[:50]}", parent=cw)
                    rid = ftree.identify_row(event.y_root - ftree.winfo_rooty())
                    tag = ftree.item(rid, "tags")[0] if rid else ""
                    tdir = (Path(tag).as_posix() + "/" if tag.endswith('/') else Path(tag).parent.as_posix() + "/").lstrip("./")
                    piid, (a, c, s) = self.n_map.get(tdir.rstrip("/"), ""), [0, 0, 0]
                    exs = {ftree.item(i, "tags")[0]: i for i in ftree.get_children(piid)}
                    new_files = []
                    for src in paths:
                        dst = f"{tdir}{src.name}"
                        if (ex := dst in exs) and not messagebox.askyesno("覆盖", f"替换 {dst}?", parent=cw):
                            s += 1; continue
                        self.modified_files[dst] = src.read_bytes() # 写入内存暂存
                        (ftree.insert(piid, "end", text=dst, tags=(dst,)), [a := a + 1]) if not ex else [c := c + 1]
                        if not ex: new_files.append(dst)
                    _opf_register_files(new_files)  # 新文件注册OPF manifest+spine(覆盖/跳过不注册)
                    if a: self._invalidate_file_order()  # 新增了树节点: 文件全序缓存作废
                    res = [f"- {k}: {v}个" for k, v in zip(["新增", "覆盖", "跳过"], [a, c, s]) if v]
                    logger.info(f"拖入导入完成 | 目标目录: '{tdir}' | 结果: 新增{a} 覆盖{c} 跳过{s}")
                    messagebox.showinfo("导入结果", "完成：\n" + "\n".join(res), parent=cw)
                except Exception as e: 
                    logger.exception(f"拖入文件处理发生错误: {e}")
                    messagebox.showerror("错误", str(e), parent=cw)
            # 拖出处理函数
            def drag_out_handler(event):
                # 双击预览的DragInit由preview_file设suppress标志拦截(一次性)
                if getattr(drag_out_handler, 'suppress_drag', False):
                    drag_out_handler.suppress_drag = False
                    ftree.tk.call('set', '::tkdnd::_state', 'press'); return "break"
                # 0.5秒内刚按下过则视为点击 非拖拽
                pt = getattr(drag_out_handler, 'press_t', None)
                if pt is not None and time.time() - pt < 0.5:
                    ftree.tk.call('set', '::tkdnd::_state', 'press'); return "break"
                if self._dragging: return "break"
                self._dragging = True # 上锁
                sel = getattr(drag_out_handler, 'locked_sel', ftree.selection())
                if not sel: return "break"
                ftree.selection_set(sel) 
                ftree.update_idletasks() # 强制 UI 立即重绘高亮，防止视觉闪烁
                try: # 指纹目录：epub_out_{路径Hash}_{修改时间} 按需创建 atexit回收
                    st = Path(self.epub_path).stat()
                    h_p = abs(hash(str(Path(self.epub_path).resolve())))
                    ts = time.strftime("%y%m%d_%H%M%S", time.localtime(st.st_mtime))
                    out = self.sesame_root / f"epub_out_{h_p}_{ts}"
                    out.exists() or [out.mkdir(parents=True), atexit.register(lambda: shutil.rmtree(out, ignore_errors=True))]
                    files = [f'{{{t.resolve().as_posix()}}}' for i in sel if not (p := ftree.item(i, "tags")[0]).endswith('/')
                             and (t := out / Path(p).name).write_bytes(self.modified_files.get(p) or 
                             zipfile.ZipFile(self.epub_path).read(p))]
                    if files: logger.info(f"拖出导出了 {len(files)} 个文件到临时目录")
                    return ('copy', DND_FILES, " ".join(files)) if files else "break"
                except Exception as ex: 
                    logger.exception(f"拖出文件发生错误: {ex}")
                    messagebox.showerror("导出错误", str(ex), parent=cw); return "break"
                finally: # 延迟解锁，给 UI 响应留出缓冲时间
                    cw.after(500, lambda: setattr(self, '_dragging', False))
            # 锁定多选: Button-1按下时记录选中集 供DragInit恢复(防tkdnd重置)
            ftree.bind("<<TreeviewSelect>>", lambda e: setattr(drag_out_handler, 'last_sel', ftree.selection()))
            def lock_sel(e):
                drag_out_handler.press_t = time.time()
                rid, l_sel = ftree.identify_row(e.y), getattr(drag_out_handler, 'last_sel', ())
                setattr(drag_out_handler, 'locked_sel', l_sel if rid in l_sel else (rid,))
            ftree.bind("<Button-1>", lock_sel, add="+")
            # 兜底: toplevel层记录按下时刻 防tkdnd在widget层break掉lock_sel
            cw.bind("<Button-1>", lambda e: setattr(drag_out_handler, 'press_t', time.time()), add="+")
            # 松开左键即作废 tkdnd 的拖拽状态: tkdnd 只在 ButtonPress 时把 _state 置 press, 松开不复位,
            # 残留的 press 会让"在别处按住左键、随后光标从文件树上划过"被当成拖拽起点 ——
            # 点阅读窗的停靠/弹出按钮后窗口重建、光标落到文件树上时, 就是这样误触了主窗口的拖出
            def _release_disarm(_e=None):
                """松开左键: 把tkdnd的拖拽状态作废, 下一次拖拽必须由新的按下重新武装。"""
                try: ftree.tk.call('set', '::tkdnd::_state', 'done')
                except Exception: pass
            ftree.bind("<ButtonRelease-1>", _release_disarm, add="+")

            # 注册拖放事件
            ftree.drop_target_register(DND_FILES); ftree.dnd_bind("<<Drop>>", drop_handler)
            ftree.drag_source_register(1, DND_FILES); ftree.dnd_bind("<<DragInitCmd>>", drag_out_handler)

        # 右侧class列表
        filter_frame = ttk.Frame(rf); filter_frame.pack(fill="x", padx=(0, 3), pady=2)
        filter_var = tk.StringVar()
        # 样式筛选改为可编辑下拉组合框(自定义词条+筛选历史 仅内存)
        fb = ttk.Combobox(filter_frame, textvariable=filter_var, values=self._combo_values(self.style_filter_terms, self.style_filter_history))
        fb.pack(side="left", fill="x", expand=True)
        self._bind_sep_combo(fb, cw, self._style_boxes)  # 筛选由textvariable的trace自动触发do_filter
        self._bind_edit_menu(fb)  # 右键编辑菜单(剪切/复制/黏贴/删除/全选)
        self._bind_multiline_paste(fb)  # 跨行粘贴自动转义\n
        tf = ttk.Frame(rf); tf.pack(fill="both", expand=True, pady=(2, 0))  # 右侧无留白: 滚动条贴齐窗口边缘
        tree = ttk.Treeview(tf, columns=("count",), show="tree headings", selectmode="extended")

        # 排序逻辑函数
        self.lc = None
        def apply_sort():
            """按当前排序列/方向重排类表并更新表头箭头"""
            col = self.lc or "#0"
            # 未点过表头时默认类名升序(与初始插入时的字母顺序重排一致)
            reverse = not self.st[col] if self.lc else False
            for n in nodes.values():
                items = sorted(
                    [(tree.set(c, "count"), tree.item(c, "text"), c) for c in tree.get_children(n)],
                    key=lambda x: int(x[0]) if col=="count" else x[1].lower(),
                    reverse=reverse)
                [tree.move(it[2], n, i) for i, it in enumerate(items)]
            # 表头箭头指示: 仅在点过表头后显示 默认状态(含筛选/清空后)无箭头
            [tree.heading(c, text=f"{'类名' if c=='#0' else '总量'}{(' ▲' if self.st[c] else ' ▼') if c==self.lc else ''}") for c in ["#0", "count"]]
        def sort_col(col):
            # 首次点击即切换到当前默认排序的反向(类名默认升序→首点降序▼ 总量默认降序→首点升序▲) 再点切回
            """点击表头切换排序列与方向后重排"""
            self.st[col], self.lc = ((col != "#0") if col != self.lc else not self.st[col]), col
            apply_sort()

        # 初始表头设置
        [tree.heading(c, text=t, anchor=a, command=lambda _c=c: sort_col(_c)) for c, t, a in [("#0", "类名", "w"), ("count", "总量", "center")]]
        [tree.column(c, width=w, anchor=a) for c, w, a in [("#0", 200, "w"), ("count", 50, "center")]]
        tree.grid(row=0, column=0, sticky="nsew"); vsb = ttk.Scrollbar(tf, command=tree.yview); vsb.grid(row=0, column=1, sticky="ns")
        tree.config(yscrollcommand=vsb.set); tf.columnconfigure(0, weight=1); tf.rowconfigure(0, weight=1)

        ttk.Style().configure("Treeview", indent=8) #调整Treeview缩进余白
        # py3.8/Tk8.6 Bug: Treeview map 的 ('!disabled','!selected') 条目覆盖 tag 颜色
        try:
            s = ttk.Style()
            for opt in ('foreground', 'background'):
                s.map('Treeview', **{opt: [e for e in (s.map('Treeview', opt) or []) if e[:2] != ('!disabled', '!selected')]})
            # 保留Windows/vista自带Treeview.field边框; 它可能被行背景局部覆盖, 但不做外框模拟
            s.layout('ColorTV', s.layout('Treeview'))
            s.layout('ColorTV.Item', s.layout('Treeview.Item'))
            s.configure('ColorTV', indent=8, background='#ffffff', fieldbackground='#ffffff', borderwidth=0, foreground='black')
            s.map('ColorTV', foreground=[('selected', '#ffffff')], background=[('selected', '#0078D7')])
            tree.configure(style='ColorTV')
        except Exception as e: logger.debug(f"Treeview 样式失败: {e}")
        # 默认展开控制
        nodes = {k: tree.insert("", "end", text=k, open=(k in ['Class列表', 'Span列表', '图片Class列表'])) for k in self.cats}
        class_to_iid = {}
        filter_var.trace_add("write", lambda *args: do_filter()) # 绑定筛选输入变化事件

        # 预览逻辑+搜索框
        def preview_file(e=None, force_new=False):
            """双击文件树: 图片交给系统查看器, 文本进预览窗(默认复用最近窗)"""
            _reader_prof = os.environ.get('READER_PROF')
            if DND_FILES:
                ftree.tk.call('set', '::tkdnd::_state', 'press')  # 重置tkdnd状态机
                drag_out_handler.suppress_drag = True  # 一次性拦截下次DragInit(防双击预览误触发拖出)
                cw.after(2000, lambda: setattr(drag_out_handler, 'suppress_drag', False))
            if not (sel := ftree.selection()) or not ftree.exists(sel[0]) or not (p := ftree.item(sel[0], "tags")[0]) or p.endswith('/'): return
            try:
                # 图片读取逻辑:解压至临时文件并调用默认图片查看器
                exts = ('.png', '.jpg', '.jpeg', '.gif', '.bmp', '.webp')
                if p.lower().endswith(exts):
                    td = self._epub_img_dir()  # 与预览面板共用同一个全量解压目录
                    target = td / Path(p).name
                    if p in self.modified_files and self.modified_files[p]:
                        target.write_bytes(self.modified_files[p])
                    return os.startfile(target) if hasattr(os, 'startfile') else __import__('subprocess').run(['open', target])
                # 内存读取预览文本逻辑 显示内容+正则搜索
                # 默认复用最近一个存活预览窗(只切正文 不重建目录/图片缓存); 右键"打开新窗口"用force_new=True绕过
                if not force_new:
                    self._preview_ctxs[:] = [c for c in self._preview_ctxs if c["win"].winfo_exists()]
                    if self._preview_ctxs:
                        ctx = self._preview_ctxs[-1]
                        ctx["load"](p)
                        # 只切换正文, 不改窗口层级: 在class列表点html不该把预览/阅读窗提到最前
                        try:
                            if ctx["win"].state() == 'iconic': ctx["win"].deiconify()  # 最小化时恢复显示
                        except tk.TclError:
                            pass
                        return
                key = "class_list_preview"
                rec = self.win_size.setup(win := tk.Toplevel(cw), key, f"600x500+{self.root.winfo_x()-300}+{self.root.winfo_y()+50}", mode='cascade')
                win.bind('<Configure>', rec, add='+')
                win.protocol("WM_DELETE_WINDOW", win.destroy); win.focus_force()
                # 停靠阅读区的层级跟随入口: 预览窗被点击/激活/重新映射时把阅读区并回整组层级
                # (阅读区是预览窗的owner子窗, 不能独立停在最前; 见 _sync_reader_layer)
                for _lseq in ("<Button-1>", "<FocusIn>", "<Map>"):
                    win.bind(_lseq, lambda e, _w=win: _sync_reader_layer(e, _w), add="+")
                
                # 状态存储 (用于搜索) 
                state = {"current_file": p, "results": [], "by_file": {}, "search_index": -1,
                         "last_q": None, "paint_token": 0, "painted": None, "file_pos": {},
                         "html_cache": {}, "cache_order": [], "scanned_files": set(),
                         "color_cache": {}, "color_tags": {}, "color_compiled": None,
                         "color_terms_key": None, "color_painted": None,
                         "tag_pinned": False,
                         "img_popup": None, "img_pinned": False, "img_info": None, "img_info_file": None,
                         "img_active": False, "img_deleted": False, "img_deleted_seq": ""}  # deleted_seq=删除前序号/分辨率快照

                # 性能优化: 兼容 py3.8，将绝对字符索引秒转为 Tkinter 的 "line.col" 格式，实现 O(1) 直接内存定位，彻底消灭 B-Tree 遍历卡顿
                # 大文本缓存行首表+二分: 同一content上批量转换(如黄底渲染几千个匹配)从 O(M×N) 降到 O(N+M·logN)
                _line_cache = {"text": None, "starts": None}
                def _line_starts(text):
                    """行首偏移表(按文本对象缓存, to_tk_idx/_tk_to_off共用)"""
                    if _line_cache["text"] is not text:
                        _line_cache["text"] = text
                        _line_cache["starts"] = [0] + [m.end() for m in re.finditer('\n', text)]
                    return _line_cache["starts"]
                def to_tk_idx(pos, text):
                    """把字符偏移转换为 Tk 文本索引(行列)。"""
                    if len(text) < 20000:  # 小文本count/rfind在C层极快, 建表反而更慢
                        return "%d.%d" % (text.count('\n', 0, pos) + 1, pos - text.rfind('\n', 0, pos) - 1)
                    starts = _line_starts(text)
                    ln = bisect.bisect_right(starts, pos)
                    return "%d.%d" % (ln, pos - starts[ln - 1])

                # 定义跳过图片的获取逻辑 (用于左右键切换)
                def get_next_text(rev):
                    """按方向返回下一个可预览的正文/文本文件节点。"""
                    curr_sel = ftree.selection()[0]
                    bro = [b for b in ftree.get_children(ftree.parent(curr_sel)) if ftree.exists(b)]
                    valid = [b for b in bro if not (p := ftree.item(b, "tags")[0].lower()).endswith(exts) and not p.endswith('/')]
                    if not valid: return curr_sel
                    if curr_sel in valid:
                        return valid[(valid.index(curr_sel) + (-1 if rev else 1)) % len(valid)]
                    return valid[0]

                # 左侧目录侧边栏(可折叠/弹出浮窗 停靠时完全贴合左侧仅分割线) 与正文的水平分割容器
                # body先于搜索行pack: 侧边栏占左侧全高(从顶部标题行开始) 搜索/替换行只覆盖右侧正文区
                body = ttk.Frame(win)
                # 经典PanedWindow: 恢复原始2px浅灰sash(原生可拖); 上方搜索行段另用覆盖条遮住 → 不通高
                pw = tk.PanedWindow(body, orient="horizontal", sashwidth=2, sashrelief="flat", bg="#B0B0B0", bd=0)
                pw.pack(fill="both", expand=True)
                left = ttk.Frame(pw, width=260); right = ttk.Frame(pw)
                pw.add(right, stretch="always", sticky="nsew"); body.pack(fill="both", expand=True)  # sticky: 经典PanedWindow子窗格需显式填满pane否则留大片空底
                sf = ttk.Frame(right); sf.pack(side="top", fill="x", padx=2, pady=2)
                
                # 增加输入验证，限制最大输入长度为1000，防止粘贴超长文本卡死
                def validate_entry(new_value):
                    """输入校验: 限制搜索框长度不超过 1000。"""
                    return len(new_value) <= 1000
                vcmd = (win.register(validate_entry), '%P')
                # 正文搜索框改为可编辑下拉组合框(自定义词条+搜索历史 仅内存)
                se = ttk.Combobox(sf, validate="key", validatecommand=vcmd, values=self._combo_values(self.text_search_terms, self.text_search_history))
                se.pack(side="left", fill="x", expand=1)
                se.bind("<Return>", lambda e: do_find(reset=True))  # 回车触发搜索(历史由do_find延迟1秒记录)
                self._bind_sep_combo(se, win, self._search_boxes,
                                     on_select=lambda: (_apply_term_repl(), do_find(reset=True)),
                                     on_clear=lambda: do_find(reset=True))
                self._bind_edit_menu(se)  # 右键编辑菜单(剪切/复制/黏贴/删除/全选)
                self._bind_multiline_paste(se, on_change=lambda: do_find(reset=True))  # 跨行粘贴自动转义\n 并立即搜索

                self._bind_history_delete(se)  # 原生下拉: 悬停历史项按Del/右键删除, 固定词条不可删

                # 全局搜索复选框(状态随[ClassListState]局部记忆)
                global_search_var = tk.BooleanVar(value=bool(self._persist_search_state.get('global_match')))
                global_search_var.trace_add("write", lambda *a: self._persist_search_state.__setitem__('global_match', global_search_var.get()))
                # 勾选切换时强制重扫但不导航跳转(避免被"弹回"到结果1所在的文件) 重扫后同步回切换前的匹配位置
                chk_group = ttk.Frame(sf)  # 全局匹配+替换视为一个整体: 内部小间距 外部统一收紧
                chk_group.pack(side="left", padx=(3, 3))
                ttk.Checkbutton(chk_group, text="全局匹配", variable=global_search_var,
                                command=lambda: do_find(reset=True, force=True, navigate=False)).pack(side="left")
                sl = ttk.Label(sf, text="0/0"); sl.pack(side="right", padx=5)
                nav_btns = [ttk.Button(sf, text=t, width=3, command=lambda r=v: do_find(rev=r)) for t, v in [("↓", 0), ("↑", 1)]]
                [b.pack(side="right") for b in nav_btns]

                # 阅读模式: 勾选后在源码上方显示清洗后的只读阅读视图(搜索二期开放)
                reader_mode_var = tk.BooleanVar(value=bool(self._reader_settings.get('reader_mode')))
                reader_mode_var.trace_add("write", lambda *a: self._reader_settings.__setitem__('reader_mode', reader_mode_var.get()))
                # 替换模式: 勾选"替换"在搜索行与正文间展开替换行(无缝切换 不动搜索结果/标色/当前匹配位置)
                replace_mode_var = tk.BooleanVar(value=bool(self._persist_search_state.get('replace_mode')))
                replace_mode_var.trace_add("write", lambda *a: self._persist_search_state.__setitem__('replace_mode', replace_mode_var.get()))
                # 替换行: 替换输入框(独立历史下拉)+单个替换(当前目标)/全部替换; 替换语法沿用regex_manager(re.sub模板: \1 \g<name>...)
                rf2 = ttk.Frame(right)
                re_box = ttk.Combobox(rf2, validate="key", validatecommand=vcmd, values=self.replace_history[::-1])
                def _apply_term_repl():
                    """选中带~>的词条时搜索框只留前半, 后半填进替换框; 无替换串则保持原样"""
                    q = se.get()
                    if not q: return
                    head, repl = ClassList._split_term_repl(q)
                    if repl:
                        se.set(head)  # 下拉显示完整词条, 选中后输入框只保留搜索正则
                        re_box.set(repl)
                self._bind_edit_menu(re_box)  # 右键编辑菜单(剪切/复制/黏贴/删除/全选)
                self._bind_multiline_paste(re_box)  # 跨行粘贴自动转义\n
                self._add_clear_btn(re_box)
                self._bind_history_delete(re_box)  # 替换历史下拉: 指向历史项按Del/右键删除
                # 右侧垫片与搜索行右侧(计数+↑↓)簇等宽 使替换框与搜索框左右缘对齐(动态同步)
                rspacer = ttk.Frame(rf2, width=1)
                chk_reader = ttk.Checkbutton(rf2, text="阅读模式", variable=reader_mode_var, command=lambda: _toggle_reader_mode(defer=True))
                reader_chk_pad = (6, 0)  # 与全部替换按钮的间距
                btn_reall = ttk.Button(rf2, text="全部替换", width=8, command=lambda: do_replace_all())
                btn_re = ttk.Button(rf2, text="替换", width=5, command=lambda: do_replace_cur())
                btn_re_pad = (5, 3)  # 左:与替换框留更大空隙; 右:与全部替换按钮间距
                rspacer.pack(side="right")
                chk_reader.pack(side="right", padx=reader_chk_pad)
                btn_reall.pack(side="right")
                btn_re.pack(side="right", padx=btn_re_pad)
                re_box.pack(side="left", fill="x", expand=1)
                def _do_align_replace_row():
                    """把替换行对齐到搜索框当前位置(基于 root 坐标)。"""
                    if not rf2.winfo_ismapped(): return
                    try:
                        # 用 root 坐标算相对位置: 不依赖主窗口自身位置, 也就不用绑 win 的 <Configure>
                        # (拖动窗口时每帧都触发, 每次都改 rspacer 宽度会让整个替换行重排+重绘)
                        target = se.winfo_rootx() + se.winfo_width() - rf2.winfo_rootx()
                        used = (btn_re.winfo_width() + sum(btn_re_pad) + btn_reall.winfo_width()
                                + chk_reader.winfo_width() + sum(reader_chk_pad))
                        w = max(0, rf2.winfo_width() - used - int(target))
                        if int(rspacer.cget('width')) != w:  # 宽度没变就不 config: 无谓改动=无谓重排
                            rspacer.config(width=w)
                    except Exception: pass
                _align_job = [None]
                def _align_replace_row(_e=None):
                    # 尾随防抖: 一次拉伸会连发几十个 Configure, 只在最后一拍对齐一次
                    """替换行对齐的尾随防抖包装, 合并多次 Configure。"""
                    if _align_job[0] is not None:
                        try: win.after_cancel(_align_job[0])
                        except Exception: pass
                    _align_job[0] = win.after(16, _do_align_replace_row)
                # 只有影响对齐的两个输入需要监听: 搜索框右缘(se)与右侧计数簇宽度(sl)
                se.bind("<Configure>", _align_replace_row, add="+")
                sl.bind("<Configure>", _align_replace_row, add="+")
                rf2.bind("<Map>", lambda e: win.after_idle(_do_align_replace_row))  # 切换显示时重对齐
                win.after(80, _do_align_replace_row)
                self._replace_boxes.append(re_box)
                re_box.bind("<Destroy>", lambda e: self._replace_boxes.remove(re_box) if re_box in self._replace_boxes else None, add="+")
                # 注意: 不绑Return执行替换(IME确认回车会以未写完的替换串误替换 致匹配丢失) 执行只走"替换/全部替换"按钮
                def toggle_replace():
                    """切换替换行显示/隐藏并重排布局。"""
                    if replace_mode_var.get(): rf2.pack(side="top", fill="x", padx=2, pady=(0, 2), before=sv)
                    else: rf2.pack_forget()
                ttk.Checkbutton(chk_group, text="替换", variable=replace_mode_var, command=toggle_replace).pack(side="left", padx=(2, 0))
                if replace_mode_var.get(): rf2.pack(side="top", fill="x", padx=2, pady=(0, 2))  # 记忆为替换模式时初始展开
                # wrap="word"渲染颜色多起来会造成卡顿 改为wrap="char"减轻渲染压力
                # borderwidth=0: 去掉Text自带sunken边框(否则和1px分割线并排成双竖线)
                txt = tk.Text(right, font=('Consolas', 10), wrap="char", undo=True, autoseparators=True,
                              borderwidth=0, relief="flat", exportselection=False)
                try:
                    # 阅读区是独立Toplevel: 在阅读区拖选时焦点在阅读画布, 源码Text失焦。
                    # Tk 的 sel 标签默认只在控件有焦点时绘制(-inactiveselectbackground 默认空串),
                    # 所以"整段选中"虽然加上了 sel tag, 屏幕上却只剩按下时的单字符 sync_cursor 高亮
                    # -> 表现为"阅读区拖选, 代码区只同步一个字符"。这里让失焦时也按同样颜色绘制选区。
                    txt.configure(inactiveselectbackground=txt.cget('selectbackground'))
                except tk.TclError:
                    pass
                sv = ttk.Scrollbar(right, command=txt.yview)
                # 载入期(分批补插)不回写滚动条: Tk 每次触发 yscrollcommand 都要算全文档可见比例
                # (需要当前全部已插入文本的行度量), 实测每批白白多花 40~50ms, 分批补插的总耗时被拖长数倍。
                # 补插完毕(_fill_done)再一次性同步, 期间滚动条拇指不动(不影响阅读/滚动)
                def _yscroll(first, last):
                    """同步滚动条位置, 载入中忽略。"""
                    if state.get("loading"): return
                    try: sv.set(first, last)
                    except Exception: pass
                txt.config(yscrollcommand=_yscroll)
                [f.pack(side=s, fill=y, expand=e) for f,s,y,e in [(sv,"right","y",0), (txt,"bottom","both",1)]]  # txt底部填充: 搜索/替换行之上 sv右侧
                [txt.tag_config(k, background=v) for k,v in [("m", "yellow"), ("cur", "orange")]]
                # sel(系统选中)提至最高优先级，避免选中标黄文本会难以辨别文字(白字黄底)
                txt.tag_raise("sel")

                # ===== 阅读模式: 独立ReaderPane(右侧停靠/无标题弹窗) =====
                READER_THEMES = {'light': ('#FFFFFF', '#222222', 'FFFFFF'),
                                 'dark': ('#1E1E1E', '#D4D4D4', '1E1E1E')}
                # 工具条配色随阅读主题走: 深色主题下不再留一条亮灰边(与阅读区断裂)
                # 深色工具条比阅读区(#1E1E1E)亮一档(#323233): 同色会让工具条与正文糊成一片, 分不清边界
                _READER_BAR_COLORS = {
                    'light': {'bg': '#F0F0F0', 'fg': '#555555', 'muted': '#8A8A8A', 'accent': '#0078D4'},
                    'dark': {'bg': '#323233', 'fg': '#D4D4D4', 'muted': '#8C8C8C', 'accent': '#0E7AD4'},
                }
                # 弹层(下拉菜单/排版面板)配色同样跟随主题: 深色下白面板会在阅读区上刺眼
                _READER_POPUP_COLORS = {
                    'light': {'border': '#8C8C8C', 'bg': '#FFFFFF', 'fg': '#333333', 'muted': '#8A8A8A',
                              'hover': '#E8F1FB', 'accent': '#0078D4', 'track': '#E4E4E4', 'field': '#F2F2F2',
                              'fill': '#BFDDF5', 'thumb': '#0078D4'},
                    'dark': {'border': '#3C3C3C', 'bg': '#252526', 'fg': '#D4D4D4', 'muted': '#8C8C8C',
                             'hover': '#1F3A57', 'accent': '#0E7AD4', 'track': '#3A3A3A', 'field': '#2D2D2D',
                             'fill': '#1E4A73', 'thumb': '#4FA8E8'},
                }
                reader_state = {'text': '', 'src_map': [], 'source': '', 'src_rev': None, 'imgs': [], 'headings': [],
                                'rubies': [], 'render_w': 0,
                                'pinned': bool(self._reader_settings.get('pinned'))}
                view_scroll = {'source_off': None, 'reader_disp': None}
                view_sel = {'source': None, 'reader': None}
                reader_dock_state = {'dock_w': 0, 'desired_w': 0,
                                     'drag': False, 'follow_bound': False, 'mounting': False,
                                     'layer_bound': False, 'hidden': False}
                reader_img_names = []
                reader_host = reader_float = reader_pane = reader_bar = reader_cv = rsv = None
                cview = None       # Canvas 阅读器(排版+绘制+选区): 阅读区只有 1 个 HWND
                reader_win = None  # 停靠阅读区所在的贴合窗口(无标题Toplevel, 与主窗停靠同款)
                reader_theme_btn = reader_font_btn = reader_layout_btn = reader_pin_btn = reader_close_btn = None
                reader_page_btn = reader_page_label = None  # 翻页按钮/页码标签(工具栏建好后才有控件)
                reader_type_btn = None  # "排版"下拉按钮(字号/行距/图高 面板)
                reader_theme_var = tk.StringVar(value=self._reader_settings.get('theme', 'light'))
                reader_size_var = tk.IntVar(value=int(self._reader_settings.get('size', 12)))
                reader_font_var = tk.StringVar(value=self._reader_settings.get('font', '宋体'))
                reader_spacing_var = tk.StringVar(value=f"行距{float(self._reader_settings.get('spacing', 1.0)):g}")
                reader_img_ratio_var = tk.StringVar(value=f"图高{float(self._reader_settings.get('img_ratio', 0.8) or 0.8):g}")

                def _reader_theme_colors():
                    # (底色, 字色, 注音色, 选区底色, 游标底色, 图片占位底色)
                    """返回当前阅读窗主题的配色元组(底色/字色/注音色等)。"""
                    dark = reader_theme_var.get() == 'dark'
                    bg, fg, imgg = READER_THEMES.get(reader_theme_var.get(), READER_THEMES['light'])
                    return (bg, fg,
                            "#9A9A9A" if dark else "#666666",   # 注音色
                            "#3A5F8F" if dark else "#B5D3F0",   # 选区底色
                            "#35506E" if dark else "#DDEBFF",   # 同步游标底色
                            imgg)

                def _apply_reader_style():
                    # 换配色: 只改颜色不重排(Canvas item 逐个改 fill, 不产生中间帧)
                    """仅应用配色到阅读窗, 不触发布局重排。"""
                    bg, fg, rt_fg, sel_bg, cur_bg, imgg = _reader_theme_colors()
                    if reader_cv is not None:
                        try: reader_cv.config(bg=bg)
                        except tk.TclError: pass
                    if cview is not None:
                        cview.set_theme(ReaderTheme(bg=bg, fg=fg, rt_fg=rt_fg,
                                                    sel_bg=sel_bg, img_bg=imgg,
                                                    cur_bg=cur_bg))
                    try: _sync_reader_grips()  # 缩放手柄底色跟随所在区域(换深色主题时不会留下亮条)
                    except NameError: pass
                    try: _sync_reader_bar_theme()  # 工具条一并跟随主题(首次建窗时该函数尚未定义)
                    except NameError: pass
                    try: _sync_reader_scrollbar()  # 自绘滚动条的轨道/滑块也要跟着换色
                    except NameError: pass
                    return imgg

                # 标题字号缩放: h1最大, h6与正文同号(按级别递减, 逐级约0.06倍)
                _HEADING_SCALE = (1.45, 1.30, 1.18, 1.10, 1.04, 1.0)

                def _reader_latin_family(fam):
                    # 西文用独立字体族: 中文字体的拉丁字形多为半角等宽(宋体12pt下 i/l/W 同宽8px),
                    # 且 hinting 按汉字栅格调过, 西文小字号下偏糊。按中文正文字体挑配套的拉丁字体
                    """按中文字体族选配套的西文字体族; 未安装或与正文同族时返回None(不区分西文)。"""
                    try:
                        key = (id(win.tk), fam)
                    except Exception:
                        key = (0, fam)
                    if key in _latin_fam_cache:
                        lat = _latin_fam_cache[key]
                    else:
                        try:
                            avail = set(tkfont.families(root=win))
                        except Exception:
                            avail = set()
                        lat = None
                        for name in _latin_families(fam):
                            if name in avail:
                                lat = name
                                break
                        _latin_fam_cache[key] = lat
                    return lat if lat and lat != fam else None

                def _reader_make_fonts():
                    # 正文 / 粗体 / 注音(小一号) / 斜体 / 粗斜体 / 标题h1-h6; 复用 Font 对象以带上宽度缓存
                    """按当前字体/字号构建正文、标题、注音、斜体字体对象。"""
                    fam = reader_font_var.get(); size = int(reader_size_var.get())
                    anchor = reader_cv or win
                    out = {'base': shared_font(anchor, fam, size),
                           'bold': shared_font(anchor, fam, size, 'bold'),
                           'rt': shared_font(anchor, fam, max(7, size - 3)),
                           'italic': shared_font(anchor, fam, size, 'normal', 'italic'),
                           'bold_italic': shared_font(anchor, fam, size, 'bold', 'italic'),
                           'rt_bold': shared_font(anchor, fam, max(7, size - 3), 'bold')}
                    for _lv, _k in enumerate(_HEADING_SCALE, 1):
                        out['h%d' % _lv] = shared_font(
                            anchor, fam, max(7, int(round(size * _k))), 'bold')
                    lat = _reader_latin_family(fam)
                    if lat:
                        # 西文变体与正文同字号: 混排时 x 高度/字面高度接近, 不另设独立字号
                        out['latin'] = shared_font(anchor, lat, size)
                        out['latin_bold'] = shared_font(anchor, lat, size, 'bold')
                        out['latin_italic'] = shared_font(anchor, lat, size, 'normal', 'italic')
                        out['latin_bold_italic'] = shared_font(anchor, lat, size, 'bold', 'italic')
                        for _lv, _k in enumerate(_HEADING_SCALE, 1):
                            out['latin_h%d' % _lv] = shared_font(
                                anchor, lat, max(7, int(round(size * _k))), 'bold')
                    return out

                # 中文字体家族 -> Windows 字体注册表里的英文名(用于定位字体文件做冷 I/O 预热)
                _FONT_FILE_ALIAS = {
                    '宋体': ('SimSun',), '新宋体': ('NSimSun',), '黑体': ('SimHei',),
                    '楷体': ('KaiTi',), '仿宋': ('FangSong',), '隶书': ('LiSu',), '幼圆': ('YouYuan',),
                    '微软雅黑': ('Microsoft YaHei',), '等线': ('DengXian',),
                    '华文宋体': ('STSong',), '华文中宋': ('STZhongsong',), '华文楷体': ('STKaiti',),
                    '华文仿宋': ('STFangsong',), '华文细黑': ('STXihei',), '华文黑体': ('STHeiti',),
                    '华文行楷': ('STXingkai',), '华文新魏': ('STXinwei',), '华文琥珀': ('STHupo',),
                    '华文彩云': ('STCaiyun',), '华文隶书': ('STLiti',),
                    '思源宋体': ('Source Han Serif', 'SourceHanSerif'),
                    '思源黑体': ('Source Han Sans', 'SourceHanSans'),
                    'ＭＳ 明朝': ('MS Mincho',), 'ＭＳ ゴシック': ('MS Gothic',),
                    '游ゴシック': ('Yu Gothic', 'YuGoth'), '游明朝': ('Yu Mincho', 'YuMin'),
                    'メイリオ': ('Meiryo',), '苹方': ('PingFang',),
                }
                _font_warm = {'lock': threading.Lock(), 'at': {}}

                def _preload_font_cache(family=None):
                    """后台整读字体文件, 把它灌进 OS 文件缓存。
                    首屏第一次画某个字要按字从字体文件取轮廓: 冷文件缓存下实测 ~1.5ms/字
                    (34 行首屏 200~260ms, 其中 CPU 只占 30ms, 其余全是等字体文件的磁盘 I/O;
                    同一份文本在文件已缓存时只要 10~30ms)。阅读窗打开前的空档, 后台线程先把
                    字体文件读一遍(读文件释放 GIL, 不占主线程时间), 开阅读窗时首帧不再等磁盘"""
                    if os.environ.get('FONTWARM') == '0': return
                    fam = family or (reader_font_var.get() if reader_font_var is not None else '')
                    if not fam: return
                    now = time.time()
                    with _font_warm['lock']:
                        if now - _font_warm['at'].get(fam, -1e9) < 60: return  # 60s 内读过就不重复读
                        _font_warm['at'][fam] = now
                    try:
                        import winreg
                        key = winreg.OpenKey(winreg.HKEY_LOCAL_MACHINE,
                                             r'SOFTWARE\Microsoft\Windows NT\CurrentVersion\Fonts')
                    except Exception:
                        return
                    alias = _FONT_FILE_ALIAS.get(fam, ())
                    files = []
                    try:
                        for i in range(winreg.QueryInfoKey(key)[1]):
                            nm, val, _ = winreg.EnumValue(key, i)
                            val = str(val)
                            if not val.lower().endswith(('.ttf', '.ttc', '.otf')): continue
                            if fam in nm or any(a in nm for a in alias):
                                files.append(os.path.join(os.environ.get('SystemRoot', r'C:\Windows'),
                                                          'Fonts', val))
                    except Exception:
                        pass
                    finally:
                        try: winreg.CloseKey(key)
                        except Exception: pass
                    if not files: return

                    def _read():
                        """预读字体文件头部以预热文件系统缓存。"""
                        for p in files[:2]:
                            try:
                                with open(p, 'rb') as fp:
                                    while fp.read(1 << 18): pass
                            except Exception:
                                pass
                    threading.Thread(target=_read, name='font-warm', daemon=True).start()

                def _reader_rebuild_fonts():
                    # 字号/字体变了: 度量函数要换 -> 重建引擎并重排
                    """字体/字号变更后重建排版引擎并重排。"""
                    if cview is None: return
                    fonts = _reader_make_fonts()
                    cview.engine = LayoutEngine(shared_styles(fonts), reader_latin_map(fonts))
                    cview.fonts = fonts

                def _toggle_reader_theme():
                    """切换阅读窗明/暗主题并持久化。"""
                    reader_theme_var.set('dark' if reader_theme_var.get() == 'light' else 'light')
                    self._reader_settings['theme'] = reader_theme_var.get()
                    _apply_reader_style()
                    if reader_theme_btn is not None:
                        reader_theme_btn.config(text='深色' if reader_theme_var.get() == 'dark' else '浅色')
                    # 透明底图片按新底色重新合成(gaiji字形在深色主题下要墨迹化成浅色)
                    if reader_mode_var.get() and cview is not None:
                        _refresh_reader_images()
                    # Canvas 方案: 换主题只改 item 颜色, 不重建不重排 -> 不会闪

                def _set_reader_size(size):
                    """直接设置阅读窗字号(限制 8~24)并持久化: 排版面板滑条调用这一入口。"""
                    try: size = int(size)
                    except Exception: return
                    size = max(8, min(24, size))
                    if size == int(reader_size_var.get()):
                        return
                    reader_size_var.set(size)
                    self._reader_settings['size'] = size
                    _apply_reader_style()
                    if reader_mode_var.get() and cview is not None:
                        _reader_rebuild_fonts()
                        _rerender_reader_keep_view(force=True)

                def _change_reader_font():
                    """切换阅读窗字体, 预热字体缓存后应用样式。"""
                    self._reader_settings['font'] = reader_font_var.get()
                    _preload_font_cache()  # 换字体后同样先预热字体文件(重排时首屏不再等冷 I/O)
                    _preload_font_cache(_reader_latin_family(reader_font_var.get()))
                    _apply_reader_style()
                    if reader_mode_var.get() and cview is not None:
                        _reader_rebuild_fonts()
                        _rerender_reader_keep_view(force=True)

                # 可选档位: 排版面板里逐档列出(比"点一下切一档"少按很多次, 且能一眼看到全集)
                _READER_SIZE_LEVELS = tuple(range(8, 25))
                # 行距只从 1.0 起: 排版引擎按"基准行高 + 额外间隙"算, 低于 1.0 只会被夹到 0(行不能互相压字),
                # 滑条前半段滑过去毫无效果反而看着别扭, 所以下限直接取有效值 1.0, 上限与引擎上限 3.0 对齐
                _READER_SPACING_LEVELS = tuple(round(1.0 + 0.1 * i, 1) for i in range(21))
                _READER_IMG_RATIO_LEVELS = tuple(round(0.3 + 0.1 * i, 1) for i in range(8))

                def _set_reader_spacing(v):
                    """直接设置行距(1.0~3.0, 步长0.1)并持久化。"""
                    try: v = round(float(v), 3)
                    except Exception: return
                    v = max(1.0, min(3.0, v))  # 低于1.0无效(行高不能再压), 高于3.0引擎会夹回
                    if abs(v - float(self._reader_settings.get('spacing', 1.0) or 1.0)) < 1e-6:
                        return
                    self._reader_settings['spacing'] = v
                    reader_spacing_var.set(f"行距{v:g}")
                    if cview is not None:
                        cview.line_spacing = v
                    if reader_mode_var.get() and cview is not None:
                        _rerender_reader_keep_view(force=True)

                def _set_reader_img_ratio(v):
                    """直接设置图片高度占比(0.3~1.0, 步长0.1)并持久化。"""
                    try: v = round(float(v), 3)
                    except Exception: return
                    if abs(v - float(self._reader_settings.get('img_ratio', 0.8) or 0.8)) < 1e-6:
                        return
                    self._reader_settings['img_ratio'] = v
                    reader_img_ratio_var.set(f"图高{v:g}")
                    if not reader_mode_var.get() or cview is None: return
                    sel = _reader_sel_disp(); top = _reader_top_disp()
                    _layout_clear()  # 规格变了: 缓存里是旧尺寸的图, 必须整篇重排
                    _render_reader(reset_scroll=False)
                    if sel: _reader_set_sel(sel)
                    _restore_reader_disp(top)

                def _src_off_to_disp(src_off):
                    """把源码字符偏移映射为显示字符偏移。"""
                    sm = reader_state.get('src_map') or []
                    if not sm: return 0
                    return min(bisect.bisect_left(sm, src_off), len(sm) - 1)

                def _source_top_off():
                    # 载入补插期间源码视图就在开头: 直接返回0, 不查 txt.index("@0,0")
                    # (该查询会迫使Tk对已插入文本做一次完整像素布局 实测63ms; 此刻查了也必然在顶部)
                    """返回源码视图顶部对应的字符偏移。"""
                    if state.get("loading"): return 0
                    try:
                        return _src_off_of(txt.index("@0,0")) or 0
                    except Exception:
                        return int(txt.yview()[0] * max(1, len(txt.get("1.0", "end-1c"))))

                def _src_off_of(tk_idx):
                    """Tk索引 → 源码字符偏移(让Tk自己数, 不拉全文: 拖拽选区时每个Motion都要算)"""
                    try:
                        return int(txt.count("1.0", str(tk_idx), "chars")[0])
                    except Exception:
                        return None

                def _src_sel_offsets():
                    """源码当前系统选区 → (起,止) 字符偏移"""
                    try:
                        ranges = txt.tag_ranges("sel")
                        if not ranges: return None
                        s, e = _src_off_of(ranges[0]), _src_off_of(ranges[-1])
                        return (s, e) if s is not None and e is not None and e > s else None
                    except Exception:
                        return None

                def _reader_top_disp():
                    """视口顶部对应的显示偏移(Canvas: 直接问排版结果)"""
                    if cview is None: return 0
                    try:
                        return cview.top_offset()
                    except Exception:
                        return 0

                def _restore_reader_disp(disp):
                    """把阅读窗滚动到指定显示偏移(恢复位置要对准行顶, 不留上方偏移)。
                    连续滚动模式也按行顶让出 pad: 与翻页模式页首留白同高, 切模式时首行文字不上下跳。"""
                    if cview is None: return
                    try: cview.scroll_to_offset(int(disp or 0), bias=0.0, top_pad=cview.pad_y)
                    except Exception: pass
                    if cview.page_mode:
                        # 翻页模式: 停到半页没有意义, 直接对齐到所在页的页首
                        cview.snap_page()
                        cview.notify_page()

                def _reader_target_disp():
                    """本次建窗应停在哪: 记忆值只在"源码视图没动过"时可信(记忆是上次关窗时的位置);
                    否则(本次启动第一次开/关窗期间源码滚过/换过文件)按当前源码视图顶部实时换算"""
                    disp = view_scroll.get('reader_disp')
                    try:
                        if disp is None or view_scroll.get('source_off') != _source_top_off():
                            disp = _src_off_to_disp(_source_top_off())
                    except Exception:
                        pass
                    return int(disp or 0)

                def _sel_offsets(widget, content):
                    """读取控件选区的字符偏移区间。"""
                    try:
                        ranges = widget.tag_ranges("sel")
                        if not ranges: return None
                        s, e = _tk_to_off(str(ranges[0]), content), _tk_to_off(str(ranges[-1]), content)
                        return (s, e) if e > s else None
                    except Exception:
                        return None

                def _set_sel_offsets(widget, content, span):
                    """按字符偏移区间设置控件选区。"""
                    if not span: return
                    s, e = span
                    try:
                        widget.tag_remove("sel", "1.0", "end")
                        widget.tag_add("sel", to_tk_idx(s, content), to_tk_idx(e, content))
                        widget.see(to_tk_idx(s, content))
                    except Exception:
                        pass

                # ===== 阅读窗偏移换算: Canvas 方案下显示偏移就是唯一坐标, 无需索引补偿 =====

                def _reader_sel_disp():
                    """阅读窗选区 → 显示偏移区间"""
                    if cview is None: return None
                    try:
                        return cview.selection()
                    except Exception:
                        return None

                def _reader_set_sel(span):
                    """按显示偏移设置阅读窗选区"""
                    if cview is None or not span: return
                    s, e = span
                    try:
                        cview.set_selection(s, e)
                        cview.see_offset(s)
                    except Exception:
                        pass

                def _span_src_to_disp(span):
                    """源码选区 → 显示偏移区间; 与注音单元相交时扩展到该注音(否则选不到注音区)"""
                    return src_to_disp_span(reader_state.get('src_map') or [], span,
                                            reader_state.get('rubies') or [])

                def _span_disp_to_src(span):
                    """显示偏移区间 → 源码选区; 选中注音时扩展到整段 ruby 源码"""
                    return disp_to_src_span(reader_state.get('src_map') or [], span,
                                            reader_state.get('rubies') or [])

                def _rerender_reader_keep_view(force=False):
                    """宽度/字号变化后重排: Canvas 只重排行盒(纯计算, 无中间帧, 不闪)"""
                    if cview is None: return
                    try:
                        w = reader_cv.winfo_width(); h = reader_cv.winfo_height()
                    except tk.TclError:
                        return
                    rw = int(reader_state.get('render_w') or 0)
                    if w <= 100: return  # 画布还没映射/宽度未算出: 按1px排会排成每行一个字, 再排一次更费
                    width_changed = force or not (rw > 100 and abs(w - rw) <= 2)
                    spec_changed = h > 100 and _img_spec_changed(w, h)
                    if not width_changed and not spec_changed:
                        return  # 宽度几乎没变且图片规格没变: 不必重排
                    if _reader_prof: print(f'[prof] rerender w={w} render_w={rw} force={force} spec={spec_changed}')
                    sel = _reader_sel_disp()
                    top = _reader_top_disp()
                    if spec_changed:
                        # 图片规格(按阅读窗宽高算)变了: 整篇重渲染换图, 否则图会停在旧尺寸
                        _layout_clear()
                        _render_reader(reset_scroll=False, width_hint=w, height_hint=h)
                    else:
                        # 分块重排: 大章节拖拽/拉伸时宽度每变一次都整篇同步重排会明显卡手
                        def _ready(lay=None, _w=w, _sel=sel, _top=top):
                            """阅读窗首帧渲染完成后的收尾: 记录尺寸、刷新版面缓存、恢复选区与滚动位置。"""
                            reader_state['render_w'] = _w
                            if cview is not None and lay is not None:
                                # 新宽度/新字号的整版版面落进缓存: 再切走又切回来能直接命中
                                reader_state['layout_key'] = _reader_layout_key(_w)
                                _layout_put(reader_state['layout_key'], lay, dict(cview._image_at))
                            if _sel: _reader_set_sel(_sel)
                            _restore_reader_disp(_top)
                            try: _schedule_text_warm()  # 规格变了: 作废旧预热链, 按新规格重排预热队列
                            except NameError: pass  # 首次渲染早于预热函数定义(闭包未就绪): 跳过
                        cview.relayout_progressive(on_layout_ready=_ready, width=w)
                        return
                    if sel: _reader_set_sel(sel)
                    _restore_reader_disp(top)

                reader_resize = {'after': None}

                def _schedule_reader_resize():
                    """调度阅读窗尺寸变化后的重排(防抖)。"""
                    if reader_resize['after'] is not None or not win.winfo_exists(): return
                    def _do():
                        """阅读窗 resize 防抖的实际执行体。"""
                        reader_resize['after'] = None
                        if cview is None: return
                        if state.get("loading"):
                            # 正文还在分批补插: 此刻画布里只是首屏几十行, 按新宽度重排这一小段
                            # 会在_fill_done整篇渲染时被整体丢弃(实测白跑一次整篇排版+图片换规格~116ms,
                            # 正好卡在代码窗补插/目录树填充同一时段); 交给_fill_done按真实宽度一次排好
                            return
                        if _reader_prof:
                            try:
                                print(f'[prof] resize-debounce winw={win.winfo_width()} '
                                      f'fww={reader_win.winfo_width() if reader_win else 0} '
                                      f'cvw={reader_cv.winfo_width()} '
                                      f'sbw={cview.scrollbar.winfo_width() if cview.scrollbar else 0}')
                            except Exception: pass
                        _rerender_reader_keep_view()
                    reader_resize['after'] = win.after(150, _do)

                def _suspend_main_dock():
                    """阅读窗占用预览窗右缘时, 主窗弹出为独立窗口(全局同一时刻只保留一个右靠边侧边栏);
                    阅读窗关闭后若原本是停靠态再自动回贴。计数支持多个预览窗同时停靠"""
                    if _closing['on'] or not cw.winfo_exists(): return
                    cnt = int(_dock.get('reader_suspend_count', 0))
                    if cnt == 0:
                        reader_dock_state['main_was_docked'] = bool(_dock.get('on'))
                        reader_dock_state['main_sash'] = self.win_size._states.get('reader_sash') if self.win_size else None
                        # 让位前记下主窗"独立形态"的几何: 停靠中取停靠前的记忆值; 未停靠时优先记忆坐标
                        # (停靠/弹出反复切换时当前坐标可能还停在上一次让位的临时位置: wm geometry 异步生效,
                        #  直接用 cw.geometry() 会把临时位置当成记忆, 关闭阅读窗后就回不到原处)
                        if _dock.get('on'):
                            _reader_dock['main_geom'] = (_dock.get('geom') or
                                                         (self.win_size._states.get('class_list_main') if self.win_size else None))
                        else:
                            # 未停靠: 记忆坐标即当前坐标(不做任何平移, 阅读窗关闭后原样留在原处)
                            try: _reader_dock['main_geom'] = cw.geometry()
                            except Exception: _reader_dock['main_geom'] = None
                        _dock['reserved'] = 0
                        _dock.pop('reserved_for', None)
                        if _dock.get('on'):
                            # 让位: 主窗恢复独立形态(恢复到记忆坐标)后压在预览窗之下(阅读窗又位于预览窗之上, 所以两者都在主窗之前)
                            _set_dock(False, keep_state=True, below=win)
                    _dock['reader_suspend_count'] = cnt + 1

                def _resume_main_dock():
                    """恢复主窗停靠(减少挂起计数并还原位置)。"""
                    if _closing['on'] or not cw.winfo_exists(): return
                    cnt = int(_dock.get('reader_suspend_count', 0))
                    if cnt <= 0: return
                    _dock['reader_suspend_count'] = cnt - 1
                    if cnt - 1 == 0:
                        reader_dock_state['dock_w'] = 0
                        _dock['reserved'] = 0
                        _dock.pop('reserved_for', None)
                        was = bool(reader_dock_state.pop('main_was_docked', False))
                        rs = reader_dock_state.pop('main_sash', None)
                        prev_geom = _reader_dock.get('main_geom')
                        # 主窗原本停靠 → 让位期间弹出的位置不算新记忆, 回到让位前坐标(未停靠则原样不动)
                        try:
                            if was and prev_geom and cw.winfo_exists():
                                cw.geometry(prev_geom)
                        except Exception: pass
                        # 让位记录延到本轮事件派发结束再清: 布局切换时 _show_reader 紧接着就会重建停靠阅读区并重新
                        # 登记让位, 这里若同步清掉, 下一轮判断就会失效
                        def _clear_main_avoid():
                            """无停靠时清除主窗让位几何记录。"""
                            if int(_dock.get('reader_suspend_count', 0)) or _reader_dock.get('active'): return
                            _reader_dock['main_geom'] = None
                        try: win.after_idle(_clear_main_avoid)
                        except Exception: pass
                        if was and not _dock.get('on'):
                            if prev_geom: _dock['resume_geom'] = prev_geom  # 回贴时用让位前坐标(见_set_dock: wm geometry异步生效)
                            # 阅读窗已关: 主窗回贴预览窗右缘(记忆仍是停靠态)。
                            # 回贴只贴层不搬层级(见_set_dock): 这是布局副作用, 不该把整组提到最前
                            _set_dock(True)
                            if rs and self.win_size: self.win_size._states['reader_sash'] = rs
                        # 放在回贴之后: 阅读窗已关, 各窗口置顶回到自身按钮的真实状态(不再被整组状态牵连)
                        try: _apply_top_pair()
                        except Exception: pass

                def _reader_bar_label(parent, text, command=None, fg=None, role="fg",
                                      on_release=False, font=None, padx=3):
                    """创建阅读窗工具条上的文字按钮标签。
                    role: 配色角色(fg 常规 / muted 次要 / bg 仅底色), 换主题时按角色统一刷新。
                    on_release=True: 松开左键才执行(且指针仍在该按钮上)。
                    "停靠/弹出"切换会销毁重建整个阅读窗: 若在按下时就重建, Tk的隐式grab随按钮销毁而失效,
                    后续鼠标移动会被派发给光标下的控件 —— 主窗源码Text被拖选出一段文字、文件树被当成拖拽起点。
                    改为松开时执行, 切换那一刻鼠标已经抬起, 不会再产生这类误触"""
                    _c = _reader_bar_colors()
                    # bd=0: Label 默认有 1px 边框, 两个相邻标签之间会白白多出 2px 缝,
                    # 文字与其下拉标记就贴不到一起(这一条正是"紧靠"的关键)
                    _opts = dict(text=text, bg=_c['bg'],
                                 fg=fg or (_c['muted'] if role == 'muted' else _c['fg']),
                                 padx=padx, pady=0, bd=0, highlightthickness=0,
                                 cursor="hand2" if command else "")
                    if font is not None:
                        _opts['font'] = font
                    w = tk.Label(parent, **_opts)
                    w._bar_role = role
                    if command:
                        if on_release:
                            def _on_rel(e, _w=w):
                                try:
                                    if not (0 <= e.x < _w.winfo_width() and 0 <= e.y < _w.winfo_height()):
                                        return
                                except Exception: return
                                command()
                            w.bind("<ButtonRelease-1>", _on_rel)
                        else:
                            w.bind("<Button-1>", lambda e: command())
                    return w

                # ===== 全书页码统计(全局翻页模式用) =====
                # 工具栏页码在全局模式下要显示"全书第N页/全书M页", 而阅读窗只知道当前文件的页数,
                # 所以按当前阅读规格(宽度/字号/行距/页高)逐文件排版算总高, 累加成全书页码。
                # 统计分帧进行(每帧一个文件): 整本书一次排完会卡住界面, 分帧后阅读不受影响。
                _pgs = {'sig': None, 'files': [], 'counts': {}, 'idx': 0, 'job': None, 'zip': None}

                def _page_files():
                    """参与页码统计的正文文件序(与翻页越界用的全书文件序一致)。"""
                    try:
                        return [p for p in _file_order() if not p.lower().endswith(exts)]
                    except Exception:
                        return []

                def _page_sig():
                    """全书页码的失效签名: 文件序/改动文件/宽度/行距/字体/字号/页高 任一变化都要重算。"""
                    try:
                        files = _page_files()
                        mods = tuple(sorted((p, len(c)) for p, c in self.modified_files.items()))
                        return (tuple(files),
                                mods,
                                int(reader_state.get('render_w') or 0),
                                round(float(cview.line_spacing), 3),
                                reader_font_var.get(), int(reader_size_var.get()),
                                int(round(cview.page_height())))
                    except Exception:
                        return None

                def _page_count_file(path, z=None):
                    """单文件页数: 按阅读窗当前规格排版算总高再切页。
                    直接读zip/改动内容, 不走正文内容缓存(否则整本逐文件统计会把LRU缓存全部冲掉)。
                    图片不解码: 行内小图忽略, 整宽插图按当前图片规格的高度计入(近似一图一行)。
                    z: 统计期间复用的zip句柄(每次重开zip要重解析中央目录, 整本统计会白花几百毫秒)。"""
                    try:
                        modified = self.modified_files.get(path)
                        if modified is not None:
                            raw = modified
                        else:
                            if z is None:
                                with zipfile.ZipFile(self.epub_path, 'r') as z2:
                                    raw = z2.read(path)
                            else:
                                raw = z.read(path)
                        view = build_reader_view(prettify(raw.decode('utf-8', 'ignore')))
                        boxes = [InlineBox(kind='ruby', offset=u.start, span=1,
                                           base_text=u.base, rt_text=u.rt)
                                 for u in view.rubies]
                        for off, _src in view.images:
                            boxes.append(InlineBox(kind='image', offset=off, span=1, payload={}))
                        for off in getattr(view, 'rules', ()) or ():
                            boxes.append(InlineBox(kind='hr', offset=off, span=1, height=10.0))
                        lay = cview.engine.layout(
                            view.text, boxes=boxes,
                            style_ranges=list(getattr(view, 'styles', ()) or ()),
                            width=float(reader_state.get('render_w') or 600),
                            default_style='base', rt_style='rt',
                            ruby_gap=cview.ruby_gap, pad_x=cview.pad_x, pad_y=cview.pad_y,
                            line_spacing=float(cview.line_spacing or 1.0),
                            emph_ranges=getattr(view, 'emph', ()) or ())
                        h = max(1.0, cview.page_height())
                        # 整宽插图(非行内图)按图片规格高度累加: 未解码时盒宽为0, 不加会把图多的文件页数算少
                        inline = getattr(view, 'img_inline', None) or set()
                        n_block = sum(1 for off, _s in view.images if off not in inline)
                        img_h = h * 0.8
                        m = re.match(r"p(\d+)x(\d+)", str(reader_state.get('img_spec') or ''))
                        if m:
                            img_h = min(h, float(m.group(2)))
                        # 与当前文件的切页方式一致(按行顶切页+页边界余量), 再按整宽插图高度折算额外页数
                        return max(1, len(lay.page_tops(h, cview.pad_y))
                                   + int((n_block * img_h + h - 1) // h))
                    except Exception:
                        return 1

                def _page_ensure():
                    """确保全书页码统计在跑: 规格(宽度/字号/行距/页高/文件序)变了就作废重算并续跑。"""
                    if cview is None or not cview.page_mode or cview.page_scope != 'global':
                        return False
                    sig = _page_sig()
                    if sig != _pgs['sig']:
                        _pgs.update(sig=sig, files=_page_files(), counts={}, idx=0)
                        _page_global_start(150)  # 拖拽改窗口大小会连续变规格: 延迟启动让连续变化合并成一次
                    return True

                def _reader_global_page(cur, total):
                    """当前文件页号 → 全书页号: 前序文件页数累加。
                    前序文件还没统计完时当前页返回 None(显示"…"), 全书总数未统计完时总数返回 None。"""
                    cf = state.get('current_file')
                    try:
                        _page_ensure()
                        files = _pgs['files']
                        counts = _pgs['counts']
                        counts[cf] = int(total)  # 当前文件页数以实际排版为准(图片/改过的正文都准)
                        if not files or cf not in files:
                            return (cur, total)
                        i = files.index(cf)
                        pre_files = files[:i]
                        # 前序没统计全之前不显示页号: 否则会先显示"1/…"再跳成真实页号, 看着像页码乱跳
                        cur_out = (sum(counts.get(p, 0) for p in pre_files) + cur
                                   if all(p in counts for p in pre_files) else None)
                        complete = all(p in counts for p in files)
                        return (cur_out, sum(counts.values()) if complete else None)
                    except Exception:
                        return (cur, total)

                def _page_global_tick():
                    """逐文件统计页数(每帧一个文件): 统计到当前文件之前的部分后页码就准了。"""
                    _pgs['job'] = None
                    if not _page_ensure():
                        return
                    files = _pgs['files']
                    if _pgs['idx'] < len(files):
                        path = files[_pgs['idx']]
                        _pgs['idx'] += 1
                        if path == state.get('current_file'):
                            # 当前文件用实际排版页数(真图/真断行), 估算值只用于其余文件
                            _pgs['counts'][path] = max(1, cview._page_count() or 1)
                        else:
                            z = _pgs['zip']
                            if z is None:
                                try:
                                    z = _pgs['zip'] = zipfile.ZipFile(self.epub_path, 'r')
                                except Exception:
                                    z = None
                            _pgs['counts'][path] = _page_count_file(path, z)
                        _update_reader_page(cview.page_info())
                    if _pgs['idx'] < len(files):
                        if _pgs['job'] is None:  # _page_ensure可能已排了下一次(规格刚变), 不重复排
                            try:
                                _pgs['job'] = win.after(16, _page_global_tick)
                            except tk.TclError:
                                _pgs['job'] = None
                    else:
                        _page_close_zip()  # 统计完就放开zip句柄(等下次规格变化重算时再开)
                        _update_reader_page(cview.page_info())

                def _page_close_zip():
                    """关掉统计期间复用的zip句柄。"""
                    z = _pgs.get('zip')
                    _pgs['zip'] = None
                    if z is not None:
                        try: z.close()
                        except Exception: pass

                def _page_global_start(delay=120):
                    """启动/续跑全书页码统计(切到全局翻页模式时调用, 已在跑就不重复排)。"""
                    if _pgs['job'] is not None:
                        return
                    try:
                        _pgs['job'] = win.after(delay, _page_global_tick)
                    except tk.TclError:
                        _pgs['job'] = None

                def _page_global_stop():
                    """离开全局翻页模式: 停掉后台统计(下次切回来重新续跑)。"""
                    job = _pgs['job']
                    _pgs['job'] = None
                    if job:
                        try: win.after_cancel(job)
                        except Exception: pass
                    _page_close_zip()

                def _update_reader_page(info):
                    """工具栏页码: (当前页, 总页数); 全局翻页模式下按全书累计; 连续滚动模式不显示页码"""
                    if reader_page_label is None:
                        return
                    # 非翻页模式(连续滚动)没有"页"的概念: 页码标签留空, 滚动时也不刷新数字
                    if cview is None or not cview.page_mode:
                        try:
                            reader_page_label.config(text="")
                        except tk.TclError:
                            pass
                        return
                    try:
                        cur, total = info
                    except Exception:
                        cur, total = 0, 0
                    if total and cview is not None and cview.page_mode and cview.page_scope == 'global':
                        cur, total = _reader_global_page(cur, total)
                    try:
                        _c = _reader_bar_colors()
                        if not total:
                            reader_page_label.config(text="", fg=_c['muted'])
                        elif cur is None or total is None:
                            # 全书页数统计中: 未就绪的部分显示"…"(统计完自动补全, 不显示会跳变的假页码)
                            reader_page_label.config(
                                text="%s/%s" % ('…' if cur is None else cur,
                                                '…' if total is None else total), fg=_c['fg'])
                        else:
                            reader_page_label.config(text="%d/%d" % (cur, total), fg=_c['fg'])
                    except tk.TclError:
                        pass

                def _reader_page_mode_value():
                    """读取翻页模式: 'off'/'chapter'/'global'(兼容旧版布尔值True=章内)。"""
                    mode = self._reader_settings.get('page_mode', 'off')
                    if mode is True:
                        return 'chapter'
                    return mode if mode in ('chapter', 'global') else 'off'

                def _reader_bar_colors():
                    """工具条配色: 跟随阅读主题(深色主题下不再留一条亮灰边)。"""
                    return _READER_BAR_COLORS.get(reader_theme_var.get(), _READER_BAR_COLORS['light'])

                def _reader_grip_bg(mode):
                    """缩放手柄底色 = 它压住的那块区域的底色, 否则会露出一条异色亮条。

                    工具条段用工具条底色; 画布/滚动条段用画布底色 —— 滚动条现在是隐形的(底色与画布同色),
                    右缘手柄若再写死浅灰, 深色主题下就是一条刺眼白边"""
                    if mode in ('n', 'nw', 'ne', 'e_bar'):
                        return _reader_bar_colors()['bg']
                    return _reader_theme_colors()[0]

                def _sync_reader_grips():
                    """按当前主题/滚动条可见性刷新缩放手柄底色(换主题、切翻页模式后调用)。

                    浮窗与停靠窗各有一套右缘手柄, 都要刷。"""
                    for _host in (reader_float, reader_win):
                        for _m, _g in (getattr(_host, '_reader_grips', None) or ()):
                            try:
                                _g.config(bg=_reader_grip_bg(_m))
                            except tk.TclError:
                                pass

                def _sync_reader_bar_theme():
                    """按当前主题刷新工具条及其子控件配色(拖拽区/字号标签/按钮文字)。"""
                    if reader_bar is None:
                        return
                    c = _reader_bar_colors()
                    try:
                        reader_bar.config(bg=c['bg'])
                    except tk.TclError:
                        pass
                    for w in list(reader_bar.winfo_children()):
                        role = getattr(w, '_bar_role', 'bg')
                        try:
                            if role == 'bg':
                                w.config(bg=c['bg'])
                            elif role == 'muted':
                                w.config(bg=c['bg'], fg=c['muted'])
                            else:
                                w.config(bg=c['bg'], fg=c['fg'])
                        except tk.TclError:
                            pass
                    _sync_reader_page_btn()
                    if reader_pin_btn is not None:  # 置顶按钮的"点亮"态要在换主题后重新套上
                        try:
                            on = bool(reader_state.get('pinned'))
                            reader_pin_btn.config(bg=c['accent'] if on else c['bg'],
                                                  fg='white' if on else c['fg'])
                        except tk.TclError:
                            pass

                def _sync_reader_scrollbar():
                    """翻页模式停用滚动条(整页翻动不靠拖动条), 连续滚动模式恢复。

                    滚动条是盖在画布右缘留白里的, 停用只改绘制/鼠标, 画布宽度始终不变 —— 切换模式不会
                    重排, 版面与分页原封不动, 切回来首行文字、页首留白完全对齐。
                    同时把滚动条配色同步到当前阅读主题(深色下不能留一条系统亮色滚动条)。"""
                    if rsv is None or reader_cv is None:
                        return
                    on = bool(cview is not None and cview.page_mode)
                    try:  # 画布顶(=工具条实际高度)若变了就跟着贴回去, 免得滚动条压到工具条或露出空隙
                        _top = int(reader_cv.winfo_y())
                        if _top > 0:
                            rsv.place_configure(y=_top, relheight=1.0, height=-_top)
                    except tk.TclError:
                        pass
                    try:
                        rsv.set_enabled(not on)
                    except tk.TclError:
                        pass
                    try: rsv.apply_theme(reader_theme_var.get())  # 扁平滚动条: 轨道/滑块跟随主题
                    except Exception: pass
                    try: _sync_reader_grips()  # 右缘手柄压在滚动条上/画布上, 底色随之切换
                    except NameError: pass

                def _sync_reader_page_btn():
                    """按当前翻页模式刷新工具栏按钮文字(滚动文本/章内翻页/全局翻页), 不标色。"""
                    if reader_page_btn is None:
                        return
                    c = _reader_bar_colors()
                    mode = _reader_page_mode_value()
                    txt = {'off': '滚动文本', 'chapter': '章内翻页', 'global': '全局翻页'}[mode]
                    try:
                        reader_page_btn.config(text=txt, bg=c['bg'], fg=c['fg'])
                    except tk.TclError:
                        pass

                def _set_reader_page_mode(mode):
                    """设置翻页模式: off(连续滚动) / chapter(章内) / global(全书)。

                    滚动条盖在画布右缘留白里、翻页模式下只停用不摘除, 两种模式的画布宽度与版面完全相同:
                    切换只做整页对齐(滚动模式停在页首时两者像素级一致), 不重排、不挪行。"""
                    if cview is None:
                        return
                    if mode not in ('off', 'chapter', 'global'):
                        mode = 'off'
                    self._reader_settings['page_mode'] = mode
                    cview.set_page_mode(mode != 'off', mode if mode != 'off' else None)
                    _sync_reader_page_btn()
                    _sync_reader_scrollbar()
                    if mode == 'global':
                        _page_global_start()   # 全书页码: 后台逐文件统计, 页码先显示"当前/…"再补全
                    else:
                        _page_global_stop()
                    _update_reader_page(cview.page_info())

                def _reader_page_boundary(step):
                    """翻页越界: 章内模式在本章html区间内切换, 全局模式在全书内切换; 到头返回False。

                    新文件的落点由_fill_done排版完成后按reader_dock_state['page_edge']决定
                    (正文是分批插入的, 此刻总页数还不准, 不能立即定位)。"""
                    if cview is None:
                        return False
                    if state.get('loading'):
                        return True  # 上一文件正文还在分批补插: 吞掉这次翻页, 免得连跳两个文件
                    cf = state.get('current_file')
                    if not cf:
                        return False
                    try:
                        files = (_chapter_files(cf) if cview.page_scope == 'chapter'
                                 else [p for p in _file_order() if not p.lower().endswith(exts)])
                        i = files.index(cf)
                    except Exception:
                        return False
                    j = i + step
                    if j < 0 or j >= len(files) or files[j] == cf:
                        return False
                    reader_dock_state['page_edge'] = 'last' if step < 0 else 'top'
                    try:
                        load_content_to_text(files[j])
                    except Exception:
                        reader_dock_state.pop('page_edge', None)
                        return False
                    return True

                def _reader_apply_page_edge():
                    """跨文件翻页落点: 向后翻停新文件首页; 向前翻停新文件末页。

                    向前翻要末页: 分块排版未完成时总高不完整, 同步重排一次再定位。"""
                    edge = reader_dock_state.pop('page_edge', None)
                    if edge != 'last' or cview is None:
                        return
                    try:
                        _render_reader(reset_scroll=False, sync=True)
                        total = cview._page_count()
                        if total > 0:
                            cview._goto_page(total - 1)
                            cview.notify_page()
                    except Exception:
                        pass

                def _reader_popup_place(top, anchor, w, h):
                    """把已建好的 overrideredirect 弹层贴到按钮下方并显示。
                    屏幕下缘放不下时向上翻; 水平方向夹在屏幕内。
                    弹层与宿主同置顶带: 宿主在置顶层时弹层也必须置顶(非置顶弹层会被置顶宿主压住),
                    不再靠"插到宿主正上方"强行跨带(那会被系统顺带提成置顶, 表现为闪一下)"""
                    host = anchor.winfo_toplevel()
                    top.update_idletasks()
                    x, y = anchor.winfo_rootx(), anchor.winfo_rooty() + anchor.winfo_height()
                    sw, sh = top.winfo_screenwidth(), top.winfo_screenheight()
                    if y + h > sh - 8: y = max(0, anchor.winfo_rooty() - h)
                    x = max(0, min(x, sw - w))
                    top.geometry(f"{w}x{h}+{x}+{y}")
                    top.deiconify()
                    _tp_host = _win_is_topmost(host)
                    _win_set_owner(top, host, topmost=_tp_host)
                    if _tp_host: _win_raise_top(top)
                    else: _win_raise_above(top, host)

                def _open_reader_font_picker(anchor):
                    """字体选择: 弹出可搜索列表(输入即过滤, 回车/单击选中), 不用在菜单里逐个翻找"""
                    _reader_popup_close()  # 与排版面板/翻页下拉互斥: 开字体列表时先收起它们
                    pal = _reader_popup_palette()
                    host = anchor.winfo_toplevel()
                    top = tk.Toplevel(host)
                    top.withdraw()
                    top.overrideredirect(True)
                    outer = tk.Frame(top, bg=pal['border'], bd=0, highlightthickness=0)
                    outer.pack(fill="both", expand=True)
                    inner = tk.Frame(outer, bg=pal['bg'], bd=0, highlightthickness=0)
                    inner.pack(fill="both", expand=True, padx=1, pady=1)
                    query = tk.StringVar()
                    ent = tk.Entry(inner, textvariable=query, relief="flat", bd=0, highlightthickness=1,
                                   bg=pal['field'], fg=pal['fg'], insertbackground=pal['fg'],
                                   highlightbackground=pal['border'], highlightcolor=pal['accent'],
                                   font=("Consolas", 10))
                    ent.pack(fill="x", padx=5, pady=(5, 3))
                    box = tk.Frame(inner, bg=pal['bg'])
                    box.pack(fill="both", expand=True, padx=1, pady=(0, 1))
                    sb = ttk.Scrollbar(box, orient="vertical")
                    sb.pack(side="right", fill="y")
                    lb = tk.Listbox(box, yscrollcommand=sb.set, relief="flat", bd=0, highlightthickness=0,
                                    activestyle="none", exportselection=False, font=("Consolas", 10),
                                    bg=pal['bg'], fg=pal['fg'],
                                    selectbackground=pal['accent'], selectforeground="white")
                    lb.pack(side="left", fill="both", expand=True)
                    sb.config(command=lb.yview)
                    families = sorted(tkfont.families())
                    shown = []

                    def _close_popup(*_e):
                        """关闭字体选择弹窗。"""
                        try: top.destroy()
                        except Exception: pass

                    def _refill(*_e):
                        """按输入过滤字体列表并重建弹窗列表。"""
                        q = query.get().strip().lower()
                        shown.clear()
                        shown.extend(f for f in families if not q or q in f.lower())
                        lb.delete(0, "end")
                        for f in shown: lb.insert("end", f)
                        if not shown: return
                        try: idx = shown.index(reader_font_var.get())
                        except ValueError: idx = 0
                        lb.selection_clear(0, "end"); lb.selection_set(idx); lb.activate(idx); lb.see(idx)

                    def _choose(*_e):
                        """选中当前高亮的字体项并写回。"""
                        sel = lb.curselection()
                        if not sel: return
                        reader_font_var.set(shown[sel[0]])
                        _change_reader_font()
                        _close_popup()

                    def _click_choose(e):
                        """鼠标点击时按位置选中字体条目。"""
                        idx = lb.nearest(e.y)
                        bb = lb.bbox(idx)
                        if bb and e.y <= bb[1] + bb[3]:  # 只在真正点到条目时选中(点空白处不误选)
                            lb.selection_clear(0, "end"); lb.selection_set(idx)
                            _choose()
                        return "break"

                    def _move(step):
                        """在字体列表中按步长移动选中项。"""
                        sel = lb.curselection()
                        idx = (sel[0] if sel else 0) + step
                        if not shown: return
                        idx = max(0, min(idx, len(shown) - 1))
                        lb.selection_clear(0, "end"); lb.selection_set(idx); lb.activate(idx); lb.see(idx)

                    def _focus_out(_e=None):
                        """字体弹窗失焦时延时校验并关闭。"""
                        def _check():
                            """失焦后检查焦点是否仍在弹窗内, 否则关闭。"""
                            try:
                                if not top.winfo_exists(): return
                                w = top.focus_get()
                            except Exception:
                                _close_popup(); return
                            while w is not None:
                                if w is top: return
                                w = getattr(w, "master", None)
                            _close_popup()
                        top.after(80, _check)

                    query.trace_add("write", _refill)
                    ent.bind("<Down>", lambda e: (_move(1), "break")[1])
                    ent.bind("<Up>", lambda e: (_move(-1), "break")[1])
                    ent.bind("<Return>", lambda e: (_choose(), "break")[1])
                    ent.bind("<Escape>", lambda e: (_close_popup(), "break")[1])
                    lb.bind("<Return>", _choose)
                    lb.bind("<Button-1>", _click_choose)
                    top.bind("<Escape>", _close_popup)
                    top.bind("<FocusOut>", _focus_out, add="+")
                    _refill()
                    _reader_popup_place(top, anchor, 260, 320)
                    ent.focus_force()
                    try:  # overrideredirect弹层未必直接拿到键盘焦点: 取不到就显式前置一次再聚焦
                        if top.focus_get() is not ent:
                            fr = top.wm_frame(); hwnd = int(fr, 16) if str(fr).startswith('0x') else int(fr)
                            ctypes.windll.user32.SetForegroundWindow(hwnd)
                            ent.focus_force()
                    except Exception: pass

                _reader_popup = {'top': None, 'anchor': None}  # 同一时刻只允许一个下拉/面板

                def _reader_popup_close():
                    """关闭当前打开的弹层(打开新弹层前先调用, 避免叠出两个)。"""
                    t = _reader_popup.get('top')
                    _reader_popup['top'] = None
                    _reader_popup['anchor'] = None
                    if t is not None:
                        try: t.destroy()
                        except Exception: pass

                def _reader_popup_open_at(anchor):
                    """点同一按钮时视为收起: 已开着且正是这个按钮的弹层, 直接关掉。"""
                    if _reader_popup.get('top') is not None and _reader_popup.get('anchor') is anchor:
                        _reader_popup_close()
                        return True
                    return False

                def _reader_popup_palette():
                    """弹层配色: 与工具条一样跟随阅读主题。"""
                    return _READER_POPUP_COLORS.get(reader_theme_var.get(), _READER_POPUP_COLORS['light'])

                def _reader_popup_shell(anchor):
                    """建一个自绘弹层外框(先不定位): 返回 (top, inner, close, place)。

                    place(w, h): 按给定尺寸贴到按钮下方; w/h 传 None 则按内容自适应。"""
                    _reader_popup_close()
                    pal = _reader_popup_palette()
                    top = tk.Toplevel(anchor.winfo_toplevel())
                    top.withdraw()
                    top.overrideredirect(True)
                    outer = tk.Frame(top, bg=pal['border'], bd=0, highlightthickness=0)
                    outer.pack(fill="both", expand=True)
                    inner = tk.Frame(outer, bg=pal['bg'], bd=0, highlightthickness=0, takefocus=1)
                    inner.pack(fill="both", expand=True, padx=1, pady=1)
                    _reader_popup['top'] = top
                    _reader_popup['anchor'] = anchor

                    def _close(*_e, restore_focus=True):
                        """关闭弹层。restore_focus=False 用于"失焦自动收起": 只消面板, 不把阅读窗提到前台。"""
                        if _reader_popup.get('top') is top:
                            _reader_popup['top'] = None
                            _reader_popup['anchor'] = None
                        try: top.destroy()
                        except Exception: pass
                        if restore_focus:
                            try: anchor.winfo_toplevel().focus_force()  # 点选/ESC 关闭: 键盘焦点回到阅读窗
                            except Exception: pass

                    def _focus_out(_e=None):
                        """失焦后延时校验焦点是否仍在弹层内, 不在则关闭(不改动窗口层级)。"""
                        def _check():
                            try:
                                if not top.winfo_exists(): return
                                w_ = top.focus_get()
                            except Exception:
                                _close(restore_focus=False); return
                            while w_ is not None:
                                if w_ is top: return
                                w_ = getattr(w_, "master", None)
                            _close(restore_focus=False)
                        top.after(80, _check)

                    def _place(w, h):
                        """定位并显示: w/h 为 None 时用弹层内容实际所需尺寸。"""
                        top.update_idletasks()
                        if w is None: w = max(60, top.winfo_reqwidth())
                        if h is None: h = max(24, top.winfo_reqheight())
                        _reader_popup_place(top, anchor, w, h)
                        try: inner.focus_force()
                        except Exception: pass

                    top.bind("<Escape>", _close)
                    top.bind("<FocusOut>", _focus_out, add="+")
                    return top, inner, _close, _place

                def _open_reader_page_menu(anchor):
                    """翻页模式下拉: 滚动文本/翻页文本/全局翻页 三选一, 当前项打勾。"""
                    if _reader_popup_open_at(anchor):
                        return  # 再点一次同一按钮 = 收起
                    pal = _reader_popup_palette()
                    cur = _reader_page_mode_value()
                    _items = (('off', '滚动文本'), ('chapter', '章内翻页'), ('global', '全局翻页'))
                    top, inner, _close, _place = _reader_popup_shell(anchor)

                    def _pick(mode):
                        _set_reader_page_mode(mode)
                        _close()

                    for mode, label in _items:
                        on = (mode == cur)
                        row = tk.Frame(inner, bg=pal['accent'] if on else pal['bg'], cursor="hand2")
                        row.pack(fill="x", padx=1, pady=1)  # 行到弹层边框只留1px(+1px外框=2px)
                        mark = tk.Label(row, text="✓" if on else "", width=2,
                                        bg=pal['accent'] if on else pal['bg'],
                                        fg="white" if on else pal['muted'], font=("Segoe UI", 9),
                                        bd=0, highlightthickness=0)
                        mark.pack(side="right", padx=(8, 0))  # 勾选标记靠右, 与文字只留 8px(原来按弹层宽度撑开太大)
                        lab = tk.Label(row, text=label, anchor="w",
                                       bg=pal['accent'] if on else pal['bg'],
                                       fg="white" if on else pal['fg'],
                                       font=("Segoe UI", 9), padx=2, bd=0, highlightthickness=0)
                        lab.pack(side="left", fill="x", expand=True)
                        for _w in (row, mark, lab):
                            _w.bind("<Button-1>", lambda e, m=mode: _pick(m))
                        if not on:
                            def _enter(_e, _ws=(row, mark, lab)):
                                for x in _ws:
                                    try: x.config(bg=pal['hover'])
                                    except tk.TclError: pass

                            def _leave(_e, _ws=(row, mark, lab)):
                                for x in _ws:
                                    try: x.config(bg=pal['bg'])
                                    except tk.TclError: pass
                            row.bind("<Enter>", _enter)
                            row.bind("<Leave>", _leave)
                    _place(None, None)  # 宽度按三行内容自适应: 勾选标记贴着文字, 不会隔一大段空白

                def _open_reader_type_panel(anchor):
                    """排版面板: 字号/行距/图高 各一条滑动条, 拖动即按最近档位生效, 右侧实时显示数值。

                    滑动条比一排小方块更直观; 档位是离散的, 拖动过程中只在跨档时真正重排, 不会卡。"""
                    if _reader_popup_open_at(anchor):
                        return  # 再点一次同一按钮 = 收起
                    pal = _reader_popup_palette()
                    cur_size = max(8, min(24, int(reader_size_var.get())))
                    try: cur_sp = max(1.0, min(3.0, float(self._reader_settings.get('spacing', 1.0) or 1.0)))
                    except Exception: cur_sp = 1.0
                    try: cur_ratio = max(0.3, min(1.0, float(self._reader_settings.get('img_ratio', 0.8) or 0.8)))
                    except Exception: cur_ratio = 0.8
                    top, inner, _close, _place = _reader_popup_shell(anchor)

                    def _slider(title, levels, cur, apply, fmt):
                        """铺一行: 标题 + 当前值 + 自绘横滑条(拖动吸附到最近的档位)。

                        tk.Scale 在 Windows 上是老式灰槽+方块滑块, 这里改画扁平轨道: 横向长方形轨道与滑块、已选段高亮。"""
                        head = tk.Frame(inner, bg=pal['bg'])
                        head.pack(fill="x", padx=9, pady=(7, 0))
                        # 标题/数值同样 bd=0: tk.Label 默认 2px 边框会把文字往里推, 与上方"字体"行左缘错开
                        tk.Label(head, text=title, bg=pal['bg'], fg=pal['fg'], anchor="w",
                                 bd=0, highlightthickness=0,
                                 font=("Segoe UI", 9)).pack(side="left")
                        val = tk.Label(head, text=fmt(cur), bg=pal['bg'], fg=pal['muted'],
                                       anchor="e", width=4, bd=0, highlightthickness=0,
                                       font=("Segoe UI", 9))
                        val.pack(side="right")
                        lo, hi = float(levels[0]), float(levels[-1])
                        st = {'v': float(cur), 'hover': False}
                        rad = 9  # 滑块半宽(横向长方形: 宽 > 高)
                        cv = tk.Canvas(inner, height=22, bg=pal['bg'], bd=0, highlightthickness=0,
                                       cursor="hand2")
                        cv.pack(fill="x", padx=9, pady=(1, 3))

                        def _xspan():
                            """轨道左右端(留出滑块半宽, 两端滑块不会画到画布外)。"""
                            w = max(40, cv.winfo_width())
                            return float(rad + 2), float(w - rad - 2)

                        def _draw():
                            """重绘: 横向长方形轨道(灰底) + 已选段浅色强调 + 横向长方形滑块(深强调色)。

                            三者用三种颜色: 轨道灰 / 已选段浅蓝 / 滑块深蓝 —— 滑块滑到最右时不会与已选段混成一片。"""
                            cv.delete('all')
                            x0, x1 = _xspan()
                            y = max(10, cv.winfo_height()) / 2.0
                            th = 3  # 轨道半高: 6px 高的横条
                            cv.create_rectangle(x0, y - th, x1, y + th, fill=pal['track'], outline='')
                            f = (st['v'] - lo) / (hi - lo) if hi > lo else 0.0
                            kx = x0 + (x1 - x0) * f
                            if kx > x0:
                                cv.create_rectangle(x0, y - th, kx, y + th, fill=pal['fill'], outline='')
                            hw = rad + (1 if st['hover'] else 0)   # 滑块半宽(悬停微放大)
                            hh = 5 + (1 if st['hover'] else 0)     # 滑块半高: 宽 > 高, 横向长方形
                            cv.create_rectangle(kx - hw, y - hh, kx + hw, y + hh,
                                                fill=pal['thumb'], outline='')

                        def _on_x(x):
                            """按点击/拖动位置取最近档位, 只有跨档才写回并重排。"""
                            x0, x1 = _xspan()
                            f = min(1.0, max(0.0, (x - x0) / (x1 - x0))) if x1 > x0 else 0.0
                            fv = lo + (hi - lo) * f
                            best = min(levels, key=lambda v: abs(float(v) - fv))
                            if abs(float(best) - st['v']) < 1e-6:
                                _draw(); return
                            st['v'] = float(best)
                            val.config(text=fmt(best))
                            _draw()
                            apply(best)

                        cv.bind("<ButtonPress-1>", lambda e: _on_x(e.x))
                        cv.bind("<B1-Motion>", lambda e: _on_x(e.x))
                        cv.bind("<Enter>", lambda e: (st.__setitem__('hover', True), _draw()))
                        cv.bind("<Leave>", lambda e: (st.__setitem__('hover', False), _draw()))
                        cv.bind("<Configure>", lambda e: _draw())
                        _draw()
                        return cv

                    # 字体入口: 不常改, 收在面板顶部一行(点开仍是可搜索字体列表)
                    # 标签一律 bd=0/highlightthickness=0: tk.Label 默认带1px边框, 两个相邻标签会凭空多出2px缝
                    frow = tk.Frame(inner, bg=pal['bg'], cursor="hand2")
                    frow.pack(fill="x", padx=9, pady=(7, 0))  # 与下方滑条标题同边距: 左缘一致、行距一致
                    fhead = tk.Label(frow, text="字体：", bg=pal['bg'], fg=pal['fg'], anchor="w",
                                     bd=0, highlightthickness=0, font=("Segoe UI", 9))
                    fhead.pack(side="left", padx=0)
                    fval = tk.Label(frow, textvariable=reader_font_var, bg=pal['bg'], fg=pal['muted'],
                                    anchor="w", bd=0, highlightthickness=0, font=("Segoe UI", 9))
                    fval.pack(side="left", padx=0)  # 字体名紧靠"字体："
                    farrow = tk.Label(frow, text="▾", bg=pal['bg'], fg=pal['muted'],
                                      bd=0, highlightthickness=0, font=("Segoe UI", 9))
                    farrow.pack(side="left", padx=0)  # 下拉标记紧靠字体名, 中间不留缝

                    def _open_font(_e=None):
                        """点字体行: 先收起本面板, 再在工具条按钮下方弹出可搜索字体列表。"""
                        _close()
                        _open_reader_font_picker(anchor)
                        return "break"

                    for _w in (frow, fhead, farrow, fval):
                        _w.bind("<Button-1>", _open_font)
                        _w.bind("<Enter>", lambda e, f=frow: [x.config(bg=pal['hover']) for x in (f, fhead, farrow, fval)])
                        _w.bind("<Leave>", lambda e, f=frow: [x.config(bg=pal['bg']) for x in (f, fhead, farrow, fval)])

                    _slider("字号", _READER_SIZE_LEVELS, cur_size, _set_reader_size, lambda v: "%g" % v)
                    _slider("行距", _READER_SPACING_LEVELS, cur_sp, _set_reader_spacing, lambda v: "%.1f" % v)
                    _slider("图高", _READER_IMG_RATIO_LEVELS, cur_ratio, _set_reader_img_ratio, lambda v: "%.1f" % v)
                    _place(210, None)  # 宽固定, 高按三组滑条实际排布

                def _reader_wheel(e):
                    """滚轮滚动阅读区(Canvas 自绘: 滚轮直接作用于画布, 不再需要转发给子窗口)"""
                    if cview is None: return 'break'
                    try:
                        d = int(-e.delta / 120) or (-1 if e.delta > 0 else 1)
                        cview.wheel_lines(d)
                    except tk.TclError:
                        pass
                    return 'break'

                def _reader_inner_size(win_w, win_h, floating):
                    """窗口外框尺寸 → 画布真实内容尺寸(扣掉1px黑边/按钮栏)。
                    滚动条盖在画布右缘留白里、不占一列, 画布宽度 = 窗口宽 - 边框(两种模式一致)。
                    首帧排版必须用这个宽度: 否则映射后画布窄几像素, 150ms防抖的<Configure>会整篇重排+重解码"""
                    try: barh = int(reader_state.get('bar_h') or reader_bar.winfo_reqheight())
                    except Exception: barh = 26
                    padx = 2 if floating else 1  # 浮窗左右各1px黑边; 停靠态左缘紧贴不留边
                    return max(160, int(win_w) - padx), max(120, int(win_h) - 2 - barh)

                def _build_reader_widgets(parent, floating):
                    """构建阅读窗的工具栏、画布与滚动条等控件。"""
                    nonlocal reader_bar, reader_cv, cview, rsv, reader_theme_btn, reader_font_btn
                    nonlocal reader_layout_btn, reader_pin_btn, reader_close_btn
                    nonlocal reader_page_btn, reader_page_label, reader_type_btn
                    # 按钮栏高度对齐左侧"文件列表"标题栏(lf_top: 标签高+上下各4px pady), 不再硬编码20px
                    try: _bar_h = max(20, int(lf_top.winfo_reqheight()))
                    except Exception: _bar_h = 26
                    reader_state['bar_h'] = _bar_h  # 供_reader_inner_size算首帧画布高度
                    _c = _reader_bar_colors()
                    reader_bar = tk.Frame(parent, bg=_c['bg'], height=_bar_h, bd=0, highlightthickness=0)
                    reader_bar.pack(side="top", fill="x")
                    reader_bar.pack_propagate(False)
                    reader_theme_btn = _reader_bar_label(reader_bar, '深色' if reader_theme_var.get() == 'dark' else '浅色', _toggle_reader_theme)
                    reader_theme_btn.pack(side="left", padx=(2, 1))
                    # 字体按钮点开可搜索列表(原Menubutton逐个翻找太慢); 字体不常改, 入口在"设置"面板顶部
                    reader_font_btn = None
                    # 字号/行距/图高/字体 统一收进"设置"面板, 工具条不再放 A-/A+ 与字号数字
                    reader_type_btn = _reader_bar_label(reader_bar, "设置", lambda: _open_reader_type_panel(reader_type_btn), padx=0)
                    reader_type_btn.pack(side="left", padx=(2, 0))
                    _reader_bar_label(reader_bar, "▾", lambda: _open_reader_type_panel(reader_type_btn),
                                      padx=0).pack(side="left", padx=(0, 2))
                    # 翻页: 紧跟排版按钮右侧 —— 右侧页码会随数字变宽变窄, 放到最右会被推来推去
                    reader_page_btn = _reader_bar_label(reader_bar, "翻页", lambda: _open_reader_page_menu(reader_page_btn), padx=0)
                    reader_page_btn.pack(side="left", padx=(2, 0))
                    _reader_bar_label(reader_bar, "▾", lambda: _open_reader_page_menu(reader_page_btn),
                                      padx=0).pack(side="left", padx=(0, 1))
                    if floating:
                        drag_area = tk.Label(reader_bar, text="", bg=_c['bg'], fg=_c['muted'], anchor="w", padx=4, pady=0)
                    else:
                        drag_area = tk.Frame(reader_bar, bg=_c['bg'], bd=0, highlightthickness=0)  # 停靠态: 空白区按住拖动整组
                    reader_layout_btn = _reader_bar_label(reader_bar, "停靠" if floating else "弹出",
                                                          lambda: _set_reader_layout('docked' if floating else 'float'),
                                                          on_release=True)
                    reader_layout_btn.pack(side="right", padx=(2, 1))
                    reader_pin_btn = _reader_bar_label(reader_bar, "置顶", _toggle_reader_pin)  # 停靠/浮窗都保留置顶
                    reader_pin_btn.pack(side="right", padx=(2, 1))
                    reader_page_label = _reader_bar_label(reader_bar, "", role="muted", padx=4)
                    reader_page_label.pack(side="right", padx=(2, 0))  # 当前页/总页数
                    # 空白拖拽区最后 pack: 窄窗时先保证右侧页码/按钮分到空间, 空白区被压缩即可
                    if floating:
                        drag_area.pack(side="left", fill="x", expand=True)
                    else:
                        drag_area.pack(side="left", fill="both", expand=True)  # 必须撑满栏高: fill="x"时空Frame高度为0 根本按不到
                    _sync_reader_page_btn()
                    reader_close_btn = None  # 停靠/浮窗都不需要关闭按钮: 用工具条的"阅读模式"开关关闭
                    if reader_state.get('pinned'):  # 记忆是置顶态: 建窗即点亮按钮(实际topmost在建窗后设置)
                        reader_pin_btn.config(bg=_c['accent'], fg="white")
                    # ===== Canvas 自绘阅读区 =====
                    # 旧方案: tk.Text + 每条注音内嵌 Frame/Label -> 每条注音 3 个 HWND,
                    #         正文与注音分属两个渲染器, 内嵌窗口位置由 Tk idle 回调后才算,
                    #         首帧必然错位(闪烁/跳动), 只能靠递归冻结 HWND 树硬压
                    # 新方案: 单个 Canvas, 正文/注音/图片全是 item, 同一趟绘制 -> 同帧同位置
                    reader_cv = tk.Canvas(parent,
                                          bg=READER_THEMES.get(reader_theme_var.get(), READER_THEMES['light'])[0],
                                          highlightthickness=0, bd=0)
                    # 扁平自绘滚动条: ttk 滚动条在深色主题下仍是系统亮色, 与深色阅读区割裂
                    rsv = FlatScrollbar(parent, command=reader_cv.yview)
                    rsv.apply_theme(reader_theme_var.get())
                    reader_cv.config(yscrollcommand=lambda f, l: cview.on_yscroll(f, l))
                    reader_cv.pack(side="bottom", fill="both", expand=1)
                    # 滚动条盖在画布右缘的留白(pad_x)里, 不再独占一列: 两种翻页模式的画布宽度完全相同,
                    # 版面与分页不会因切换模式而变, 切来切去首行文字和页首留白都对得上(无缝切换)。
                    # 翻页模式下只停用不摘除: 摘除会改变画布宽度 -> 整篇重排 -> 页边界与行位置全变。
                    try: _barh = int(reader_state.get('bar_h') or reader_bar.winfo_reqheight())
                    except Exception: _barh = 26
                    rsv.place(relx=1.0, x=-FlatScrollbar.WIDTH, y=_barh,
                              relheight=1.0, height=-_barh, width=FlatScrollbar.WIDTH)
                    rsv.lift()
                    rsv.set_enabled(_reader_page_mode_value() == 'off')
                    _reader_fonts = _reader_make_fonts()
                    cview = CanvasReader(reader_cv,
                                         LayoutEngine(shared_styles(_reader_fonts),
                                                      reader_latin_map(_reader_fonts)),
                                         ReaderTheme(), _reader_fonts,
                                         pad_x=FlatScrollbar.WIDTH, pad_y=14)
                    # 右边距正好等于滚动条宽: 滚动条盖在这条留白里, 一个字也不会被它压住
                    try:
                        cview.line_spacing = float(self._reader_settings.get('spacing', 1.0) or 1.0)
                    except Exception:
                        cview.line_spacing = 1.0
                    cview.scrollbar = rsv
                    cview.page_listener = _update_reader_page  # 滚动/排版后刷新工具栏页码
                    _pmode = _reader_page_mode_value()
                    cview.page_mode = _pmode != 'off'
                    cview.page_scope = _pmode if _pmode != 'off' else 'chapter'
                    cview.page_boundary = _reader_page_boundary  # 翻页越界时按章内/全局切文件
                    if _pmode == 'global':
                        _page_global_start(delay=300)  # 记忆是全局翻页: 建窗后后台统计全书页码
                    # 注: 图片改为开窗即解码, 不走按需(按需容易出不了图)
                    reader_cv.bind("<Button-1>", _reader_press, add="+")
                    # 阅读窗拖拽选区过程持续反同步到源码(否则途中源码只停在起始字符)
                    reader_cv.bind("<B1-Motion>", _reader_motion_sync, add="+")
                    reader_cv.bind("<ButtonRelease-1>", _reader_release, add="+")
                    reader_cv.bind("<MouseWheel>", _reader_wheel, add="+")
                    # 滚动条盖在画布右缘留白上: 在它上面滚轮也要滚正文, 否则右侧 15px 是滚轮死区
                    rsv.cv.bind("<MouseWheel>", _reader_wheel, add="+")
                    reader_cv.bind("<Configure>", _place_sash_cover, add="+")

                    def _reader_hover(e):
                        """鼠标横向位置变化: 翻页模式下淡入/淡出边缘翻页箭头(正文区不显示)。"""
                        if cview is None: return
                        try: cview.update_page_arrows(e.x)
                        except Exception: pass

                    def _reader_leave(_e=None):
                        """鼠标离开阅读区: 两侧翻页箭头淡出。"""
                        if cview is None: return
                        try: cview.update_page_arrows(None)
                        except Exception: pass

                    reader_cv.bind("<Motion>", _reader_hover, add="+")
                    reader_cv.bind("<Leave>", _reader_leave, add="+")
                    # 键盘滚动: 上下逐行、PgUp/PgDn整页(Canvas 没有插入点, 无需拦截)
                    def _reader_scroll(delta, unit='units'):
                        """按行或按页滚动阅读窗画布。"""
                        try:
                            if unit == 'pages': cview.scroll_pages(delta)
                            else: cview.scroll_lines(delta)
                        except tk.TclError: pass
                        return 'break'
                    reader_cv.bind("<Up>", lambda e: _reader_scroll(-1))
                    reader_cv.bind("<Down>", lambda e: _reader_scroll(1))
                    reader_cv.bind("<Prior>", lambda e: _reader_scroll(-1, 'pages'))
                    reader_cv.bind("<Next>", lambda e: _reader_scroll(1, 'pages'))
                    # 停靠态阅读窗是不抢焦点的独立Toplevel: 画布拿不到键盘焦点时
                    # 快捷键(上下/翻页)会直接落到预览窗。这里把同一套键绑到阅读窗顶层,
                    # 只要焦点在阅读窗内(含画布/工具栏)都能滚动阅读区。
                    try:
                        _rtop = parent.winfo_toplevel()
                        _rtop.bind("<Up>", lambda e: _reader_scroll(-1), add="+")
                        _rtop.bind("<Down>", lambda e: _reader_scroll(1), add="+")
                        _rtop.bind("<Prior>", lambda e: _reader_scroll(-1, 'pages'), add="+")
                        _rtop.bind("<Next>", lambda e: _reader_scroll(1, 'pages'), add="+")
                    except tk.TclError:
                        pass
                    # 按钮栏不抢焦点: 点它不会触发<FocusIn>, 必须逐控件绑定才能把整组前置
                    def _bind_raise_tree(w, cb):
                        """递归给控件树绑定点击回调以提升层级(把事件源控件一并传给回调, 供其判断是否该搬层级)"""
                        w.bind("<Button-1>", lambda e, _w=w: cb(_w), add="+")
                        for c in w.winfo_children():
                            _bind_raise_tree(c, cb)
                    if floating:
                        _bind_reader_drag(reader_bar, drag_area)
                        _bind_raise_tree(reader_bar, _raise_reader_float)  # 浮窗: 点工具栏把浮窗本身调上前
                    else:
                        _bind_reader_dock_drag(drag_area)  # 与主窗停靠工具栏空白拖动同一套: 拖预览窗, 阅读窗/主窗跟着贴合
                        _bind_raise_tree(reader_bar, _raise_reader_group)  # 停靠窗: 点工具栏激活预览窗整组
                    parent.bind("<Configure>", lambda e: _schedule_reader_resize(), add="+")
                    _apply_reader_style()

                def _bind_reader_drag(bar, drag_area):
                    """给阅读窗标题栏绑定拖动移动逻辑。"""
                    drag = {"x": 0, "y": 0, "gx": 0, "gy": 0}
                    def _start(e):
                        """记录拖动起点与窗口初始位置。"""
                        drag.update(x=e.x_root, y=e.y_root, gx=reader_float.winfo_x(), gy=reader_float.winfo_y())
                    def _move(e):
                        """按拖动位移移动阅读浮窗。"""
                        if reader_float is None or not reader_float.winfo_exists(): return
                        reader_float.geometry(f"+{drag['gx'] + e.x_root - drag['x']}+{drag['gy'] + e.y_root - drag['y']}")
                    drag_area.bind("<ButtonPress-1>", _start)
                    drag_area.bind("<B1-Motion>", _move)

                def _bind_reader_dock_drag(drag_area):
                    """停靠态按钮栏空白拖动: 拖的是预览窗(整组一起移动), 与主窗停靠态工具栏空白拖动同一逻辑"""
                    st = {"on": False, "px": 0, "py": 0, "gx": 0, "gy": 0}
                    def _start(e):
                        """开始拖动主窗(记录外框坐标)。"""
                        if win is None or not win.winfo_exists(): return None
                        try:
                            m = re.match(r"\d+x\d+\+(-?\d+)\+(-?\d+)", win.geometry())  # 外框坐标(客户区会差边框)
                            gx, gy = (int(m.group(1)), int(m.group(2))) if m else (win.winfo_x(), win.winfo_y())
                            st.update(on=True, px=e.x_root, py=e.y_root, gx=gx, gy=gy)
                        except Exception:
                            return None
                        return None  # 不吞事件: 让窗口级<Button-1>继续把整组前置
                    def _move(e):
                        """拖动主窗时同步移动。"""
                        if not st["on"]: return None
                        if win is None or not win.winfo_exists():
                            st["on"] = False; return None
                        try:
                            win.geometry(f"+{st['gx'] + e.x_root - st['px']}+{st['gy'] + e.y_root - st['py']}")
                        except Exception: pass
                        return "break"
                    def _end(_e):
                        """结束主窗拖动。"""
                        if not st["on"]: return None
                        st["on"] = False
                        return "break"
                    drag_area.bind("<ButtonPress-1>", _start)
                    drag_area.bind("<B1-Motion>", _move)
                    drag_area.bind("<ButtonRelease-1>", _end)

                def _install_reader_resize(fw):
                    """安装阅读浮窗的边缘/角缩放手势。"""
                    rs = {"mode": None, "x": 0, "y": 0, "w": 0, "h": 0, "gx": 0, "gy": 0}
                    grips = []  # (mode, frame): 换主题时要跟着重设底色
                    def _start(e, mode):
                        """记录缩放起点、模式与初始几何。"""
                        rs.update(mode=mode, x=e.x_root, y=e.y_root, gx=fw.winfo_x(), gy=fw.winfo_y(),
                                  w=fw.winfo_width(), h=fw.winfo_height())
                    def _move(e):
                        """按缩放模式计算并应用新几何。"""
                        if not rs["mode"] or not fw.winfo_exists(): return
                        dx, dy = e.x_root - rs["x"], e.y_root - rs["y"]
                        x, y, w, h = rs["gx"], rs["gy"], rs["w"], rs["h"]
                        if 'e' in rs["mode"]: w = max(300, w + dx)
                        if 's' in rs["mode"]: h = max(220, h + dy)
                        if 'w' in rs["mode"]:
                            nw = max(300, w - dx); x += w - nw; w = nw
                        if 'n' in rs["mode"]:
                            nh = max(220, h - dy); y += h - nh; h = nh
                        sw, sh = fw.winfo_screenwidth(), fw.winfo_screenheight()
                        x, y = max(0, min(x, sw - w)), max(0, min(y, sh - h))
                        fw.geometry(f"{w}x{h}+{x}+{y}")
                    # 手柄几何必须只压在"自己底色所属的那块区域"上: 边条/角块只要多伸几像素,
                    # 就会在相邻区域上露出一个异色方块(左上角压住工具栏左缘、右下角压住滚动条槽底,
                    # 是浅色画布上最显眼的两处) —— 所以左缘条从工具栏下沿才开始, 底边条到滚动条左缘就停
                    try: sbw = int(rsv.winfo_reqwidth()) if rsv is not None else 17
                    except Exception: sbw = 17
                    try: barh = int(reader_state.get('bar_h') or reader_bar.winfo_reqheight())
                    except Exception: barh = 26
                    specs = (("n", "size_ns", dict(x=1, y=1, relwidth=1, width=-2, height=4)),
                             ("s", "size_ns", dict(x=1, rely=1.0, y=-5, relwidth=1, width=-(2 + sbw), height=4)),
                             ("w", "size_we", dict(x=1, y=barh + 1, relheight=1, height=-(barh + 2), width=4)),
                             ("e_bar", "size_we", dict(relx=1.0, x=-5, y=1, height=barh, width=4)),
                             ("e", "size_we", dict(relx=1.0, x=-5, y=barh + 1, relheight=1, height=-(barh + 2), width=4)),
                             ("nw", "size_nw_se", dict(x=1, y=1, width=6, height=6)),
                             ("ne", "size_ne_sw", dict(relx=1.0, x=-7, y=1, width=6, height=6)),
                             ("sw", "size_ne_sw", dict(x=1, rely=1.0, y=-7, width=6, height=6)),
                             ("se", "size_nw_se", dict(relx=1.0, rely=1.0, x=-7, y=-7, width=6, height=6)))
                    for mode, cursor, geo in specs:
                        # 手柄只当热区用: 底色必须跟随它压住的区域 —— 压工具栏/滚动条的用工具条灰,
                        # 压画布的取画布底色, 否则四角会露出一圈灰块(深色主题下则是亮块)
                        gbg = _reader_grip_bg(mode)
                        grip = tk.Frame(fw, bg=gbg, cursor=cursor, bd=0, highlightthickness=0)
                        grip.place(**geo)
                        grip.bind("<ButtonPress-1>", lambda e, m=mode: _start(e, m))
                        grip.bind("<B1-Motion>", _move)
                        grips.append((mode, grip))
                    fw._reader_grips = grips  # 交给_apply_reader_style在换主题时同步底色

                def _build_reader_float():
                    """构建无标题阅读浮窗: 先withdraw建好并渲染, 内容就绪后再由_reveal_reader_float显示"""
                    nonlocal reader_host, reader_float, reader_pane
                    fw = tk.Toplevel(win); fw.withdraw()
                    rw = int(self.win_size._states.get('reader_sash') or 0) if self.win_size else 0
                    rw = max(360, rw) if rw > 0 else max(360, int(win.winfo_width() * 0.45))
                    default = f"{rw}x{max(300, win.winfo_height())}+{win.winfo_rootx() + win.winfo_width() - 20}+{win.winfo_rooty()}"
                    hint_w = rw
                    hint_h = max(300, win.winfo_height())
                    if self.win_size:
                        rec = self.win_size.setup(fw, "reader_float", default)  # 应用上次记忆的位置/大小(不做级联偏移)
                        fw.bind('<Configure>', rec, add='+')  # 拖动/拉伸后防抖记录, 下次弹窗原位原尺寸
                        m = re.match(r"(\d+)x", self.win_size._states.get('reader_float') or '')
                        if m: hint_w = max(280, int(m.group(1)))  # 按记忆宽度渲染, 首帧就按最终宽度换行
                        mh = re.match(r"\d+x(\d+)", self.win_size._states.get('reader_float') or '')
                        if mh: hint_h = max(260, int(mh.group(1)))  # 高度也按记忆值: 图片规格按阅读窗高算, 首帧就按最终高度取图
                    fw.overrideredirect(True)
                    fw.configure(bg="#000000")
                    border = tk.Frame(fw, bg="#000000", bd=0, highlightthickness=0)
                    border.pack(fill="both", expand=True)
                    pane = tk.Frame(border, bg="#F0F0F0", bd=0, highlightthickness=0)
                    pane.pack(fill="both", expand=True, padx=1, pady=1)  # 1px黑边
                    reader_host, reader_float, reader_pane = fw, fw, pane
                    reader_state['pinned'] = bool(self._reader_settings.get('pinned', True))  # 弹出态: 未手动切换过则默认置顶, 取消过就保持取消(与停靠态共享同一记忆)
                    _build_reader_widgets(pane, True)
                    _install_reader_resize(fw)
                    _float_pin_set(fw, reader_state, "pinned", reader_state['pinned'], reader_pin_btn)
                    _reader_dock['float'] = fw  # 同步给外层层级逻辑(浮窗是预览函数局部变量, 外层看不到)
                    _reader_dock['float_pin'] = bool(reader_state['pinned'])
                    # 浮窗沿用主窗口的窗口逻辑: 不挂owner(有owner就不进任务栏), 显式登记任务栏/Alt+Tab条目
                    _win_set_taskbar(fw, topmost=reader_state['pinned'])
                    fw.bind("<Escape>", lambda e: _close_reader())
                    return hint_w, hint_h  # 外框尺寸, 首帧渲染宽度由_reader_inner_size换算

                def _reveal_reader_float():
                    """内容已渲染: 一次性显示浮窗(不再有空白首帧/尺寸跳变)"""
                    fw = reader_float
                    if fw is None or not fw.winfo_exists(): return
                    # 同停靠态: 先定位再显示, 避免首帧停在文件开头
                    try: _restore_reader_disp(_reader_target_disp())
                    except Exception: pass
                    fw.deiconify(); fw.lift()
                    reader_dock_state['busy'] = False  # 浮窗已显形: 让代码窗的补插继续
                    _fs = reader_dock_state.pop('after_show', None)  # 显形后才做的收尾(代码窗首屏/目录还原)
                    for _f in (_fs if isinstance(_fs, list) else ([_fs] if _fs else [])):
                        try: fw.after(30, _f)
                        except tk.TclError: pass
                    # 关键: 内嵌ruby窗口映射前都是1x1@(0,0), 只有完整update()才会跑Tk的idle几何回调把它们
                    # 定位到正文位置。用update()而非update_idletasks(): 它在paint事件之前先跑idle, 首帧即最终布局,
                    # 不会出现"ruby先在左上角闪一下再合并进正文"
                    try: fw.update_idletasks()
                    except tk.TclError: pass
                    # 首帧宽度即最终宽度, 回填render_w后150ms的<Configure>防抖不会再整篇重建一次
                    try:
                        if reader_cv is not None and reader_cv.winfo_width() > 100:
                            reader_state['render_w'] = reader_cv.winfo_width()
                    except Exception: pass
                    # Tk在首次映射overrideredirect窗口时会重建HWND(之前设置的样式全丢): 映射后再登记任务栏并重试
                    _t = bool(reader_state.get('pinned'))  # 置顶按共享记忆(取消过就保持不置顶)
                    def _taskbar_again(w=fw, t=_t):
                        """窗口重建后重新设置任务栏归属/置顶。"""
                        if not w.winfo_exists(): return
                        _win_set_taskbar(w, topmost=t)
                    _taskbar_again()
                    fw.after(120, _taskbar_again)
                    fw.after(300, _taskbar_again)
                    # "停靠→弹出"时整组会被系统连带激活(点击停靠窗即激活其owner链), 这是系统行为,
                    # 不做还原: 弹出的浮窗自身在最前, 已满足这次点击的预期

                def _reader_sash_index():
                    """返回阅读窗在 PanedWindow 中的窗格索引。"""
                    panes = [str(p) for p in pw.panes()]
                    try: return panes.index(str(reader_host)) - 1
                    except Exception: return None

                def _reader_sash_metrics():
                    """计算阅读区停靠分割线的安全位置; 布局未完成/空间不足返回None"""
                    idx = _reader_sash_index()
                    if idx is None or idx < 0: return None
                    w = pw.winfo_width()
                    if w <= 1: return None
                    panes = [str(p) for p in pw.panes()]
                    desired = reader_dock_state.get('desired_w') or 0
                    if desired <= 0:
                        desired = int(self.win_size._states.get('reader_sash') or 0) if self.win_size else 0
                    if desired <= 0: desired = int(_dock.get('w') or 0)
                    desired = max(280, desired)
                    left_w = 0
                    if len(panes) >= 3 and panes[0] != panes[idx]:
                        left_w = pw.nametowidget(panes[0]).winfo_width()
                    min_x = (left_w + 2 if left_w > 1 else 0) + 200  # 源码区至少保留200px 不被阅读区挤成0
                    max_x = w - 280 - 2                             # 阅读区至少保留280px
                    if max_x < min_x: return None
                    sash_x = max(min_x, min(max_x, w - desired - 2))
                    return idx, sash_x

                def _reader_width_now():
                    """返回阅读窗当前宽度。"""
                    idx = _reader_sash_index()
                    if idx is None or idx < 0: return None
                    panes = [str(p) for p in pw.panes()]
                    if len(panes) <= idx + 1: return None
                    return pw.nametowidget(panes[idx + 1]).winfo_width()

                def _restore_reader_sash(n=0):
                    """按期望宽度摆放阅读区分割线; 预览窗尚未完成布局时退避重试(否则按临时宽度算出的
                    绝对位置会一直留着, 窗口放大后源码区被阅读区覆盖)"""
                    _pf = _reader_prof
                    _t0 = time.perf_counter() if _pf else 0
                    try:
                        if reader_host is None: return  # 阅读区已销毁: 不再空转重试
                        m = _reader_sash_metrics()
                        if m is None:
                            if n < 40: win.after(50, lambda: _restore_reader_sash(n + 1))
                            return
                        idx, sash_x = m
                        pw.sash_place(idx, sash_x, 0)
                        _place_sash_cover()
                    except Exception: pass
                    finally:
                        if _pf: print(f'[prof] restore_sash n={n} {(time.perf_counter()-_t0)*1000:.0f}ms')

                def _enforce_reader_sash(tries=0):
                    """停靠后校验一次分割线位置: 布局正常时不做任何动作(每次sash_place都会让两栏整屏重排)"""
                    _pf = _reader_prof
                    _t0 = time.perf_counter() if _pf else 0
                    try:
                        if reader_host is None or reader_dock_state.get('drag'): return
                        desired = int(reader_dock_state.get('desired_w') or 0)
                        if desired <= 0:
                            reader_dock_state['mounting'] = False; return
                        rw = _reader_width_now()
                        if rw is None:
                            if tries < 6: win.after(80, lambda: _enforce_reader_sash(tries + 1))
                            else: reader_dock_state['mounting'] = False
                            return
                        if abs(rw - desired) > 8:
                            _restore_reader_sash()
                        else:
                            _place_sash_cover()
                        reader_dock_state['mounting'] = False
                    except Exception: pass
                    finally:
                        if _pf: print(f'[prof] enforce_sash tries={tries} {(time.perf_counter()-_t0)*1000:.0f}ms')

                def _guard_reader_sash(_e=None):
                    """窗口尺寸变化后校验停靠布局: 源码区/阅读区被压缩或阅读区偏离期望宽度时重新摆放
                    合并成一次延迟校正: 停靠瞬间/拖动分割线时会连续触发多次Configure"""
                    if reader_dock_state.get('drag') or reader_dock_state.get('mounting'): return
                    idx = _reader_sash_index()
                    if idx is None or idx < 0: return
                    try:
                        panes = [str(p) for p in pw.panes()]
                        if len(panes) <= idx + 1: return
                        src = pw.nametowidget(panes[idx]); rdr = pw.nametowidget(panes[idx + 1])
                        desired = int(reader_dock_state.get('desired_w') or 0)
                        src_w, rdr_w = src.winfo_width(), rdr.winfo_width()
                        if src_w >= 160 and rdr_w >= 280 and (desired <= 0 or abs(rdr_w - desired) <= 8): return
                        if reader_dock_state.get('guard_after') is not None: return
                        if _reader_prof: print(f'[prof] guard fires src={src_w} rdr={rdr_w} desired={desired}')
                        def _apply():
                            """拖动结束后恢复阅读窗 sash 位置。"""
                            reader_dock_state['guard_after'] = None
                            if reader_dock_state.get('drag'): return
                            _restore_reader_sash()
                        reader_dock_state['guard_after'] = win.after(80, _apply)
                    except Exception: pass


                def _save_reader_sash(_e=None):
                    """保存阅读窗 sash 位置。"""
                    idx = _reader_sash_index()
                    if idx is None: return
                    try:
                        w = max(280, pw.winfo_width() - pw.sash_coord(idx)[0])
                        self.win_size._states['reader_sash'] = str(w)
                        reader_dock_state['desired_w'] = w
                    except Exception: pass

                def _place_reader_dock(_e=None):
                    """贴合: 左缘贴预览窗可见右缘, 上/下与预览窗外框对齐(与主窗停靠共用偏差缓存)。
                    只做算术+geometry, 拖动/缩放预览窗时每帧只花几十微秒(与主窗停靠同手感)。
                    返回是否已算出并下发几何: False 表示预览窗还没映射(宽度=1), 调用方不能急着显示窗口"""
                    fw = reader_win
                    if fw is None or not fw.winfo_exists(): return False
                    if not win.winfo_exists(): return False
                    if reader_dock_state.get('drag'): return True  # 拖宽度时几何由拖拽方控制
                    if _reader_prof and _e is not None:
                        _dbg = reader_dock_state
                        _dbg['pc'] = _dbg.get('pc', 0) + 1
                        if _dbg['pc'] <= 3:
                            import traceback as _tb
                            print('[prof] place.trigger widget=%r type=%r stack:\n%s' % (
                                str(_e.widget), getattr(_e, 'type', None), ''.join(_tb.format_stack()[-5:])))
                    _pt0 = time.perf_counter()
                    try:
                        ww, wh = win.winfo_width(), win.winfo_height()
                        if ww <= 1 or wh <= 1: return False  # 预览窗尚未映射: 等Configure再来
                        if _preview_maxed(win):
                            # 预览窗最大化: 右侧没有可贴的空间 → 交给最大化监视自动弹出为浮窗
                            # (不再直接withdraw隐藏, 还原后自动回停靠)
                            _reader_max_watch()
                            return False
                        if (ww, wh) != (_dock_geo["w"], _dock_geo["h"]):
                            _refresh_dock_geo(win)
                        x = win.winfo_rootx() + ww
                        y = win.winfo_rooty() + _dock_geo["tp"]
                        h = max(220, wh + _dock_geo["bh"])
                        dw = max(280, int(reader_dock_state.get('desired_w') or 280))
                        # 这里只算位置: 层级由_apply_z_order统一维护(跟随回调动z序会和置顶按钮互相覆盖)
                        if (fw.winfo_rootx(), fw.winfo_rooty(), fw.winfo_width(), fw.winfo_height()) != (x, y, dw, h):
                            fw.geometry(f"{dw}x{h}+{x}+{y}")
                        reader_dock_state['target_geo'] = (x, y, dw, h)  # 供_show校验几何是否真的落地
                        if _reader_prof:
                            print(f'[prof]         place.calc {time.perf_counter()-_pt0:+.0f}ms '
                                  f'geo={dw}x{h}+{x}+{y} '
                                  f'cur={(fw.winfo_rootx(), fw.winfo_rooty(), fw.winfo_width(), fw.winfo_height())} '
                                  f'abs={time.perf_counter()*1e3:.0f}')
                        return True
                    except Exception:
                        return False

                def _install_reader_dock_resize(fw):
                    """停靠阅读窗只留右缘4px可拖(调宽度); 高度/位置完全跟随预览窗"""
                    st = {"on": False, "x": 0, "w": 0}
                    try: barh = int(reader_state.get('bar_h') or reader_bar.winfo_reqheight())
                    except Exception: barh = 26
                    # 右缘分两段: 工具栏段用工具条底色, 画布段用画布底色(深色主题下不会留下一条亮边)
                    grip_bar = tk.Frame(fw, bg=_reader_grip_bg('e_bar'), cursor="size_we", bd=0, highlightthickness=0)
                    grip_bar.place(relx=1.0, x=-4, y=1, width=4, height=barh)
                    grip = tk.Frame(fw, bg=_reader_grip_bg('e'), cursor="size_we", bd=0, highlightthickness=0)
                    grip.place(relx=1.0, x=-4, y=barh + 1, width=4, relheight=1.0, height=-(barh + 2))
                    grip_bar.lift(); grip.lift()
                    fw._reader_grips = [('e_bar', grip_bar), ('e', grip)]  # 交给_sync_reader_grips换主题时刷新
                    def _sync_reserved(w):
                        # 主窗停靠时让位宽度 = 阅读窗宽度: 拖动中即时更新, 主窗跟着右移不重叠
                        """拖动中同步主窗让位宽度等于阅读窗宽度。"""
                        if _dock.get('on') and _dock.get('reserved_for') == str(win):
                            _dock['reserved'] = max(0, int(w))
                    def _press(e):
                        """记录拖动开始状态与宽度。"""
                        st.update(on=True, x=e.x_root, w=fw.winfo_width())
                        reader_dock_state['drag'] = True
                    def _move(e):
                        """拖动调整阅读窗宽度(最小 280)。"""
                        if not st["on"] or not fw.winfo_exists(): return
                        nw = max(280, st["w"] + e.x_root - st["x"])
                        if nw == fw.winfo_width(): return
                        reader_dock_state['desired_w'] = nw
                        fw.geometry(f"{nw}x{fw.winfo_height()}+{fw.winfo_rootx()}+{fw.winfo_rooty()}")
                        _sync_reserved(nw)
                        if _dock.get('on'): _place_docked()
                    def _release(e):
                        """结束宽度拖动并清除拖动标志。"""
                        if not st["on"]: return
                        st["on"] = False
                        reader_dock_state['drag'] = False
                        w = max(280, int(reader_dock_state.get('desired_w') or 0))
                        if self.win_size: self.win_size._states['reader_sash'] = str(w)
                        _sync_reserved(w)
                        _place_docked()  # 主窗停靠时跟着右移: 不留缝不重叠
                    grip.bind("<ButtonPress-1>", _press)
                    grip.bind("<B1-Motion>", _move)
                    grip.bind("<ButtonRelease-1>", _release)
                    grip_bar.bind("<ButtonPress-1>", _press)
                    grip_bar.bind("<B1-Motion>", _move)
                    grip_bar.bind("<ButtonRelease-1>", _release)

                def _build_reader_dock():
                    """构建停靠阅读区: 与主窗停靠同款的无标题贴合窗口(贴预览窗右缘, 并列不重叠),
                    不占预览窗面积; 宽度取主窗停靠时的宽度, 内容渲染完成后再由_mount_reader_dock显示"""
                    nonlocal reader_host, reader_float, reader_pane, reader_win
                    reader_dock_state['dock_w'] = int(_dock.get('w') or 0) if _dock.get('on') else 0
                    expand_w = reader_dock_state['dock_w'] or (int(self.win_size._states.get('reader_sash') or 0) if self.win_size else 0)
                    desired_w = max(280, int(expand_w or 280))
                    reader_dock_state['desired_w'] = desired_w
                    _reader_dock['active'] = True  # 从此刻起主窗不得再停靠到同一右缘(否则两窗完全重叠)
                    _suspend_main_dock()  # 宽度算好后再让主窗右移(仅平移, 不切形态/不重建窗口)
                    fw = tk.Toplevel(win)
                    fw.withdraw()  # 先隐藏建好: 内容就绪再显示, 避免空白闪一帧
                    fw.overrideredirect(True)
                    fw.configure(bg="#8C8C8C")  # 1px边框: 贴靠时与其他窗口边界可辨
                    border = tk.Frame(fw, bg="#8C8C8C", bd=0, highlightthickness=0)
                    border.pack(fill="both", expand=True)
                    pane = tk.Frame(border, bg="#F0F0F0", bd=0, highlightthickness=0)
                    pane.pack(fill="both", expand=True, padx=(0, 1), pady=(1, 1))  # 左缘紧贴预览窗: 不留边框
                    reader_host, reader_float, reader_pane, reader_win = pane, None, pane, fw
                    _reader_dock['win'] = fw  # 同步给外层贴合/置顶逻辑(reader_win 是本函数局部变量)
                    _reader_dock['owner'] = win  # 它贴靠的预览窗: 外层整组置顶时要按这个窗口重挂owner
                    reader_dock_state['owner'] = win  # 记录所有者窗口: 置顶切换/层级重挂都要用到
                    reader_state['pinned'] = bool(self._reader_settings.get('pinned'))  # 停靠态: 置顶按记忆按钮(与浮窗默认置顶分开)
                    _build_reader_widgets(pane, False)
                    _install_reader_dock_resize(fw)
                    # 停靠态"整组置顶": 阅读区与隔壁代码区(预览窗/主窗)一起置顶, 否则只有阅读区在最前、代码区被别的窗口盖住
                    _grp = _grp_top()
                    _win_set_owner(fw, win, topmost=_grp)
                    _win_set_topmost(win, _grp)
                    fw.bind("<Escape>", lambda e: _close_reader())
                    # 全透明提前映射: overrideredirect 窗口首次映射要重建 HWND 并重新走一遍 WM 尺寸协商,
                    # 实测 deiconify 到"真实高度生效"要 300~500ms。这段若落在内容就绪之后, 首屏可见时间
                    # 就被白白拖长(内容早就画好了, 窗口还是 1x1)。放到这里: 窗口在全透明(alpha=0)状态下
                    # 提前映射并按预览窗右缘定位, 这段开销落在排版期间(不可见), 就绪时只剩 alpha 0->1
                    try:
                        fw.attributes('-alpha', 0.0)
                        _place_reader_dock()
                        fw.deiconify()
                    except Exception: pass

                def _mount_reader_dock(_tries=0):
                    """内容已渲染: 一次性贴合到预览窗右缘并显示(首帧即最终布局, 无分步重排)"""
                    fw = reader_win
                    if fw is None or not fw.winfo_exists(): return
                    _mt = [time.perf_counter()]
                    def _mm(tag):
                        """输出挂载阶段性能日志。"""
                        if _reader_prof:
                            _now = time.perf_counter()
                            print(f'[prof]       mount.{tag} +{(_now-_mt[0])*1000:.0f}ms abs={_now*1000:.0f}')
                            _mt[0] = _now
                    _mm('enter n=%d' % _tries)
                    reader_dock_state['mounting'] = False
                    # 预览窗几何必须"连续两次一致"才贴合: 打开预览窗时窗口先按默认尺寸映射, 随后才被记忆几何撑开。
                    # 早一拍贴合会把阅读窗按中间尺寸显形, 表现为"先缩着, 再延伸到对应位置"
                    try:
                        _maxed = _preview_maxed(win)
                    except Exception:
                        _maxed = True
                    if not _maxed:
                        try:
                            _probe = (win.winfo_width(), win.winfo_height(), win.winfo_rootx(), win.winfo_rooty())
                        except tk.TclError:
                            return
                        _prev = reader_dock_state.get('mount_probe')
                        reader_dock_state['mount_probe'] = _probe
                        # 只比宽高: _show_reader 的等待循环只记 (w,h), 若按四元组整体比较,
                        # 首次进入必然"不一致"多等一拍(主线程繁忙时这一拍实测可拖到 500ms+)
                        _prev_wh = _prev[:2] if _prev else None
                        if _probe[0] <= 1 or _probe[1] <= 1 or _probe[:2] != _prev_wh:
                            if _reader_prof:
                                print(f'[prof]       mount.probe n={_tries} {_probe} prev={_prev} abs={time.perf_counter()*1e3:.0f}')
                            if _tries < 40:
                                try: fw.after(16, lambda: _mount_reader_dock(_tries + 1))
                                except tk.TclError: pass
                            return
                    _ok = _place_reader_dock()
                    _mm('place')
                    if not _ok:
                        # 预览窗还没映射(宽度=1)时算不出贴合位置: 现在显示只会停在映射初始位置
                        # (表现为"远处一个x/替换栏上冒出奇怪字符"), 等预览窗映射后再挂
                        try: _maxed = _preview_maxed(win)
                        except Exception: _maxed = True
                        if _maxed: return  # 最大化: 交给 _reader_max_watch 切成浮窗, 不在错误位置显示
                        if _tries < 40:
                            try: fw.after(30, lambda: _mount_reader_dock(_tries + 1))
                            except tk.TclError: pass
                        return
                    # 先定位到目标位置再显示: 否则deiconify那一帧在文件开头, 随后after_idle再滚过去(肉眼可见地"先跳到开头")
                    try: _restore_reader_disp(_reader_target_disp())
                    except Exception: pass
                    _mm('restore_disp')
                    # 全透明上屏再显形: 首次映射overrideredirect窗口会重建HWND(owner/置顶位全丢),
                    # 层级修正(SetWindowPos)又会作废Tk待生效的几何请求 -> 首帧可能停在映射初始位置,
                    # 看起来就是"远处残留一个x/替换栏上出现奇怪字符"的闪烁。中间帧全部不可见, 显形即最终布局
                    # Tk首次映射overrideredirect窗口会重建HWND, 建窗时挂的owner(以及WS_EX_TOPMOST)全部丢失:
                    # 丢了owner的WS_POPUP不再跟随预览窗的z序组, 停靠后会被其他窗口压住(表现为"显示了程序主窗口")
                    def _tuck_dock_layer(w=fw):
                        """把停靠阅读区插回"紧贴预览窗正上方"这一层(幂等, 整组置顶时不压层)。
                        映射/激活时Windows会把owner子窗顶到普通带最前: 预览窗上面若还压着别的窗口,
                        阅读区就浮在那些窗口上面 —— 看着像"没和代码窗连成整体"。
                        只插一层: 预览窗上面是什么窗口, 阅读区就排在它下面, 与整组一起被压住/浮起。
                        停靠只是把阅读区贴到预览窗右侧的布局动作, 不该把整组越过别的窗口提到最前"""
                        try:
                            if w is None or not w.winfo_exists() or _grp_top(): return
                            _ow = reader_dock_state.get('owner') or win
                            if _ow is None or not _ow.winfo_exists(): return
                            _win_raise_above(w, _ow)
                        except Exception: pass

                    def _relayer(w=fw):
                        """把阅读浮窗重新提层到正确层级。"""
                        if w is None or not w.winfo_exists(): return
                        # 置顶态每次重试时现取: 这120/300ms内可能刚点了置顶按钮, 用建窗时的快照会把它覆盖回旧值
                        t = _grp_top()
                        _win_set_owner(w, reader_dock_state.get('owner') or win, topmost=t)
                        _win_square_corners(w)  # 压成直角(Win10本就无圆角, 见_win_square_corners)
                        # 整组置顶: 隔壁代码区(预览窗)同步同一个置顶态, 否则只有阅读区在最前
                        try:
                            _ow = reader_dock_state.get('owner') or win
                            if _ow is not None and _ow.winfo_exists(): _win_set_topmost(_ow, t)
                        except Exception: pass
                        _tuck_dock_layer(w)  # 只做紧贴锚定: 停靠不改变整组与其他窗口的先后
                        # 层级调整(SetWindowPos)会把Tk待生效的几何请求作废: 必须在层级操作之后重发一次定位,
                        # 否则首帧挂载时窗口会停在映射初始位置(0,0), 直到预览窗下一次Configure(拖动)才归位
                        _place_reader_dock()
                    try: fw.attributes('-alpha', 0.0)
                    except Exception: pass
                    if _reader_prof:
                        def _dbg_cfg(e, _w=fw):
                            """打印浮窗 Configure 调试信息。"""
                            if e.widget is _w:
                                print(f'[prof] fw.cfg {e.width}x{e.height}+{e.x}+{e.y} abs={time.perf_counter()*1e3:.0f}')
                        try: fw.bind('<Configure>', _dbg_cfg, add='+')
                        except Exception: pass
                    if os.environ.get('IDLEPROBE'):
                        _ti = time.perf_counter()
                        try: fw.update_idletasks()
                        except tk.TclError: pass
                        print(f'[idle] pre-deiconify {((time.perf_counter()-_ti)*1000):.0f}ms', flush=True)
                    try:
                        fw.deiconify()
                    except tk.TclError: pass
                    _mm('deiconify')
                    if os.environ.get('IDLEPROBE'):
                        _c = []
                        for _ in range(3):
                            _ti = time.perf_counter()
                            try: fw.update_idletasks()
                            except tk.TclError: pass
                            _c.append(round((time.perf_counter()-_ti)*1000))
                        print(f'[idle] post-deiconify chunks={_c}', flush=True)
                    # 映射后立刻跑一趟 idle: 窗口本身的 Configure 只需几毫秒, 但内层 frame/canvas 的尺寸传播
                    # 全靠 idle 几何回调。此刻全局 idle 队列里还排着代码窗全文插入后的 Text 重排,
                    # 两者同队串行 —— 实测画布高度落地被压到 330ms 之后, 显形就白等这 330ms。
                    # 放在这里(内容已画好、窗口 alpha=0 不可见): 代价只是把本来就要做的 idle 工作提前,
                    # 不额外增加总耗时, 却让"窗口尺寸 + 画布尺寸"在同一个 tick 内一起落地
                    if os.environ.get('SETTLE_IDLE') != '0':
                        _ti = time.perf_counter()
                        try: fw.update_idletasks()
                        except tk.TclError: pass
                        if _reader_prof: print(f'[prof]       settle.idle {((time.perf_counter()-_ti)*1000):.0f}ms abs={time.perf_counter()*1e3:.0f}')

                    def _settle(w=fw):
                        """映射后的收尾交给事件循环: 首次映射要铺首屏+定位内嵌ruby子窗(实测~800ms),
                        同步 update_idletasks 会把这整段占住主线程, 期间代码窗的分批补插全部停摆。
                        此刻窗口 alpha=0 不可见, 让 Tk 在正常事件循环里画完, 再一次显形即最终布局"""
                        if w is None or not w.winfo_exists(): return
                        _mm('map-paint')
                        if _reader_prof:
                            try:
                                print(f'[prof] settle-geo fww={w.winfo_width()} '
                                      f'cvw={reader_cv.winfo_width() if reader_cv is not None else 0} '
                                      f'sbw={cview.scrollbar.winfo_width() if cview is not None and cview.scrollbar else 0}')
                            except Exception: pass
                        # 首帧宽度即最终宽度: 记下真实宽度, 挂载后的<Configure>防抖就不会再把整篇重建一次
                        try:
                            if reader_cv is not None and reader_cv.winfo_width() > 100:
                                reader_state['render_w'] = reader_cv.winfo_width()
                        except Exception: pass
                        # 停靠落位只做"紧贴预览窗正上方"的锚定, 不再把整组提到普通带最前:
                        # 停靠动作本身不该改变这一组与其他窗口的先后, 否则停靠后整组就压到了别的窗口上面
                        _relayer()
                        _mm('relayer')

                        _show_st = {'ready': 0, 'geo': 0, 'busy': False, 'cv_id': None}

                        def _show_once(w=w):
                            """显形: 几何/层级已在上一轮 idle 里落地, 这里只切 alpha。
                            不再同步 update_idletasks: 它会把全局 idle 队列一次性跑完(代码窗首帧铺排也被拖进来,
                            实测单次阻塞1.5s), 而窗口此刻还不可见, 没有任何需要抢跑的理由"""
                            if w is None or not w.winfo_exists(): return
                            # 首屏没画完就不显形: 显形那一刻画布还是空的, 表现为"空白窗格再慢慢长字";
                            # 窗口全程 alpha=0 不可见, 多等几拍没有任何视觉代价。
                            # 两个重试各自计数: 首屏就绪与几何落地互不占用对方的预算
                            if _show_st['ready'] < 40:
                                _ready = False
                                try:
                                    _ready = (reader_cv is not None and reader_cv.winfo_exists()
                                              and reader_cv.winfo_height() > 1 and cview is not None
                                              and bool(cview._drawn))
                                except tk.TclError:
                                    _ready = False
                                if _reader_prof:
                                    try:
                                        print(f'[prof]       show.ready n={_show_st["ready"]} cvh={reader_cv.winfo_height() if reader_cv is not None else -1} '
                                              f'cvmap={reader_cv.winfo_ismapped() if reader_cv is not None else -1} '
                                              f'fmap={w.winfo_ismapped()} drawn={bool(cview is not None and cview._drawn)} abs={time.perf_counter()*1e3:.0f}')
                                    except Exception:
                                        pass
                                if not _ready:
                                    _show_st['ready'] += 1
                                    try: w.after(8, _show)
                                    except tk.TclError: pass
                                    return
                            # 几何没真正落地就不显形: 首次映射 overrideredirect 会重建 HWND 并把待生效的 geometry
                            # 请求作废, 此刻切 alpha=1 就会"先按小尺寸显形, 再由系统撑到目标位置"。
                            # 窗口全程不可见, 多等几拍重发几何没有任何视觉代价
                            _tg = reader_dock_state.get('target_geo')
                            if _tg is not None and _show_st['geo'] < 12:
                                try:
                                    _cur = (w.winfo_rootx(), w.winfo_rooty(), w.winfo_width(), w.winfo_height())
                                except tk.TclError:
                                    return
                                if _cur != _tg and _place_reader_dock():
                                    _show_st['geo'] += 1
                                    try: w.after(8, _show)
                                    except tk.TclError: pass
                                    return
                            _land_fn = reader_dock_state.get('land')
                            if _land_fn is not None:
                                reader_dock_state['land'] = None
                                try: _land_fn()  # 显形前把滚动位置/选区就位: 首帧即最终版面
                                except Exception: pass
                            # 显形前最后一次层级落位: 映射/激活后owner子窗可能又被顶到普通带最前,
                            # 此刻 alpha 仍是 0, 纠偏完全不可见; 显形后只剩 +120/+300ms 的兜底重试
                            _tuck_dock_layer(w)
                            try: w.attributes('-alpha', 1.0)
                            except Exception: pass
                            # 弹出→停靠(点击切换按钮): 前台本该交给被点击的阅读窗, 但停靠窗是预览窗的
                            # owner子窗, 销毁浮窗后系统把前台交给了别的窗口 —— 结果"停靠后阅读窗不在激活窗口之上"。
                            # 显形后再激活一次(alpha已=1, 不会看到透明窗闪): 系统连带激活owner, 整组接手前台
                            if reader_dock_state.pop('raise_group_on_show', False):
                                try:
                                    _ow2 = reader_dock_state.get('owner') or win
                                    _cw2 = cw if (_dock.get('on') and _dock.get('win') is _ow2) else None
                                    _win_raise_group(_ow2, _cw2, w)  # 阅读区放最后: 组内它始终压在主窗之上
                                    _win_activate(w)
                                    _apply_z_order('reader')
                                except Exception: pass
                            reader_dock_state['busy'] = False  # 首屏已可见: 让代码窗的补插继续
                            _fs = reader_dock_state.pop('after_show', None)  # 显形后才做的收尾(代码窗首屏/目录还原)
                            for _f in (_fs if isinstance(_fs, list) else ([_fs] if _fs else [])):
                                try: w.after(30, _f)
                                except tk.TclError: pass
                            try:
                                if _show_st.get('cv_id') is not None and reader_cv is not None:
                                    reader_cv.unbind('<Configure>', _show_st['cv_id'])
                                    _show_st['cv_id'] = None
                            except Exception: pass
                            _mm('show')
                            w.after(120, _relayer)  # 与主窗停靠同款: 三次重试确保owner/topmost稳定
                            w.after(300, _relayer)
                            if _dock.get('on'): _place_docked()  # 主窗停靠时跟随阅读窗右缘

                        def _show(w=w):
                            """显形入口: 画布自身的Configure是窗口事件(Tk按优先级先派发窗口事件),
                            在代码窗补插造成的消息洪峰里也能立刻触发; 定时器轮询只作兜底。
                            重入保护: 事件与定时器可能在同一轮里都进来"""
                            if _show_st.get('busy'): return
                            _show_st['busy'] = True
                            try: _show_once(w)
                            finally: _show_st['busy'] = False
                        try:
                            _show_st['cv_id'] = reader_cv.bind('<Configure>', lambda e: _show(), add='+')
                        except Exception: pass
                        try: w.after(16, _show)
                        except tk.TclError: pass
                    try: fw.after(1, _settle)
                    except tk.TclError: pass
                    if not reader_dock_state.get('follow_bound'):
                        reader_dock_state['follow_bound'] = True
                        # 跟随预览窗移动/缩放: 每帧只做算术, 与主窗停靠同一套即时贴合
                        reader_dock_state['follow_ids'] = [(seq, win.bind(seq, _on_reader_follow, add='+'))
                                                           for seq in ('<Configure>', '<Map>')]
                    if not reader_dock_state.get('layer_bound'):
                        reader_dock_state['layer_bound'] = True
                        # 点阅读窗工具栏(Label)不会触发系统激活, 显式激活保证键盘焦点留在阅读区(翻页键有效);
                        # 层级/置顶位一律不动: 由系统正常前置, 只受置顶按钮控制。
                        # 这里必须传事件源控件: 点"弹出"时不能把代码窗整组提上来(见_raise_reader_group)
                        reader_dock_state['layer_ids'] = [(seq, fw.bind(seq, lambda e: _raise_reader_group(e.widget), add='+'))
                                                          for seq in ('<Button-1>',)]

                def _on_reader_follow(_e=None):
                    """预览窗几何变化 → 重新贴合阅读窗。
                    两个必要动作:
                    1) 过滤事件源: Tk 把 <Configure>/<Map> 绑在 Toplevel 上时, 该窗口内所有子控件的同名事件
                       也会投递到这条绑定(Toplevel 路径是每个子控件 bindtags 的一环)。首屏布局阶段子控件
                       密集产生 Configure/Map, 不过滤会让贴合被调用数百次, 把 Tk 事件队列灌满 ——
                       后续 after 定时器(含首屏显形)实测被挤到 700ms 之后。
                    2) 合并连续事件: 同一轮事件派发里只算一次几何, 拖动时仍是每帧一次(手感不变)"""
                    if _e is not None and _e.widget is not win:
                        return
                    if reader_dock_state.get('follow_pending'):
                        return
                    reader_dock_state['follow_pending'] = True
                    def _run():
                        """执行跟随停靠的延迟任务。"""
                        reader_dock_state['follow_pending'] = False
                        _place_reader_dock()
                    try: win.after_idle(_run)
                    except tk.TclError: reader_dock_state['follow_pending'] = False

                def _raise_reader_group(src=None):
                    """停靠阅读窗: 激活自身(键盘焦点留在阅读区, 上下/翻页键才有效);
                    自身点亮置顶时提到置顶层最前(点亮即提级的自然延伸)。
                    未点亮时也要把整组(预览窗+主窗+阅读区)一起提到普通带最前:
                    阅读区是owner子窗, 系统激活它只让自己到最前, 预览窗仍留在别的窗口之下"""
                    fw = reader_win
                    if fw is None or not fw.winfo_exists(): return
                    # 点"弹出"按钮不搬层级: 弹出后代码区就不再和阅读窗成组, 此刻把整组提上来
                    # 等于"弹出顺手把代码窗也提到最前" —— 只该有弹出的窗口本身提前
                    if src is reader_layout_btn: return
                    _ow = reader_dock_state.get('owner') or win
                    # 只带上确实挂在同一预览窗下的停靠主窗: 挂别组的一起搬会把它从自己的组里拽出来
                    _cw = cw if (_dock.get('on') and _dock.get('win') is _ow) else None
                    _win_raise_group(_ow, _cw, fw)  # 阅读区放最后: 组内它始终压在主窗之上
                    _win_activate(fw)
                    _apply_z_order('reader')

                def _raise_reader_float(src=None):
                    """浮窗阅读窗: 点击工具栏子控件(Label)不会触发系统激活, 显式激活保证键盘焦点在阅读区;
                    自身点亮置顶时提到置顶层最前。
                    点"停靠"按钮时不激活: 那一击之后这个浮窗就被销毁重建为停靠形态, 激活只会闪一下"""
                    fw = reader_float
                    if fw is None or not fw.winfo_exists(): return
                    if src is reader_layout_btn: return
                    _win_activate(fw)
                    _apply_z_order('reader')

                def _destroy_reader_host():
                    """销毁阅读窗宿主及其全部子控件。"""
                    nonlocal reader_host, reader_float, reader_pane, reader_bar, reader_cv, cview, rsv, reader_win
                    nonlocal reader_theme_btn, reader_font_btn, reader_layout_btn, reader_pin_btn, reader_close_btn
                    nonlocal reader_page_btn, reader_page_label, reader_type_btn
                    if cview is not None:
                        view_scroll['reader_disp'] = _reader_top_disp()
                        view_scroll['source_off'] = _source_top_off()  # 记住当时的源码视图: 关闭期间源码被滚动则记忆作废
                        view_sel['reader'] = _reader_sel_disp()
                        _clear_reader_images(relayout=False)  # 马上要销毁画布: 不用再整篇重排一遍
                    old, fl, dw_ = reader_host, reader_float, reader_win
                    seen = set()
                    for _w in (fl, dw_, old):
                        if _w is not None and id(_w) not in seen:
                            seen.add(id(_w)); _cancel_pending_afters(_w)
                    for seq, fid in reader_dock_state.get('follow_ids') or []:
                        try: win.unbind(seq, fid)
                        except Exception: pass
                    for seq, fid in reader_dock_state.get('max_ids') or []:
                        try: win.unbind(seq, fid)
                        except Exception: pass
                    for seq, fid in reader_dock_state.get('layer_ids') or []:
                        try: dw_ and dw_.unbind(seq, fid)
                        except Exception: pass
                    if reader_dock_state.get('layout_after') is not None:
                        try: win.after_cancel(reader_dock_state['layout_after'])
                        except tk.TclError: pass
                        reader_dock_state['layout_after'] = None
                    reader_dock_state.update({'follow_bound': False, 'follow_ids': [],
                                              'max_bound': False, 'max_ids': [],
                                              'layer_bound': False, 'layer_ids': [], 'hidden': False})
                    if reader_resize['after'] is not None:
                        try: win.after_cancel(reader_resize['after'])
                        except tk.TclError: pass
                        reader_resize['after'] = None
                    reader_dock_state['mounting'] = False
                    reader_dock_state['land'] = None
                    reader_dock_state['await_content'] = False
                    reader_host = reader_float = reader_pane = reader_bar = reader_cv = rsv = None
                    cview = None
                    reader_win = None
                    _reader_dock['win'] = None  # 同步清除: 外层贴合/置顶逻辑不再引用已销毁的阅读窗
                    _reader_dock['owner'] = None
                    _reader_dock['float'] = None
                    _reader_dock['float_pin'] = False
                    reader_dock_state.pop('owner', None)
                    reader_theme_btn = reader_font_btn = reader_layout_btn = reader_pin_btn = reader_close_btn = None
                    reader_page_btn = reader_page_label = reader_type_btn = None
                    _reader_popup_close()  # 阅读窗销毁时连带关掉还开着的下拉/面板
                    if fl is not None:
                        try: fl.destroy()
                        except tk.TclError: pass
                    elif dw_ is not None:
                        try: dw_.destroy()
                        except tk.TclError: pass
                    elif old is not None:
                        try: old.destroy()
                        except tk.TclError: pass
                    _reader_dock['active'] = False  # 阅读窗已销毁: 主窗恢复可停靠(且可回贴)
                    _resume_main_dock()

                def _reader_max_watch(_e=None):
                    """预览窗最大化 ↔ 还原: 阅读窗在 停靠/浮窗 之间自动切换。
                    最大化时预览窗右侧没有可贴空间 → 弹出为浮窗; 还原后自动回停靠。
                    记忆里的layout偏好不改写, 当前形态由 _show_reader 按最大化状态推导"""
                    if not reader_mode_var.get(): return
                    if reader_host is None or reader_dock_state.get('layout_after') is not None: return
                    try:
                        if not win.winfo_exists(): return
                        maxed = _preview_maxed(win)
                    except Exception: return
                    want_dock = self._reader_settings.get('layout') == 'docked' and not maxed
                    if want_dock == (reader_win is not None): return
                    def _do():
                        """布局调度回调: 重建阅读窗。"""
                        reader_dock_state['layout_after'] = None
                        if not reader_mode_var.get(): return
                        _show_reader()
                    reader_dock_state['layout_after'] = win.after(60, _do)

                def _show_reader(_wait=0):
                    """构建并显示阅读窗(可带等待轮询)。"""
                    if _closing['on'] or not cw.winfo_exists(): return
                    _pf = os.environ.get('READER_PROF')
                    _t0 = time.perf_counter()
                    def _mark(tag):
                        """输出阅读窗构建阶段耗时日志。"""
                        if _pf: print(f'[prof] {tag} +{(time.perf_counter()-_t0)*1000:.0f}ms')
                    if not reader_mode_var.get():
                        reader_dock_state['busy'] = False
                        reader_dock_state.pop('layout_switch', None)  # 切换标记一次性: 阅读窗关着时不残留
                        _destroy_reader_host(); _mark('destroy')
                        # 阅读窗关闭: 停靠期整组置顶留下的置顶位一并收回, 预览窗只按自己的按钮决定层级
                        _apply_top_pair()
                        return
                    if os.environ.get('IDLEPROBE'):
                        _ti = time.perf_counter()
                        try: win.update_idletasks()
                        except tk.TclError: pass
                        print(f'[idle] pre-build {(time.perf_counter()-_ti)*1000:.0f}ms', flush=True)
                    # 正文还没交过来时先不建窗: 此刻 Text 是空的, 建出来只会是一屏空白,
                    # 而正文一到位就通过 content_override 直接渲染(见 load_content_to_text)
                    if reader_dock_state.get('await_content') and _wait < 40:
                        if os.environ.get('FILLDBG'): print(f'[wait] await_content _wait={_wait}', flush=True)
                        try: win.after(16, lambda: _show_reader(_wait + 1))
                        except tk.TclError: pass
                        return
                    if os.environ.get('FILLDBG'):
                        print(f'[wait] build _wait={_wait} '
                              f'ovr={len(reader_dock_state.get("content_override") or "")} '
                              f'txtlen={len(txt.get("1.0","end-1c"))}', flush=True)
                    # 停靠态的渲染高度取自预览窗实际高度: 预览窗尚未映射(高度=1)/几何还在跳变时先等它稳定。
                    # 否则按兜底高度(220)排出来的首屏只有小半屏, 映射后要再补画一次(实测 +206ms,
                    # 且看得到"先半屏再长满"); 与 _mount_reader_dock 用同一个 probe, 判定口径一致
                    if _wait < 40 and self._reader_settings.get('layout') == 'docked':
                        _probe = None
                        try:
                            if not _preview_maxed(win):
                                _probe = (win.winfo_width(), win.winfo_height())
                        except Exception:
                            _probe = None
                        if _probe is not None:
                            _prev = reader_dock_state.get('mount_probe')
                            reader_dock_state['mount_probe'] = _probe
                            if _probe[0] <= 1 or _probe[1] <= 1 or _probe != _prev:
                                try: win.after(16, lambda: _show_reader(_wait + 1))
                                except tk.TclError: pass
                                return
                    # 侧边栏先于阅读窗显形: 左侧目录树还没真正映射上屏时先让出一拍。
                    # 阅读窗渲染只泵 idle 不处理窗口事件, 一旦开始就把 PanedWindow 的窗格布局与宽度传播
                    # 压到渲染之后 —— 实测左侧目录栏要拖到~900ms 才可见(而代码窗模式~200ms)。
                    # 判据用"目录树已 mapped"而非 left 宽度: left 先拿到宽度, 但宽度传到内层 treeview
                    # 还需几轮 idle, 用 left 宽度会过早放行, 目录树仍被渲染截断。与阅读窗浮窗/停靠无关。
                    if _wait < 40:
                        try:
                            _ttree = toc.get("tree")
                            if (toc.get("mode") == "docked" and _ttree is not None
                                    and _ttree.winfo_exists() and not _ttree.winfo_ismapped()):
                                try: win.after(16, lambda: _show_reader(_wait + 1))
                                except tk.TclError: pass
                                return
                        except tk.TclError:
                            pass
                    # 目标形态先算出来: 下面的层级处理与重建都要用(最大化时右侧无可贴空间 → 浮窗)
                    docked = self._reader_settings.get('layout') == 'docked'
                    try:
                        if docked and _preview_maxed(win): docked = False
                    except Exception: pass
                    # 弹出→停靠(点击切换按钮): 前台理应交给切换后的阅读窗, 显形后补一次整组前置(见_show_once)。
                    # 自动重建(启动/切文件/最大化回贴)不设这个标记, 不能顺手把整组提到最前
                    if docked and reader_dock_state.pop('layout_switch', False) and reader_win is None:
                        reader_dock_state['raise_group_on_show'] = True
                    # 停靠→弹出不做层级还原: 点击停靠窗即被系统激活其owner链, 整组前置是系统行为,
                    # 弹出的浮窗自身在最前, 已满足这次点击的预期
                    _destroy_reader_host(); _mark('destroy')
                    # 首屏挂载期标记: 代码窗的分批补插要让路(见_fill), 否则那一批正文插入产生的
                    # 窗口消息洪峰会按优先级压住Tk定时器与阅读窗的Configure, 把显形拖到1s+
                    reader_dock_state['busy'] = True
                    # 兜底: 挂载路径异常(预览窗最大化/被销毁等)时不能把代码窗补插永久卡住
                    try: win.after(1500, lambda: reader_dock_state.update({'busy': False}))
                    except tk.TclError: pass
                    # 先建好容器并完成渲染, 再一次性显示/挂载: 避免"空白窗格→文字→分割线跳动"的闪烁
                    if docked:
                        _build_reader_dock(); _mark('build dock')
                        hint_w = int(reader_dock_state.get('desired_w') or 280)
                        # 高度按"最终贴合高度"算, 不能用 winfo_height(): 预览窗此刻可能还没映射(返回1),
                        # 按1渲染会让图片先按200px高解码, 贴合后150ms防抖再整篇重取图 —— 肉眼就是"先缩着再延伸"。
                        # 未映射时退回Tk请求几何(win_size已写入记忆尺寸), 与 _place_reader_dock 的 h 同源
                        hint_h = int(win.winfo_height() or 0)
                        if hint_h <= 1:
                            try: hint_h = int(win.geometry().split('x')[1].split('+')[0])
                            except Exception: hint_h = 0
                        hint_h = max(220, hint_h + _dock_geo["bh"])
                        floating = False
                    else:
                        hint_w, hint_h = _build_reader_float(); _mark('build float')
                        floating = True
                        # 弹出态阅读窗不再与代码窗成组: 把预览窗的置顶位收回它自己的按钮状态,
                        # 否则停靠期整组置顶留下的 WS_EX_TOPMOST 会一直挂着 —— 表现为"一弹出代码窗也浮到最前"
                        _apply_top_pair()
                    # 渲染宽度/高度必须是画布的真实内容尺寸(窗口宽扣掉滚动条/边距/按钮栏),
                    # 否则首帧按"估计宽度"排版, 映射后画布实际窄几像素 → 150ms 防抖再整篇重排一次(实测+560ms)
                    hint, hint_h2 = _reader_inner_size(hint_w, hint_h, floating)
                    _render_reader(reset_scroll=False, width_hint=hint, height_hint=hint_h2); _mark('render')
                    if reader_float is not None: _reveal_reader_float(); _mark('reveal')
                    elif reader_host is not None:
                        _mount_reader_dock(); _mark('mount')
                    if not reader_dock_state.get('max_bound'):
                        # 常驻监视预览窗最大化/还原: 最大化时阅读窗弹出为浮窗, 还原后自动回停靠
                        reader_dock_state['max_bound'] = True
                        reader_dock_state['max_ids'] = [(seq, win.bind(seq, _reader_max_watch, add='+'))
                                                         for seq in ('<Configure>', '<Map>')]
                    def _land():
                        """首帧落地后恢复选区与滚动位置。"""
                        if cview is None: return
                        if view_sel.get('reader'): _reader_set_sel(view_sel['reader'])
                        _restore_reader_disp(_reader_target_disp())
                        _mark('land')
                    # 显形前一刻执行(idle 队列优先级低于定时器, 单靠 after_idle 会被代码窗的
                    # 消息洪峰压到显形之后, 表现为"先按旧位置显形再跳一下")
                    reader_dock_state['land'] = _land
                    win.after_idle(_land)

                def _show_reader_async():
                    """控件事件回调里切换阅读窗时, 延后到本次事件派发结束再重建窗口。
                    在事件派发中销毁/重建 Toplevel, Tk 会把当前事件错派给新窗口同序号标签上的绑定
                    (实测: 点"停靠"按钮会被新停靠窗的 <Escape> 绑定收到 → 阅读窗被意外关闭)"""
                    try: win.after_idle(_show_reader)
                    except tk.TclError: pass

                def _set_reader_layout(mode):
                    """切换阅读窗布局(停靠/浮动)并重开。"""
                    self._reader_settings['layout'] = mode
                    # 这一击之后窗口会销毁重建、光标可能落到文件树上: 先作废 tkdnd 的按下状态,
                    # 否则"还按着左键移动"会被文件树当成拖拽起点(误导出到临时目录)
                    try: ftree.tk.call('set', '::tkdnd::_state', 'done')
                    except Exception: pass
                    if reader_mode_var.get():
                        # 点击切换按钮: 弹出→停靠时前台要交给切换后的阅读窗(见_show_reader里的raise_group_on_show)。
                        # 自动重建(启动/切文件/最大化回贴)不设这个标记, 不能顺手改动整组层级
                        reader_dock_state['layout_switch'] = True
                        _show_reader_async()

                def _toggle_reader_pin():
                    """切换阅读浮窗置顶状态并写回记忆。"""
                    if reader_float is not None:
                        # 弹出态: 切浮窗置顶, 并写回共享记忆(重开/切停靠都按这次选择, 不再被强制点亮)
                        on = not bool(reader_state.get('pinned'))
                        self._reader_settings['pinned'] = on
                        _float_pin_set(reader_float, reader_state, "pinned", on, reader_pin_btn)
                        _reader_dock['float_pin'] = on
                        _win_set_taskbar(reader_float, topmost=on)
                        _apply_z_order('reader')  # 点亮即提级/熄灭则把置顶主窗提回最前(不压浮窗)
                        return
                    on = not bool(self._reader_settings.get('pinned'))
                    self._reader_settings['pinned'] = on
                    if reader_win is not None:
                        _float_pin_set(reader_win, reader_state, "pinned", on, reader_pin_btn)
                        # 统一走整组置顶同步: 阅读区点亮即整组置顶; 主窗按钮仅在停靠形态下代表整组
                        _apply_top_pair()
                        if on: _win_activate(reader_win)  # 顺带拿到键盘焦点(翻页键可用)
                        _apply_z_order('reader')  # 点亮→提到置顶层最前; 熄灭→停靠形态下带内补回预览窗之上

                def _close_reader():
                    """关闭阅读窗并复位相关状态。"""
                    reader_mode_var.set(False)
                    _page_global_stop()  # 停掉全书页码后台统计(阅读窗即将销毁)
                    reader_dock_state['busy'] = False  # 阅读窗关闭: 代码窗补插立即恢复
                    reader_dock_state['content_override'] = None  # 直供正文只在首帧建窗那一次有效
                    _show_reader_async()

                def _toggle_reader_mode(defer=False):
                    """切换阅读窗开关(立即或异步)。"""
                    if defer: _show_reader_async()
                    else: _show_reader()

                pw.bind("<ButtonRelease-1>", _save_reader_sash, add="+")
                _apply_reader_style()
                # 2px浅灰sash保留原生可拖; 搜索行那一段用面板色覆盖 → 分割线从正文顶部开始, 不通高
                sash_cover = tk.Frame(body, width=2, bg=_pane_bg, bd=0, highlightthickness=0)
                reader_sash_cover = tk.Frame(body, width=2, bg=_pane_bg, bd=0, highlightthickness=0)
                def _place_sash_cover(_e=None):
                    """把 sash 遮挡条放到阅读窗分隔位置。"""
                    try:
                        if not (pw.winfo_exists() and sash_cover.winfo_exists() and txt.winfo_exists()): return
                        panes = [str(p) for p in pw.panes()]
                        if len(panes) < 2 or str(left) not in panes or not txt.winfo_ismapped():
                            sash_cover.place_forget(); return
                        x = pw.sash_coord(0)[0]
                        y = txt.winfo_rooty() - pw.winfo_rooty()
                        if x < 0 or y <= 0: return  # 尚未布局: 等下次Configure
                        sash_cover.place(in_=pw, x=x, y=0, width=2, height=y)
                        sash_cover.lift()
                        if reader_host is not None and reader_cv is not None and str(reader_host) in panes:
                            ridx = panes.index(str(reader_host)) - 1
                            rx = pw.sash_coord(ridx)[0]
                            ry = reader_cv.winfo_rooty() - pw.winfo_rooty()
                            if rx >= 0 and ry > 0:
                                reader_sash_cover.place(in_=pw, x=rx, y=0, width=2, height=ry)
                                reader_sash_cover.lift()
                            else: reader_sash_cover.place_forget()
                        else: reader_sash_cover.place_forget()
                    except (tk.TclError, ValueError):
                        try: reader_sash_cover.place_forget()
                        except Exception: pass
                for _w in (pw, right, txt, body, win):
                    _w.bind("<Configure>", _place_sash_cover, add="+")
                pw.bind("<B1-Motion>", _place_sash_cover, add="+")
                pw.bind("<ButtonRelease-1>", _place_sash_cover, add="+")
                win.after_idle(_place_sash_cover)
                # ===== 双击: 命中标签→弹窗修改 / 命中空白→切换编辑态(仅方向键移光标) =====
                # 左键命中标签→高亮开闭配对(标出闭合 不滚动) 双击标签→快速菜单(换种/删标签/删整块) 右键→同菜单
                # 方向键: 浏览态(默认)→切文件/导航结果(原逻辑) 编辑态(空白双击)→移动光标; 正文始终可编辑/可复制; Ctrl+Z/Y 撤销重做
                txt.tag_config("tagsel", background="#379BEA", foreground="#000000")  # 普通标签选中(蓝底黑字)
                txt.tag_config("tagpair", background="#379BEA", foreground="#000000")   # 配对的闭合标签(与tagsel同色)
                txt.tag_config("imgsel", background="#FFF2A8", foreground="#000000", underline=1)  # 当前img src: 只标黄下划线部分
                txt.tag_config("imgsrc", underline=1)  # 全部img/image src: 常驻下划线(不额外标灰/标色)
                txt.tag_config("curimg", background="#FFC864", foreground="#000000", underline=1)  # 搜索当前标∩图片src: 橙黄混色 两者都可辨
                txt.tag_config("sync_cursor", background="#DDEBFF")  # 阅读窗点击后映射到源码的定位字符
                # 层级(自下而上): tagsel/tagpair(点选蓝) < m/cur(匹配黄/橙) < 标色tag < imgsrc < imgsel < curimg < sel
                # imghl无样式仅作img点选语义; imgsel盖过搜索匹配与自定义BG色(如[-BG#B7B9FF]<img.*?>)；
                # 但重叠处用curimg混色盖在imgsel上, 否则gaiji这类落在img src里的匹配被imgsel浅黄吞掉看不见
                def _raise_img_tags():
                    """提升图片相关 tag 的层级。"""
                    txt.tag_raise("imgsrc")
                    txt.tag_raise("imgsel")  # 当前src浅黄底 覆盖搜索黄/橙与自定义BG色
                    txt.tag_raise("curimg")  # 搜索当前标与imgsel重叠: 混色最上
                    txt.tag_raise("sync_cursor")  # 阅读定位字符高于图片/搜索标记
                    txt.tag_raise("sel")     # 手动选中仍最上
                txt.tag_lower("tagsel", "m"); txt.tag_lower("tagpair", "m")
                _raise_img_tags()
                # tagsel=(open_s,open_e,close_s,close_e,name) close可能None; loaded_content=载入态基准; edit_mode=编辑态(双击切换)
                state.update({"tagsel": None, "loading": False, "loaded_content": "", "edit_mode": False})

                _TAG_HEAD = re.compile(r'<(/?)([a-zA-Z][a-zA-Z0-9]*)\b')
                _ATTR_RE = re.compile(r'(\+?)([A-Za-z_][\w:-]*)\s*=\s*"([^"]*)"|(\+?)([A-Za-z_][\w:-]*)\s*=\s*\'([^\']*)\'')  # 组1/4=可选+ 2/5=属性名 3/6=值
                _VOID_TAGS = {'br','hr','img','input','meta','link','col','area','base','embed','source','track','wbr',
                              'path','rect','circle','ellipse','line','polyline','polygon','stop','use','image','param','colgroup'}

                def _tk_to_off(tk_idx, content):
                    """tk 'line.col' → 绝对字符偏移(行首表直接取值; 原逐字符Python循环在大文件上单次点击几十ms)"""
                    line, col = tk_idx.split("."); line, col = int(line), int(col)
                    starts = _line_starts(content)
                    return (starts[line - 1] + col) if 0 < line <= len(starts) else len(content)

                def _tag_at(content, off):
                    """定位 content[off] 处 HTML 标签; 返回 (tag_start, tag_end, name, is_closing) 或 None"""
                    lt = content.rfind('<', 0, off + 1)
                    if lt < 0: return None
                    gt = content.find('>', lt)
                    if gt < 0 or off > gt: return None  # off 须落在 <..> 区间内
                    m = _TAG_HEAD.match(content[lt:gt + 1])
                    if not m: return None
                    return (lt, gt + 1, m.group(2).lower(), bool(m.group(1)))

                def _pair_of(content, ts, te, name, is_closing):
                    """由开找闭 / 由闭找开(处理嵌套); 返回 (pair_start, pair_end) 或 None"""
                    if is_closing:
                        depth = 1; pos = ts
                        while pos > 0:
                            lt = content.rfind('<', 0, pos)
                            if lt < 0: return None
                            gt = content.find('>', lt)
                            if gt < 0 or gt >= ts: pos = lt; continue
                            seg = content[lt:gt + 1]; m = _TAG_HEAD.match(seg)
                            if m and m.group(2).lower() == name:
                                if m.group(1): depth += 1
                                elif not seg.endswith('/>') and name not in _VOID_TAGS:
                                    depth -= 1
                                    if depth == 0: return (lt, gt + 1)
                            pos = lt
                        return None
                    else:
                        if name in _VOID_TAGS or content[te - 2:te - 1] == '/': return None  # 自闭合/void无配对
                        depth = 1; pos = te
                        while pos < len(content):
                            lt = content.find('<', pos)
                            if lt < 0: return None
                            gt = content.find('>', lt)
                            if gt < 0: return None
                            seg = content[lt:gt + 1]; m = _TAG_HEAD.match(seg)
                            if m and m.group(2).lower() == name:
                                if m.group(1):
                                    depth -= 1
                                    if depth == 0: return (lt, gt + 1)
                                elif not seg.endswith('/>'): depth += 1
                            pos = gt + 1
                        return None

                def _clear_tagsel():
                    """清除全部标签选择相关高亮。"""
                    txt.tag_remove("tagsel", "1.0", "end"); txt.tag_remove("tagpair", "1.0", "end")
                    txt.tag_remove("imghl", "1.0", "end"); txt.tag_remove("imgsel", "1.0", "end")
                    txt.tag_remove("curimg", "1.0", "end")  # 混色依赖imgsel: imgsel清掉时一并清
                    state["tagsel"] = None
                    if state.get("refresh_popup"): state["refresh_popup"]()

                def _select_tag(off):
                    """选中 off 处标签: 高亮本身+配对闭合(仅标色不滚动 避免大标签瞬间飞到闭合处致失向); 返回 tagsel 或 None。
                    点选蓝垫底: 匹配黄/标色叠加其上(叠加显示 双方均可见)"""
                    _clear_tagsel()
                    content = txt.get("1.0", "end-1c")
                    info = _tag_at(content, off)
                    if not info: return None
                    ts, te, name, is_closing = info
                    pair = _pair_of(content, ts, te, name, is_closing)
                    vtag = "imghl" if name in ("img", "image") else "tagsel"  # 图片用浅黄底 普通标签仍蓝底
                    txt.tag_add(vtag, to_tk_idx(ts, content), to_tk_idx(te, content))
                    if pair:
                        txt.tag_add("tagpair", to_tk_idx(pair[0], content), to_tk_idx(pair[1], content))
                        state["tagsel"] = (ts, te, pair[0], pair[1], name)
                    else:
                        state["tagsel"] = (ts, te, None, None, name)
                    if state.get("refresh_popup"): state["refresh_popup"]()
                    return state["tagsel"]

                def _commit_current():
                    """把当前正文(若有改动)写入 modified_files 并同步缓存
                    守卫: 首次加载骨架阶段 current_file已设但Text仍为空 不得把空内容误提交为修改"""
                    cf = state.get("current_file")
                    if not cf or state.get("loading"): return
                    try: cur = txt.get("1.0", "end-1c")
                    except tk.TclError: return
                    if not cur and not state.get("loaded_content"): return  # 尚未加载任何正文
                    if cur != state["html_cache"].get(cf, ""):
                        self.modified_files[cf] = cur.encode("utf-8")
                        state["html_cache"][cf] = cur
                        # 同步cache_order: 缓存被逐出后cf不在order 直接写html_cache会产生孤儿条目
                        # (后续get_cached_content触发 list.remove(x): x not in list 崩溃 连锁正则搜索失败)
                        if cf in state["cache_order"]: state["cache_order"].remove(cf)
                        state["cache_order"].append(cf)

                def _sync_dirty_mark():
                    """刷新标题: 文件名 + ●(相对载入态有改动; 撤销到最前即清●)"""
                    cf = state.get("current_file") or ""
                    try: cur = txt.get("1.0", "end-1c")
                    except tk.TclError: cur = state.get("loaded_content")
                    win.title(f"{cf}{' ●' if cur != state.get('loaded_content') else ''}")

                def _set_edit_mode(on):
                    """双击空白处切换编辑态: 仅切换方向键行为(浏览=切文件/导航结果 编辑=移光标)。
                    正文始终可编辑/可复制 不变色; 退出时提交改动并清标签选中。"""
                    if state.get("edit_mode") == on: return
                    state["edit_mode"] = on
                    if on:
                        txt.focus_set()
                    else:
                        _commit_current(); _clear_tagsel()
                    _sync_dirty_mark()

                def _ensure_editable():
                    """返回是否临时解锁了正文(供标签操作/撤销重做在只读态下执行) 调用方需按返回值还原"""
                    if str(txt.cget('state')) == 'disabled':
                        txt.config(state="normal"); return True
                    return False

                def _apply_splices(splices, content, resel_off=None):
                    """对 txt 做多段替换(按原偏移 倒序执行防漂移) 包入undo分隔符; 之后同步缓存并重渲染。
                    不做全量delete+insert 故不产生位移/yview跳变。只读态下临时解锁执行。
                    resel_off: 操作后重选该偏移处标签(恢复点选 防目标瞬间丢失; 前段splice不改变其前偏移)。"""
                    unlocked = _ensure_editable()
                    txt.configure(autoseparators=False)  # 关自动分隔 保证本次多段编辑归为单一撤销单元
                    txt.edit_separator()
                    for s, e, repl in sorted(splices, key=lambda x: x[0], reverse=True):
                        txt.delete(to_tk_idx(s, content), to_tk_idx(e, content))
                        if repl: txt.insert(to_tk_idx(s, content), repl)
                    txt.edit_separator()
                    txt.configure(autoseparators=True)
                    if unlocked: txt.config(state="disabled")
                    new = txt.get("1.0", "end-1c")
                    cf = state["current_file"]
                    state["html_cache"][cf] = new
                    self.modified_files[cf] = new.encode("utf-8")
                    for k in ("painted", "color_painted"): state[k] = None
                    state["by_file"].pop(cf, None); state["scanned_files"].discard(cf)
                    state["color_cache"].pop(cf, None)
                    _clear_tagsel()
                    async_render_colors(new, cf)
                    paint_m_async(new)
                    if state.get("last_q"): do_find(reset=True, navigate=False)
                    _mark_all_imgsrc()  # 文本变更后重标全部img src常驻下划线
                    _sync_dirty_mark()
                    if resel_off is not None: _select_tag(resel_off)  # 重渲染后再恢复点选(混合色按新tags计算)
                    return new

                def _parse_open_tag(seg):
                    """解析开标签: 返回 (slash, name, attrs_dict, order_list, self_closing)"""
                    m = _TAG_HEAD.match(seg)
                    slash, name = m.group(1), m.group(2)
                    attrs, order = {}, []
                    if not slash:  # 闭标签无属性
                        seen = set()
                        for am in _ATTR_RE.finditer(seg):
                            k = am.group(2) if am.group(2) is not None else am.group(5)
                            v = am.group(3) if am.group(1) is not None else am.group(6)
                            if k.lower() not in seen: order.append(k); seen.add(k.lower())
                            attrs[k] = v
                    return slash, name, attrs, order, seg.rstrip().endswith('/>')

                def _build_open_tag(name, attrs, order, self_closing):
                    """按属性顺序重建开始标签字符串。"""
                    s = '<' + name
                    for k in order: s += f' {k}="{attrs[k]}"'
                    return s + ('/>' if self_closing else '>')

                def _parse_tag_item(item):
                    """解析菜单条目语法: 返回 (tag, attrs, order, append_map, clear_attrs)
                    语法:
                      h3                      仅换标签种类(属性不动)
                      h3-                     换标签种类并清空标签属性(正文不动)
                      div class="a b"         换标签+替换class
                      div +class="a b"        换标签+追加class
                      class="a b"             仅替换class(不动标签)
                      +class="a" / +style="x" 追加到指定属性(不动标签)
                      +cls / +color:red       裸token追加 自动识别(含:为style 否则class)"""
                    s = item.strip()
                    attrs, order, append_map = {}, [], {}
                    for am in _ATTR_RE.finditer(s):
                        plus = am.group(1) if am.group(1) is not None else am.group(4)
                        k = am.group(2) if am.group(2) is not None else am.group(5)
                        v = am.group(3) if am.group(1) is not None else am.group(6)
                        lk = k.lower()
                        if lk not in append_map: order.append(k)
                        attrs[k] = v; append_map[lk] = (plus == '+')
                    rest = _ATTR_RE.sub('', s).strip()  # 去掉属性后剩余
                    tag, clear_attrs = None, False
                    if rest:
                        if rest.startswith('+'):  # 裸token追加 自动识别 class/style
                            tok = rest[1:].strip()
                            if tok and not attrs:
                                if ':' in tok: attrs['style'] = tok; order = ['style']; append_map['style'] = True
                                else: attrs['class'] = tok; order = ['class']; append_map['class'] = True
                        elif rest.endswith('-'):  # 形如 h3- 换种并清空标签属性(正文不动)
                            cand = rest[:-1].strip()
                            if re.fullmatch(r'[a-zA-Z][a-zA-Z0-9]*', cand):
                                tag = cand; clear_attrs = True
                            else:
                                m2 = re.match(r'([a-zA-Z][a-zA-Z0-9]*)', rest)
                                if m2: tag = m2.group(1)
                        elif re.fullmatch(r'[a-zA-Z][a-zA-Z0-9]*', rest):
                            tag = rest
                        else:
                            m2 = re.match(r'([a-zA-Z][a-zA-Z0-9]*)', rest)
                            if m2: tag = m2.group(1)
                    return tag, attrs, order, append_map, clear_attrs

                def _apply_tag_item(item):
                    """按条目语法修改选中标签: 换种类/替换或追加class或style"""
                    s = state.get("tagsel")
                    if not s: return
                    ts, te, cs, ce, _ = s
                    content = txt.get("1.0", "end-1c")
                    # tagsel的(ts,te)是被点中的标签(可能开/闭) 需定位真正的开标签
                    clicked = content[ts:te]
                    if clicked.startswith('</'):
                        if cs is None: return  # 闭标签无配对 无法改属性
                        o_ts, o_te, c_ts, c_te = cs, ce, ts, te
                    else:
                        o_ts, o_te, c_ts, c_te = ts, te, cs, ce
                    _, oname, attrs, order, sc = _parse_open_tag(content[o_ts:o_te])
                    itag, iattrs, iorder, append_map, clear_attrs = _parse_tag_item(item)
                    new_name = itag if itag else oname
                    if clear_attrs: attrs, order = {}, []  # 清空标签全部属性(正文不动)
                    existing = {k.lower(): k for k in order}
                    for k in iorder:
                        v, lk = iattrs[k], k.lower()
                        ap = append_map.get(lk, False)
                        if lk in existing:
                            ek = existing[lk]
                            if ap:
                                ev = attrs[ek]
                                if lk == 'class': attrs[ek] = (ev + ' ' + v).strip() if ev else v
                                elif lk == 'style':
                                    # 声明级去重: 已存在的同名同值声明(如height:100vh)不重复追加 仅补新声明
                                    if ev:
                                        have = {d.strip() for d in ev.split(';') if d.strip()}
                                        add = [d.strip() for d in v.split(';') if d.strip() and d.strip() not in have]
                                        if add: attrs[ek] = (ev.rstrip().rstrip(';') + '; ' + '; '.join(add)).strip()
                                    else: attrs[ek] = v
                                else: attrs[ek] = v
                            else: attrs[ek] = v
                        else:
                            attrs[k] = v; order.append(k); existing[lk] = k
                    new_open = _build_open_tag(new_name, attrs, order, sc)
                    close_change = c_ts is not None and itag and itag.lower() != oname.lower()
                    if new_open == content[o_ts:o_te] and not close_change and not clear_attrs:
                        sl.config(text="无变化"); return  # 同名同属性且不清属性: 无操作 不落modified标记
                    sp = [(o_ts, o_te, new_open)]
                    if close_change: sp.append((c_ts, c_te, f'</{new_name}>'))
                    _apply_splices(sp, content, resel_off=o_ts)  # 前段splice不动o_ts前偏移: 操作后重选新开标签
                    sl.config(text=f"已应用: {item}")

                def _op_insert_literal(literal):
                    """插入字面标签(如 <hr/> <br/>): 有选中标签时插在其闭标签后(无闭标签则开标签后) 否则插在光标处; 插入后恢复原选中"""
                    content = txt.get("1.0", "end-1c")
                    s = state.get("tagsel")
                    res = None
                    if s:
                        ts, te, cs, ce, _ = s
                        if content[ts:te].startswith('</'):
                            after = te; res = cs  # 点中闭标签: 插在其后 重选配对开标签
                        elif cs is not None:
                            after = ce; res = ts  # 有闭标签: 插在闭标签后 重选开标签
                        else:
                            after = te; res = ts  # 自闭/void无闭标签: 插在开标签后
                    else:
                        try: after = _tk_to_off(txt.index("insert"), content)
                        except tk.TclError: after = 0
                    _apply_splices([(after, after, literal)], content, resel_off=res)
                    sl.config(text=f"已插入: {literal}")

                def _op_delete_tag_only():
                    """删除选中标签本身(保留正文)。"""
                    s = state.get("tagsel")
                    if not s or s[2] is None: return  # 无配对(自闭合/void) 不适用
                    ts, te, cs, ce, _ = s
                    content = txt.get("1.0", "end-1c")
                    _apply_splices([(ts, te, ""), (cs, ce, "")], content)
                    sl.config(text="已删标签")

                def _op_delete_block():
                    """删除选中标签及其包裹内容块。"""
                    s = state.get("tagsel")
                    if not s: return
                    ts, te, cs, ce, _ = s
                    content = txt.get("1.0", "end-1c")
                    # 点中闭标签时tagsel=(闭区间,开区间): 取min/max规范化 防反向区间(start>end)删除无效
                    st, en = (min(ts, cs), max(te, ce)) if cs is not None else (ts, te)
                    _apply_splices([(st, en, "")], content)
                    sl.config(text="已删整块")

                def _copy_tag():
                    """复制选中的标签本身(仅主要开标签 不含正文/闭合); 点中闭标签则复制其配对开标签"""
                    s = state.get("tagsel")
                    if not s: return
                    ts, te, cs, ce, _ = s
                    content = txt.get("1.0", "end-1c")
                    seg = (content[cs:ce] if cs is not None else content[ts:te]) if content[ts:te].startswith('</') else content[ts:te]
                    txt.clipboard_clear(); txt.clipboard_append(seg)
                    sl.config(text=f"已复制标签 {len(seg)} 字符")

                def _copy_block():
                    """复制块: 当前标签完整闭合块; 若块含换行 自动转可跨行正则"""
                    s = state.get("tagsel")
                    if not s: return
                    ts, te, cs, ce, _ = s
                    content = txt.get("1.0", "end-1c")
                    st, en = (min(ts, cs), max(te, ce)) if cs is not None else (ts, te)
                    seg = content[st:en]
                    if '\n' in seg:
                        seg = r'\s+'.join(re.escape(part) for part in re.split(r'\s+', seg) if part)
                    txt.clipboard_clear(); txt.clipboard_append(seg)
                    sl.config(text=f"已复制块 {len(seg)} 字符")

                def _copy_sel():
                    """复制文本选区(源码框当前选中的文字)。"""
                    try: seg = txt.get("sel.first", "sel.last")
                    except tk.TclError: return
                    if not seg: return
                    txt.clipboard_clear(); txt.clipboard_append(seg)
                    sl.config(text=f"已复制选中 {len(seg)} 字符")

                def _op_change_custom():
                    """自定义修改标签种类/属性。"""
                    item = simpledialog.askstring("改标签/属性",
                        '语法:\n'
                        '  h3  仅换种类\n'
                        '  h3-  换种并清空属性(正文不动)\n'
                        '  div class="a b"  换种+替换class\n'
                        '  div +class="a b"  换种+追加class\n'
                        '  class="a b"  仅替换class\n'
                        '  +cls / +color:red  追加(自动识别class/style)',
                        parent=win)
                    if not item: return
                    itag, iattrs, _o, _ap, _cc = _parse_tag_item(item)
                    if not itag and not iattrs:
                        messagebox.showwarning("无效", "无法解析(需标签名 或 属性=值 或 +追加)", parent=win); return
                    _apply_tag_item(item)

                # 多列弹窗(双击/右键共用): 条目按 [列头] 分列(支持 [1][2][3] 数值定列序); --- 列内分隔横线; <hr/> 字面插入; 其余修改选中标签
                def _popup_tag_menu(sel, e):
                    # 解析条目按 [列头] 分列: [换种]h3 -> 列"换种" 条目"h3"; [1]h3 -> 数值列; 无前缀入默认列
                    """弹出标签操作菜单(按列头分列)。"""
                    cols, col_order = {}, []
                    for it in self.tag_menu_terms:
                        s = it.strip()
                        if not s: continue
                        col, body = "", s
                        m = re.match(r'\[([^\]]*)\]\s*(.*)$', s)
                        if m: col, body = m.group(1).strip(), m.group(2).strip()
                        if col not in cols: cols[col] = []; col_order.append(col)
                        if body: cols[col].append(body)
                    if not col_order: col_order = [""]  # 无条目兜底空列
                    # 列序: 无[]前缀默认列最左; [1][2][3]数值列按数字; 其余命名列按出现顺序
                    def _col_key(item):
                        """标签菜单条目的列排序键。"""
                        i, c = item
                        if c == "": return (0, 0, i)
                        if c.isdigit(): return (1, int(c), i)
                        return (2, 0, i)
                    col_order = [c for _, c in sorted(enumerate(col_order), key=_col_key)]

                    # 固定态弹窗存活则复用: 不重建不重置固定(双击/右键仅切换选中 灰显已由refresh_popup刷新)
                    old = state.get("tag_popup")
                    if old is not None and state.get("tag_pinned"):
                        try:
                            if old.winfo_exists():
                                if state.get("refresh_popup"): state["refresh_popup"]()  # 复制按钮按新文本选区刷新
                                return
                        except tk.TclError: pass
                    # 关闭旧弹窗(防叠加)
                    if old is not None:
                        try: old.destroy()
                        except tk.TclError: pass

                    popup = tk.Toplevel(win)
                    popup.overrideredirect(True)  # 无边框 菜单外观
                    POPUP_BG = "#F0F0F0"  # 弹窗底色(改这一处即可: overrideredirect窗自身bg不重绘 底色实际由host及子Frame承载)
                    popup.configure(bg=POPUP_BG)
                    state["tag_popup"] = popup
                    state["tag_pinned"] = False  # 新弹窗重置固定态

                    def _close(_e=None, force=False):
                        """关闭标签操作弹窗(固定态除外)。"""
                        if state.get("tag_pinned") and not force: return  # 固定态: 点外部/常规操作不关闭
                        try: popup.destroy()
                        except tk.TclError: pass
                        if state.get("tag_popup") is popup: state["tag_popup"] = None

                    SEP_BG = "#909090"  # 统一分隔线颜色(外边框/列间竖线/排间横线 同色同粗=1px, 取旧版 ttk 细线与上版 2px 之中)
                    # py3.8/Tk8.6: overrideredirect 窗口自身 bg 不重绘, 用一个 fill 子 Frame 承载底色(同 tooltip.py 写法); highlightthickness 作 1px 外边框
                    host = tk.Frame(popup, bg=POPUP_BG,
                        highlightthickness=1, highlightbackground=SEP_BG, highlightcolor=SEP_BG)
                    host.pack(fill="both", expand=True)

                    # 按钮工厂: 无边框 左对齐 悬停高亮如右键菜单(始终绑command: 固定态弹窗随选中状态动态恢复可用)
                    def _mk_btn(parent, text, cmd=None, disabled=False):
                        """创建标签弹窗内的按钮。"""
                        # Label实现(无Tk按钮按下动画/位移); 悬停蓝底、禁用灰显
                        b = tk.Label(parent, text=text, bd=0, highlightthickness=0, takefocus=0,
                            anchor="w", padx=3, pady=1, bg=POPUP_BG, fg="#000000",
                            disabledforeground="#999999", cursor="hand2")
                        b._cmd = cmd
                        def _click(_e, _b=b):
                            """点击执行(禁用态不响应)。"""
                            try:
                                if str(_b.cget("state")) != "disabled" and _b._cmd:
                                    _b._cmd()
                            except tk.TclError: pass
                        b.bind("<Button-1>", _click)
                        if disabled: b.config(state="disabled")
                        orig_fg = b.cget("fg")
                        def _ent(_e):
                            """按钮悬停进入: 高亮底色。"""
                            try:
                                if str(b.cget("state")) != "disabled":
                                    b.config(bg="#0078D4", fg="white")
                            except tk.TclError: pass
                        def _lev(_e):
                            """按钮悬停离开: 还原底色。"""
                            try: b.config(bg=POPUP_BG, fg=orig_fg)
                            except tk.TclError: pass
                        b.bind("<Enter>", _ent)
                        b.bind("<Leave>", _lev)
                        return b

                    # 依赖选中态的按钮(二元组: 按钮, 需求'tsel'=有文本选区/'sel'=有标签选中/'pair'=选中且带配对)
                    mutable = []
                    def _needs_ok(needs, s):
                        """按需求类型判断按钮是否可用。"""
                        if needs == 'tsel':
                            try: return bool(txt.tag_ranges("sel"))
                            except tk.TclError: return False
                        return bool(s) if needs == 'sel' else (bool(s) and s[2] is not None)
                    def _refresh_pinned():
                        """固定态下刷新标签弹窗内容。"""
                        tp = state.get("tag_popup")
                        if tp is None or not state.get("tag_pinned"): return
                        try:
                            if not tp.winfo_exists(): return
                        except tk.TclError: return
                        s = state.get("tagsel")
                        for b, needs in mutable:
                            ok = _needs_ok(needs, s)
                            try: b.config(state="normal" if ok else "disabled")
                            except tk.TclError: pass
                    state["refresh_popup"] = _refresh_pinned

                    # 各列(纵向堆叠按钮) 列间竖线分隔(rowspan 贯穿至底部横线 使之粘合); 不显示列头
                    col_idx = 0
                    for ci, col in enumerate(col_order):
                        if ci > 0:  # 列间竖线(贯穿列区与底部分隔线)
                            tk.Frame(host, width=1, bg=SEP_BG).grid(
                                row=0, column=col_idx, rowspan=2, sticky="ns")
                            col_idx += 1
                        cf = tk.Frame(host, bg=POPUP_BG, pady=3)  # padx=0: 条目/横线贴列分隔线 文字间隔由按钮内边距控制
                        cf.grid(row=0, column=col_idx, sticky="ns")
                        col_idx += 1
                        for body in cols.get(col, []):
                            if re.fullmatch(r'-{3,}', body):  # 列内分隔横线(统一1px)
                                tk.Frame(cf, height=1, bg=SEP_BG).pack(fill="x", pady=3); continue  # padx=0 两端贴列分隔线
                            if body.startswith('<') and body.endswith('>'):  # 字面插入(不依赖选中)
                                _mk_btn(cf, body, cmd=lambda x=body: (_close(), _op_insert_literal(x))).pack(fill="x"); continue
                            b = _mk_btn(cf, body, cmd=lambda x=body: (_close(), _apply_tag_item(x)))
                            if not sel: b.config(state="disabled")  # 无选中标签 修改项禁用
                            b.pack(fill="x"); mutable.append((b, 'sel'))
                    # 底部分隔横线(跨列, 与竖线粘合)
                    tk.Frame(host, height=1, bg=SEP_BG).grid(
                        row=1, column=0, columnspan=max(col_idx, 1), sticky="ew")
                    # 底部公共操作(跨列): 最初的 ttk.Button 样式(原生边框/悬停)
                    bf = tk.Frame(host, bg=POPUP_BG, padx=1)
                    bf.grid(row=2, column=0, columnspan=max(col_idx, 1), sticky="ew", pady=(2, 2))  # 上留2px 下贴浮窗底边
                    rb = tk.Frame(bf, bg=POPUP_BG); rb.pack(fill="x")  # 横向填满: 左侧组靠左 取消/固定靠右
                    # ===== 底部按钮可调参数 =====
                    BTN_TEXT = {"copy_sel": "复制选中", "copy_block": "复制块",
                                "del_tag": "删标签", "del_block": "删整块",
                                "custom": "自定义", "cancel": "取消选中", "pin": "固定"}
                    BTN_TEXT_PAD_X = 3  # ttk主题自身留白 + 此值 ≈ 文字到边框2px
                    BTN_TEXT_PAD_TOP = 1  # 按钮内文字垂直居中
                    BTN_TEXT_PAD_BOTTOM = 1
                    BTN_GAP = 2          # 按钮之间及左右外边距(px)
                    tbtn = ttk.Style()
                    tbtn.configure("TagPopup.TButton",
                                   padding=(BTN_TEXT_PAD_X, BTN_TEXT_PAD_TOP,
                                            BTN_TEXT_PAD_X, BTN_TEXT_PAD_BOTTOM), width=0)
                    # 去掉vista主题Button.focus内框焦点虚线 保留按钮边框
                    def _strip_focus(ls):
                        """去除按钮 focus 元素避免边框残影。"""
                        out = []
                        for el, opts in ls:
                            if el == "Button.focus":
                                out.extend(opts.get("children", [])); continue
                            o = dict(opts)
                            if o.get("children"): o["children"] = _strip_focus(o["children"])
                            out.append((el, o))
                        return out
                    try: tbtn.layout("TagPopup.TButton", _strip_focus(tbtn.layout("TButton")))
                    except Exception: pass
                    def _bottom_btn(text, cmd):
                        """创建弹窗底部按钮。"""
                        return ttk.Button(rb, text=text, style="TagPopup.TButton", command=cmd, takefocus=0)
                    # 右下角固定按钮: tk.Label做纯色块 无按压文字位移/动画
                    probe = _bottom_btn(BTN_TEXT["pin"], None); pin_h = probe.winfo_reqheight(); probe.destroy()
                    pin_holder = tk.Frame(rb, bg=POPUP_BG, height=pin_h)
                    pin_holder.pack(side="right", padx=(0, 0)); pin_holder.pack_propagate(False)
                    def _toggle_pin(_e=None):
                        """切换标签弹窗置顶。"""
                        _float_pin_toggle(popup, state, "tag_pinned", pin)  # 与目录调整浮窗/图片浮窗共用置顶实现
                    pin = tk.Label(pin_holder, text=BTN_TEXT["pin"], bg=POPUP_BG, fg="#555555",
                        padx=3, pady=0, anchor="center", justify="center", takefocus=0)
                    pin.bind("<Button-1>", _toggle_pin)
                    pin.pack(fill="both", expand=True, pady=1)  # 上下各缩1px 对齐ttk按钮可见面
                    pin_holder.configure(width=pin.winfo_reqwidth())
                    # 操作按钮全集(右键/双击/固定态共用同一集合): 复制选中—复制块—删标签—删整块—自定义; 无对应选中则灰显
                    mutable.append((_bottom_btn(BTN_TEXT["copy_sel"], _copy_sel), 'tsel'))  # 复制文本选区
                    mutable[-1][0].pack(side="left", padx=(0, BTN_GAP))
                    mutable.append((_bottom_btn(BTN_TEXT["copy_block"], _copy_block), 'sel'))  # 整块复制 换行自动转正则
                    mutable[-1][0].pack(side="left", padx=(0, BTN_GAP))
                    mutable.append((_bottom_btn(BTN_TEXT["del_tag"], lambda: (_close(), _op_delete_tag_only())), 'pair'))
                    mutable[-1][0].pack(side="left", padx=(0, BTN_GAP))
                    mutable.append((_bottom_btn(BTN_TEXT["del_block"], lambda: (_close(), _op_delete_block())), 'sel'))
                    mutable[-1][0].pack(side="left", padx=(0, BTN_GAP))
                    _bottom_btn(BTN_TEXT["custom"], lambda: (_close(), _op_change_custom())).pack(side="left", padx=(0, BTN_GAP))
                    mutable.append((_bottom_btn(BTN_TEXT["cancel"], lambda: (_close(), _clear_tagsel())), 'sel'))
                    mutable[-1][0].pack(side="right", padx=(0, 0))
                    for b, needs in mutable:  # 初始灰显(与_refresh_pinned同规则 基于本次sel)
                        if not _needs_ok(needs, sel): b.config(state="disabled")

                    # 浮动拖动: 在空白/分隔区按住拖动移动弹窗(按钮点击不受影响)
                    drag = {"dx": 0, "dy": 0}
                    def _drag_start(ev):
                        """记录标签弹窗拖动起点。"""
                        drag["dx"] = ev.x_root - popup.winfo_x()
                        drag["dy"] = ev.y_root - popup.winfo_y()
                    def _drag_move(ev):
                        """按拖动位移移动标签弹窗。"""
                        popup.geometry(f"+{max(0, ev.x_root - drag['dx'])}+{max(0, ev.y_root - drag['dy'])}")
                    def _collect_frames(w):
                        """递归收集弹窗内的 Frame 控件。"""
                        out = []
                        for c in w.winfo_children():
                            if isinstance(c, tk.Frame):
                                out.append(c); out.extend(_collect_frames(c))
                        return out
                    for wdg in [host] + _collect_frames(host):
                        wdg.bind("<Button-1>", _drag_start, add="+")
                        wdg.bind("<B1-Motion>", _drag_move, add="+")

                    # 定位(贴右键点 并夹在屏幕内)
                    popup.update_idletasks()
                    w, h = popup.winfo_reqwidth(), popup.winfo_reqheight()
                    sw, sh = popup.winfo_screenwidth(), popup.winfo_screenheight()
                    x = max(0, min(e.x_root, sw - w)); y = max(0, min(e.y_root, sh - h))
                    popup.geometry(f"+{x}+{y}")
                    popup.focus_set()
                    popup.lift()

                    # 点外部/Escape关闭: 仅当指针不在弹窗内时才关(点按钮不触发); 固定态点外部不关
                    def _on_focusout(ev):
                        """标签弹窗失焦时按指针位置判断是否关闭。"""
                        if state.get("tag_pinned"): return
                        # py3.8: FocusOut 的 x_root/y_root 可能为 "??" 致 winfo_containing 抛 bad screen distance; 改用实时指针位置
                        try: wdg = popup.winfo_containing(ev.x_root, ev.y_root)
                        except tk.TclError:
                            try: wdg = popup.winfo_containing(popup.winfo_pointerx(), popup.winfo_pointery())
                            except tk.TclError: return  # 仍取不到则忽略 避免崩溃
                        while wdg is not None:
                            if wdg is popup: return
                            try: wdg = wdg.master
                            except Exception: return
                        _close()
                    popup.bind("<FocusOut>", _on_focusout, add="+")
                    popup.bind("<Escape>", lambda e=None: _close(force=True))

                # 右键: 保留已有文本选区/标签选中态; 仅在没有任何选中时才选中光标处标签
                def _on_text_menu(e):
                    """源码文本框右键菜单: 按选区/标签弹出对应菜单。"""
                    text_sel = bool(txt.tag_ranges("sel"))
                    tag_sel = state.get("tagsel")
                    if text_sel or tag_sel:
                        _popup_tag_menu(tag_sel, e)  # 不动insert/不重选 避免取消当前选中状态
                    else:
                        content = txt.get("1.0", "end-1c")
                        off = _tk_to_off(txt.index("@%d,%d" % (e.x, e.y)), content)
                        txt.mark_set("insert", "@%d,%d" % (e.x, e.y))
                        _select_tag(off); _mark_imgsel()
                        _popup_tag_menu(state.get("tagsel"), e)
                    return "break"  # 阻止Text默认Button-3改光标/清文本选区

                # 双击: 命中img/image标签→弹图片浮窗; 其他标签→快速菜单(换种/删标签/删整块); 命中空白→切换编辑态(仅方向键移光标) 拦截系统双击选词
                def _on_text_dbl(e):
                    """源码文本框双击: 选中标签。"""
                    content = txt.get("1.0", "end-1c")
                    off = _tk_to_off(txt.index("@%d,%d" % (e.x, e.y)), content)
                    sel = _select_tag(off)
                    _mark_imgsel()  # _select_tag内部_clear_tagsel清过imgsel 需重标
                    if sel and sel[4] in ("img", "image") and (info := _current_img_info()):
                        _popup_image_popup(info, e)  # 图片浏览浮窗(尺寸循环/删除引用/前后翻图)
                    elif sel:
                        _popup_tag_menu(sel, e)
                    else:
                        _set_edit_mode(not state.get("edit_mode"))
                        if state.get("edit_mode"):
                            try: txt.mark_set("insert", "@%d,%d" % (e.x, e.y))
                            except tk.TclError: pass
                    return "break"

                # 左键: 命中标签则高亮开闭(标出闭合 不滚动); img标签仅同步已有预览载体(侧边栏面板/已打开浮窗),
                # 无侧边栏时不弹窗(需双击才弹) —— 单击以目录/正文定位为主, 不打断阅读
                def _on_text_click(e):
                    """源码文本框单击: 更新标签选择。"""
                    content = txt.get("1.0", "end-1c")
                    off = _tk_to_off(txt.index("@%d,%d" % (e.x, e.y)), content)
                    s = _select_tag(off)
                    _mark_imgsel()
                    win.after_idle(lambda o=off: _sync_reader_from_source(o))  # 点击同步: 源码→阅读窗
                    if s and s[4] in ("img", "image"):
                        try:
                            panel_ok = (toc.get("mode") == "docked" and imgv.get("pcanvas") is not None
                                        and imgv["pcanvas"].winfo_exists() and imgv["pcanvas"].winfo_ismapped())
                            flt_ok = bool(_floats())
                        except Exception:
                            panel_ok = flt_ok = False
                        if (panel_ok or flt_ok) and (info := _current_img_info()):
                            _popup_image_popup(info, auto=True)  # 仅就地刷新可见面板/已打开浮窗预览
                # 键入: 清除标签选中(防高亮随编辑漂移) 并按改动刷新●标记; 修饰键不清(否则按Ctrl+C时前置Ctrl已丢选中)
                _MOD_KEYS = {'Control_L', 'Control_R', 'Shift_L', 'Shift_R', 'Alt_L', 'Alt_R', 'Win_L', 'Win_R', 'Caps_Lock', 'Num_Lock'}
                def _on_text_key(e):
                    """源码文本框按键: 非修饰键时清除标签选择。"""
                    if e.keysym not in _MOD_KEYS: _clear_tagsel()
                    _sync_dirty_mark()
                txt.bind("<Button-1>", _on_text_click, add="+")
                # 源码内容版本号: 阅读窗同步/几何记忆等只需知道"有没有编辑过", 避免每次事件都拉全文比对
                def _on_src_modified(e=None):
                    """源码被修改时刷新脏标记。"""
                    try:
                        if txt.edit_modified():
                            txt.edit_modified(False)  # 复位(会再触发一次<<Modified>>, 那时flag已是False直接跳过)
                            state['src_rev'] = int(state.get('src_rev') or 0) + 1
                    except tk.TclError: pass
                txt.bind("<<Modified>>", _on_src_modified, add="+")
                # 拖拽选区的过程同步: 只靠ButtonRelease的话拖拽途中阅读窗停在起始字符, 松手才一次补齐
                def _sync_from_pointer(e):
                    """按指针位置同步阅读窗。"""
                    off = _src_off_of(txt.index(f"@{e.x},{e.y}"))
                    if off is not None: _sync_reader_from_source(off)
                txt.bind("<B1-Motion>", lambda e: win.after_idle(lambda ev=e: _sync_from_pointer(ev)), add="+")
                txt.bind("<ButtonRelease-1>", lambda e: win.after_idle(lambda ev=e: _sync_from_pointer(ev)), add="+")
                txt.bind("<Double-Button-1>", _on_text_dbl)
                txt.bind("<KeyPress>", _on_text_key, add="+")
                txt.bind("<Button-3>", _on_text_menu)
                # 复制: 手动选区优先走系统; 无选区但有标签选中→Ctrl+C复制标签本身(不含正文/闭合)
                def _on_copy(e):
                    """有标签选择时复制标签内容。"""
                    if txt.tag_ranges("sel") or not state.get("tagsel"): return
                    _copy_tag(); return "break"
                txt.bind("<Control-c>", _on_copy)
                txt.bind("<Control-C>", _on_copy)
                # 固定态弹窗: 点击正文时保持置顶(防被主窗口盖住)
                def _lift_popup(_e):
                    """固定态标签弹窗重新提层。"""
                    tp = state.get("tag_popup")
                    if tp is not None and state.get("tag_pinned"):
                        try: tp.lift()
                        except tk.TclError: pass
                    for c in _floats():
                        if c.get("pinned"):
                            try: c["win"].lift()
                            except tk.TclError: pass
                    try: op = toc.get("order_popup")
                    except Exception: op = None
                    if op is not None and op.winfo_exists():
                        try: op.lift()
                        except tk.TclError: pass
                txt.bind("<Button-1>", _lift_popup, add="+")
                win.bind("<Button-1>", _lift_popup, add="+")

                # ===== 图片浮窗: img/image标签src下划线选中→弹出图片浏览窗 =====
                # 空格/双击画布切换 适配窗口⇄100%(模式仅内存记忆 不写配置); 100%始终居中显示 超窗时按住拖动平移(Canvas scan); 按钮区: 删除引用/←/→/固定
                IMG_POP_BG, IMG_SEP = "#F0F0F0", "#909090"  # 沿用代码浮窗配色(浅灰底/1px分隔)

                _img_entries_cache = {"text": None, "ents": ()}
                def _img_entries(content):
                    """文本内全部图片引用 按出现序: [(tag_s, tag_e, src, src_s, src_e)]
                    按content对象缓存(切文件/搜索导航会重复调用多次; 返回列表调用方只读勿修改)"""
                    if _img_entries_cache["text"] is content: return _img_entries_cache["ents"]
                    out = []
                    for tm in re.finditer(r'<(?:img|image)\b[^>]*>', content, re.I):
                        sm = re.search(r'(?:\bsrc|xlink:href)\s*=\s*["\']([^"\']+)["\']', tm.group(0), re.I)
                        if sm and sm.group(1).strip():  # 空src不是有效图片: 不纳入自动预览/翻图清单
                            out.append((tm.start(), tm.end(), sm.group(1), tm.start() + sm.start(1), tm.start() + sm.end(1)))
                    _img_entries_cache["text"] = content
                    _img_entries_cache["ents"] = out
                    return out

                def _resolve_img_zip(src, base=None):
                    """src相对路径(../image/x.jpg) → zip内路径(URL解码+posix归一化) base=None用当前正文"""
                    rel = unquote((src or '').split('#')[0]).replace('\\', '/')
                    return posixpath.normpath(posixpath.join(posixpath.dirname(base or state.get("current_file") or ''), rel))

                def _current_img_info():
                    """由当前tagsel解析img信息: (src, zip_path, tag_start) 或 None"""
                    s = state.get("tagsel")
                    if not s or s[4] not in ("img", "image"): return None
                    content = txt.get("1.0", "end-1c")
                    seg = content[s[0]:s[1]]
                    if seg.lstrip().startswith('</'): return None  # 闭标签无src
                    m = re.search(r'(?:\bsrc|xlink:href)\s*=\s*["\']([^"\']+)["\']', seg, re.I)
                    return (m.group(1), _resolve_img_zip(m.group(1)), s[0]) if m and m.group(1).strip() else None

                def _mark_all_imgsrc():
                    """全部img/image标签的src属性值常驻下划线(imgsrc) 正文载入后调用一次"""
                    txt.tag_remove("imgsrc", "1.0", "end")
                    content = txt.get("1.0", "end-1c")
                    for t in _img_entries(content):  # (tag_s, tag_e, src, src_s, src_e)
                        txt.tag_add("imgsrc", to_tk_idx(t[3], content), to_tk_idx(t[4], content))

                def _clear_cur():
                    """清搜索橙标及其与图片src的混色标(只清这两tag 不全文大范围tag_remove)"""
                    txt.tag_remove("curimg", "1.0", "end"); txt.tag_remove("cur", "1.0", "end")

                def _sync_curimg_overlap():
                    """搜索当前匹配落在当前图片src内时叠橙黄混色(curimg高于imgsel), 否则imgsel浅黄会把cur整段吞掉"""
                    _ci = txt.tag_ranges("curimg")  # 仅清已有区间: 全文tag_remove在大文本上每次导航都要扫一遍
                    if _ci: txt.tag_remove("curimg", _ci[0], _ci[-1])
                    cr, ir = txt.tag_ranges("cur"), txt.tag_ranges("imgsel")
                    if not (cr and ir): return
                    def key(s):
                        """把 Tk 文本索引转换为可比较的 (行, 列) 元组。"""
                        return tuple(map(int, txt.index(s).split('.')))
                    lo, hi = max(key(cr[0]), key(ir[0])), min(key(cr[1]), key(ir[1]))
                    if lo < hi: txt.tag_add("curimg", f"{lo[0]}.{lo[1]}", f"{hi[0]}.{hi[1]}")

                def _mark_imgsel():
                    """当前选中img/image标签src蓝底高亮(imgsel) 常驻下划线由imgsrc负责 无img选中则清除"""
                    txt.tag_remove("imgsel", "1.0", "end")
                    _sync_curimg_overlap()
                    s = state.get("tagsel")
                    if not s or s[4] not in ("img", "image"): return
                    content = txt.get("1.0", "end-1c")
                    seg = content[s[0]:s[1]]
                    if seg.lstrip().startswith('</'): return
                    m = re.search(r'(?:\bsrc|xlink:href)\s*=\s*["\']([^"\']+)["\']', seg, re.I)
                    if m:
                        txt.tag_add("imgsel", to_tk_idx(s[0] + m.start(1), content), to_tk_idx(s[0] + m.end(1), content))
                        _sync_curimg_overlap()  # imgsel变化后重算与搜索当前标的混色

                def _img_extract_dir():
                    """返回图片解压目录。"""
                    return self._epub_img_dir()  # 文件树打开图片共用同一解压目录

                def _img_local(zp):
                    """zip内图片路径 → 本地文件; 唯一解压入口=self._epub_img_dir()(含锁)"""
                    td = _img_extract_dir()  # 内部已保证全量解压完成
                    return _img_local_extracted(zp, td)

                def _img_local_cached(zp):
                    """只查已解压目录 不触发全量解压(后台解码前快速判断文件是否已落盘)"""
                    td = _img_extract_dir()
                    local = td / Path(zp).name if td.exists() else None
                    return local if local and local.exists() else None

                def _img_local_extracted(zp, td):
                    """检查图片是否已解压到本地(考虑修改过的文件)。"""
                    try:
                        local = td / Path(zp).name
                        if self.modified_files.get(zp):
                            local.write_bytes(self.modified_files[zp])  # 内存改动覆盖落盘版
                            with self._ppm_lock:  # 图片内容被改写: 清掉该图失败记录 允许重新解码并重新告警
                                for k in [k for k in self._ppm_failed if k[0] == zp]: self._ppm_failed.pop(k, None)
                                self._ppm_warned.discard(zp)
                        return local if local.exists() else None
                    except Exception as ex:
                        logger.warning(f"图片解压失败: {zp} - {ex}")
                        return None

                # ===== 图片解码(方案B): 复用image_converter.exe新增imgd子命令 输出二进制PPM(P6)到stdout =====
                _IMG_EXE = _IMG_CONV_EXE  # 统一用模块级路径(打包取本exe目录 源码取本文件同目录, 见_app_dir)
                _IMG_NATIVE = ('.png', '.gif')  # Tk photo原生支持格式 直接文件加载(保alpha) 其余格式经imgd解码
                photos = OrderedDict()  # 盒式规格PhotoImage LRU(阅读窗/面板/浮窗适配): cap 20=当前工作集(视口±滚过的章内图)
                # 原尺寸照片独立小缓存: 只留当前工作集, 不囤积解码位图。
                # 原尺寸照片解码位图较大, 按张累积会占用大量内存。
                # 显示中的照片由 cv._photo 钉住不受逐出影响。
                photos_full = OrderedDict()
                # 墨迹化小图(gaiji字形)独立仓: 单张~3KB 但数量多, 与大图分仓防挤占(64张≈200KB)
                photos_ink = OrderedDict()
                ppm_cache = self._ppm_cache  # 压缩PPM缓存跨窗复用(避免每次新窗重解码首图0.42s)
                _img_warm = self._img_warm_shared  # 已预热规格跨窗复用 避免重复起imgd子进程

                def _ppm_pack(ppm):
                    """P6位图→zlib压缩封装(头8字节=原始宽高) 未压缩RGB的位图字节流体积是图片文件10倍 压缩后缓存省内存
                    注意split须取第4段: P6头共3行(P6/宽高/255) 取[2]会把"255\n"混进像素致严重变色"""
                    try:
                        parts = ppm.split(b"\n", 3)
                        w, h = map(int, parts[1].split())
                        return struct.pack(">II", w, h) + zlib.compress(parts[3], 1)
                    except Exception:
                        return ppm

                def _ppm_unpack(blob):
                    """压缩封装→P6位图(bytes %格式化拼接 命中缓存时zlib解压~30ms photos LRU命中则不走此路径)"""
                    w, h = struct.unpack(">II", blob[:8])
                    rgb = zlib.decompress(blob[8:])
                    return b"P6\n%d %d\n255\n" % (w, h) + rgb

                def _ppm_to_ink(ppm, fg, bg, box=None):
                    """透明底小图在深色主题下重绘: imgd把透明像素合成为白底, 白底会在深色底上留下白框。
                    近无彩色的字形图(gaiji): 亮度当墨迹 a=1-亮度/255, 白底->主题底色, 深色字形->主题字色;
                    彩色小图(图标/彩色插图): a=1-min(r,g,b)/255 保留原色, 只把白底透成主题底色, 不洗成灰度。
                    box=(tw,th): 在"原尺寸"上先算透明度再盒式缩小 —— 先缩小会把细笔画平均成浅灰,
                    再按亮度当透明度就等于把笔画擦掉(小字号gaiji会看不见); 先缩透明度则笔画粗细保持。"""
                    try:
                        parts = ppm.split(b"\n", 3)
                        w, h = map(int, parts[1].split())
                        px = parts[3]
                        fr, fgr, fb = (int(fg[0:2], 16), int(fg[2:4], 16), int(fg[4:6], 16))
                        br, bgr, bb = (int(bg[0:2], 16), int(bg[2:4], 16), int(bg[4:6], 16))
                        tw, th = box if box else (w, h)
                        tw = min(w, max(1, tw)); th = min(h, max(1, th))
                        r, g, b = px[0::3], px[1::3], px[2::3]   # C级切片, 不逐像素判断
                        if r == g == b:
                            al = r.translate(_INV255)
                            colorful = False
                        else:
                            # 采样1/8像素判断彩度: 深色gaiji常带轻微色调(如(46,38,35)),
                            # 按"保留原色"渲染会在深色底上消失, 必须按墨迹重绘
                            ns = (len(r) + 7) // 8
                            sat = 0
                            for i in range(0, len(r), 8):
                                v = max(r[i], g[i], b[i]) - min(r[i], g[i], b[i])
                                if v > 32: sat += 1
                            colorful = sat * 50 > ns
                            al = bytes(map(min, r, g, b)).translate(_INV255)
                        if not colorful:
                            # 字形图(gaiji): alpha = 255-最深通道, 缩到目标尺寸后再按主题色合成
                            # (每通道用translate在C层完成映射, 与原图尺寸无关的开销)
                            if (tw, th) != (w, h):
                                al = _ppm_box_avg(al, w, h, tw, th)
                            n = tw * th
                            cr = al.translate(bytes(br + (fr - br) * a // 255 for a in range(256)))
                            cg = al.translate(bytes(bgr + (fgr - bgr) * a // 255 for a in range(256)))
                            cb = al.translate(bytes(bb + (fb - bb) * a // 255 for a in range(256)))
                            out = bytearray(n * 3)
                            out[0::3] = cr
                            out[1::3] = cg
                            out[2::3] = cb
                            return b"P6\n%d %d\n255\n" % (tw, th) + bytes(out)
                        # 彩色小图: 先把"白底合成色"换算成"主题底色合成色"(每像素一次查表加法), 再盒式缩小
                        tr = [(255 - br) * a // 255 + br - 255 for a in range(256)]
                        tg = [(255 - bgr) * a // 255 + bgr - 255 for a in range(256)]
                        tb = [(255 - bb) * a // 255 + bb - 255 for a in range(256)]
                        cr = bytes([max(0, min(255, c + tr[a])) for c, a in zip(r, al)])
                        cg = bytes([max(0, min(255, c + tg[a])) for c, a in zip(g, al)])
                        cb = bytes([max(0, min(255, c + tb[a])) for c, a in zip(b, al)])
                        if (tw, th) != (w, h):
                            cr = _ppm_box_avg(cr, w, h, tw, th)
                            cg = _ppm_box_avg(cg, w, h, tw, th)
                            cb = _ppm_box_avg(cb, w, h, tw, th)
                        n = tw * th
                        out = bytearray(n * 3)
                        out[0::3] = cr
                        out[1::3] = cg
                        out[2::3] = cb
                        return b"P6\n%d %d\n255\n" % (tw, th) + bytes(out)
                    except Exception:
                        return ppm

                def _ppm_mark_failed(key, failed=True, reason="图片解码失败"):
                    """记录/清除失败原因; 同一zip路径只告警一次(不同规格不刷屏), 原因供画布提示"""
                    with self._ppm_lock:
                        if not failed:
                            self._ppm_failed.pop(key, None); return
                        self._ppm_failed[key] = reason
                        need_log = key[0] not in self._ppm_warned
                        if need_log: self._ppm_warned.add(key[0])
                    if need_log: logger.warning(f"图片解码失败: {key[0]} - {reason}")

                def _ppm_fail_reason(zp, spec, bg='1E1E1E'):
                    """取该图该规格的失败原因(空串=未失败); 供预览画布显示具体原因"""
                    with self._ppm_lock:
                        return self._ppm_failed.get((zp, spec, bg), "")

                def _get_ppm(zp, spec, low=False, bg='1E1E1E'):
                    """imgd子命令解码本地图片→P6字节 spec="0"原尺寸/"N"最长边/"WxH"盒式适配(等比缩小仅缩不放)
                    low=True: 预热调用 降子进程优先级(BELOW_NORMAL)给UI现场解码让路
                    ppm_cache 64MB字节上限 失败None; bg=透明像素合成背景色(阅读浅色主题传FFFFFF)"""
                    key = (zp, spec, bg)
                    with self._ppm_lock:
                        blob = ppm_cache.get(key)
                        if blob is not None:
                            ppm_cache.move_to_end(key); _ppm_mark_failed(key, False)
                    if blob is not None: return _ppm_unpack(blob)
                    with self._ppm_lock:
                        if key in self._ppm_failed: return None  # 已知缺失/损坏: 不再重复起子进程/刷日志
                    if not _IMG_EXE.exists():
                        _ppm_mark_failed(key, reason=f"解码程序不存在: {_IMG_EXE}"); return None
                    local = _img_local(zp)
                    if local is None:
                        _ppm_mark_failed(key, reason="图片文件不存在或解压失败"); return None
                    if local.is_dir():
                        _ppm_mark_failed(key, reason=f"图片路径是目录: {local}"); return None
                    try:
                        flags = subprocess.CREATE_NO_WINDOW if os.name == "nt" else 0
                        if low and os.name == "nt": flags |= 0x00004000  # BELOW_NORMAL_PRIORITY_CLASS
                        r = subprocess.run([str(_IMG_EXE), "imgd", str(local), str(spec), bg],
                                           capture_output=True, timeout=30, creationflags=flags)
                    except Exception as ex:
                        _ppm_mark_failed(key, reason=f"imgd调用异常: {ex}"); return None
                    if r.returncode != 0 or not r.stdout.startswith(b'P6'):
                        err = (r.stderr or b'').decode('utf-8', 'replace').strip()
                        _ppm_mark_failed(key, reason=f"imgd返回错误 rc={r.returncode}: {err[:160] or '无错误输出'}")
                        return None
                    try:  # imgd在stderr输出原始分辨率(缩放前) 供按钮行显示
                        if m := re.search(r"imgd-orig (\d+)x(\d+)", r.stderr.decode("ascii", "ignore")):
                            imgv["img_dims"][zp] = (int(m.group(1)), int(m.group(2)))
                    except Exception: pass
                    blob = _ppm_pack(r.stdout)  # zlib压缩数~十~百ms: 必须在锁外完成——预热线程4并行时若持锁压缩,
                    # UI线程取图会阻塞在锁上, 切章时出现卡顿
                    with self._ppm_lock:
                        ppm_cache[key] = blob  # 缓存zlib压缩位图(照片1.5-2x/插画3-5x) 内存占用大幅降低
                        _ppm_mark_failed(key, False)
                        try:
                            # 原尺寸条目按数量上限(只留预取窗口+余量): 整本预解会占用较多缓存。
                            # gaiji等小条目(<256KB)不计入(墨迹化解码走"0")。
                            # 被逐出的图翻到时由预取/按需重解(一次性子进程解码)。
                            zero_cnt = sum(1 for k, v in ppm_cache.items()
                                           if k[1] == "0" and len(v) > 262144)
                            while zero_cnt > 10 and ppm_cache:
                                k0 = next((k for k, v in ppm_cache.items()
                                           if k[1] == "0" and len(v) > 262144), None)
                                if k0 is None: break
                                self._img_warm.discard(k0)  # 解除预热标记: 翻回时允许重新解码
                                ppm_cache.pop(k0)
                                zero_cnt -= 1
                        except Exception: pass
                        try:  # 字节总量上限128MB(压缩位图; 全尺寸缓存保流畅切换, 逐出优先"0"原尺寸条目(大) 保住盒式小条目)
                            total = sum(len(v) for v in ppm_cache.values())
                            while total > 128 * 1024 * 1024 and ppm_cache:
                                k0 = next((k for k, v in ppm_cache.items() if k[1] == "0"), None)
                                total -= len(ppm_cache.pop(k0 or next(iter(ppm_cache)))[1])
                        except Exception: pass
                    return r.stdout

                _IMG_MANY = [None]  # imgd-many(批量解码)支持探测: None=未探测 True=支持 False=不支持

                def _ppm_prefetch_many(zps, spec, bg='1E1E1E'):
                    """批量预解码(单次子进程 imgd-many): 预取场景一次解N张进压缩缓存,
                    消除逐张子进程启动开销。不支持批量子命令时自动逐张回退;
                    回退路径不写失败负缓存(换新exe后立即可用)。"""
                    todo = []
                    with self._ppm_lock:
                        for zp in zps:
                            if not zp: continue
                            key = (zp, spec, bg)
                            if key in ppm_cache or key in self._ppm_failed or key in self._ppm_pending:
                                continue
                            self._ppm_pending.add(key)
                            todo.append(key)
                    if not todo: return
                    if _IMG_MANY[0] is False:
                        with self._ppm_lock:
                            for k in todo: self._ppm_pending.discard(k)
                        for k in todo:
                            _request_ppm(k[0], k[1], lambda: True, k[2])
                        return

                    def _task():
                        try:
                            # zp是zip内路径: 必须先转解压后的本地路径(与_get_ppm同源), 否则exe读不到文件
                            # (此前漏了这步, 预取窗口的图全部IMGD-ERR并被误标失败负缓存=翻到永远解码失败)
                            keys, bad = [], []
                            for k in todo:
                                lp = _img_local_cached(k[0]) or _img_local(k[0])
                                if lp is None:
                                    _ppm_mark_failed(k, reason="图片文件不存在或解压失败")
                                    bad.append(k)
                                else:
                                    keys.append((k, str(lp)))
                            if not keys: return
                            try:
                                flags = subprocess.CREATE_NO_WINDOW if os.name == "nt" else 0
                                if os.name == "nt": flags |= 0x00004000
                                r = subprocess.run([str(_IMG_EXE), "imgd-many", spec, bg] + [lp for _, lp in keys],
                                                   capture_output=True, timeout=120, creationflags=flags)
                            except Exception as ex:
                                logger.debug(f"imgd-many调用异常: {ex}")
                                _IMG_MANY[0] = False
                                with self._ppm_lock:
                                    for k in todo: self._ppm_pending.discard(k)
                                for k in todo:
                                    _request_ppm(k[0], k[1], lambda: True, k[2])
                                return
                            buf = r.stdout or b''
                            pos, idx, ok = 0, 0, True
                            with self._ppm_lock:
                                while pos < len(buf):
                                    nl = buf.find(b'\n', pos)
                                    if nl < 0: ok = False; break
                                    line = buf[pos:nl]
                                    if line.startswith(b'IMGD-ERR'):
                                        # 单张解码失败: 标记该张(真实解码错误), 其余继续
                                        try: i = int(line[8:])
                                        except Exception: ok = False; break
                                        if i < len(keys):
                                            _ppm_mark_failed(keys[i][0], reason="imgd-many解码失败")
                                        idx = i + 1
                                        pos = nl + 1
                                    elif line.startswith(b'IMGD '):
                                        try: ln = int(line[5:])
                                        except Exception: ok = False; break
                                        blob = buf[nl + 1:nl + 1 + ln]
                                        if len(blob) != ln or idx >= len(keys): ok = False; break
                                        ppm_cache[keys[idx][0]] = _ppm_pack(blob)  # 锁内pack: 后台线程无UI竞争
                                        idx += 1
                                        pos = nl + 1 + ln
                                    else:
                                        ok = False; break
                                if r.returncode != 0 and idx == 0:
                                    # 无批量子命令(rc!=0且无任何帧): 探测失败→回退
                                    _IMG_MANY[0] = False
                                elif ok:
                                    _IMG_MANY[0] = True
                                rest = keys[idx:] if idx < len(keys) else []
                                if not ok or _IMG_MANY[0] is False:
                                    for k in rest: self._ppm_pending.discard(k[0])
                                else:
                                    try:  # 与_get_ppm同款字节总量上限(批量插入后同样执行)
                                        total = sum(len(v) for v in ppm_cache.values())
                                        while total > 128 * 1024 * 1024 and ppm_cache:
                                            k0 = next((k for k, v in ppm_cache.items() if k[1] == "0"), None)
                                            total -= len(ppm_cache.pop(k0 or next(iter(ppm_cache)))[1])
                                    except Exception: pass
                            if not ok or _IMG_MANY[0] is False:
                                for k in keys[idx:]:
                                    _request_ppm(k[0][0], k[0][1], lambda: True, k[0][2])
                        finally:
                            with self._ppm_lock:
                                for k in todo: self._ppm_pending.discard(k)
                    try:
                        self._decode_pool.submit(_task)
                    except RuntimeError:
                        with self._ppm_lock:  # 关窗时池已shutdown: 撤回pending
                            for k in todo: self._ppm_pending.discard(k)

                def _ppm_spec(mode):
                    """把图片显示模式归一为规格字符串。"""
                    return "0" if mode == "full" else (mode[1:] if mode.startswith("p") else mode)

                def _ppm_pending(zp, spec, bg='1E1E1E'):
                    """判断某图片规格是否正在后台生成。"""
                    with self._ppm_lock:
                        return (zp, spec, bg) in self._ppm_pending

                def _request_ppm(zp, spec, done, bg='1E1E1E'):
                    """缓存未命中时后台解码(不阻塞开窗/切图); 同一(zp,spec,bg)只解一次 完成后回UI线程重绘"""
                    key = (zp, spec, bg)
                    hit = False
                    with self._ppm_lock:
                        if key in ppm_cache:  # 已解码(可能刚被预热线程解完): 也必须回调 否则宿主永远停在占位图
                            self._ppm_done.append((win, done)); hit = True
                        elif key in self._ppm_failed: return
                        else:
                            waiters = self._ppm_waiters.setdefault(key, [])
                            if key in self._ppm_pending:  # 已有解码在跑: 只挂新等待者 不再重复起任务
                                waiters.append((win, done)); return
                            self._ppm_pending.add(key)
                            waiters.append((win, done))
                    _start_ppm_drain()  # 必须有UI线程执行者, 否则完成回调全堆在队列里 图片永远不显示
                    if hit: return
                    def _task():
                        """后台生成指定图片的 PPM。"""
                        try:
                            _get_ppm(zp, spec, bg=bg)
                        except Exception as ex:
                            _ppm_mark_failed(key, reason=f"后台解码异常: {ex}")
                        finally:
                            with self._ppm_lock:
                                self._ppm_pending.discard(key)
                                waiters = self._ppm_waiters.pop(key, [])
                                # 禁止后台线程触Tk: 交给UI轮询队列执行(winfo_exists/after均须主线程)
                                self._ppm_done.extend(waiters)
                    try:
                        self._decode_pool.submit(_task)
                    except RuntimeError:
                        with self._ppm_lock:  # 关窗时池已shutdown: 撤回等待项 避免残留
                            self._ppm_pending.discard(key); self._ppm_waiters.pop(key, None)

                _drain_key = str(win)

                def _start_ppm_drain():
                    """确保解码完成回调有UI线程执行者(每个宿主窗口一条轮询链)"""
                    if _drain_key in self._ppm_drain: return
                    self._ppm_drain[_drain_key] = True
                    try:
                        if win.winfo_exists(): win.after(30, _drain_ppm_done)
                        else: self._ppm_drain.pop(_drain_key, None)
                    except Exception:
                        self._ppm_drain.pop(_drain_key, None)

                def _drain_ppm_done():
                    """UI线程轮询后台解码完成队列: 立即重绘+150ms补绘(宿主可能尚未布局完成)"""
                    with self._ppm_lock:
                        done_items = self._ppm_done[:]
                        self._ppm_done.clear()
                        more = bool(self._ppm_pending) or bool(self._ppm_done)
                    for w, cb in done_items:
                        try:
                            # 回调返回 False 表示宿主尚未布局(尺寸守卫跳过绘制): 才补绘一次
                            # 成功绘制不再重复回调 否则同一图会触发两次 set_images(多删多建一行 item)
                            if w.winfo_exists() and cb() is False:
                                w.after(150, cb)
                        except Exception as ex:
                            logger.warning(f"图片解码完成回调失败: {ex}")
                    if not more:  # 队列空且没有解码在跑: 停轮询(下次_request_ppm重新启动)
                        self._ppm_drain.pop(_drain_key, None); return
                    try:
                        if win.winfo_exists(): win.after(80, _drain_ppm_done)
                        else: self._ppm_drain.pop(_drain_key, None)
                    except Exception:
                        self._ppm_drain.pop(_drain_key, None)

                def _img_photo(zp, mode, bg='1E1E1E', ink=None):
                    """(zp, mode, bg, ink)取PhotoImage: mode="full"(原尺寸)/"p<W>x<H>"(盒式等比适配到WxH内 不放大)
                    ink=(前景色, 背景色): 透明底小图(gaiji字形)按墨迹重绘, 深色主题下深色字形不会消失
                    缓存命中直接构造PhotoImage; 未命中后台解码后回调重绘(不显示极小临时图 不阻塞开窗)"""
                    key = (zp, mode, bg, ink)
                    cache = photos_ink if ink is not None else (photos_full if mode == "full" else photos)
                    if key in cache:
                        cache.move_to_end(key)
                        return cache[key]
                    spec = _ppm_spec(mode)
                    dec_bg = 'FFFFFF' if ink else bg  # 墨迹化按"白底合成"解码, 再由亮度反推透明度
                    if ink:
                        # 墨迹化必须按原尺寸解码(先缩透明度再盒式缩小), 否则细笔画被洗成浅灰=看不见
                        spec, box = "0", _img_spec_dims(mode)
                    else:
                        box = None
                    with self._ppm_lock:
                        cached = (zp, spec, dec_bg) in ppm_cache
                        failed = (zp, spec, dec_bg) in self._ppm_failed
                    if not cached:
                        if not failed: _request_ppm(zp, spec, _img_repaint, dec_bg)
                        return None  # 单图后台解码中/已确认失败: 宿主留空 完成后重绘(失败不再重试)
                    local = _img_local_cached(zp) or _img_local(zp)
                    if local is None: return None
                    ph = None
                    if not ink and mode == "full" and local.suffix.lower() in _IMG_NATIVE:
                        try: ph = tk.PhotoImage(master=win, file=str(local))
                        except Exception as ex:
                            logger.debug(f"原生图片加载失败，改用imgd结果: {zp} - {ex}")
                            ph = None
                    if ph is None:
                        data = _get_ppm(zp, spec, bg=dec_bg)  # 命中缓存
                        if data is None: return None
                        if ink: data = _ppm_to_ink(data, ink[0], ink[1], box)
                        try: ph = tk.PhotoImage(master=win, data=data)  # 原始P6字节可被Tk photo自动识别 base64串反而识别失败
                        except Exception as ex:
                            _ppm_mark_failed((zp, spec, dec_bg), reason=f"Tk图片构造失败: {ex}")
                            return None
                    if ink is not None:
                        photos_ink[key] = ph
                        while len(photos_ink) > 64: photos_ink.popitem(last=False)  # 小图多而廉价: 分仓防挤占大图位
                    elif mode == "full":
                        photos_full[key] = ph
                        while len(photos_full) > 3: photos_full.popitem(last=False)  # 原尺寸只保留当前工作集
                    else:
                        photos[key] = ph
                        while len(photos) > 20: photos.popitem(last=False)  # 盒式位图只装工作集, 其余按需物化
                    return ph

                # ===== 阅读模式图片/点击同步: 复用imgd解码链路 图片按name插入/延迟替换 =====
                reader_state['placeholder'] = tk.PhotoImage(master=win, width=16, height=10)
                try: reader_state['placeholder'].put("#C8C8C8", to=(0, 0, 15, 9))
                except tk.TclError: pass

                def _reader_editable(on):
                    """Canvas 没有插入点/编辑态, 天然只读; 保留此入口仅为兼容旧调用点"""
                    return

                def _clear_reader_images(relayout=True):
                    """清空阅读窗图片缓存并可触发重排。"""
                    reader_img_names.clear(); reader_state['imgs'].clear()
                    if cview is not None: cview.clear_images(relayout=relayout)

                def _common_img_spec(width=None, height=None):
                    """阅读窗图片规格: 只按阅读窗自身宽高算。
                    (旧实现把源码Text和阅读窗宽度取min, 侧栏面板的窄规格也会被带进来,
                    导致封面图首次打开大、切回来变小; 现在不再参考侧栏 img_box_spec)
                    width/height: 阅读窗尚未映射(winfo返回1)时传入的预期尺寸"""
                    try: rw = int(width or (reader_cv.winfo_width() if reader_cv is not None else 0) or 0)
                    except Exception: rw = 0
                    if rw <= 100:  # 未映射: 退回上次渲染宽度
                        try: rw = int(reader_state.get('render_w') or 0)
                        except Exception: rw = 0
                    if rw <= 100: rw = 720
                    try: rh = int(height or (reader_cv.winfo_height() if reader_cv is not None else 0) or 0)
                    except Exception: rh = 0
                    if rh <= 100:  # 未映射: 停靠/浮窗都与预览窗同高, 用它估(扣掉按钮栏)
                        try: rh = int(win.winfo_height() or 0) - 40
                        except Exception: rh = 0
                    if rh <= 100: rh = 600
                    try: ratio = float(self._reader_settings.get('img_ratio', 0.8) or 0.8)
                    except Exception: ratio = 0.8
                    ratio = 0.2 if ratio < 0.2 else (1.0 if ratio > 1.0 else ratio)  # 图片高度占比(可调)
                    w = max(280, min(1600, rw - 40))          # 图宽=阅读窗整宽(留左右边距)
                    h = max(240, min(2000, int(rh * ratio)))
                    # 规格量化到 32px 网格(向上取整): 拉伸窗口只在跨档时才产生新规格,
                    # 相邻尺寸复用同一份解码缓存, 避免逐像素拉伸反复整篇重渲染+重解码
                    w = min(1600, -(-w // 32) * 32)
                    h = min(2016, -(-h // 32) * 32)
                    return f"p{w}x{h}"

                def _img_spec_dims(spec):
                    """从规格字符串解析图片像素尺寸。"""
                    try:
                        m = re.match(r"p(\d+)x(\d+)", spec or "")
                        return (int(m.group(1)), int(m.group(2))) if m else None
                    except Exception:
                        return None

                def _img_fit_dims(zp, spec):
                    """按显示规格算图片最终尺寸(不解码): 原始尺寸来自文件头缓存(_img_orig_dims已填),
                    盒式等比缩小不放大; 取整与imgd的round(半远离零)一致。
                    版面正确性只依赖尺寸——位图可延后物化(见_render_reader的_mat_tick)。"""
                    d = self._img_dims_shared.get(zp)
                    if not d or not d[0] or not d[1]: return None
                    w0, h0 = int(d[0]), int(d[1])
                    if spec in ("0", None, ""): return (w0, h0)
                    m = re.match(r"p(\d+)x(\d+)", str(spec))
                    if not m: return (w0, h0)
                    W, H = int(m.group(1)), int(m.group(2))
                    r = min(W / w0, H / h0, 1.0)
                    if r >= 1.0: return (w0, h0)
                    return (max(1, int(w0 * r + 0.5)), max(1, int(h0 * r + 0.5)))

                def _img_spec_changed(w, h):
                    """阅读窗宽高变化后图片规格是否已明显不同(容差24px: 避免逐像素抖动就整篇重渲染)"""
                    cur = _img_spec_dims(reader_state.get('img_spec'))
                    if not cur: return False
                    nxt = _img_spec_dims(_common_img_spec(w, h))
                    if not nxt: return False
                    return abs(cur[0] - nxt[0]) >= 24 or abs(cur[1] - nxt[1]) >= 24

                def _inline_img_spec():
                    """行内小图(gaiji字形/脚注图标)规格: 1.3em 见方。
                    量化到32px网格, 与整宽规格共用同一套解码缓存/预热逻辑。"""
                    try:
                        f = cview.fonts.get('base')
                        em = int(f.metrics('ascent')) + int(f.metrics('descent'))
                    except Exception:
                        em = 20
                    side = max(16, min(128, int(em * 1.3)))
                    side = min(128, -(-side // 32) * 32)  # 量化到32px网格(向上取整)
                    return f"p{side}x{side}"

                def _img_orig_dims(zps):
                    """批量补全图片原始宽高+透明标记: 已解码过的直接查(解码回填), 其余只读zip文件头。
                    不读CSS、不解码整图 -> 每张图首次判定的开销只有一次文件头读取, 之后全命中缓存。"""
                    todo = [zp for zp in zps if zp not in self._img_alpha_shared]
                    if not todo: return
                    try:
                        with zipfile.ZipFile(self.epub_path, 'r') as z:
                            for zp in todo:
                                head = None
                                if zp in self.modified_files:  # 编辑过(或已删除)的图: 用内存里的字节
                                    head = (self.modified_files.get(zp) or b'')[:65536]
                                else:
                                    try:
                                        if z.getinfo(zp).file_size <= 32 * 1024 * 1024:
                                            with z.open(zp) as f: head = f.read(65536)
                                    except Exception:
                                        self._img_alpha_shared[zp] = False; continue
                                if not head:
                                    self._img_alpha_shared[zp] = False; continue
                                d = _img_head_dims(head)
                                if d: self._img_dims_shared[zp] = d
                                self._img_alpha_shared[zp] = _img_head_alpha(head)
                    except Exception as ex:
                        logger.debug(f"阅读窗读图片文件头失败: {ex}")

                def _inline_img_specs(view):
                    """行内图规格表 {显示偏移: 规格} + 可"墨迹化"的图集合:
                    只有"同一行还有文字 且 原图<300x300"的图改用1.3em(这类多是gaiji字形,
                    按整宽放大会撑满一行); 其余图片(插图/封面/独占一行的图)保持阅读窗整宽。
                    可墨迹化 = 原图<300x300 + 图片含透明像素(深色主题下按主题色重绘字形, 否则深色字形看不见);
                    独占一行的透明gaiji(<div><img/></div>)同样要墨迹化, 所以不再要求行内。"""
                    if not view.images: return {}, set()
                    # 顺带读完本章所有图片文件头(宽高+是否透明), 供行内判定和换主题时重新合成
                    _img_orig_dims([_resolve_img_zip(src) for off, src in view.images])
                    inline = getattr(view, 'img_inline', None) or ()
                    specs, inks = {}, set()
                    for off, src in view.images:
                        zp = _resolve_img_zip(src)
                        d = self._img_dims_shared.get(zp)
                        if not d or d[0] >= 300 or d[1] >= 300: continue
                        if off in inline: specs[off] = _inline_img_spec()
                        if self._img_alpha_shared.get(zp): inks.add(off)
                    return specs, inks

                def _ensure_reader_current():
                    """源码被编辑后确保阅读窗内容同步。"""
                    if cview is None or state.get("loading"): return
                    # 未编辑过就不做全文比对: 拖拽选区时每个Motion都会进来, 大文件txt.get是O(N)
                    if reader_state.get('src_rev') == state.get('src_rev', 0): return
                    content = txt.get("1.0", "end-1c")
                    if reader_state.get('source') != content: _render_reader(reset_scroll=False)
                    else: reader_state['src_rev'] = state.get('src_rev', 0)

                # 同步定位挂起: 分块排版还没排完时 layout 只含前半部分, 拿它算出的 y 会贴底,
                # 表现为"序号跳了但阅读窗停在文末"。所以定位推迟到版面最终就绪(on_layout_ready)。
                # span=已换算好的显示偏移(版面就绪但还没滚); src=还没法换算的源码偏移
                # (正文补插/换文件期间 src_map 还是旧的, 等新版面就绪后再换算, 不依赖轮询次数)
                _reveal_pending = {'span': None, 'src': None, 'mark': True}

                # 多文件版面缓存: 键=文件+正文哈希+排版规格, 来回切文件(含往回切)直接命中已排好的整版版面
                # 按文件+规格缓存多份版面, 往回切时无需整篇重排
                # 容量8: 条目只存版面与图片描述(见_layout_put, 不钉PhotoImage), 大章节单份版面3~10MB,
                # 覆盖"顺序+倒序来回切"的章节组(槽位不足时重排走分块首屏, 锚点定位要等排完=卡慢)
                _LAYOUT_CACHE_MAX = 8

                def _layout_store():
                    """取(必要时创建)多文件版面缓存。"""
                    lru = reader_state.get('layout_lru')
                    if lru is None:
                        lru = reader_state['layout_lru'] = OrderedDict()
                    return lru

                def _layout_put(key, lay, imgs=None):
                    """存入某个文件/规格的整版版面(超出容量挤掉最久未用的)。

                    条目只存可重建的图片描述, 不保留 PhotoImage: 位图寿命交给 photos LRU 管理,
                    避免版面缓存按章钉住整章位图。行内 _xs 命中测试坐标表在复用时惰性重算。"""
                    if key is None or lay is None: return
                    if getattr(lay, 'lines', None):
                        for _ln in lay.lines:
                            for _c in _ln.cells:
                                _c._xs = None
                    desc = {}
                    for _off, _rec in (imgs or {}).items():
                        desc[_off] = {k: _rec[k] for k in ('src', 'zp', 'spec', 'ink', 'w', 'h')
                                      if k in _rec}
                    lru = _layout_store()
                    lru[key] = (lay, desc)
                    lru.move_to_end(key)
                    while len(lru) > _LAYOUT_CACHE_MAX: lru.popitem(last=False)

                def _layout_get(key):
                    """取该文件/规格的整版版面(命中则刷新使用顺序)。"""
                    if key is None: return None
                    lru = _layout_store()
                    ent = lru.get(key)
                    if ent is not None: lru.move_to_end(key)
                    return ent

                def _layout_clear():
                    """清空版面缓存(图片规格/主题/宽度变化后旧版面里的图尺寸已失效)。"""
                    reader_state['layout_lru'] = None

                # 解析结果缓存(ReaderView): 键=文件+正文哈希(与版面键不同, 不含排版规格——
                # 解析只取决于源码内容, 字体/字号/宽度/主题变化都不影响它)。
                # 切文件时txt的delete/insert会增src_rev, 键含src_rev会导致每次切章都全量重析;
                # _warm_text_ahead预热相邻章时解析过一遍却把结果丢弃, 也因为没有这个缓存可存。
                # 多槽后: 预热过的章切过去0ms解析, 来回切直接命中; 正文编辑后哈希变化自动失效。
                # 解析产物按正文缓存; 槽位与总字符上限共同限制占用。
                # 另设总显示字符上限: 单章超长的书按量逐出(src_map是逐字int列表, 100万字≈45MB),
                # 防个别巨型章节把缓存撑爆; 超限时先逐最久未用的(当前章刚刷新过序, 不会被逐)。
                _VIEW_CACHE_MAX = 16
                _VIEW_CACHE_MAX_CHARS = 3_000_000

                def _view_store():
                    """取(必要时创建)解析结果缓存。"""
                    lru = reader_state.get('view_lru')
                    if lru is None:
                        lru = reader_state['view_lru'] = OrderedDict()
                    return lru

                def _reader_view_key(path=None, content=None):
                    """构造解析缓存键: 文件+正文哈希(不用src_rev, 见上)。"""
                    if not content:
                        content = reader_state.get('source')
                    if not content:
                        return None
                    return (path or state.get('current_file'), hash(content))

                def _view_put(key, view):
                    """存入某章的解析结果(槽位数/总字符超限都按最久未用逐出)。"""
                    if key is None or view is None: return
                    lru = _view_store()
                    lru[key] = view
                    lru.move_to_end(key)
                    while len(lru) > _VIEW_CACHE_MAX or (
                            _VIEW_CACHE_MAX_CHARS
                            and sum(len(v.text) for v in lru.values()) > _VIEW_CACHE_MAX_CHARS):
                        if len(lru) <= 1: break   # 只剩当前章: 保留(逐了也得重析)
                        lru.popitem(last=False)

                def _view_get(key):
                    """取某章的解析结果(命中则刷新使用顺序)。"""
                    if key is None: return None
                    lru = _view_store()
                    ent = lru.get(key)
                    if ent is not None: lru.move_to_end(key)
                    return ent

                def _reader_layout_key(width, path=None, content=None):
                    """构造版面缓存键: 文件+正文哈希+宽度/行距/字体/字号/主题
                    (不能用 src_rev: 切文件时的 delete/insert 也会让版本号自增, 每次回来都变成新键 -> 永远命不中)
                    渲染与预热必须共用这一套口径, 否则预热排好的版面切过去命不中"""
                    if content is None:
                        content = reader_state.get('source')
                    if content is None: return None
                    return (path or state.get('current_file'), hash(content), int(width or 0) or 600,
                            round(float(cview.line_spacing), 3) if cview is not None else 1.0,
                            reader_font_var.get(), int(reader_size_var.get()), reader_theme_var.get())

                def _reader_layout_ready():
                    """当前阅读窗版面是否已排完(分块排版未完成时不能用于定位)。"""
                    ent = _layout_get(reader_state.get('layout_key'))
                    if not ent or ent[0] is None:
                        return False
                    try:
                        if cview is None or cview.layout is not ent[0]:
                            return False
                        # 分块排版中途 apply_layout 也会换 layout: 只有整版排完才可用于定位
                        return bool(getattr(cview, 'layout_final', False))
                    except Exception:
                        return False

                def _apply_pending_reveal():
                    """落地挂起的同步定位: 版面就绪后把目标滚到视口上部 1/3(翻页模式则翻到所在页)。

                    src 挂起项在此刻才换算(此时 src_map 已是新版面的), 同时补上选区/游标;
                    mark=False 的挂起项(目录跳转)只滚动定位, 不标选区/游标。"""
                    span = _reveal_pending.get('span')
                    src = _reveal_pending.get('src')
                    if not span and not src:
                        return
                    if cview is None or not reader_state.get('text'):
                        return
                    if state.get('loading') or not _reader_layout_ready():
                        return
                    mark = bool(_reveal_pending.get('mark', True))
                    _reveal_pending['span'] = None
                    _reveal_pending['src'] = None
                    _reveal_pending['mark'] = True
                    text = reader_state.get('text') or ''
                    try:
                        if src:
                            dspan = _span_src_to_disp(src)
                            if not dspan:
                                dspan = (_src_off_to_disp(src[0]),) * 2
                            ds, de = dspan
                            if de <= ds: de = min(ds + 1, len(text))
                            has_sel = mark and src[1] is not None and src[1] > src[0]
                            if not mark: cview.set_selection(None, None)  # 只定位: 清掉选区与游标
                            elif has_sel: cview.set_selection(ds, de)
                            else: cview.set_cursor(ds)
                        else:
                            ds, de = span
                            has_sel = bool(de and de > ds)
                        if cview.page_mode:
                            h = cview.page_height()
                            y = cview.layout.offset_y(ds)
                            # 页首按行顶对齐: 目标行所在页 = 页首表二分, 不能用 y//h(会落在半行处)
                            cview._goto_page(cview.layout.page_of_y(y, h, cview.pad_y))
                            cview.notify_page()
                        else:
                            cview.reveal_offset(ds, de if (has_sel and de > ds + 1) else None)
                    except Exception:
                        pass

                def _sync_reader_from_source(src_off, src_end=None, mark=True):
                    """源码Text点击/跳转 → 阅读窗对应位置; 有完整选区时同步整段选区。
                    src_end: 显式给定时按 [src_off, src_end) 同步选区(搜索命中用, 不依赖源码当前选区)。
                    mark=False: 只滚动定位, 不设选区/游标(目录跳转用: 跳过去不该在阅读窗留色块)。"""
                    if not reader_mode_var.get() or cview is None: return
                    # 正文还在分批补插 / 阅读窗还没排过: 此刻 reader_state 里是旧文件映射,
                    # 直接换算会指到完全不同的位置(搜索跳转后阅读窗不动就是这个原因), 等就绪再来一次
                    if state.get('loading') or not (reader_state.get('text') or ''):
                        # 记下源码偏移而不是换算结果: 新版面就绪后 src_map 才准确, 由排版完成回调落地
                        _reveal_pending['src'] = (src_off, src_end)
                        _reveal_pending['span'] = None
                        _reveal_pending['mark'] = bool(mark)
                        try:
                            win.after(40, lambda off=src_off, end=src_end, mk=mark:
                                      _retry_reader_sync(off, end, mark=mk))
                        except tk.TclError:
                            pass
                        return
                    _ensure_reader_current()
                    text = reader_state.get('text') or ''
                    if not text: return
                    # 显式给了命中区间(搜索跳转)时以它为准: 源码里可能残留上一次手动选区的sel标签,
                    # 若仍优先取sel, 阅读窗会同步到旧选区而不是搜索命中的位置
                    src_sel = _src_sel_offsets() if (src_end is None and mark) else None
                    has_sel = bool(src_sel) or bool(src_end is not None and src_end > src_off)
                    span = src_sel or ((src_off, src_end) if (src_end or 0) > src_off
                                       else (src_off, src_off + 1))
                    dspan = _span_src_to_disp(span)
                    if not dspan:
                        dspan = (_src_off_to_disp(src_off),) * 2
                    ds, de = dspan
                    if de <= ds: de = min(ds + 1, len(text))
                    try:
                        txt.tag_remove("sync_cursor", "1.0", "end")  # 源码此刻是驱动侧: 清掉它作为被动侧时的游标高亮
                        if not mark:
                            cview.set_selection(None, None)  # 只定位不标色: 清掉选区与游标
                        elif has_sel: cview.set_selection(ds, de)   # 整段选区
                        else: cview.set_cursor(ds)                # 单点游标
                    except tk.TclError: pass
                    # 定位: 版面已就绪就立刻滚(目标落在视口上部 1/3, 保留下文), 否则挂起等排版完成
                    _reveal_pending['src'] = None
                    _reveal_pending['mark'] = bool(mark)
                    _reveal_pending['span'] = (ds, de if (has_sel and mark) else None)
                    _apply_pending_reveal()

                def _retry_reader_sync(src_off, src_end=None, n=0, mark=True):
                    """正文补插/首排未完成时轮询等待, 就绪后再同步一次阅读窗位置。"""
                    if n >= 100 or not reader_mode_var.get() or cview is None:
                        return
                    if state.get('loading') or not (reader_state.get('text') or ''):
                        try:
                            win.after(40, lambda: _retry_reader_sync(src_off, src_end, n + 1, mark))
                        except tk.TclError:
                            pass
                        return
                    _sync_reader_from_source(src_off, src_end, mark=mark)

                # 阅读区->源码 同步队列: 每个事件循环只落地一次, 用最新选区
                # (旧实现每个<B1-Motion>都排一个after_idle并全文tag_remove, 快速拖动会堆积上百次全文扫描)
                _rsync = {'pending': None, 'scheduled': False}

                def _flush_reader_sync():
                    """执行挂起的阅读窗同步任务。"""
                    _rsync['scheduled'] = False
                    job = _rsync['pending']
                    _rsync['pending'] = None
                    if job is None: return
                    _sync_source_from_reader(*job)

                def _queue_reader_sync(disp, span):
                    """合并调度阅读窗同步(防抖)。"""
                    _rsync['pending'] = (disp, span)
                    if _rsync['scheduled']: return
                    _rsync['scheduled'] = True
                    win.after_idle(_flush_reader_sync)

                def _txt_reveal(sidx, eidx=None):
                    """源码区同步定位: 已在视口舒适区就不动, 否则把目标抬到视口上部约 1/3。

                    Tk Text 的 see 只保证贴边可见(目标停在底边), 与阅读窗的同步跳转对不上;
                    这里先看 dlineinfo(仅对视口内行有效), 行在视口外就先 see 再按像素修正。
                    """
                    try:
                        h = txt.winfo_height() or 400
                        margin = min(72, h // 5)
                        info = txt.dlineinfo(sidx)
                        if info is not None:
                            y, lh = info[1], info[3]
                            end_y = y + lh
                            if eidx:
                                einfo = txt.dlineinfo(eidx)
                                if einfo is not None: end_y = einfo[1] + einfo[3]
                            span_h = max(0, end_y - y)
                            if span_h <= h - 2 * margin:
                                if margin <= y and end_y <= h - margin: return
                                target = y - (h - span_h) // 2
                            else:
                                if margin <= y <= h - margin - lh: return
                                target = y - h // 3
                            delta = int(y - target)
                            if delta: txt.yview_scroll(delta, 'pixels')
                            return
                        txt.see(sidx)  # 目标在视口外: 先贴边可见, 再按像素抬到上部 1/3
                        info = txt.dlineinfo(sidx)
                        if info is None: return
                        delta = int(info[1] - h // 3)
                        if delta: txt.yview_scroll(delta, 'pixels')
                    except tk.TclError:
                        pass

                def _sync_source_from_reader(disp, span=None):
                    """阅读窗点击 -> 源码Text对应位置; 有完整选区时同步整段选区。
                    span: 事件时刻捕获的显示选区(idle回调执行时_sel可能已被后续操作清空)"""
                    if disp is None and span is None: return
                    try:
                        _ensure_reader_current()   # 兜底: 源码改过就用新映射
                    except Exception:
                        pass
                    rtext = reader_state.get('text') or ''
                    if not rtext: return
                    rsel = span if span else _reader_sel_disp()
                    has_sel = bool(rsel)
                    dspan = rsel or (disp, disp + 1)
                    sspan = _span_disp_to_src(dspan)
                    if not sspan:
                        sm = reader_state.get('src_map') or []
                        if not sm or disp is None: return
                        off = sm[min(max(disp, 0), len(sm) - 1)]
                        sspan = (off, off + 1)
                    ss, se = sspan
                    try:
                        if cview is not None: cview.clear_cursor()  # 阅读窗是驱动侧
                        content = reader_state.get('source') or ''
                        slen = len(content)
                        if se <= ss: se = min(ss + 1, slen)
                        tag = "sel" if has_sel else "sync_cursor"
                        # 索引用行首表换算: 不能用 "1.0+N chars"(让Tk逐字符数, 大文件会卡住不跳转)
                        sidx = to_tk_idx(ss, content)
                        eidx = to_tk_idx(se, content)
                        txt.tag_remove("sel", "1.0", "end")
                        txt.tag_remove("sync_cursor", "1.0", "end")
                        txt.tag_add(tag, sidx, eidx)
                        txt.mark_set("insert", sidx)   # 插入光标也移过去(看起来就是"跳过去了")
                        _txt_reveal(sidx, eidx if has_sel else None)  # 目标抬到视口上部1/3, 留出下文
                    except tk.TclError: pass

                def _reader_press(e):
                    """阅读窗按下: 边缘热区先挂起待定(短按才翻页), 其余情况记拖拽锚点 + 定位源码"""
                    if cview is None: return
                    try:
                        reader_cv.focus_set()  # 键盘上下滚动要靠画布焦点
                    except tk.TclError: pass
                    # 翻页模式: 左右各一条窄热区(40~72px)。这里不立刻翻页, 只记下时刻/位置/方向,
                    # 松开时仍是"短按且没拖动"才翻页 —— 长按和从边缘起手的拖拽都归选区, 不再和翻页抢这一下
                    _step = cview.page_click_step(e.x)
                    cview._edge_press = (time.monotonic(), _step, e.x, e.y) if _step else None
                    try:
                        # 源码被改过: 先把阅读窗同步到最新(否则用的还是旧映射 -> 点哪都错位)
                        _ensure_reader_current()
                    except Exception:
                        pass
                    try:
                        disp, _ = cview.on_press(e.x, e.y)
                        if not _step:  # 边缘按下先不同步源码: 等松开确认是选字再同步, 免得翻页前源码区闪一下
                            _queue_reader_sync(disp, cview.selection())
                    except Exception:
                        pass

                def _reader_release(e):
                    """阅读窗松开: 边缘热区若仍是短按(没拖动且不足0.35秒)才翻页, 否则按选区收尾"""
                    if cview is None: return
                    _pend = cview._edge_press
                    cview._edge_press = None
                    if _pend is not None:
                        _t0, _step, _x0, _y0 = _pend
                        if (time.monotonic() - _t0) < 0.35 and abs(e.x - _x0) <= 4 and abs(e.y - _y0) <= 4:
                            cview.cancel_press()   # 短按翻页: 撤掉按下时留下的锚点/空选区
                            cview.scroll_pages(_step)
                            return
                    try:
                        disp, _cell = cview.on_release(e.x, e.y)
                        _queue_reader_sync(disp, cview.selection())
                    except Exception:
                        pass

                def _reader_motion_sync(e):
                    """阅读窗拖拽选区: 只反同步选区, 不做图片点击(否则拖过图片会连续弹浮窗)"""
                    if cview is None: return
                    _pend = cview._edge_press
                    if _pend is not None:
                        if abs(e.x - _pend[2]) <= 4 and abs(e.y - _pend[3]) <= 4:
                            return  # 手还在轻微抖动: 仍算"短按候选", 不提前当拖拽
                        cview._edge_press = None  # 真拖起来了: 撤销翻页待定, 这一下归选区
                    try:
                        disp, _cell = cview.on_drag(e.x, e.y)
                        if disp is None: return
                        _queue_reader_sync(disp, cview.selection())
                    except Exception: pass

                def _reader_goto_img(src, occurrence=0):
                    """阅读模式下跟随侧栏/浮窗翻图: 跳到同zip路径的第N个img引用并短暂高亮"""
                    if not reader_mode_var.get() or cview is None or not reader_state.get('text'): return
                    target_zp = _resolve_img_zip(src)
                    imgs = [r for r in reader_state['imgs'] if r['zp'] == target_zp]
                    if not imgs: return
                    rec = imgs[min(occurrence, len(imgs) - 1)]
                    cview.scroll_to_offset(rec['off'])
                    cview.highlight_image(rec['off'])
                    cv_now = cview

                    def _clear_img_hl(cv_=cv_now):
                        """清除图片高亮。"""
                        try:
                            if cv_ is not None and cv_.canvas.winfo_exists():
                                cv_.highlight_image(None)
                        except Exception:
                            pass
                    win.after(1500, _clear_img_hl)

                def _render_reader_progressive(view, boxes, style_ranges, images, width,
                                               lay_key=None):
                    # 分块排版: 排一段让出事件循环, 但只在"够一屏"时整屏画一次
                    # (逐段补画会让正文一行行长出来; 整屏一次出现才是正常观感)
                    """分块排版并整屏绘制阅读窗。"""
                    if cview is None: return
                    cview.set_content(view.text, boxes, style_ranges, images=images,
                                      do_relayout=False,
                                      deco=getattr(view, 'deco', ()),
                                      emph=getattr(view, 'emph', ()))
                    _imgs0 = dict(images or {})  # 渲染时点的图片记录: 切章后cview._image_at已是新章的, 落缓存不能混用

                    def _fin(lay):
                        """排版完成后缓存布局结果(含被切章转后台收尾的链路), 并落地挂起的同步定位。"""
                        if cview is not None and lay_key is not None and lay is not None:
                            same = False
                            try: same = (cview.text is view.text)
                            except Exception: pass
                            _layout_put(lay_key, lay, dict(cview._image_at) if same else _imgs0)
                        _apply_pending_reveal()
                    cview.relayout_progressive(on_layout_ready=_fin, width=width)

                def _render_reader(reset_scroll=True, width_hint=None, height_hint=None, sync=False,
                                   jump_span=None):
                    """重建阅读窗内容: 排版(纯计算) -> 画布只画视口内的行
                    整段没有中间帧, 正文/注音/图片同一趟绘制 -> 同帧同位置, 不会闪
                    jump_span: 新文件的源码偏移区间(搜索跳转): 首帧直接画在命中处, 不等全量分块排完"""
                    if not reader_mode_var.get() or cview is None: return
                    # 阅读窗可能已在回调间隙被销毁(切文件/关窗的定时器仍在跑): 画布已销毁就直接放弃,
                    # 否则 winfo_width 抛 TclError 打断 Tk 回调链
                    try:
                        if reader_cv is None or not reader_cv.winfo_exists(): return
                    except tk.TclError:
                        return
                    _pf = _reader_prof
                    _t0 = time.perf_counter() if _pf else 0
                    def _pm(tag):
                        """输出阅读窗渲染阶段耗时日志。"""
                        if _pf: print(f'[prof]   {tag} +{(time.perf_counter()-_t0)*1000:.0f}ms')
                    rev = state.get('src_rev', 0)
                    # 首次开阅读窗时代码窗正文还没插(见 load_content_to_text), 正文由 content_override 直供
                    content = reader_dock_state.get('content_override')
                    if content is None:
                        content = txt.get("1.0", "end-1c")
                    # 解析缓存键=文件+正文哈希(不含src_rev): 切文件时的delete/insert会增版本号,
                    # 含rev的键会导致每次切章都全量重析; 正文没变(改宽度/换主题/来回切)时直接复用
                    _vk = _reader_view_key(state.get('current_file'), content)
                    view = _view_get(_vk)
                    if view is None:
                        view = build_reader_view(content)
                        _view_put(_vk, view)
                    _pm('view')
                    reader_state['source'] = content
                    reader_state['src_rev'] = rev
                    reader_state['text'], reader_state['src_map'] = view.text, view.src_map
                    reader_state['headings'] = view.headings
                    # 跳转落点(显示偏移): src_map 已是新文件的, 此刻就能换算, 不必等排版完成
                    _jtgt = None
                    if jump_span:
                        try:
                            _jtgt = int(_src_off_to_disp(int(jump_span[0])))
                        except Exception:
                            _jtgt = None
                        if not _jtgt:
                            # 命中就在文首: 首屏本来就在那里, 没必要为它放弃分块排版(全量排更慢)
                            _jtgt = None
                    imgg = _apply_reader_style()
                    # 深色主题下透明底小图(gaiji字形)按墨迹重绘: 深色字形在深色底上会消失
                    ink = None
                    if reader_theme_var.get() == 'dark':
                        ink = (_reader_theme_colors()[1].lstrip('#'), imgg)
                    # 图片规格只按阅读窗自身宽高算(不再沿用左侧边栏的窄规格, 否则阅读窗图被缩得很小)
                    spec = _common_img_spec(width_hint, height_hint)
                    reader_state['img_spec'] = spec  # 记下本次规格: 窗口拉伸后据此判断是否需要换图重排
                    if not os.environ.get('NO_WARMAHEAD'):
                        # 预解码全书图片(阅读窗规格): 切文件/翻章零等待。
                        # 必须放到首帧之后: 预解码线程一起就占满 CPU/GIL, 首屏的每次 Tcl 量宽/绘制
                        # 都要排队等 GIL(实测首帧从 ~1.4s 掉到 ~0.65s), 而预解码本身没有任何紧迫性
                        _wid = reader_state.get('warm_after_id')
                        if _wid:
                            try: reader_cv.after_cancel(_wid)
                            except Exception: pass
                        def _warm_later(_spec=spec, _bg=imgg):
                            """延迟预热后续图片。"""
                            reader_state['warm_after_id'] = None
                            try: _warm_reader_ahead(_spec, _bg)
                            except Exception: pass
                        try:
                            reader_state['warm_after_id'] = reader_cv.after(700, _warm_later)
                        except Exception:
                            try: _warm_reader_ahead(spec, imgg)
                            except Exception: pass
                    _pm('warm')
                    img_specs, ink_offs = _inline_img_specs(view)  # 行内小图(gaiji字形)逐图规格
                    # 未挂载(宽度还是1)时按预期宽度记下渲染宽度: 挂载后不会因宽度变化再重排一次(那样会闪)
                    # 注意: winfo_width() 在未映射时返回 1, 按 1px 排版会排成"每行一个字"(大章节白排几万行),
                    # 所以三级兜底: 外部预期宽度 -> 画布实测 -> 上次有效渲染宽度/停靠期望宽度 -> 600
                    _rw = int(width_hint or 0)
                    if _rw <= 100:
                        try: _rw = int(reader_cv.winfo_width() or 0)
                        except tk.TclError: _rw = 0
                    if _rw <= 100:
                        _rw = int(reader_state.get('render_w') or 0)
                    if _rw <= 100:
                        try: _rw = _reader_inner_size(int(reader_dock_state.get('desired_w') or 0), 600, False)[0]
                        except Exception: _rw = int(reader_dock_state.get('desired_w') or 0) - 18
                    if _rw <= 100:
                        _rw = 600
                    reader_state['render_w'] = _rw
                    cview.width = _rw   # 画布尚未映射时用预期宽度排版
                    # 同理记下预期画布高度: 映射前首屏就按它算可见行并预先画好
                    _rh = int(height_hint or 0)
                    if _rh <= 1:
                        try: _rh = int(reader_cv.winfo_height() or 0)
                        except tk.TclError: _rh = 0
                    if _rh <= 1:
                        _rh = int(reader_state.get('render_h') or 0)
                    cview.view_h = _rh
                    if _rh > 1:
                        reader_state['render_h'] = _rh

                    # 注音/图片 -> 排版引擎的原子盒
                    # (注音占0字符并锚定偏移, 图片占1字符, 与 reader_view 的输出语义一致)
                    boxes = []
                    for u in view.rubies:
                        boxes.append(InlineBox(kind='ruby', offset=u.start, span=1,
                                               base_text=u.base, rt_text=u.rt))
                    for off, src in view.images:
                        boxes.append(InlineBox(kind='image', offset=off, span=1,
                                               payload={'src': src}))
                    # <hr> -> 分隔线盒(宽度按排版宽度铺满, 高度留出线距)
                    for off in getattr(view, 'rules', ()) or ():
                        boxes.append(InlineBox(kind='hr', offset=off, span=1, height=10.0))
                    # 字体样式区间(标题h1-h6/粗体/斜体/粗斜体): 标题已并入 view.styles, 傍点/装饰单独成表
                    style_ranges = list(getattr(view, 'styles', ()) or ()) \
                        or [(hs, he, 'h%d' % _lv) for (hs, he, _lv) in view.headings]
                    deco_ranges = list(getattr(view, 'deco', ()) or ())
                    emph_ranges = list(getattr(view, 'emph', ()) or ())
                    # 源码偏移换算要用注音的源码范围
                    reader_state['rubies'] = [{'start': u.start, 'src': u.src,
                                               'src_end': u.src_end} for u in view.rubies]

                    # 图片记录: 尺寸按规格+原始尺寸预计算(不解码, 与imgd的box-fit取整一致)——
                    # 版面正确性只依赖尺寸; 位图(解码+Tk位图化)只物化首屏/视口内的图(
                    # 同一时刻只有可见帧占位图内存), 其余由 _mat_tick 轮询在滚近时物化
                    # (imgd-many批量预取保证压缩层已热)。位图与版面分离, 避免按章囤积位图:
                    # 位图层不再按图囤积解码位图(photos LRU只装"看过/看着"的帧)。
                    placeholder = reader_state.get('placeholder')
                    init_top = _jtgt or 0
                    init_vh = max(400, _rh or 800)
                    init_imgs = {}
                    for off, src in view.images:
                        ispec = img_specs.get(off, spec)
                        zp = _resolve_img_zip(src)
                        use_ink = ink if off in ink_offs else None
                        if use_ink or off <= init_top + init_vh + 400:
                            # gaiji(行内小图)与首屏图: 立即物化
                            ph = None
                            try:
                                ph = _img_photo(zp, ispec, imgg, use_ink)
                            except Exception as ex:
                                logger.debug(f"阅读窗取缓存图失败: {src} - {ex}")
                            if ph is not None:
                                init_imgs[off] = {'photo': ph, 'w': ph.width(),
                                                  'h': ph.height(), 'src': src,
                                                  'zp': zp, 'spec': ispec, 'ink': off in ink_offs}
                                continue
                        dims = _img_fit_dims(zp, ispec) \
                            or (placeholder.width() if placeholder else 16,
                                placeholder.height() if placeholder else 10)
                        if placeholder is not None:
                            init_imgs[off] = {'photo': placeholder,
                                              'w': dims[0], 'h': dims[1], 'src': src,
                                              'zp': zp, 'spec': ispec, 'ink': off in ink_offs}
                    _pm('imgs')
                    # 大章节分块排版(边排边显示): 先出一屏, 其余在事件循环里补 -> 窗口先出来, 界面不卡
                    # 版面键: 文件+正文哈希+宽度/行距/字体/字号/主题 都没变就复用该文件已排好的整版版面
                    lay_key = _reader_layout_key(_rw)
                    lay_ent = _layout_get(lay_key)
                    reader_state['layout_key'] = lay_key
                    if lay_ent is not None and lay_ent[0] is not None:
                        # 缓存条目只存图片描述(不钉PhotoImage): 尺寸用缓存记录的真实解码尺寸
                        # (与版面一致, 不会触发重排); 位图只同步物化gaiji(行内小图),
                        # 其余保持占位, 由 _mat_tick 滚近时物化
                        if lay_ent[1]:
                            merged = dict(init_imgs)
                            for _off, _rec in lay_ent[1].items():
                                _cur = merged.get(_off)
                                if _cur is not None and _cur.get('photo') is not placeholder:
                                    continue  # 真图已在手(gaiji/首屏已物化): 不覆盖
                                if _rec.get('ink') and not (_cur and _cur.get('ink')):
                                    _ph = None
                                    try:
                                        _ph = _img_photo(_rec.get('zp') or _resolve_img_zip(_rec.get('src') or ''),
                                                         _rec.get('spec') or spec, imgg, ink)
                                    except Exception:
                                        _ph = None
                                    if _ph is not None:
                                        merged[_off] = {'photo': _ph, 'w': _ph.width(), 'h': _ph.height(),
                                                        'src': _rec.get('src'), 'zp': _rec.get('zp'),
                                                        'spec': _rec.get('spec'), 'ink': True}
                                        continue
                                if placeholder is not None:
                                    # 占位+缓存记录的真实解码尺寸(尺寸对, 不触发重排); 位图滚近时物化
                                    merged[_off] = {'photo': placeholder,
                                                    'w': _rec.get('w') or (_cur or {}).get('w') or placeholder.width(),
                                                    'h': _rec.get('h') or (_cur or {}).get('h') or placeholder.height(),
                                                    'src': _rec.get('src'), 'zp': _rec.get('zp'),
                                                    'spec': _rec.get('spec'), 'ink': _rec.get('ink')}
                            init_imgs = merged
                        cview.set_content(view.text, boxes, style_ranges, images=init_imgs,
                                          do_relayout=False,
                                          deco=deco_ranges, emph=emph_ranges)
                        cview.apply_layout(lay_ent[0], scroll_to=_jtgt)
                        cview.layout_final = True  # 缓存里存的是整版排完的结果
                        if _pf: print('[prof] render_reader layout-cache hit')
                    else:
                        # 分块排版(边排边显示): 文本够长就分块 -> 窗口立刻可见, 不用等全量排完
                        # 但仅限"从顶部看"的场景: 从中间续读要先有完整版面才能定位,
                        # 分块会把滚动位置夹在半截版面上, 反而跳
                        try: _tgt_disp = _reader_target_disp()
                        except Exception: _tgt_disp = 0
                        if _pf:
                            print('[prof] render_reader branch tgt_disp=%d len=%d sync=%s' % (
                                _tgt_disp, len(view.text), sync))
                        if len(view.text) > 1200 and _tgt_disp <= 2000 and not sync and _jtgt is None:
                            _render_reader_progressive(view, boxes, style_ranges, init_imgs, _rw,
                                                       lay_key=lay_key)
                        else:
                            # 跳转时传 scroll_to: 首帧就画在命中处, 不等"先画页首再定位重画"那第二趟
                            cview.set_content(view.text, boxes, style_ranges, images=init_imgs,
                                              deco=deco_ranges, emph=emph_ranges,
                                              scroll_to=_jtgt)
                            _layout_put(lay_key, cview.layout, dict(cview._image_at))
                    _pm('layout')
                    # 版面同步就绪(缓存命中/短文本直接排)时立即落地挂起的同步定位:
                    # 分块排版要等 on_layout_ready 回调, 这里不能也等 -> 否则跳转后阅读窗停在旧位置
                    _apply_pending_reveal()
                    if _jtgt is not None:
                        # 跳转落点: 画面已在首帧画到命中处, 这里只补选区/游标(不触发滚动)
                        try:
                            ds = _jtgt
                            de = None
                            if len(jump_span) > 1 and jump_span[1] is not None:
                                dspan = _span_src_to_disp((int(jump_span[0]), int(jump_span[1])))
                                if dspan: ds, de = dspan
                            if de is not None and de > ds: cview.set_selection(ds, de)
                            else: cview.set_cursor(ds)
                            if cview.page_mode:
                                cview.notify_page()
                            else:
                                cview.reveal_offset(ds, de if (de and de > ds + 1) else None)
                        except Exception:
                            pass

                    # 图片记录 + 解码启动 + 惰性位图物化:
                    # 解码保留"开窗即解"(压缩层有界: imgd-many预取/整本预热走ppm压缩缓存);
                    # 位图(解码+Tk位图化)只物化首屏+滚动视口±一屏的图——photos LRU不再按图囤积位图,
                    # 未物化的图由 _mat_tick 轮询在滚近时物化(每tick≤2张防卡)。
                    reader_img_names.clear()
                    reader_state['imgs'] = []
                    reader_state['img_bg'] = imgg
                    mat_tok = int(reader_state.get('mat_tok') or 0) + 1
                    reader_state['mat_tok'] = mat_tok
                    for i, (off, src) in enumerate(view.images):
                        zp = _resolve_img_zip(src)
                        name = f"reader_img_{i}"
                        ispec = img_specs.get(off, spec)
                        use_ink = ink if off in ink_offs else None  # 浅色主题不做墨迹化(ink=None)
                        reader_img_names.append(name)
                        rec = {'name': name, 'src': src, 'zp': zp, 'off': off,
                               'spec': ispec, 'req': True, 'ink': off in ink_offs,
                               'mat': False}
                        reader_state['imgs'].append(rec)

                        def _mat(off=off, zp=zp, ispec=ispec, src=src, ink=use_ink, has_ink=off in ink_offs):
                            """物化单张位图: PhotoImage就绪则set_images(尺寸与记录一致→不重排),
                            未就绪返回False(解码仍在后台, 下个tick再试)。"""
                            if cview is None: return True
                            ph = _img_photo(zp, ispec, reader_state.get('img_bg') or imgg, ink)
                            if ph is None: return False
                            _txt0 = cview.text  # 本章渲染时点的显示文本: 回调时已切章则落缓存交给后台收尾链, 防串章
                            def _after_layout(lay):
                                # 真图尺寸与占位图不同会触发重排(大章节分块跑完才回调): 版面最终就绪后刷新缓存,
                                # 来回切阅读模式不再按占位尺寸重排, 也不会缓存到半截版面
                                """布局最终就绪后刷新布局缓存。"""
                                if cview is None or lay is None: return
                                try:
                                    if cview.text is not _txt0: return  # 已切章: 旧章缓存由后台收尾链落
                                except Exception:
                                    return
                                _layout_put(reader_state.get('layout_key'), lay,
                                            dict(cview._image_at))
                                _apply_pending_reveal()
                            ok = cview.set_images({off: {'photo': ph, 'w': ph.width(),
                                                         'h': ph.height(), 'src': src,
                                                         'zp': zp, 'spec': ispec, 'ink': has_ink}},
                                                  on_layout_ready=_after_layout)
                            return True if ok is not False else False
                        rec['_mat'] = _mat
                        # 启动解码(压缩层): done为noop——位图物化时机由_mat_tick按可见性决定
                        _request_ppm(zp, "0" if use_ink else _ppm_spec(ispec), lambda: True,
                                     'FFFFFF' if use_ink else imgg)
                        # 首屏内的图立即物化(init_imgs已做过一次, 这里对未就绪的补试一次)
                        if off <= init_top + init_vh + 400 and rec['mat'] is not True:
                            if init_imgs.get(off, {}).get('photo') is not placeholder:
                                rec['mat'] = True  # init阶段已物化
                            elif _mat() is True:
                                rec['mat'] = True

                    def _mat_tick():
                        """可见图片惰性物化轮询: 视口±一屏内的未物化图逐tick物化(每tick≤2张防卡),
                        全部物化完自停; 连续无进展时退避到300ms避免空转。"""
                        if mat_tok != reader_state.get('mat_tok'): return  # 已切章: 本轮作废
                        if cview is None: return
                        pending = [r for r in reader_state.get('imgs') or () if not r.get('mat')]
                        if not pending:
                            reader_state['mat_after'] = None
                            return
                        try:
                            top = cview.top_offset()
                            vh = max(400, int(cview.view_h or 800))
                        except Exception:
                            top, vh = 0, 800
                        lo, hi = top - vh, top + vh * 2
                        did = 0
                        for r in pending:
                            if did >= 2: break
                            if lo - 100 <= r['off'] <= hi + 100:
                                did += 1
                                if r['_mat']() is True:
                                    r['mat'] = True
                        if did:
                            reader_state['mat_backoff'] = 60
                        else:
                            reader_state['mat_backoff'] = min(300, int(reader_state.get('mat_backoff') or 60) * 2)
                        try:
                            reader_state['mat_after'] = win.after(reader_state.get('mat_backoff') or 60, _mat_tick)
                        except Exception:
                            reader_state['mat_after'] = None
                    try:
                        reader_state['mat_after'] = win.after(60, _mat_tick)
                    except Exception:
                        pass

                    if reset_scroll and _jtgt is None:
                        try: reader_cv.yview_moveto(0)
                        except tk.TclError: pass
                        view_scroll['reader_disp'] = None
                    if not os.environ.get('NO_WARMAHEAD'):
                        try: _schedule_text_warm()
                        except NameError: pass  # 首次渲染早于预热函数定义(闭包未就绪): 跳过
                    if _pf: print(f'[prof] render_reader total {(time.perf_counter()-_t0)*1000:.0f}ms imgs={len(view.images)} rubies={len(view.rubies)}')

                def _refresh_reader_images():
                    """换主题后重取透明底图片: 透明像素的合成底色变了(gaiji还要重新墨迹化),
                    非透明图不受影响不重解。缓存命中时回调立即执行, 不重排不闪。"""
                    if cview is None or not reader_state.get('text'): return
                    imgg = _apply_reader_style()
                    ink = (_reader_theme_colors()[1].lstrip('#'), imgg) \
                        if reader_theme_var.get() == 'dark' else None
                    for rec in reader_state.get('imgs') or ():
                        zp = rec.get('zp')
                        if not self._img_alpha_shared.get(zp): continue
                        off, ispec, src = rec['off'], rec['spec'], rec['src']
                        use_ink = ink if rec.get('ink') else None
                        dec_bg = 'FFFFFF' if use_ink else imgg
                        def _done(off=off, zp=zp, ispec=ispec, src=src,
                                  use_ink=use_ink, dec_bg=dec_bg, has_ink=rec.get('ink')):
                            """带解码底色的图片就绪后绘制回调。"""
                            if cview is None: return True
                            ph = _img_photo(zp, ispec, dec_bg, use_ink)
                            if ph is None: return False  # 解码未就绪: 让轮询补绘一次
                            return cview.set_images({off: {'photo': ph, 'w': ph.width(),
                                                           'h': ph.height(), 'src': src,
                                                           'zp': zp, 'spec': ispec, 'ink': has_ink}})
                        # 墨迹化按原尺寸解码(与_img_photo一致), 其余按显示规格
                        _request_ppm(zp, "0" if use_ink else _ppm_spec(ispec), _done, dec_bg)

                def _warm_order_from_tree(rotate=True):
                    """文件树全序(预热队列) 旋转至当前文件起始: 最近的图最先预热"""
                    order = []
                    def _walk(item):
                        """递归遍历文件树收集非目录路径。"""
                        for c in ftree.get_children(item):
                            pth = ftree.item(c, "tags")[0]
                            if not pth.endswith('/'): order.append(pth)
                            _walk(c)
                    _walk("")
                    cf = state.get("current_file")
                    if rotate and cf in order:
                        i = order.index(cf)
                        order = order[i:] + order[:i]
                    return order

                def _schedule_text_warm():
                    """首帧画完后延迟预热后续文件正文: 无图文件连整版版面一起排好, 所有文件焐热字形回退缓存。
                    冷字形首次绘制单字 5~25ms(整屏 80~180ms)是切文件卡手感的全部来源, 提前焐热后绘制只剩缓存命中"""
                    if not reader_mode_var.get() or cview is None: return
                    wid = reader_state.get('text_warm_after')
                    if wid:
                        try: reader_cv.after_cancel(wid)
                        except Exception: pass
                        reader_state['text_warm_after'] = None
                    tok = int(reader_state.get('text_warm_token') or 0) + 1
                    reader_state['text_warm_token'] = tok
                    def _start():
                        """延迟到首帧之后启动预热(不和首屏绘制抢主线程)。"""
                        reader_state['text_warm_after'] = None
                        if tok != reader_state.get('text_warm_token'): return
                        try: _warm_text_ahead(tok)
                        except Exception as ex: logger.debug(f"阅读窗正文预热失败: {ex}")
                    try:
                        reader_state['text_warm_after'] = reader_cv.after(500, _start)
                    except Exception: pass

                def _warm_text_ahead(tok, ahead=3, head_limit=2000):
                    """按文件树顺序预热当前文件前后的正文(前后各 ahead 个, 交替排序: 最近要切到的先热)。
                    有图的文件只焐字形: 图片尺寸要真解码才定, 预排了也会因占位尺寸变化重排一次;
                    无图文件预排整版, 切过去直接命中 layout_lru。全程分块让出事件循环"""
                    if not self._running or cview is None: return
                    try:
                        if reader_cv is None or not reader_cv.winfo_exists(): return
                    except tk.TclError: return
                    if not reader_mode_var.get(): return
                    if state.get('loading'):
                        # 代码窗正在补插正文: 稍后再来(不能直接放弃, 否则打开文件时这次预热被整个跳过)
                        try: reader_cv.after(400, lambda: _warm_text_ahead(tok))
                        except Exception: pass
                        return
                    # 前后都要预热: 只热"下一个"的话往回切(上一个文件)永远整篇重排 -> 表现为"下一个流畅 前一个卡一下"
                    order = [p for p in _warm_order_from_tree(rotate=False)
                             if p.lower().endswith(('.html', '.xhtml', '.htm'))]
                    cur = state.get('current_file')
                    if cur in order:
                        i = order.index(cur)
                        _fwd, _back = order[i + 1:], list(reversed(order[:i]))
                    else:
                        _fwd, _back = order, []
                    files = []
                    for k in range(ahead):
                        if k < len(_fwd): files.append(_fwd[k])
                        if k < len(_back): files.append(_back[k])
                    if not files: return
                    engine = cview.engine
                    _rw = int(reader_state.get('render_w') or 0) or 600
                    _dbg = os.environ.get('READER_PROF')

                    def _gen():
                        """逐文件预热: 先预排版(仅无图文件), 再焐热首屏附近的字形。"""
                        for pth in files:
                            if not self._running: return
                            if tok != reader_state.get('text_warm_token'): return
                            try:
                                with zipfile.ZipFile(self.epub_path, 'r') as z:
                                    content = get_cached_content(pth, z)
                                if not content: continue
                                # 解析结果存入多槽缓存: 预热的章切过去直接命中(不再解析完就丢,
                                # 切过去还要在主线程重新全量解析一遍)
                                _vk = _reader_view_key(pth, content)
                                view = _view_get(_vk)
                                if view is None:
                                    view = build_reader_view(content)
                                    _view_put(_vk, view)
                            except Exception:
                                continue
                            boxes = [InlineBox(kind='ruby', offset=u.start, span=1,
                                               base_text=u.base, rt_text=u.rt)
                                     for u in view.rubies]
                            for off in getattr(view, 'rules', ()) or ():
                                boxes.append(InlineBox(kind='hr', offset=off, span=1, height=10.0))
                            style_ranges = list(getattr(view, 'styles', ()) or ()) \
                                or [(hs, he, 'h%d' % _lv) for (hs, he, _lv) in view.headings]
                            emph_ranges = list(getattr(view, 'emph', ()) or ())
                            if not (getattr(view, 'images', ()) or ()):
                                # 无图文件: 整版预排, 版面键与 _render_reader 的命中键一致
                                lay = None
                                for lay in engine.layout_iter(view.text, boxes=boxes,
                                                              style_ranges=style_ranges,
                                                              width=_rw, default_style='base',
                                                              rt_style='rt',
                                                              ruby_gap=cview.ruby_gap,
                                                              pad_x=cview.pad_x,
                                                              pad_y=cview.pad_y,
                                                              line_spacing=cview.line_spacing,
                                                              emph_ranges=emph_ranges):
                                    yield
                                if lay is not None:
                                    # 版面键与 _render_reader 的命中键完全一致: 切过去直接命中, 不再整章排版
                                    _layout_put(_reader_layout_key(_rw, pth, content),
                                                engine.merge(list(lay), _rw, pad_x=cview.pad_x))
                            # 焐热字形(按样式分组整串真量, 系统回退缓存按字体族+字号全局共享)
                            head = view.text[:head_limit]
                            parts = {'base': [head]}
                            for (s, e, stn) in style_ranges:
                                if s >= head_limit: continue
                                parts.setdefault(stn, []).append(view.text[s:min(e, head_limit)])
                            for u in view.rubies:
                                if u.start < head_limit and u.rt:
                                    parts.setdefault('rt', []).append(u.rt)
                            for stn, segs in parts.items():
                                style = stn if stn in engine.styles else 'base'
                                for _ in engine.warm_tk_iter(style, ''.join(segs)):
                                    yield

                    gen = _gen()
                    if _dbg: print(f'[prof] warm_text start files={len(files)}')
                    def _step():
                        """预热一步: 单个排版块/字形块, 然后让出事件循环。"""
                        if tok != reader_state.get('text_warm_token') or not self._running: return
                        try:
                            next(gen)
                        except StopIteration:
                            if _dbg: print('[prof] warm_text done')
                            return
                        except Exception as ex:
                            if _dbg: print(f'[prof] warm_text abort: {ex!r}')
                            logger.debug(f"阅读窗正文预热中断: {ex}")
                            return
                        try: reader_cv.after(1, _step)
                        except Exception: pass
                    _step()

                def _warm_specs_parallel(order, spec, bg='1E1E1E'):
                    """4线程并行调imgd预解码预热(子进程I/O密集 并行显著缩短热身时间)
                    bg必须与宿主实际解码用的底色一致(阅读窗浅色主题是FFFFFF), 否则缓存key错位 预热全白热"""
                    if not self._running: return
                    def _dec(pth):
                        """预热时对单个图片解码。"""
                        if not self._running: return
                        if not pth.lower().endswith(exts): return
                        if (pth, spec, bg) in _img_warm: return
                        if _ppm_pending(pth, spec, bg): return  # 现场解码已在跑: 不重复起子进程
                        if _get_ppm(pth, spec, low=True, bg=bg) is not None: _img_warm.add((pth, spec, bg))
                    try:
                        list(imgv["warm_pool"].map(_dec, order))
                    except RuntimeError:
                        pass  # 关窗时池已shutdown: 预热直接结束, 不再submit

                def _warm_reader_ahead(spec, bg='1E1E1E'):
                    """阅读窗预热: 按阅读窗自身规格把全书图片预解码一遍(低优先级后台线程),
                    之后切文件/翻章图片直接命中缓存, 不再先出占位图再等几百毫秒解码。
                    从当前位置往后轮转排序: 最近要翻到的图最先预热"""
                    if not self._running: return
                    try:
                        ppm_spec = spec[1:] if spec.startswith("p") else spec
                        if int(ppm_spec.split("x")[0]) < 120: return  # 宿主未布局完成的失真规格不预热
                    except Exception: return
                    cur = state.get("current_file")
                    key = (ppm_spec, bg)
                    if imgv.get("warm_ahead_key") == key: return  # 同规格同底色已发起过 不重复起线程
                    imgv["warm_ahead_key"] = key
                    order = _warm_order_from_tree()
                    if cur in order:  # 旋转到当前位置之后: 最近要翻到的图最先预热
                        i = order.index(cur)
                        order = order[i + 1:] + order[:i + 1]
                    imgs = [p for p in order if p.lower().endswith(exts)]
                    if not imgs: return
                    def _run():
                        """并行预热全部图片(该规格)。"""
                        if not self._running: return
                        _warm_specs_parallel(imgs, ppm_spec, bg)
                    threading.Thread(target=_run, daemon=True).start()

                def _warm_box_spec(spec):
                    """首次用到某盒式规格(面板/浮窗适配尺寸)后 后台并行预解码全部图片 该规格后续切图零等待
                    spec须剥掉p前缀转成_get_ppm实际key(曾因带p前缀key错位预热全白热)
                    宿主未布局完成的失真小规格(如48x48宽不足120)不预热 重绘出真实规格后再触发
                    盒式热完补热"0"原尺寸(100%模式切图零等待; 逐出策略优先挤"0"不会挤掉盒式条目)"""
                    if not self._running: return
                    if spec in imgv["warm_specs"]: return
                    try:
                        ppm_spec = spec[1:] if spec.startswith("p") else spec
                        w, _ = map(int, ppm_spec.split("x"))
                        if w < 120: return  # 失真规格: 宿主尚未布局完成(宽度失真)
                    except Exception: return
                    imgv["warm_specs"].add(spec)
                    order = _warm_order_from_tree()
                    def _run():
                        """并行预热全部图片(仅盒式规格)。"0"原尺寸不再整本预解(压缩58MB, 大头)——
                        原尺寸模式由 ±2邻图批量预取(_paint_canvas)覆盖顺序切换, 冷跳转一次性解码。"""
                        if not self._running: return
                        _warm_specs_parallel(order, ppm_spec)
                    threading.Thread(target=_run, daemon=True).start()

                # ===== 图片浏览: 停靠宿主=侧边栏图片面板(目录下方预埋 按窗格自动缩放) / 浮窗(弹出或侧边栏收起时) =====
                # 浮窗空格/双击循环两模式: 适配窗口(等比缩放适应浮窗大小)⇄100%(原尺寸 居中显示 可拖动平移)
                imgv = {"pcanvas": None, "plabel": None,
                        "warm_specs": self._warm_specs_shared, "bf": None,
                        "img_dims": self._img_dims_shared, "seq_lbls": [],
                        "chapter_only": bool(self._persist_search_state.get('chapter_only', False)),
                        "scope_btns": [],
                        # 链接态会话记忆(不写入配置): 面板"弹出"按此默认开链接; 记忆沿用最后关闭/切换的窗
                        # (与几何/置顶的"最后关闭为主"惯例一致)。多开互斥不变: 链接窗全局仍最多1个。
                        "link_mem": True,
                        # 多开: 每个独立图片预览浮窗一个上下文dict(win/cv/mode/link/fchapter_only/flist/fidx/finfo/pinned/link_btn/pin_btn)
                        "floats": [],
                        "warm_pool": self._warm_pool}  # 预热线程池(ClassList级共享 随主窗关闭统一shutdown)

                def _floats():
                    """存活的图片预览浮窗上下文列表(顺带清理已销毁的)"""
                    out = []
                    for c in imgv.get("floats", []):
                        try:
                            w = c.get("win")
                            if w is not None and w.winfo_exists(): out.append(c)
                        except tk.TclError: pass
                    imgv["floats"][:] = out
                    return out

                def _link_float():
                    """当前唯一的链接态浮窗(全局最多1个 链接互斥); 无则None"""
                    for c in _floats():
                        if c.get("link"): return c
                    return None

                def _set_link_btn(ctx, on):
                    """同步链接按钮配色(链接=蓝底白字 独立=灰底)"""
                    b = ctx.get("link_btn")
                    if b is None: return
                    try:
                        bg, fg = ("#0078D4", "white") if on else (IMG_POP_BG, "#555555")
                        b.config(bg=bg, fg=fg); b._base_bg, b._base_fg = bg, fg
                    except Exception: pass

                def _img_cycle(ctx):
                    """切换图片显示模式(适配窗口/100%)。"""
                    ctx["mode"] = {"fitwin": "full", "full": "fitwin"}[ctx.get("mode", "fitwin")]
                    self._img_mode_mem = ctx["mode"]  # 记忆最后选择的显示模式(仅内存) 新开浮窗沿用
                    _img_repaint()

                def _img_cover():
                    """解析OPF封面图片: properties含cover-image的item / EPUB2 meta[name=cover]→item id 返回zip路径
                    结果按_epub_cache_sig缓存 跨预览窗复用"""
                    sig = self._epub_cache_sig()
                    hit = self._meta_cache.get("cover")
                    if hit and hit[0] == sig: return hit[1]
                    try:
                        with zipfile.ZipFile(self.epub_path, 'r') as z:
                            opf_p = (BeautifulSoup(z.read("META-INF/container.xml"), "xml").find("rootfile") or {}).get("full-path")
                            if not opf_p: return None
                            opf_dir = posixpath.dirname(opf_p)
                            soup = BeautifulSoup(self.modified_files.get(opf_p) or z.read(opf_p), "xml")
                            it = next((i for i in soup.find_all('item') if 'cover-image' in (i.get('properties') or '')), None)
                            if not it:
                                mc = soup.find('meta', attrs={'name': 'cover'})
                                if mc: it = soup.find('item', id=mc.get('content'))
                            if not it or not it.get('href'): return None
                            czp = posixpath.normpath(posixpath.join(opf_dir, it['href']))
                            self._meta_cache["cover"] = (sig, czp)
                            return czp
                    except Exception as ex:
                        logger.debug(f"封面解析失败: {ex}"); return None

                def _ensure_cover_info():
                    """无选中图片时默认显示封面图 供面板/浮窗初始显示(img_info=(文件名, zip路径, -1) 封面不在正文引用中)"""
                    if state.get("img_info"): return
                    czp = _img_cover()
                    if czp: state["img_info"] = (posixpath.basename(czp), czp, -1)

                def _ensure_default_img():
                    """面板初始图: 章内模式直接取当前html首图(窗口建好即显示正确图,
                    不再"先画封面, 等全文补插完才切到章内图"闪一下); 当前html无图时取本章首图;
                    全局模式或本章也无图时才回退封面。
                    这里读的正文会进state["html_cache"], load_content_to_text随后直接命中缓存, 总开销不变"""
                    if state.get("img_info"): return
                    fp = state.get("current_file")
                    if imgv.get("chapter_only") and fp:
                        try:
                            with zipfile.ZipFile(self.epub_path, 'r') as z:
                                ents = _img_entries(get_cached_content(fp, z))
                            if not ents: ents = _chapter_ents(fp)  # 正文页无图: 用本章首图(常是独立插图页html)
                            if ents:
                                t = ents[0]
                                state["img_info"] = (t[2], _resolve_img_zip(t[2], t[5] if len(t) > 5 else fp), t[0])
                                state["img_info_file"] = t[5] if len(t) > 5 else fp
                                return
                        except Exception as ex:
                            logger.debug(f"面板初始图取章内首图失败: {ex}")
                    _ensure_cover_info()

                def _file_order():
                    """文件树全序(缓存: 一次性递归取值很贵——每节点2次Tcl调用; 树增删/移动处调_invalidate_file_order作废)"""
                    order = getattr(self, '_file_order_cache', None)
                    if order is not None: return order
                    order = []
                    def _walk(item):
                        """递归遍历文件树收集文件路径。"""
                        for c in ftree.get_children(item):
                            pth = ftree.item(c, "tags")[0]
                            if not pth.endswith('/'): order.append(pth)
                            _walk(c)
                    _walk("")
                    self._file_order_cache = order
                    self._file_rank_cache = {p: i for i, p in enumerate(order)}
                    return order

                def _file_rank():
                    """{文件路径: 全序下标} 与_file_order同步构建, 供章内范围/目录跟随 O(1) 比较"""
                    _file_order()
                    return self._file_rank_cache

                def _chapter_index(cf=None):
                    """指定html归属的目录条目下标: 精确匹配取最后 无条目按ftree全序往前归最近(同目录选中逻辑)
                    cf=None时用面板当前文件; 传html路径则按该文件定位(浮窗章内按当前图所在html定章)"""
                    cf = cf or state.get("current_file")
                    if not cf: return -1
                    # 章内范围依赖目录: 侧边栏折叠/浮窗未打开时条目还没提取 按需解析一次(失败记标记避免每次切文件都重读zip)
                    if not toc.get("entries") and not toc.get("toc_none") and not _load_toc(): toc["toc_none"] = True
                    if not toc.get("entries"): return -1
                    files = [en['href'].split('#')[0] for en in toc["entries"]]
                    if cf in files:
                        return max(i for i, f in enumerate(files) if f == cf)
                    rank = _file_rank()
                    r = rank.get(cf, -1)
                    cands = [i for i, f in enumerate(files) if rank.get(f, -1) <= r and f in rank]
                    return max(cands, key=lambda i: rank[files[i]]) if cands else -1

                def _chapter_files(cf=None):
                    """指定html所在章节覆盖的html区间: 从归属目录条目文件起 到下一目录条目文件前
                    cf=None时用面板当前文件; 传html路径则按该文件定章(浮窗章内按当前图所在html)"""
                    idx = _chapter_index(cf)
                    if idx < 0: return [cf or state.get("current_file")] if (cf or state.get("current_file")) else []
                    entries = toc["entries"]
                    cur = entries[idx]['href'].split('#')[0]
                    nxt = entries[idx + 1]['href'].split('#')[0] if idx + 1 < len(entries) else None
                    order = _file_order(); rank = _file_rank()
                    if cur not in rank or (nxt and nxt not in rank): return [cur]
                    a, b = rank[cur], (rank[nxt] if nxt and nxt in rank else len(order))
                    return [f for f in order[a:b] if not f.lower().endswith(exts)]

                def _chapter_ents(cf=None):
                    """指定html所在章节内全部图片引用(按html阅读序) [(tag_s,tag_e,src,src_s,src_e,所在html)]
                    cf=None时用面板当前文件; 传html路径则按该文件定章(浮窗章内按当前图所在html)"""
                    files = _chapter_files(cf)
                    if not files: return []
                    out = []
                    try:
                        with zipfile.ZipFile(self.epub_path, 'r') as z:
                            for fp in files:
                                out.extend(t + (fp,) for t in _img_entries(get_cached_content(fp, z)))
                    except Exception:
                        if state.get("current_file") in files:
                            out = _img_entries(txt.get("1.0", "end-1c"))
                    return out

                def _auto_select_visible_html_first(fpath=None, token=None):
                    """章内切html后: 当前html首个在正文可视区的图片直接选中(表纸~目次间无独立条目的彩插页)"""
                    try:
                        if not imgv.get("chapter_only") or state.get("img_active") or state.get("img_deleted"): return
                        if token is not None and token != state.get("fill_token"): return
                        fpath = fpath or state.get("current_file")
                        if fpath != state.get("current_file"): return
                        content = txt.get("1.0", "end-1c")
                        ents = _img_entries(content)
                        if not ents: return
                        # 不用 txt.bbox(): 图片在文末时 bbox 会迫使 Tk 把整篇排版一遍(18k字实测卡353ms),
                        # 只需判断图片所在行是否落在可视行范围内 -> 取可视首末行索引再比较(只排可视区, 极快)
                        vis_first = txt.index("@0,0")
                        vis_last = txt.index("@0,%d" % max(0, txt.winfo_height() - 1))
                        for t in ents:
                            idx = to_tk_idx(t[0], content)
                            if txt.compare(idx, ">=", vis_first) and txt.compare(idx, "<=", vis_last):
                                _goto_img_entry(t)  # 同时清删除态/序号快照 并定位到该图
                                return
                    except Exception: pass

                def _nav_after_delete(ents, rev, off, fp=None, chapter=False):
                    """删除后按原位置找剩余前/后一张: 全局按同文件偏移 章内按文件顺序+偏移"""
                    if not state.get("img_deleted") or not state.get("img_info"): return None
                    if chapter:
                        order = _chapter_files()
                        rk = {f: i for i, f in enumerate(order)}
                        anchor = (rk.get(fp or state.get("img_info_file"), 0), off)
                        keys = [(rk.get(t[5], 0), t[0]) for t in ents]
                    else:
                        anchor = off
                        keys = [t[0] for t in ents]
                    if rev:
                        idxs = [i for i, k in enumerate(keys) if k < anchor]
                        return ents[max(idxs)] if idxs else None
                    idxs = [i for i, k in enumerate(keys) if k > anchor]
                    return ents[min(idxs)] if idxs else None

                def _show_img_nojump(t):
                    """章内默认显示首图; 若其img引用正在当前html可视范围内 则视为已选中并跳转定位到该处"""
                    state["img_deleted"] = False; state["img_deleted_seq"] = ""  # 正常预览/导航不再是删除态
                    if not t:  # 章内无图片: 清空预览 不沿用上一张/别章图片
                        state["img_info"] = None; state["img_info_file"] = None; state["img_active"] = False
                        _img_repaint(); return
                    src = t[2]
                    fp = t[5] if len(t) > 5 else state.get("current_file")
                    off = t[0] if fp == state.get("current_file") else -1
                    state["img_info"] = (src, _resolve_img_zip(src, fp), off)  # 固定三元组 避免全局切图解包崩溃
                    state["img_info_file"] = fp  # 所在html单独存 供章内跨文件序号/翻图定位
                    state["img_active"] = False  # 仅预览显示目标 尚未主动跳转选中
                    _img_repaint()
                    if fp == state.get("current_file"):
                        win.after(120, lambda: _auto_select_visible_html_first(fp))  # 首帧布局后选当前html可视首图

                def _reading_imgs(z):
                    """按阅读顺序收集图片引用(不去重: 重复引用的gaiji外字各计一次 否则全局序号跳号):
                    [(zip路径, 所在html, img标签偏移)] OPF spine顺序遍历正文 每文件内按引用出现序
                    封面插到最前; 无spine时回退manifest声明序。结果按_epub_cache_sig缓存跨窗复用"""
                    sig = self._epub_cache_sig()
                    hit = self._meta_cache.get("reading")
                    if hit and hit[0] == sig: return list(hit[1])
                    out = []
                    try:
                        spine, _navs = get_opf_spine_order(z)
                        for fp in sorted(spine, key=lambda f: spine[f]):
                            for t in _img_entries(get_cached_content(fp, z)):  # 用缓存(含modified_files改动)
                                zp_ = _resolve_img_zip(t[2], fp)  # base=引用所在html: 各文件目录深度不同 按当前打开文件解析会错位(重复gaiji序号跳号)
                                if zp_: out.append((zp_, fp, t[0]))
                        czp = _img_cover()
                        if czp:
                            out = [e for e in out if e[0] != czp]
                            out.insert(0, (czp, "", -1))
                        if not out:  # 正文无图片引用: 回退manifest声明序
                            with zipfile.ZipFile(self.epub_path, 'r') as zz:
                                opf_p = (BeautifulSoup(zz.read("META-INF/container.xml"), "xml").find("rootfile") or {}).get("full-path")
                                if opf_p:
                                    opf_dir = posixpath.dirname(opf_p)
                                    soup = BeautifulSoup(self.modified_files.get(opf_p) or zz.read(opf_p), "xml")
                                    out = [(posixpath.normpath(posixpath.join(opf_dir, it['href'])), "", -1)
                                           for it in soup.find_all('item')
                                           if it.get('href') and posixpath.splitext(it['href'])[1].lower() in exts]
                    except Exception as ex:
                        logger.warning(f"阅读顺序图片解析失败: {ex}")
                    self._meta_cache["reading"] = (sig, tuple(out))
                    return out

                def _img_seq(info):
                    """图片序号/总数(按阅读顺序: spine+html引用序; 缓存imgv["reading_imgs"] 删除图片后失效) 返回(idx,total)或None
                    info=(src,zp,off)时按当前文件的引用偏移精确定位(重复引用的gaiji外字各占一个序号) 传zp则取首个引用位"""
                    imgs = imgv.get("reading_imgs")
                    if imgs is None:
                        try:
                            with zipfile.ZipFile(self.epub_path, 'r') as z: imgs = imgv["reading_imgs"] = _reading_imgs(z)
                        except Exception:
                            imgs = imgv["reading_imgs"] = []
                    if not imgs: return None
                    seq = None
                    if isinstance(info, tuple):
                        fp = state.get("current_file")
                        seq = next((i for i, (z2, f2, o2) in enumerate(imgs)
                                    if z2 == info[1] and f2 == fp and abs(o2 - info[2]) < 8), None)
                    if seq is None:
                        zp = info[1] if isinstance(info, tuple) else info
                        seq = next((i for i, e in enumerate(imgs) if e[0] == zp), None)
                    return (seq + 1, len(imgs)) if seq is not None else None

                def _paint_canvas(cv, info_c, is_float, ctx=None):
                    """把info_c画到cv: 适配模式按盒式等比缩放到边框(不放大)居中; 100%模式图片始终在画布内居中
                    (超出画布时视点落在图片中心 可向四周拖动平移)
                    is_float: 浮窗(取ctx的mode/章内态语义不同); 面板恒适配窗格
                    返回绘制的PhotoImage(供浮窗标题显示分辨率)或None"""
                    cw, ch = cv.winfo_width(), cv.winfo_height()
                    min_side = 60 if is_float else 20  # 面板窗格本就矮(请求60) 阈值低; 浮窗须布局完成才画
                    if cw < min_side or ch < min_side: return None  # 宿主未布局完成(1x1): 跳过避免先画极小图 等Configure后按真实尺寸重绘
                    cv.delete("all")
                    if not info_c or (state.get("img_deleted") and not is_float):
                        cv.config(scrollregion=(0, 0, cw, ch))
                        if state.get("img_deleted") and not is_float:
                            msg = "图片已删除"
                        elif (ctx.get("fchapter_only") if is_float else imgv.get("chapter_only")):
                            msg = "章节内无图"
                        else:
                            msg = "点正文图片引用预览"
                        cv.create_text(cw // 2, ch // 2, text=msg, fill="#999999")
                        return None
                    mode = (ctx.get("mode", "fitwin") if is_float else "fitwin")
                    if is_float and mode == "full":
                        spec = "0"
                        ph = _img_photo(info_c[1], "full")
                    else:  # 面板恒适配窗格 浮窗适配模式按浮窗尺寸盒式适配(等比到边框 不放大)
                        spec = f"p{cw}x{ch}"  # 盒=画布全域: 受限边正好贴画布边缘(不再预留内边距)
                        state['img_box_spec'] = spec   # 侧栏自身预览规格(阅读窗不再复用, 各按自己的宽高算)
                        ph = _img_photo(info_c[1], spec)
                        if ph is not None: _warm_box_spec(spec)  # 后台预解码全部图片该规格 后续切图零等待
                    if ph is None:
                        cv.config(scrollregion=(0, 0, cw, ch))
                        if not _ppm_pending(info_c[1], _ppm_spec(spec)):  # 后台解码中保持空画布 不闪"失败"也不画小图
                            reason = _ppm_fail_reason(info_c[1], _ppm_spec(spec))
                            msg = f"图片解码失败：{reason[:72]}" if reason else "图片解码失败"
                            cv.create_text(cw // 2, ch // 2, text=msg, fill="#999999")
                        return None
                    cv._photo = ph  # 画布持有引用(防LRU淘汰后显示空白)
                    iw, ih = ph.width(), ph.height()
                    over_x, over_y = iw > cw, ih > ch
                    ox, oy = (cw - iw) // 2, (ch - ih) // 2  # 图片在画布内居中(100%超窗时也居中摆放 可向四周拖动平移)
                    sx1, sx2 = (ox, ox + iw) if over_x else (0, cw)  # 超窗轴平移范围=图片全域; 另一轴锁死画布拖不出边界
                    sy1, sy2 = (oy, oy + ih) if over_y else (0, ch)
                    cv.config(scrollregion=(sx1, sy1, sx2, sy2))
                    cv.create_image(ox, oy, image=ph, anchor="nw")
                    if is_float and mode == "full":
                        # 邻图预取: 当前图显示完后, 批量预解码清单里前后各2张的原尺寸图——
                        # 后台解码进压缩缓存, 切换时只需解压与位图构造; 冷跳转一次性解码后进缓存。
                        # imgd-many单次进程解多张(不支持时自动回退逐张)。面板恒适配窗格不走此路径;
                        # 盒式规格已由 _warm_box_spec 整本预热。
                        try:
                            lst = ctx.get("flist") or []
                            cur = ctx.get("fidx", -1)
                            n = len(lst)
                            if lst and 0 <= cur < n:
                                _ppm_prefetch_many(
                                    [lst[k][0] for k in ((cur + 1) % n, (cur + 2) % n,
                                                         (cur - 1) % n, (cur - 2) % n)],
                                    "0", "1E1E1E")
                        except Exception as ex:
                            logger.debug(f"100%邻图预取失败: {ex}")
                    sig = (info_c[1], mode, iw, ih, cw, ch)  # 同图同模式同尺寸(如纯移动窗体)保留平移视图 不重置
                    reset = getattr(cv, "_lastsig", None) != sig
                    prev = (cv.xview()[0], cv.yview()[0]) if getattr(cv, "_lastimg", None) == info_c[1] else (0.0, 0.0)
                    cv._lastsig = sig; cv._lastimg = info_c[1]
                    if reset:  # 重绘(切图/切模式/改尺寸): 超窗轴回到居中视点(图片中心对画布中心) 不跳左上
                        cv.xview_moveto(max(0.0, min(1.0, -sx1 / (sx2 - sx1))) if over_x else 0.0)
                        cv.yview_moveto(max(0.0, min(1.0, -sy1 / (sy2 - sy1))) if over_y else 0.0)
                    else:  # 同图同模式同尺寸: 保留当前平移视图
                        cv.xview_moveto(max(0.0, min(1.0, prev[0])))
                        cv.yview_moveto(max(0.0, min(1.0, prev[1])))
                    return ph

                def _img_repaint():
                    """面板画state.img_info; 每个浮窗画各自finfo(互不影响): 适配模式按盒式等比缩放到边框(不放大)居中
                    100%模式图片在画布内居中 超出时经scrollregion约束向四周拖动平移(拖不出图片边界)
                    链接态浮窗的finfo由导航/面板切图同步(_popup_image_popup/_img_nav_detached) 浮窗跟随面板
                    返回 False 表示有宿主尚未布局(尺寸守卫跳过): 调用方补绘一次"""
                    info = state.get("img_info")
                    not_ready = False
                    pcanvas = imgv.get("pcanvas")
                    if pcanvas is not None and pcanvas.winfo_exists():
                        if _paint_canvas(pcanvas, info, False) is None and pcanvas.winfo_width() < 20:
                            not_ready = True
                    for ctx in _floats():
                        cv = ctx.get("cv")
                        if cv is None or not cv.winfo_exists(): continue
                        ph = _paint_canvas(cv, ctx.get("finfo"), True, ctx)
                        if ph is None and cv.winfo_width() < 60: not_ready = True
                        tinfo = ctx.get("finfo")
                        if tinfo:
                            tag = '适配窗口' if ctx.get("mode", "fitwin") == "fitwin" else '100%'
                            try: ctx["win"].title(f"{tinfo[0]}  [{tag}]" + (f"  {ph.width()}x{ph.height()}" if ph else ""))
                            except Exception: pass
                    lbl = imgv.get("plabel")
                    if lbl is not None and lbl.winfo_exists():
                        lbl.config(text=info[0] if info else "未选中图片")  # 面板只显示src(适配/100%字样仅浮窗标题)
                    # 按钮行右端标签: 原始分辨率(imgd stderr) + spine序号/总数
                    # 面板用state.img_info(同步状态); 浮窗用各自finfo(独立清单)
                    def _panel_seq():
                        """返回面板显示的图片信息文本。"""
                        if state.get("img_deleted") and state.get("img_deleted_seq"):
                            return state["img_deleted_seq"]  # 删除后保留原分辨率/序号 直到切换下一张
                        if not info: return ""
                        parts = []
                        if (dims := imgv.get("img_dims", {}).get(info[1])): parts.append(f"{dims[0]}x{dims[1]}")
                        if imgv.get("chapter_only"):  # 章内模式: 当前章内顺序/章内图片总数
                            cents = _chapter_ents()
                            cur_file, cf = state.get("img_info_file"), state.get("current_file")
                            # 同文件按偏移优先(重名gaiji外字各占一张, 只按src会一直显示第一张的序号)
                            idx = None
                            if info[2] >= 0 and cur_file in (None, cf):
                                idx = next((i + 1 for i, t in enumerate(cents)
                                            if len(t) > 5 and t[5] == cf and abs(t[0] - info[2]) < 8), None)
                            if idx is None:
                                idx = next((i + 1 for i, t in enumerate(cents) if t[2] == info[0] and
                                            (not cur_file or (len(t) > 5 and t[5] == cur_file))), None)
                            if idx: parts.append(f"{idx}/{len(cents)}")
                        elif (seq := _img_seq(info)): parts.append(f"{seq[0]}/{seq[1]}")
                        return "  ".join(parts)
                    def _float_seq(ctx):
                        """返回浮窗显示的图片信息文本。"""
                        if not (tinfo := ctx.get("finfo")): return ""
                        parts = []
                        if (dims := imgv.get("img_dims", {}).get(tinfo[1])): parts.append(f"{dims[0]}x{dims[1]}")
                        fi = ctx.get("fidx", -1)
                        parts.append(f"{fi + 1}/{len(ctx.get('flist') or [])}" if fi >= 0 else f"-/{len(ctx.get('flist') or [])}")
                        return "  ".join(parts)
                    imgv["seq_lbls"][:] = [l for l in imgv.get("seq_lbls", []) if l.winfo_exists()]
                    for l in imgv["seq_lbls"]:
                        try:
                            lctx = getattr(l, "_seq_ctx", None)
                            if lctx is not None:
                                l.config(text=_float_seq(lctx))
                            else:
                                l.config(text=_panel_seq())
                        except Exception: pass
                    return not not_ready

                def _hover_btn(w):
                    """平按钮划过变色(与删除引用同款): 进入蓝底白字 离开恢复进入前底色(全局按钮蓝/灰两态均可)
                    基础色存控件属性 状态切换时由调用方同步更新该属性。
                    用Label实现文字按钮(见_mk_label_btn/_mk_img_b): 无Tk按钮的按下active色/浮雕/焦点框动画"""
                    def _enter(_e):
                        """鼠标进入按钮时高亮。"""
                        w._base_bg, w._base_fg = w.cget("bg"), w.cget("fg")
                        w.config(bg="#0078D4", fg="white")
                    w.bind("<Enter>", _enter)
                    w.bind("<Leave>", lambda _e: w.config(bg=getattr(w, "_base_bg", IMG_POP_BG),
                                                            fg=getattr(w, "_base_fg", "#555555")))
                    return w

                def _mk_label_btn(parent, text, command=None, padx=1, pady=0,
                                  bg=IMG_POP_BG, fg="#000000"):
                    """浅色文字按钮(Label实现, 无按下动画/位移): 悬停蓝底; 状态配色改bg/fg/_base即可"""
                    w = tk.Label(parent, text=text, bd=0, padx=padx, pady=pady,
                                 highlightthickness=0, takefocus=0, bg=bg, fg=fg,
                                 cursor="hand2" if command else "")
                    _hover_btn(w)
                    w._cmd = command
                    if command is not None:
                        w.bind("<Button-1>", lambda _e, _w=w: _w._cmd() if _w._cmd else None)
                    return w

                def _mk_img_b(parent, text, cmd, side="left", padx=8, pady=2, outer_padx=3):
                    """创建图片浮窗/面板的按钮(Label实现, 无按下动画/位移)。"""
                    b = tk.Label(parent, text=text, bd=0, highlightthickness=0, takefocus=0,
                        padx=padx, pady=pady, bg=IMG_POP_BG, fg="#555555", cursor="hand2")
                    b._img_nav_btn = True
                    orig_fg = b.cget("fg")
                    b._cmd = cmd
                    b.bind("<Enter>", lambda _e: b.config(bg="#0078D4", fg="white") if str(b.cget("state")) != "disabled" else None)
                    b.bind("<Leave>", lambda _e: b.config(bg=getattr(b, "_base_bg", IMG_POP_BG), fg=getattr(b, "_base_fg", orig_fg)))
                    b.bind("<Button-1>", lambda _e: (b._cmd() if b._cmd else None))
                    b.pack(side=side, padx=outer_padx, pady=3)
                    return b

                def _float_chapter(ctx):
                    """浮窗当前章内状态: 独立fchapter_only(完全独立于面板/链接)"""
                    return ctx.get("fchapter_only", imgv["chapter_only"]) if ctx is not None else imgv["chapter_only"]

                def _make_scope_btn(parent, src="panel", ctx=None):
                    """全局/章内切换按钮(面板与浮窗同款): 文字恒"全局" 蓝=全局 灰=章内
                    src="panel"/"float" 标记触发来源: 浮窗用各自ctx的fchapter_only 与面板互不干扰"""
                    chap = _float_chapter(ctx) if src == "float" else imgv["chapter_only"]
                    b = _mk_label_btn(parent, "全局", lambda: _toggle_chapter(src, ctx), padx=1,
                                      bg="#0078D4" if not chap else IMG_POP_BG,
                                      fg="white" if not chap else "#555555")
                    b._scope_src = src
                    b._scope_ctx = ctx
                    imgv["scope_btns"].append(b)
                    return b

                def _goto_current_img_target():
                    """按当前预览目标精确跳转(章内→全局保持所在目标 不回章头)"""
                    info = state.get("img_info")
                    if not info: return
                    fp = state.get("img_info_file") or state.get("current_file")
                    if not fp: return
                    try:
                        with zipfile.ZipFile(self.epub_path, 'r') as z:
                            ents = _img_entries(get_cached_content(fp, z))
                    except Exception:
                        return
                    tgt = next((t for t in ents if t[2] == info[0] and
                                (abs(t[0] - info[2]) < 8 if info[2] >= 0 else True)), None)
                    if not tgt: return
                    if fp != state.get("current_file"):
                        load_content_to_text(fp, after_load=lambda: _goto_img_entry(tgt), skip_chapter_preview=True)
                    else:
                        _goto_img_entry(tgt)

                def _rebuild_float_list(ctx):
                    """按ctx的fchapter_only重建该浮窗flist并定位到当前finfo所在页
                    切换章内/全局不跳正文/面板 只刷新浮窗自身清单
                    章内范围按浮窗当前图所在html定章(非面板当前章) 切换后保持当前图不跳到侧边栏的图
                    flist格式=2-tuple(zip路径, 所在html) 与_open_img_float_for/_img_nav_detached一致"""
                    info = ctx.get("finfo")
                    # 从当前finfo的zip路径反查所在html(旧flist里找) 用于章内定章
                    cur_html = None
                    if info and isinstance(info, (tuple, list)) and len(info) > 1:
                        zp = info[1]
                        cur_html = next((f for z, f in (ctx.get("flist") or []) if z == zp), None)
                    try:
                        with zipfile.ZipFile(self.epub_path, 'r') as z:
                            if ctx.get("fchapter_only", False):
                                # 章内: 按浮窗当前图所在html定章(非面板当前章) 保持当前图不跳
                                ents = _chapter_ents(cur_html) if cur_html else _chapter_ents()
                                lst = [(_resolve_img_zip(t[2], t[5]), t[5]) for t in ents]
                            else:
                                # 全局: _reading_imgs返回3-tuple(zip,html,offset) → 取前两项
                                lst = [(a, b) for a, b, _o in _reading_imgs(z)]
                    except Exception:
                        lst = []
                    ctx["flist"] = lst
                    if not lst:  # 当前范围无图: 清空浮窗
                        ctx["fidx"] = -1; ctx["finfo"] = None; _img_repaint(); return
                    if info is None:  # 无当前目标: 从头
                        ctx["fidx"] = 0; ctx["finfo"] = (posixpath.basename(lst[0][0]), lst[0][0], -1); _img_repaint(); return
                    zp = info[1] if isinstance(info, (tuple, list)) and len(info) > 1 else None
                    for i, (z2, _f) in enumerate(lst):
                        if z2 == zp:
                            ctx["fidx"] = i; ctx["finfo"] = (posixpath.basename(z2), z2, -1); _img_repaint(); return
                    # 当前图不在新范围: 保持当前图不跳到首图(序号标-1表示不在当前清单内)
                    ctx["fidx"] = -1; _img_repaint()

                def _sync_scope_btns():
                    """按各按钮的_scope_src同步颜色: 面板=chapter_only 浮窗=各自ctx的_float_chapter()"""
                    imgv["scope_btns"][:] = [b for b in imgv["scope_btns"] if b.winfo_exists()]
                    for b in imgv["scope_btns"]:
                        src = getattr(b, "_scope_src", "panel")
                        chap = _float_chapter(getattr(b, "_scope_ctx", None)) if src == "float" else imgv["chapter_only"]
                        bg = IMG_POP_BG if chap else "#0078D4"
                        fg = "#555555" if chap else "white"
                        b.config(bg=bg, fg=fg)
                        b._base_bg, b._base_fg = bg, fg

                def _toggle_chapter(src="panel", ctx=None):
                    # 链接态浮窗章内状态与面板共享: 任一侧切换都同步两侧; 否则各自独立
                    """切换图片浮窗的章内状态(与面板同步)。"""
                    linked = _link_float()
                    if src == "float":
                        ctx["fchapter_only"] = not ctx.get("fchapter_only", False)
                        if ctx.get("link"):  # 链接: 同步面板chapter_only并刷新面板显示
                            was_chapter = imgv["chapter_only"]
                            imgv["chapter_only"] = ctx["fchapter_only"]
                            ps = getattr(self, "_persist_search_state", None)
                            if ps is not None: ps['chapter_only'] = imgv["chapter_only"]
                            _sync_scope_btns()
                            _rebuild_float_list(ctx)
                            if imgv["chapter_only"]:
                                ents = _chapter_ents()
                                _show_img_nojump(ents[0] if ents else None)
                            else:
                                if was_chapter: _goto_current_img_target()
                                _img_repaint()
                            return
                        _sync_scope_btns()
                        _rebuild_float_list(ctx)
                        return
                    # 面板触发: 切共享chapter_only 更新面板显示
                    was_chapter = imgv["chapter_only"]
                    imgv["chapter_only"] = not was_chapter
                    # 预览窗全局/章内状态写入局部记忆(随设置自动落盘)
                    ps = getattr(self, "_persist_search_state", None)
                    if ps is not None: ps['chapter_only'] = imgv["chapter_only"]
                    if linked is not None:  # 链接: 同步该链接浮窗fchapter_only并重建其清单(保持当前图)
                        linked["fchapter_only"] = imgv["chapter_only"]
                    _sync_scope_btns()
                    if imgv["chapter_only"]:  # 只显示本章首图: 不加载/不跳转正文 不改tagsel(避免误选闭合html)
                        ents = _chapter_ents()
                        _show_img_nojump(ents[0] if ents else None)  # 本章无图则清空预览
                    else:
                        if was_chapter: _goto_current_img_target()  # 章内→全局: 停在刚才目标 不从头开始
                        _img_repaint()
                    if linked is not None:  # 链接: 重建浮窗清单(当前图不在新范围时保持当前图)
                        _rebuild_float_list(linked)

                def _img_btn_row(parent, compact=False, ctx=None):
                    """公共按钮行: 删除引用/←/→; 右端原始分辨率+spine序号(浮窗的全局按钮紧贴序号左侧)
                    compact=True(侧边栏面板)按钮宽度减半 全局按钮在面板头部 浮窗保持原宽度
                    ctx=浮窗上下文(浮窗按钮行传入; 面板为None)"""
                    pady = 0 if compact else 2
                    bf = tk.Frame(parent, bg=IMG_POP_BG)
                    _mk_img_b(bf, "删除引用", lambda: _delete_ref(ctx), padx=2, pady=pady, outer_padx=1)
                    tk.Frame(bf, width=1, bg=IMG_SEP).pack(side="left", fill="y", padx=0)
                    _nav_call = (lambda rev: _img_nav(rev, jump=True)) if compact else (lambda rev: _float_nav(ctx, rev))
                    _mk_img_b(bf, "←", lambda: _nav_call(True), padx=2, pady=pady, outer_padx=1)
                    _mk_img_b(bf, "→", lambda: _nav_call(False), padx=2, pady=pady, outer_padx=1)
                    def _toggle_img_link(ctx, btn):
                        """链接开关(全局互斥: 本窗开链接则其它链接窗自动降级为独立态)
                        关=浮窗翻图不影响正文+章内独立; 开=←/→同时跳转正文+章内共享
                        开链接时面板(侧边栏)章内状态同步到浮窗(浮窗为主) 重建清单 并让侧边栏/正文同步到浮窗当前图片"""
                        want = not ctx.get("link")
                        if want:  # 互斥: 降级其它链接窗
                            prev = _link_float()
                            if prev is not None and prev is not ctx:
                                prev["link"] = False
                                _set_link_btn(prev, False)
                        ctx["link"] = want
                        imgv["link_mem"] = want  # 会话记忆: 最后操作的窗状态为准(不写入配置)
                        _set_link_btn(ctx, want)
                        if want:  # 开链接: 面板章内状态跟随浮窗(浮窗为主)
                            imgv["chapter_only"] = ctx.get("fchapter_only", imgv["chapter_only"])
                            ps = getattr(self, "_persist_search_state", None)
                            if ps is not None: ps['chapter_only'] = imgv["chapter_only"]
                            _sync_scope_btns()
                            _rebuild_float_list(ctx)
                            # 开链接: 侧边栏/正文同步到浮窗当前图片(切换html+定位引用)
                            finfo = ctx.get("finfo")
                            zp = finfo[1] if finfo and isinstance(finfo, (tuple, list)) and len(finfo) > 1 else None
                            cur_html = next((f for z, f in (ctx.get("flist") or []) if z == zp), None) if zp else None
                            if cur_html:
                                def _locate():
                                    """定位源码中当前图片对应的位置。"""
                                    content = txt.get("1.0", "end-1c")
                                    cf = state.get("current_file")
                                    for t in _img_entries(content):
                                        if _resolve_img_zip(t[2], cf) == zp:
                                            _goto_img_entry(t); return
                                state["img_active"] = True; state["img_deleted"] = False
                                if cur_html != state.get("current_file"):
                                    load_content_to_text(cur_html, after_load=_locate, skip_chapter_preview=True)
                                else:
                                    _locate()
                    if not compact:  # 浮窗: → 右侧加"链接"开关
                        link_btn = _mk_img_b(bf, "链接", lambda: None, padx=2, pady=pady, outer_padx=1)
                        link_btn._cmd = lambda: _toggle_img_link(ctx, link_btn)
                        ctx["link_btn"] = link_btn
                        _set_link_btn(ctx, bool(ctx.get("link")))
                    sl = tk.Label(bf, text="", bg=IMG_POP_BG, fg="#777777")
                    sl._seq_ctx = ctx  # 浮窗序号标签绑定各自ctx(面板为None)
                    sl.pack(side="right", padx=6 if not compact else 3)
                    imgv["seq_lbls"].append(sl)
                    if not compact:  # 浮窗: 全局按钮紧贴分辨率标签左侧, 置顶按钮再贴其左侧
                        _make_scope_btn(bf, "float", ctx).pack(side="right", padx=(0, 2))
                        pin = _mk_img_b(bf, "置顶", lambda: _float_pin_toggle(ctx["win"], ctx, "pinned", pin),
                                        side="right", padx=2, pady=pady, outer_padx=(0, 2))
                        ctx["pin_btn"] = pin
                        _float_pin_set(ctx["win"], ctx, "pinned", ctx.get("pinned", False), pin)  # 建窗时恢复固定态
                    return bf

                def _build_img_panel(parent):
                    """侧边栏图片面板(目录下方预埋): 头部(src标签+弹出按钮)+Canvas居中+按钮行"""
                    f = ttk.Frame(parent)
                    f.pack(fill="both", expand=True)
                    f.rowconfigure(1, weight=1); f.columnconfigure(0, weight=1)
                    head = ttk.Frame(f); head.grid(row=0, column=0, sticky="ew", padx=(1, 2), pady=1)  # 靠左1px 贴合字体高度
                    lbl = tk.Label(head, text="未选中图片", bg="#F0F0F0", fg="#555555", anchor="w")
                    lbl.pack(side="left", fill="x", expand=True)
                    _ip = _mk_label_btn(head, "弹出",
                              lambda: _img_open_float(link_default=bool(imgv.get("link_mem", True))),  # 链接默认沿用会话记忆(默认True=现行为)
                              padx=1, fg="#555555"); _ip._img_pop = True
                    _ip.pack(side="right")  # 先pack=更靠右
                    _make_scope_btn(head).pack(side="right", padx=(0, 1))  # 全局按钮恢复在弹出左侧 两标色间留1px
                    # 小请求高度: 经典PanedWindow按请求尺寸初分, 60保证目录占大头
                    cv = tk.Canvas(f, bg="#1E1E1E", highlightthickness=0, height=60)
                    cv.grid(row=1, column=0, sticky="nsew")
                    def _on_rc(_e):  # 拖拽缩放防抖: 停止变化150ms后按新窗格尺寸自动重适配(无点击交互)
                        """画布尺寸变化后防抖重适配图片。"""
                        if getattr(cv, "_rct", None): cv.after_cancel(cv._rct)
                        cv._rct = cv.after(150, _img_repaint)
                    cv.bind("<Configure>", _on_rc)
                    cv.bind("<Button-1>", lambda e: cv.focus_set())
                    cv.bind("<Left>", lambda e: (_img_nav(True), "break")[1])
                    cv.bind("<Right>", lambda e: (_img_nav(False), "break")[1])  # 键盘前后翻图(点击canvas获得焦点) break阻断冒泡到win浏览态切文件绑定
                    _img_btn_row(f, compact=True).grid(row=2, column=0, sticky="ew")
                    imgv.update({"pcanvas": cv, "plabel": lbl})
                    _ensure_default_img()  # 章内模式直接显示当前html首图, 否则默认封面
                    # 首绘优先: 等画布真实映射且宽度>60后立即重绘(不等Configure防抖), 避免固定延时不可靠
                    def _first_img_paint(_n=0):
                        """首帧绘制图片(轮询等待画布可见)。"""
                        try:
                            if cv.winfo_ismapped() and cv.winfo_width() > 60:
                                _img_repaint(); return
                            if _n < 30: cv.after(30, lambda: _first_img_paint(_n + 1))
                        except tk.TclError: pass
                    cv.after(20, _first_img_paint)
                    return f

                def _dock_left():
                    """侧边栏停靠至最左(经典PanedWindow用add(before=right); minsize保证首次停靠不被缩成~1px)
                    恢复记忆宽度: pack_propagate(False)锁定请求尺寸=分割线初始位置 拖拽由panedwindow直接缩放"""
                    panes = [str(p) for p in pw.panes()]
                    if panes and panes[0] == str(left):
                        pw.after_idle(_place_sash_cover); return
                    if str(left) in panes: pw.forget(left)
                    stored = int(self.win_size._states.get('toc_sash_h') or 0)  # 大小记忆随[WinSize]段自动落盘
                    if stored >= 240: left.config(width=stored)
                    left.pack_propagate(False)
                    pw.add(left, before=right, stretch="never", minsize=240)
                    pw.after_idle(_place_sash_cover)

                def _save_sash_pos():
                    """记忆侧边栏宽度(拖动分割线/折叠/关窗时触发 存win_size._states随[WinSize]段落盘)"""
                    try:
                        panes = pw.panes()
                        if panes and str(panes[0]) == str(left):
                            self.win_size._states['toc_sash_h'] = max(240, pw.nametowidget(str(panes[0])).winfo_width())
                    except Exception: pass
                pw.bind("<ButtonRelease-1>", lambda e: _save_sash_pos(), add="+")

                def _save_sash_v():
                    """记忆图片面板底部窗格高度(即目录/图片垂直分割线位置; tf stretch=always吸收多余空间故记底部)"""
                    try:
                        bf = imgv.get("bf")
                        if bf is not None and bf.winfo_exists() and bf.winfo_height() > 100:
                            self.win_size._states['toc_sash_v'] = bf.winfo_height()
                    except Exception: pass

                def _img_open_float(link_default=False, sync_chapter=True, finfo=None, force_global=False):
                    """新建一个独立图片预览浮窗(可多开) 记忆大小位置(级联错位) 常驻不自动关闭(仅X/Esc关闭)
                    每个浮窗有独立上下文ctx(win/cv/mode/link/fchapter_only/flist/fidx/finfo/pinned)
                    link_default: 开链接默认值(面板弹出=True 侧边栏切图同步; 右键/双击=False 独立浏览)
                    sync_chapter: True=章内状态同步面板(面板弹出/双击); False=沿用调用方预设(右键全局)
                    finfo: 指定初始图片(外部指定); force_global: 强制全局清单(右键打开)
                    链接互斥: 若新窗要链接 先把旧链接窗降级为独立态(全局最多1个链接窗)"""
                    if finfo is None:
                        _ensure_cover_info()
                    ctx = {"win": None, "cv": None, "mode": self._img_mode_mem,
                           "link": link_default, "fchapter_only": (imgv["chapter_only"] if sync_chapter else False),
                           "flist": [], "fidx": -1, "finfo": None,
                           "pinned": bool(state.get("img_pinned")), "link_btn": None, "pin_btn": None}
                    if force_global:
                        ctx["fchapter_only"] = False
                    info = finfo or state.get("img_info")  # 优先用外部指定图 否则用面板当前图
                    try:
                        with zipfile.ZipFile(self.epub_path, 'r') as z:
                            if ctx["fchapter_only"]:
                                ents = _chapter_ents()
                                ctx["flist"] = [(_resolve_img_zip(t[2], t[5]), t[5]) for t in ents]
                            else:
                                ctx["flist"] = [(a, b) for a, b, _o in _reading_imgs(z)]  # 与预览窗全局序同源
                    except Exception:
                        ctx["flist"] = []
                    if info and ctx["flist"]:
                        zp = info[1]
                        ctx["fidx"] = next((i for i, (z2, _f) in enumerate(ctx["flist"]) if z2 == zp), 0)
                        ctx["finfo"] = (posixpath.basename(zp), zp, info[2] if len(info) > 2 else -1)
                    elif ctx["flist"]:
                        ctx["fidx"] = 0; z0 = ctx["flist"][0][0]
                        ctx["finfo"] = (posixpath.basename(z0), z0, -1)
                    else:
                        ctx["fidx"] = -1; ctx["finfo"] = None
                    # 链接互斥: 新窗要链接时先把旧链接窗降级
                    if link_default:
                        prev = _link_float()
                        if prev is not None:
                            prev["link"] = False
                            _set_link_btn(prev, False)
                    fw = tk.Toplevel(win); fw.title("图片预览")
                    ctx["win"] = fw
                    rec = self.win_size.setup(fw, "image_popup", f"760x760+{self.root.winfo_x()+120}+{self.root.winfo_y()+60}", mode='cascade')
                    fw.bind('<Configure>', rec, add='+')
                    br = _img_btn_row(fw, ctx=ctx)
                    br.pack(fill="x")
                    canvas = tk.Canvas(fw, bg="#1E1E1E", highlightthickness=0)
                    canvas.pack(fill="both", expand=True)
                    ctx["cv"] = canvas
                    imgv["floats"].append(ctx)
                    canvas.bind("<Button-1>", lambda e: (canvas.scan_mark(e.x, e.y), canvas.focus_set()))
                    canvas.bind("<B1-Motion>", lambda e: canvas.scan_dragto(e.x, e.y, gain=1))  # 100%模式超窗时按住拖动平移
                    def _on_space(_e):
                        # 空格切换 适配窗口⇄100%; 焦点在按钮时空格仍归按钮激活 不抢
                        """空格切换图片显示模式。"""
                        if isinstance(fw.focus_get(), tk.Button): return None
                        _img_cycle(ctx); return "break"
                    canvas.bind("<space>", _on_space)  # 画布获焦点时优先命中 break 阻止冒泡到Toplevel重复切换
                    fw.bind("<space>", _on_space)
                    canvas.bind("<Double-Button-1>", lambda e: (_img_cycle(ctx), "break")[1])  # 双击画布同样切换(拖动不会触发双击)
                    fw.bind("<Left>", lambda e: (_float_nav(ctx, True), "break")[1])
                    fw.bind("<Right>", lambda e: (_float_nav(ctx, False), "break")[1])  # 键盘前后翻图(浮窗走独立/链接逻辑) break统一返回防冒泡
                    def _on_copy_img(_e=None):
                        """Ctrl+C复制当前图: 跟随显示模式(适配=画布内等比图, 100%=原尺寸), 写入CF_DIB供其他程序粘贴"""
                        info = ctx.get("finfo")
                        if not (info and len(info) > 1):
                            messagebox.showwarning("复制图片", "当前没有可复制的图片", parent=fw); return "break"
                        cw_, ch_ = canvas.winfo_width(), canvas.winfo_height()
                        spec = "0" if ctx.get("mode", "fitwin") == "full" else f"{cw_}x{ch_}"

                        def _put(data):
                            """把图片数据复制到剪贴板并提示结果。"""
                            ok, msg = self._copy_ppm_to_clipboard(data)
                            if not ok:
                                messagebox.showwarning("复制图片", msg, parent=fw); return
                            suffix = f"  [已复制 {msg}]"
                            fw.title(fw.title() + suffix)  # 瞬时标题反馈, 与普通Ctrl+C静默复制一致
                            fw.after(1200, lambda: fw.title(fw.title().replace(suffix, "")) if fw.winfo_exists() else None)

                        data = _get_ppm(info[1], spec)
                        if data is not None:
                            _put(data)
                        elif _ppm_pending(info[1], spec):  # 后台解码中: 等缓存落地再取, 不重复起子进程
                            def _retry(n=0):
                                """图片未就绪时轮询重试绘制。"""
                                if not fw.winfo_exists(): return
                                d = _get_ppm(info[1], spec)
                                if d is not None: _put(d)
                                elif n < 3: fw.after(150, lambda: _retry(n + 1))
                                else: messagebox.showwarning("复制图片", "图片解码中，请稍后再试", parent=fw)
                            fw.after(150, _retry)
                        else:
                            messagebox.showwarning("复制图片", "图片解码失败，无法复制", parent=fw)
                        return "break"
                    for _seq in ("<Control-c>", "<Control-C>"):
                        canvas.bind(_seq, _on_copy_img)
                        fw.bind(_seq, _on_copy_img)  # 焦点在按钮行时也能复制
                    def _on_rc_f(_e):  # 拖动窗体不实时重绘 停止变化150ms后才按新尺寸重适配(与面板画布同款防抖)
                        # 仅位置移动(宽高未变)不重绘: 100%平移视图不被重置回左上
                        """浮窗尺寸变化后防抖重适配图片。"""
                        w, h = canvas.winfo_width(), canvas.winfo_height()
                        if getattr(fw, "_rcwh", None) == (w, h): return
                        fw._rcwh = (w, h)
                        if getattr(fw, "_rct", None): fw.after_cancel(fw._rct)
                        fw._rct = fw.after(150, _img_repaint)
                    fw.bind("<Configure>", lambda e: (rec(e), _on_rc_f(e)), add="+")
                    def _close_float(_e=None):
                        # 记忆沿用最后关闭的窗: 几何(大小位置)与置顶态都以本窗为准
                        """关闭图片浮窗并记忆几何/置顶状态。"""
                        try: self.win_size._states["image_popup"] = fw.winfo_geometry()
                        except Exception: pass
                        try:
                            if getattr(fw, "_ds", None):
                                fw.after_cancel(fw._ds); fw._ds = None  # 取消挂起的防抖记录 防关闭后被旧值覆盖
                        except Exception: pass
                        _cancel_pending_afters(fw)  # 同阅读窗: 悬空定时器的命令名会被后续注册复用而误炸
                        _safe_destroy(fw)
                        if ctx in imgv["floats"]: imgv["floats"].remove(ctx)
                        state["img_pinned"] = ctx.get("pinned", False)  # 置顶记忆沿用最后关闭的窗
                        imgv["link_mem"] = bool(ctx.get("link"))  # 链接态记忆沿用最后关闭的窗(会话内 不写配置)
                        _img_repaint()
                    fw.bind("<Escape>", _close_float)
                    fw.protocol("WM_DELETE_WINDOW", _close_float)
                    fw.lift(); fw.focus_set()  # 弹出即前置并抓焦点(←/→键盘翻图立即可用)
                    _img_repaint()  # 常驻: 不绑FocusOut自动关闭 点外部不关
                    return fw

                def _open_img_float_for(zp):
                    """外部(class文件树)用图片浮窗打开该图: 独立浏览(非链接) 全局清单 新建一个浮窗"""
                    return _img_open_float(link_default=False, sync_chapter=False,
                                           finfo=(posixpath.basename(zp), zp, -1), force_global=True)

                def _img_nav_detached(ctx, rev):
                    """浮窗ctx的←/→: 未链接=只翻独立清单(不改侧栏/正文); 链接=联动预览窗跳转并跟随
                    链接态翻图时按ctx的fchapter_only决定章内/全局范围(临时同步chapter_only供_img_nav使用)"""
                    lst = ctx.get("flist") or []
                    if not lst: return
                    if ctx.get("link"):
                        # 链接联动: 临时让_img_nav按浮窗的章内状态翻图(面板chapter_only不受影响)
                        saved_co = imgv.get("chapter_only")
                        imgv["chapter_only"] = ctx.get("fchapter_only", saved_co)
                        try:
                            _img_nav(rev, jump=True)  # 联动: 预览窗跳转 其img_info随之更新
                        finally:
                            imgv["chapter_only"] = saved_co  # 恢复面板状态
                        info = state.get("img_info")
                        if info:
                            idx = next((i for i, (z2, _f) in enumerate(lst) if z2 == info[1]), None)
                            if idx is not None: ctx["fidx"] = idx
                            _zp = info[1] if isinstance(info, (tuple, list)) and len(info) > 1 else None
                            _off = info[2] if isinstance(info, (tuple, list)) and len(info) > 2 else -1
                            ctx["finfo"] = (posixpath.basename(_zp), _zp, _off)  # basename保持标题一致
                        _img_repaint(); return
                    n = len(lst)
                    cur = ctx.get("fidx", -1)
                    if cur < 0:  # 当前图不在清单内: →到首图 ←到末图
                        k = 0 if not rev else n - 1
                    else:  # 环绕: 首图←到尾图 尾图→到首图
                        k = (cur + (-1 if rev else 1)) % n
                    ctx["fidx"] = k
                    z2, _f = lst[k]
                    ctx["finfo"] = (posixpath.basename(z2), z2, -1)
                    _img_repaint()

                def _float_nav(ctx, rev):
                    """浮窗←/→统一入口: 独立清单(链接时联动预览窗); 面板按钮直接走 _img_nav(jump=True)"""
                    return _img_nav_detached(ctx, rev)

                def _popup_image_popup(info, e=None, auto=False):
                    """图片浏览总入口: 有链接态浮窗→同步该窗; 否则面板停靠→面板显示 都无→弹浮窗
                    auto=True: 程序自动选中(切文件的首图选中/翻图跳转)只就地刷新已有可见面板或链接浮窗,
                    绝不新建浮窗(浮窗只由双击图片引用/面板「弹出」按钮触发)
                    独立态浮窗不受正文选图影响(各自浏览) 链接互斥保证全局最多1个链接窗"""
                    if info:
                        state["img_info_file"] = state.get("current_file")  # 正文点选/跳转的图片归属当前html
                        state["img_active"] = True  # 直接点图也算主动选中 下次切图从该图继续
                        state["img_deleted"] = False; state["img_deleted_seq"] = ""
                    state["img_info"] = info
                    # 链接态浮窗(全局最多1个): 面板切图→该窗跟随
                    linked = _link_float()
                    if linked is not None and info:
                        _zp = info[1] if isinstance(info, (tuple, list)) and len(info) > 1 else None
                        _off = info[2] if isinstance(info, (tuple, list)) and len(info) > 2 else -1
                        linked["finfo"] = (posixpath.basename(_zp), _zp, _off)
                        linked["fidx"] = next((i for i, (z2, _f) in enumerate(linked.get("flist") or []) if z2 == _zp), -1)
                        _img_repaint()  # 就地刷新(面板+链接浮窗)
                        return
                    if (imgv.get("pcanvas") is not None and imgv["pcanvas"].winfo_exists()
                            and imgv["pcanvas"].winfo_ismapped()):
                        _img_repaint()  # 侧边栏图片面板可见: 面板就地显示
                    elif not auto:
                        _img_open_float()  # 无可见侧边栏: 弹图片浮窗(仅双击图片引用/按钮弹出)
                    else:
                        _img_repaint()  # 自动选中且无宿主: 只记录当前图(面板/浮窗之后打开时按img_info显示) 不弹窗

                def _delete_ref(ctx=None):
                    """删除图片全链同步(均写入内存 点「保存」才落盘): 当前文件img代码块+其他html全部引用+文件树节点+文件+OPF引用
                    ctx=浮窗上下文(浮窗按钮传入; 面板为None 用面板当前img_info)"""
                    info = (ctx.get("finfo") if ctx is not None else state.get("img_info"))
                    if not info: return
                    src, zp, off = info[0], info[1], (info[2] if len(info) > 2 else -1)
                    host = ctx["win"] if ctx is not None and ctx.get("win") and ctx["win"].winfo_exists() else win
                    content = txt.get("1.0", "end-1c")
                    cf = state.get("current_file")
                    # 浮窗ctx的finfo[0]是basename: 用zip路径在当前正文里反查真实src(可能为相对路径)
                    if ctx is not None:
                        hit = [t for t in _img_entries(content) if _resolve_img_zip(t[2], cf) == zp]
                        if hit: src = min(hit, key=lambda x: abs(x[0] - off))[2]
                    if not messagebox.askyesno("确认", f"删除图片 {src} ?\n将删除img代码块、全部引用及文件与OPF项(点「保存」后生效)", parent=host): return
                    cands = [t for t in _img_entries(content) if t[2] == src]
                    if not cands: return messagebox.showwarning("提示", "正文内未找到该图片引用", parent=host)
                    # 删除前快照原分辨率/序号 删除后保留到切换下一张为止
                    seq_lbls = imgv.get("seq_lbls", [])
                    seq_snap = next((l.cget("text") for l in seq_lbls if l.winfo_exists() and
                                     (getattr(l, "_seq_ctx", None) == ctx if ctx is not None else getattr(l, "_seq_ctx", None) is None)), "")
                    if not seq_snap:
                        parts = []
                        if (dims := imgv.get("img_dims", {}).get(zp)): parts.append(f"{dims[0]}x{dims[1]}")
                        if (seq := _img_seq(info)): parts.append(f"{seq[0]}/{seq[1]}")
                        seq_snap = "  ".join(parts)
                    state["img_deleted_seq"] = seq_snap
                    _apply_splices([(t[0], t[1], "") for t in cands], content)  # 删当前文件全部同src引用(单一撤销单元)
                    self.modified_files[zp] = None               # 删文件
                    _img_purge_refs(zp, src, state["current_file"])  # 其他html删引用+文件树删节点+缓存失效
                    _sync_opf([zp])                              # 删OPF manifest项+itemref
                    logger.info(f"图片删除全链同步(内存): {src}")
                    _img_after_delete(zp)

                def _img_purge_refs(zp, src, skip_cf):
                    """其他html文件倒序splice删除该图引用+缓存失效(by_file/scanned/color)+文件树删节点(当前文件已由_apply_splices处理)"""
                    order = []
                    def _walk(item):
                        """递归遍历文件树查找目标路径节点。"""
                        for c in ftree.get_children(item):
                            pth = ftree.item(c, "tags")[0]
                            if pth == zp:
                                try: ftree.delete(c)
                                except Exception: pass
                                continue  # 已删节点不能再递归(否则TclError: Item not found)
                            if not pth.endswith('/') and pth != skip_cf:
                                order.append(pth)
                            _walk(c)
                    _walk("")
                    self._invalidate_file_order()  # 删了图片文件节点: 全序缓存作废
                    try:
                        with zipfile.ZipFile(self.epub_path, 'r') as z:
                            for f in order:
                                content = get_cached_content(f, z)
                                splices = [(t[0], t[1], "") for t in _img_entries(content) if t[2] == src]
                                if not splices: continue
                                for s, e, _ in sorted(splices, key=lambda x: x[0], reverse=True):
                                    content = content[:s] + content[e:]
                                state["html_cache"][f] = content  # 内容已更新 直接覆写缓存
                                self.modified_files[f] = content.encode("utf-8")
                                state["by_file"].pop(f, None); state["scanned_files"].discard(f); state["color_cache"].pop(f, None)
                                logger.info(f"已删除图片引用x{len(splices)}: {f}")
                    except Exception as ex:
                        logger.warning(f"图片引用清理失败: {ex}")

                def _img_after_delete(zp):
                    """删除后留在原位置: 保留img_info/分辨率/序号快照供继续翻图, 切到下一张才清除
                    各浮窗: 重建自身清单; 若当前图正是被删的图 则前进到清单内下一张(无图则清空)"""
                    for d in (photos, ppm_cache):
                        for k in [k for k in d if k[0] == zp]: d.pop(k, None)
                    _img_warm.difference_update({k for k in _img_warm if k[0] == zp})
                    imgv["reading_imgs"] = None  # manifest/spine与正文已变 阅读顺序序号缓存失效重算
                    state["img_deleted"] = True  # 区分"刚删掉图片"与"本章本来无图"
                    state["img_active"] = True  # 保留当前位置 使上下张能从原偏移继续
                    for ctx in _floats():
                        old_i = ctx.get("fidx", -1)
                        _rebuild_float_list(ctx)
                        fi = ctx.get("finfo")
                        if fi and fi[1] == zp:  # 浮窗当前图被删: 前进到下一张 不显示已删图
                            lst = ctx.get("flist") or []
                            if lst:
                                k = min(old_i, len(lst) - 1) if old_i >= 0 else 0
                                ctx["fidx"] = k; z2 = lst[k][0]
                                ctx["finfo"] = (posixpath.basename(z2), z2, -1)
                            else:
                                ctx["fidx"] = -1; ctx["finfo"] = None
                    _img_repaint()

                def _show_img_float_only(t):
                    """浮窗未链接时翻图: 只换浮窗/面板里的图, 不跳转正文(不滚动/不改选中/不切文件)"""
                    state["img_deleted"] = False; state["img_deleted_seq"] = ""
                    if not t:
                        state["img_info"] = None; state["img_info_file"] = None; state["img_active"] = False
                        _img_repaint(); return
                    src = t[2]
                    fp = t[5] if len(t) > 5 else state.get("current_file")
                    off = t[0] if fp == state.get("current_file") else -1
                    state["img_info"] = (src, _resolve_img_zip(src, fp), off)
                    state["img_info_file"] = fp
                    state["img_active"] = True
                    _img_repaint()

                def _nav_show(t, jump):
                    """翻图落点: 链接=跳转正文(原逻辑); 未链接=只更新浮窗图片"""
                    if jump: _goto_img_entry(t)
                    else: _show_img_float_only(t)

                def _img_nav(rev, jump=True):
                    """上/下一张: 全局=按全书图片流从前到后(文件内到边界必须跨文件 不在文件内环绕); 章内=仅当前章节内循环
                    未选中图片时兜底选中当前文件首/末图"""
                    if imgv.get("chapter_only"):
                        ents = _chapter_ents()
                        if not ents:  # 本章无图片: 清空预览 不显示别章/上一张
                            _show_img_nojump(None); return
                        info = state.get("img_info")
                        cur_file = state.get("img_info_file")
                        cf = state.get("current_file")
                        # 默认只是预览首图 不算选中: 第一次→必须从头开始(第一张)
                        # 当前图定位: 同文件优先按偏移(重名gaiji外字各占一张, 只按src会永远命中第一张→翻不动), 跨文件才按文件+src
                        cur = None
                        if state.get("img_active") and info:
                            if info[2] >= 0 and cur_file in (None, cf):
                                cur = next((i for i, t in enumerate(ents)
                                            if len(t) > 5 and t[5] == cf and abs(t[0] - info[2]) < 8), None)
                            if cur is None:
                                cur = next((i for i, t in enumerate(ents)
                                            if t[2] == info[0] and
                                            (not cur_file or (len(t) > 5 and t[5] == cur_file))), None)
                        tgt = ents[0] if not rev else ents[-1]
                        if state.get("img_deleted") and info:
                            tgt = _nav_after_delete(ents, rev, info[2], cur_file, chapter=True) or tgt
                        elif cur is not None:
                            k = cur + (-1 if rev else 1)
                            if 0 <= k < len(ents): tgt = ents[k]
                        # 章内显式切图要跳到图片引用位置; 图片在别的html时先切文件再等补插完成定位
                        fp = tgt[5] if len(tgt) > 5 else state.get("current_file")
                        if not jump:
                            _show_img_float_only(tgt); return
                        if fp and fp != state.get("current_file"):
                            load_content_to_text(fp, after_load=lambda: _goto_img_entry(tgt), skip_chapter_preview=True)
                        else:
                            _goto_img_entry(tgt)
                        return
                    info = state.get("img_info")
                    if info and state.get("img_info_file") not in (None, state.get("current_file")):
                        info = None  # 章内刚显示的图片属于别的文件时 全局导航不拿其偏移在当前文件误匹配
                    content = txt.get("1.0", "end-1c")
                    ents = _img_entries(content)
                    if not ents: return _img_nav_cross(rev, jump)
                    if info is None: return _nav_show(ents[0] if not rev else ents[-1], jump)
                    src, _, off = info
                    if state.get("img_deleted"):
                        if (tgt := _nav_after_delete(ents, rev, off)) is not None:
                            _nav_show(tgt, jump); return
                        return _img_nav_cross(rev, jump)
                    cur = next((i for i, t in enumerate(ents) if t[2] == src and abs(t[0] - off) < 8), None)
                    if cur is not None:
                        k = cur + (-1 if rev else 1)
                        if 0 <= k < len(ents):  # 文件内下一张(不环绕: 到边界走跨文件 全书顺序)
                            _nav_show(ents[k], jump)
                            return
                    _img_nav_cross(rev, jump)

                def _img_nav_cross(rev, jump=True):
                    """跨文件翻图: 按文件树全序从当前文件向目标方向逐文件扫图片引用(联动加载html并选中img行)"""
                    texts = [p for p in _file_order() if not p.lower().endswith(exts)]
                    cf = state.get("current_file")
                    if cf not in texts: return
                    i = texts.index(cf)
                    try:
                        with zipfile.ZipFile(self.epub_path, 'r') as z:
                            for step in range(1, len(texts)):
                                f = texts[(i + (-step if rev else step)) % len(texts)]
                                ents = _img_entries(get_cached_content(f, z))
                                if ents:
                                    tgt = ents[0] if not rev else ents[-1]
                                    if not jump:
                                        _show_img_float_only(tgt); return
                                    load_content_to_text(f, after_load=lambda: _goto_img_entry(tgt), skip_chapter_preview=True)
                                    return
                    except Exception as ex:
                        logger.warning(f"跨文件翻图失败: {ex}")
                    logger.info("未找到其他图片引用")

                def _goto_img_entry(t):
                    """跳转选中图片引用: 滚动到该img标签并恢复点选+下划线+图片面板/浮窗
                    自动跳转(切文件首图选中/翻图)只刷新已有面板或已打开浮窗, 不主动弹独立预览窗"""
                    content = txt.get("1.0", "end-1c")
                    txt.see(to_tk_idx(t[0], content))
                    _select_tag(t[0] + 1)
                    _mark_imgsel()
                    if reader_mode_var.get():
                        try:
                            src_ents = _img_entries(content)
                            pos = next(i for i, e in enumerate(src_ents) if e[0] == t[0])
                            zp = _resolve_img_zip(t[2])
                            occ = sum(1 for e in src_ents[:pos] if _resolve_img_zip(e[2]) == zp)
                            _reader_goto_img(t[2], occ)
                        except Exception:
                            pass
                    if info := _current_img_info():
                        state["img_active"] = True
                        _popup_image_popup(info, auto=True)

                win.after(60, _drain_ppm_done)  # UI线程轮询后台解码完成(线程安全)

                # ===== 目录侧边栏/浮窗: nav/ncx双源提取(仅原始目录不修改) 蓝选跳转 可弹出浮窗 右键编辑 =====
                toc = {"mode": (getattr(self, "_persist_search_state", None) or {}).get('toc_mode', 'collapsed'),
                       "meta": {}, "meta_src": None, "source": None,
                       "entries": [], "undo": [], "redo": [], "tree": None, "frame": None, "float": None}

                def _parse_toc_mem(z):
                    """内存版nav/ncx双源目录提取(沿用_parse_toc算法思想 只提取原始目录不做分割修改)
                    产出meta: {'nav': {'kind','path','soup','parser'}, 'ncx': {...}} 供显示与编辑共用
                    z: 由_load_toc统一打开的zip句柄(每次重开ZipFile实测1ms级 × 多次调用会拖慢首帧)"""
                    toc["meta"] = {}

                    def _pth(base, raw):
                        """把相对 href 解析为规范路径。"""
                        fp, *_ = unquote(raw).split('#', 1)
                        return posixpath.normpath(posixpath.join(base, fp))

                    try:
                        opf_p = (BeautifulSoup(z.read("META-INF/container.xml"), "xml").find("rootfile") or {}).get("full-path")
                        if not opf_p: return
                        opf_dir = posixpath.dirname(opf_p)
                        opf_soup = BeautifulSoup(self.modified_files.get(opf_p) or z.read(opf_p), "xml")
                        nav_item = next((it for it in opf_soup.find_all('item') if 'nav' in (it.get('properties') or '')), None)
                        if nav_item and (nav_p := _pth(opf_dir, nav_item.get('href', ''))):
                            # XHTML导航优先xml解析(保XML声明/自闭合) 失败回退html.parser
                            raw = self.modified_files.get(nav_p) or z.read(nav_p)
                            nsoup, parser = None, 'xml'
                            try: nsoup = BeautifulSoup(raw, 'xml')
                            except Exception: nsoup = None
                            if nsoup is None or not nsoup.find('nav'):
                                nsoup, parser = BeautifulSoup(raw, 'html.parser'), 'html.parser'
                            if nsoup.find('nav'):
                                toc["meta"]['nav'] = {'kind': 'nav', 'path': nav_p, 'soup': nsoup, 'parser': parser}
                        ncx_item = opf_soup.find('item', attrs={"media-type": "application/x-dtbncx+xml"})
                        if ncx_item and (ncx_p := _pth(opf_dir, ncx_item.get('href', ''))):
                            toc["meta"]['ncx'] = {'kind': 'ncx', 'path': ncx_p, 'parser': 'xml',
                                                  'soup': BeautifulSoup(self.modified_files.get(ncx_p) or z.read(ncx_p), 'xml')}
                    except Exception as ex:
                        logger.warning(f"目录提取失败: {ex}")

                def _toc_resolve_for(meta, raw):
                    """条目href → 以指定meta(nav/ncx)所在目录为基准的zip内路径(保留锚点)"""
                    base = posixpath.dirname(meta["path"])
                    fp, *anch = unquote(raw).split('#', 1)
                    p = posixpath.normpath(posixpath.join(base, fp))
                    return f"{p}#{anch[0]}" if anch else p

                def _toc_resolve(raw):
                    """按当前目录源解析原始 href。"""
                    return _toc_resolve_for(toc["meta_src"], raw)

                def _entry_anchor(fp, raw, z):
                    """NCX表纸/目次等无锚点条目: 取目标html首个带id的正文行做显示/标色锚点(不写回源文件)
                    z: 复用_load_toc的zip句柄; 直接读原始字节做正则(走get_cached_content会先prettify整文件,
                    25个条目实测白花60ms 而这里只需要找id)"""
                    if '#' in raw: return None
                    try:
                        sig = self._epub_cache_sig()
                        hit = self._meta_cache.get("anchor")
                        if hit and hit[0] == sig and fp in hit[1]: return hit[1][fp]
                        data = self.modified_files.get(fp)
                        if data is None:
                            if fp not in self._zip_names(z): return None
                            data = z.read(fp)
                        text = data.decode('utf-8', 'ignore') if isinstance(data, (bytes, bytearray)) else data
                        m = re.search(r'\sid\s*=\s*["\']([^"\']+)["\']', text)
                        anch = m.group(1) if m else None
                        cache = hit[1] if hit and hit[0] == sig else {}
                        cache[fp] = anch
                        self._meta_cache["anchor"] = (sig, cache)
                        return anch
                    except Exception:
                        return None

                def _meta_entries(meta, z=None):
                    """从指定meta(nav/ncx)提取节点与条目(保持nodes/entries同序) 供显示与双源同步定位
                    z: 可复用外部zip句柄; 未传时自开一次(编辑/检查等零散调用 仍比每条目重开省)"""
                    if z is None:
                        try:
                            with zipfile.ZipFile(self.epub_path, 'r') as zz:
                                return _meta_entries(meta, zz)
                        except Exception as ex:
                            logger.warning(f"目录条目提取失败: {ex}")
                            return [], []
                    soup, kind = meta["soup"], meta["kind"]
                    ents, nodes = [], []
                    if kind == 'nav':
                        for a in (soup.find('nav') or soup).find_all('a', href=True):
                            raw = a['href']; href = _toc_resolve_for(meta, raw)
                            if '#' not in href and (anch := _entry_anchor(href.split('#')[0], raw, z)):
                                href = f"{href}#{anch}"
                            ents.append({'title': a.get_text(strip=True), 'href': href, 'raw': raw,
                                         'depth': max(0, len(a.find_parents('li')) - 1)})
                            nodes.append(a)
                    else:
                        for np in (soup.find('navMap') or soup).find_all('navPoint'):
                            if not np.find('content'): continue
                            lbl = np.find('navLabel'); raw = np.find('content')['src']; href = _toc_resolve_for(meta, raw)
                            if '#' not in href and (anch := _entry_anchor(href.split('#')[0], raw, z)):
                                href = f"{href}#{anch}"
                            ents.append({'title': lbl.get_text(strip=True) if lbl else '', 'href': href, 'raw': raw,
                                         'depth': len(np.find_parents('navPoint'))})
                            nodes.append(np)
                    return ents, nodes

                def _derive_entries(z=None):
                    """从meta_src提取节点与条目(保持nodes/entries同序) 供显示与编辑定位"""
                    if z is None:
                        try:
                            with zipfile.ZipFile(self.epub_path, 'r') as zz: return _derive_entries(zz)
                        except Exception as ex:
                            logger.warning(f"目录条目提取失败: {ex}")
                            return
                    ents, nodes = _meta_entries(toc["meta_src"], z)
                    toc["meta_src"]["nodes"] = nodes
                    toc["entries"] = ents

                def _load_toc():
                    """提取目录并确定来源(nav优先) 返回是否有可用条目"""
                    try:
                        with zipfile.ZipFile(self.epub_path, 'r') as z:  # 全程复用一个句柄 解析与锚点提取都免重开
                            _parse_toc_mem(z)
                            srcs = [k for k in ('nav', 'ncx') if toc["meta"].get(k)]
                            if srcs and toc["source"] not in srcs: toc["source"] = 'nav' if 'nav' in srcs else srcs[0]
                            if toc["source"] and toc["meta"].get(toc["source"]):
                                toc["meta_src"] = toc["meta"][toc["source"]]
                                _derive_entries(z)
                                toc["undo"].clear(); toc["redo"].clear()
                    except Exception as ex:
                        logger.warning(f"目录解析失败: {ex}")
                    return bool(toc["entries"])

                def _apply_toc_highlight(idx=None):
                    """按「锚点」开关标黄当前锚点行; 关闭时只清标黄(跳转定位不受影响)。"""
                    txt.tag_remove("tocline", "1.0", "end")
                    if not self._toc_anchor_mem: return
                    if idx is None: idx = toc.get("anchor_tk_idx")
                    if not idx: return
                    line = str(idx).split('.')[0]
                    txt.tag_config("tocline", background=_TOC_HL_BG)
                    txt.tag_add("tocline", f"{line}.0", f"{line}.end")
                    txt.tag_lower("tocline")  # 让选中/匹配高亮优先于底色
                    try: _fix_fg_contrast()  # 标黄行与前景标色(灰字)相交处: 前景自动加深保可读
                    except NameError: pass  # 首次调用早于染色层定义(闭包未就绪): 跳过

                def _toc_jump(href):
                    """目录跳转: 加载href对应文件并定位锚点; 标黄由「锚点」开关控制
                    无锚点(表紙/目次/奥付等整文件条目)或锚点在正文里找不到时不标黄(原兜底会误标<div class="main">这类结构行)"""
                    fp, _, anch = href.partition('#')
                    def _locate():
                        """跳转到锚点所在文件并按开关标黄该行。"""
                        toc["anchor_tk_idx"] = None
                        if not anch: return  # 无锚点: 只加载文件, 不标黄
                        content = txt.get("1.0", "end-1c")
                        m = re.search(r'id\s*=\s*["\']%s["\']' % re.escape(anch), content, re.I)
                        if not m: return  # 锚点不存在(死锚点): 不标黄
                        idx = to_tk_idx(m.start(), content)
                        toc["anchor_tk_idx"] = idx
                        if not self._toc_anchor_mem: return  # 锚点跳转关: 只加载文件, 不定位不标黄
                        _apply_toc_highlight(idx)
                        txt.see(idx)
                        # 阅读窗只跟着滚动定位, 不标选区/游标: 目录跳转是"跳到某处",
                        # 不该在阅读窗留下一个字符的选中色块(那也是看着像"选错了"的源头)
                        _sync_reader_from_source(m.start(), mark=False)
                    load_content_to_text(fp, after_load=_locate)

                def _toc_sync_select():
                    """目录树选中同步当前正文html: 精确匹配href文件的条目(同文件多条目取最后一条);
                    当前html无条目则按文件树全序往前找最近的含条目html的条目选中(切图/切文件后目录跟随)"""
                    tree = toc.get("tree")
                    if not tree or not toc.get("entries"): return
                    cf = state.get("current_file")
                    if not cf: return
                    if (manual := state.pop("_toc_manual", None)) is not None and 0 <= manual < len(toc["entries"]):
                        try: tree.selection_set(str(manual)); tree.focus(str(manual)); tree.see(str(manual))
                        except Exception: pass
                        return  # 手动选中跳转: 保持选中该条目(不按当前html重选)
                    # 文件树全序(供"往回最近"比较; 缓存+rank字典, 原每次切文件都递归走树且循环内order.index为O(条目×文件))
                    rank = _file_rank()
                    idx = None
                    for i, en in enumerate(toc["entries"]):
                        if en['href'].split('#')[0] == cf: idx = i  # 同文件多条目取最后
                    if idx is None:
                        best_rank, cf_rank = -1, rank.get(cf, -1)
                        for i, en in enumerate(toc["entries"]):
                            r = rank.get(en['href'].split('#')[0], -1)
                            if r >= 0 and r <= cf_rank and r > best_rank: best_rank, idx = r, i  # 往回最近
                    if idx is None and toc["entries"]: idx = 0  # 全部在cf之后 兜底首条
                    if idx is None: return
                    try:
                        tree.selection_set(str(idx)); tree.focus(str(idx)); tree.see(str(idx))
                    except Exception: pass

                def _render_toc():
                    """刷新目录树显示(层级缩进 文件缺失红色标记 列宽按内容自适应完整显示 超宽由横向滚动条兜底)"""
                    tree = toc.get("tree")
                    if not tree: return
                    old_sel = tree.selection()
                    tree.delete(*tree.get_children())
                    try:
                        with zipfile.ZipFile(self.epub_path, 'r') as z:
                            names = self._zip_names(z)
                    except Exception:
                        names = set()
                    tree.tag_configure("mis", foreground="red")
                    entries = toc["entries"]
                    rows = []

                    def _insert_range(a, b):
                        """批量插入指定范围的目录条目。"""
                        for idx in range(a, b):
                            en = entries[idx]
                            fp = en['href'].split('#')[0]
                            tags = ("mis",) if (fp not in names and fp not in self.modified_files) else ()
                            title = ("\u3000" * max(0, en.get('depth', 0))) + en['title']  # 全角空格缩进层级
                            href = en['href']  # 含原始锚点#toc-001 完整显示
                            tree.insert("", "end", iid=str(idx), values=(title, href), tags=tags)
                            rows.append((title, href))

                    def _finish():
                        # 自动列宽: 按内容最大像素宽设置(完整显示不截断 内容超出可视区由已有hsb横向滚动)
                        """目录树插入完成后的收尾(自动列宽)。"""
                        try:
                            fname = tree.tk.call("ttk::style", "lookup", "Treeview", "-font") or "TkDefaultFont"
                            # 直接对命名字体量宽: tkfont.Font(font=fname) 会 font create 出一个新 Tcl 字体,
                            # 临时对象被回收时 font delete 会波及引用同一字体的画布/文本项重排(实测卡 1.1s)
                            _m = lambda s: float(tree.tk.call('font', 'measure', fname, s))
                            tw = max([60] + [_m(t) + 12 for t, _ in rows])
                            hw = max([80] + [_m(h) + 12 for _, h in rows])
                            tree.column("t", width=int(tw), stretch=False)
                            tree.column("h", width=int(hw), stretch=False)
                        except Exception:
                            pass
                        if old_sel and str(old_sel[0]).isdigit():
                            i = int(old_sel[0])
                            if 0 <= i < len(rows):
                                try: tree.selection_set(str(i)); tree.focus(str(i))
                                except Exception: pass
                        if toc.get("order_popup") is not None and toc["order_popup"].winfo_exists():
                            _toc_order_refresh()

                    _insert_range(0, len(entries))
                    _finish()

                def _set_source(s):
                    """切换目录源(nav/ncx)并刷新。"""
                    if not toc["meta"].get(s): return
                    toc["source"] = s
                    toc["meta_src"] = toc["meta"][s]
                    _derive_entries()
                    toc["undo"].clear(); toc["redo"].clear()
                    _render_toc()
                    cb = toc.get("src_cb")
                    if cb and cb.winfo_exists(): cb.set(s)

                def _check_refs():
                    """检查图片/HTML引用完整性: 图片=OPF manifest条目 vs 实际HTML引用(双向缺漏+文件缺失);
                    HTML=文件树正文 vs OPF manifest存在性 结果弹窗报告"""
                    try:
                        with zipfile.ZipFile(self.epub_path, 'r') as z:
                            names = self._zip_names(z)
                            opf_p = (BeautifulSoup(z.read("META-INF/container.xml"), "xml").find("rootfile") or {}).get("full-path")
                            soup = BeautifulSoup(self.modified_files.get(opf_p) or z.read(opf_p), "xml") if opf_p else BeautifulSoup("", "xml")
                            opf_dir = posixpath.dirname(opf_p or "")
                            man = [(it.get('id'), posixpath.normpath(posixpath.join(opf_dir, it['href'])))
                                   for it in soup.find_all('item') if it.get('href')]
                            man_imgs = {p for _, p in man if posixpath.splitext(p)[1].lower() in exts}
                            man_htmls = {p for _, p in man if posixpath.splitext(p)[1].lower() in ('.xhtml', '.html', '.htm')}
                            htmls = [p for p in _file_order()
                                     if posixpath.splitext(p)[1].lower() in ('.xhtml', '.html', '.htm')]
                            used = set()
                            for fp in htmls:  # 按每个html自己的目录解析src 不依赖当前文件
                                for t in _img_entries(get_cached_content(fp, z)):
                                    zp_ = _resolve_img_zip(t[2], fp)
                                    if zp_ not in used: used.add(zp_)
                            alive = lambda p: p in names or (p in self.modified_files and self.modified_files[p] is not None)
                            lines = ["【图片检查】", f"OPF图片 {len(man_imgs)} / HTML引用图片 {len(used)}",
                                     f"OPF有但HTML未引用: {len(man_imgs - used)}", f"HTML引用但OPF缺失: {len(used - man_imgs)}",
                                     f"引用图片文件缺失: {len([p for p in man_imgs | used if not alive(p)])}",
                                     "【HTML检查】", f"文件树HTML {len(htmls)} / OPF登记 {len(man_htmls)}",
                                     f"OPF中不存在: {len([f for f in htmls if f not in man_htmls])}"]
                            for title, items in (("OPF未引用:", man_imgs - used), ("OPF缺失:", used - man_imgs),
                                                 ("文件缺失:", [p for p in man_imgs | used if not alive(p)]),
                                                 ("HTML未登记:", [f for f in htmls if f not in man_htmls])):
                                if items: lines.append(title + "  " + "、".join(sorted(items)[:6]) + ("…" if len(items) > 6 else ""))
                            messagebox.showinfo("引用检查", "\n".join(lines), parent=win)
                    except Exception as ex:
                        logger.warning(f"引用检查失败: {ex}")
                        messagebox.showwarning("引用检查", f"检查失败: {ex}", parent=win)

                def _build_toc_content(parent):
                    """构建目录面板内容(标题栏+目录树+底部来源下拉) 返回容器Frame"""
                    f = ttk.Frame(parent)
                    f.pack(fill="both", expand=True)
                    f.rowconfigure(1, weight=1); f.columnconfigure(0, weight=1)
                    head = ttk.Frame(f); head.grid(row=0, column=0, sticky="ew", padx=(1, 2), pady=1)  # 靠左1px 贴合字体高度
                    # 展开态折叠入口=「目录」按钮(与检查/弹出同款平按钮hover样式) padx=0贴左边框
                    toc_lbl = _mk_label_btn(head, "目录", _toggle_sidebar, padx=0, fg="#000000")
                    toc["head_lbl"] = toc_lbl
                    toc_lbl.pack(side="left")
                    _mk_label_btn(head, "停靠" if toc["mode"] == "float" else "弹出", _pop_toc,
                                  padx=1, fg="#000000").pack(side="right")  # 弹出在最右
                    _mk_label_btn(head, "检查", _check_refs, padx=1,
                                  fg="#000000").pack(side="right", padx=(0, 1))  # 检查在弹出左侧 标色间留1px
                    tf = ttk.Frame(f); tf.grid(row=1, column=0, sticky="nsew", pady=2)  # 无padx: 标题列贴最左
                    tree = ttk.Treeview(tf, columns=("t", "h"), show="headings", selectmode="browse", height=6)  # 默认10行请求高度会把停靠布局下方图片面板挤没
                    # show="headings"隐藏#0树列: 消除树形默认缩进(标题几贴左缘) 层级用全角空格前缀 标题改入t列
                    vsb = ttk.Scrollbar(tf, command=tree.yview); vsb.pack(side="right", fill="y")
                    hsb = ttk.Scrollbar(tf, orient="horizontal", command=tree.xview)  # 横向滚动条: 长标题/路径显示不全
                    hsb.pack(side="bottom", fill="x")
                    tree.pack(side="left", fill="both", expand=True); tree.config(yscrollcommand=vsb.set, xscrollcommand=hsb.set)
                    hsep = tk.Frame(tf, bg="#D0D0D0", height=1)  # 放在tf层 避免Treeview横向裁切
                    def _place_hsep(_e=None, _n=0):
                        """标题行下沿画1px浅色分割线: 高度每次按实际布局现算(表头高度随主题/字体变),
                        行未布局完成时(bbox空或y<=0)重试而不缓存, 否则会把1px线钉在y=0被上边框盖住"""
                        try:
                            if not tf.winfo_exists() or not tree.winfo_exists(): return
                            kid = tree.get_children("")
                            bb = tree.bbox(kid[0]) if kid else None
                            if bb and bb[1] > 0:
                                toc["hsep_h"] = max(1, int(bb[1]))  # 表头高度=首行y偏移
                            elif _n < 20:
                                tree.after(60, lambda: _place_hsep(None, _n + 1)); return
                            hh = toc.get("hsep_h") or 25
                            hsep.place(in_=tf, x=tree.winfo_x(), y=tree.winfo_y() + hh - 1,
                                       width=tree.winfo_width(), height=1)
                            hsep.lift()
                        except Exception: pass
                    tree.bind("<Configure>", _place_hsep)
                    tf.bind("<Configure>", _place_hsep)
                    tree.after(80, _place_hsep)
                    tree.heading("t", text="标题", anchor="w"); tree.heading("h", text="HTML文件", anchor="w")
                    tree.column("t", width=180, minwidth=60); tree.column("h", width=140, minwidth=60)
                    try: tree.configure(style='ColorTV')  # 蓝底白字选中(show_class_list已全局配置并修复py3.8样式bug)
                    except Exception: pass
                    def _jump(e=None):
                        """点击目录条目跳转并记录手动选中。"""
                        iid = tree.identify_row(e.y) if e else tree.focus()
                        if not (iid and iid.isdigit()): return
                        state["_toc_manual"] = int(iid)  # 手动选中: sync_select不覆盖
                        if toc.get("order_mode"):  # 十字标调整中: 点条目不跳转 只切换调整目标
                            try: tree.selection_set(iid); tree.focus(iid); tree.see(iid)
                            except Exception: pass
                            _toc_order_refresh()
                            return "break"
                        _toc_jump(toc["entries"][int(iid)]['href'])
                        # 不返回break: 放行Treeview默认选中高亮(单击即选中并跳转)
                    tree.bind("<Button-1>", _jump)  # 单击即跳转(原双击)
                    tree.bind("<Return>", _jump)
                    def _tree_updown(e):  # 目录聚焦时↑↓切条目并立即跳转(不冒泡到win的搜索结果导航)
                        """目录树聚焦时上下键切换并跳转。"""
                        sel = tree.selection()
                        i = int(sel[0]) if sel and sel[0].isdigit() else -1
                        n = len(toc["entries"])
                        if not n: return "break"
                        j = i - 1 if e.keysym == "Up" else i + 1
                        if i < 0: j = 0 if e.keysym == "Down" else n - 1
                        j = max(0, min(n - 1, j))
                        tree.selection_set(str(j)); tree.focus(str(j)); tree.see(str(j))
                        state["_toc_manual"] = j  # 手动选中: sync_select不覆盖(跳到该条目html 即使当前html另有条目)
                        _toc_jump(toc["entries"][j]['href'])
                        return "break"
                    tree.bind("<Up>", _tree_updown)
                    tree.bind("<Down>", _tree_updown)
                    tree.bind("<Button-3>", _on_toc_menu)  # 右键编辑菜单(添加/修改/删除)
                    # 独立撤销栈(仅目录面板聚焦时生效 不与预览正文撤销串栈)
                    tree.bind("<Control-z>", lambda e: (_toc_undo(), "break")[1])
                    tree.bind("<Control-y>", lambda e: (_toc_redo(), "break")[1])
                    tree.bind("<Control-Z>", lambda e: (_toc_redo(), "break")[1])
                    toc["tree"] = tree; toc["frame"] = f
                    tree._toc_order_ui = _toc_order_ui  # 供外部/测试直接打开调整浮窗(绕开原生菜单)
                    bot = ttk.Frame(f); bot.grid(row=2, column=0, sticky="ew", padx=(1, 2), pady=1)
                    srcs = [k for k in ('nav', 'ncx') if toc["meta"].get(k)]
                    src_cb = ttk.Combobox(bot, state="readonly" if len(srcs) > 1 else "disabled", width=5, values=srcs)
                    src_cb.set(toc["source"] or "")
                    src_cb.pack(side="left")
                    src_cb.bind("<<ComboboxSelected>>", lambda e: _set_source(src_cb.get()))
                    def _sync_anchor_btns(on):
                        """所有目录面板的锚点按钮同步配色: 蓝底白字=开 灰底=关(_base供_hover_btn离开恢复)"""
                        bg, fg = ("#0078D4", "white") if on else (IMG_POP_BG, "#555555")
                        self._toc_anchor_btns[:] = [b for b in self._toc_anchor_btns
                                                     if b.winfo_exists()]
                        for b in self._toc_anchor_btns:
                            try:
                                b.config(bg=bg, fg=fg)
                                b._base_bg, b._base_fg = bg, fg
                            except tk.TclError:
                                pass
                    def _toggle_anchor():
                        """切换目录锚点跳转(局部记忆), 立即作用到当前已定位的锚点。"""
                        self._toc_anchor_mem = not self._toc_anchor_mem
                        self._persist_search_state['toc_anchor'] = self._toc_anchor_mem
                        _sync_anchor_btns(self._toc_anchor_mem)
                        _apply_toc_highlight()
                    anchor_btn = _mk_label_btn(bot, "锚点跳转", _toggle_anchor, padx=2, fg="#555555")
                    anchor_btn.pack(side="left", padx=(2, 0))
                    self._toc_anchor_btns.append(anchor_btn)
                    toc["anchor_btn"] = anchor_btn
                    _sync_anchor_btns(self._toc_anchor_mem)
                    ttk.Label(bot, text=f"{len(toc['entries'])}条").pack(side="right")
                    toc["src_cb"] = src_cb
                    _render_toc()
                    return f

                def _build_dock(parent):
                    """左侧栏停靠内容: 垂直PanedWindow(经典 可见分割线) 上目录/下图片面板(预埋 可弹出浮窗)
                    目录stretch=always吸收多余空间 图片面板stretch=never保持紧凑"""
                    for w in parent.winfo_children():
                        try: w.destroy()
                        except Exception: pass
                    sp = tk.PanedWindow(parent, orient="vertical", sashwidth=2, sashrelief="flat", bg="#B0B0B0", bd=0)
                    sp.pack(fill="both", expand=True)
                    tf = ttk.Frame(sp)
                    sp.add(tf, stretch="always", sticky="nsew")
                    _build_toc_content(tf)
                    bf = ttk.Frame(sp)
                    sbh = int(self.win_size._states.get('toc_sash_v') or 0)
                    if sbh >= 110: bf.config(height=sbh)
                    bf.pack_propagate(False)  # 记忆底部窗格高度=分割线位置(tf stretch=always吸收多余空间 记顶部无效)
                    sp.add(bf, stretch="never", minsize=110, sticky="nsew")
                    _build_img_panel(bf)
                    imgv["bf"] = bf
                    sp.bind("<ButtonRelease-1>", lambda e: _save_sash_v(), add="+")

                def _raise_toc_floats(_e=None):
                    """所有存活独立浮窗目录置前(保证始终在预览窗/主窗之上)"""
                    for x in list(getattr(self, "_toc_float_wins", [])):
                        try:
                            if x.winfo_exists(): x.lift()
                        except Exception: pass

                def _reg_toc_float(w):
                    """登记浮窗目录并置前(后弹出在上)"""
                    try: self._toc_float_wins[:] = [x for x in self._toc_float_wins if x.winfo_exists() and x is not w]
                    except Exception: self._toc_float_wins[:] = []
                    self._toc_float_wins.append(w)
                    if not getattr(self, "_toc_float_raise_bound", False):  # 主窗获取焦点/被点击时浮窗跟随置前
                        self._toc_float_raise_bound = True
                        try:
                            cw.bind("<FocusIn>", _raise_toc_floats, add="+")
                            cw.bind("<Button-1>", _raise_toc_floats, add="+")
                        except Exception: pass
                    _raise_toc_floats()

                def _unreg_toc_float(w):
                    """注销浮窗目录登记"""
                    try: self._toc_float_wins[:] = [x for x in self._toc_float_wins if x is not w]
                    except Exception: pass

                def _pop_toc():
                    """弹出为独立浮窗(记忆大小位置 仅目录) / 停靠回左侧栏(目录+图片面板)"""
                    _toc_close_order()
                    if toc["mode"] == "docked":
                        if toc.get("frame"): toc["frame"].destroy(); toc["frame"] = None; toc["tree"] = None
                        _save_sash_pos()
                        if str(left) in [str(p) for p in pw.panes()]: pw.forget(left)  # 未托管时跳过(状态还原路径) Tcl_Obj须转str比较
                        pw.after_idle(_place_sash_cover)  # 目录弹出: sash覆盖条随之隐藏
                        toc["mode"] = "float"; toc["float_hidden"] = False
                        tfw = tk.Toplevel(win)
                        try: tfw.transient(win)  # 始终置于预览窗之上(避免被预览窗覆盖)
                        except Exception: pass
                        tfw.title("目录")
                        rec = self.win_size.setup(tfw, "toc_float", f"340x520+{win.winfo_rootx()-350}+{win.winfo_rooty()+40}", mode='cascade')
                        tfw.bind('<Configure>', rec, add='+')
                        _build_toc_content(tfw)
                        toc["float"] = tfw
                        try: tfw.deiconify()
                        except Exception: pass
                        _reg_toc_float(tfw)  # 登记+置前(后弹出在上)
                        def _on_float_close():
                            """目录浮窗关闭后停靠回侧边栏。"""
                            toc["float"] = None; _unreg_toc_float(tfw); _safe_destroy(tfw)
                            toc["mode"] = "docked"; toc["float_hidden"] = False   # 关浮窗自动停靠回侧边栏
                            _build_dock(left); _dock_left()
                            _update_colorblock()
                        tfw.protocol("WM_DELETE_WINDOW", _on_float_close)
                    elif toc["mode"] == "float":
                        if toc.get("float"):
                            _unreg_toc_float(toc["float"]); toc["float"].destroy(); toc["float"] = None
                        toc["mode"] = "docked"; toc["float_hidden"] = False
                        _build_dock(left); _dock_left()
                    _update_colorblock()

                def _toggle_sidebar():
                    """入口色块点击: 停靠⇄折叠; 浮窗态切换浮窗显隐(隐藏时色块变灰)"""
                    if toc["mode"] == "float":
                        f = toc.get("float")
                        if f and f.winfo_exists():  # 可见则隐藏 否则唤出并置顶
                            if f.winfo_viewable():
                                f.withdraw(); toc["float_hidden"] = True
                            else:
                                f.deiconify(); f.lift(); toc["float_hidden"] = False
                            _update_colorblock()
                        return
                    _toc_close_order()
                    if toc["mode"] == "docked":
                        _save_sash_pos(); pw.forget(left); toc["mode"] = "collapsed"
                        pw.after_idle(_place_sash_cover)  # 目录折叠: sash覆盖条随之隐藏
                    else:
                        if not toc["meta"] and not _load_toc():
                            return messagebox.showwarning("警告", "未找到目录条目")
                        if (getattr(self, "_persist_search_state", None) or {}).get("toc_mode") == "float":
                            # 记忆为弹出态: 入口唤出独立浮窗(还原弹出形态, 而非停靠)
                            toc["mode"] = "docked"; _pop_toc(); return
                        if not toc["frame"]: _build_dock(left)
                        _dock_left(); toc["mode"] = "docked"
                    _update_colorblock()

                def _update_colorblock(sync=True):
                    """更新目录按钮颜色块以反映显隐状态。"""
                    _vis = toc["mode"] != "collapsed" and not toc.get("float_hidden")
                    toc_btn.config(bg="#0078D4" if _vis else "#909090",
                                   fg="white" if _vis else "#DDDDDD")
                    # 停靠态: 搜索行不显示☰(折叠入口改用侧边栏「目录」文字) 折叠/浮窗态: 搜索行显示☰
                    if toc["mode"] == "docked": toc_btn.pack_forget()
                    else: toc_btn.pack(side="left", padx=(2, 4), before=se)
                    ps = getattr(self, "_persist_search_state", None)  # 共享持久化状态(save_app_settings落盘)
                    if sync and ps is not None: ps['toc_mode'] = toc["mode"]  # sync=False: 仅改显示不改记忆(开窗降级为收起)

                # ----- 目录右键编辑: 添加(上方/下方/末尾)/修改(标题+文件下拉)/删除 写modified_files+独立撤销栈 -----
                def _toc_text_files():
                    """文件树全序正文文件列表(供条目文件下拉选择)"""
                    order = []
                    def _walk(item):
                        """递归遍历文件树收集文件路径。"""
                        for c in ftree.get_children(item):
                            p = ftree.item(c, "tags")[0]
                            if not p.endswith('/'): order.append(p)
                            _walk(c)
                    _walk("")
                    return [p for p in order if not p.lower().endswith(exts)]

                def _toc_snapshot():
                    """操作前快照当前下拉选中源(nav/ncx)的内容(撤销栈上限50)"""
                    toc["undo"].append(toc["meta_src"]["soup"].encode(formatter="minimal"))
                    if len(toc["undo"]) > 50: toc["undo"].pop(0)
                    toc["redo"].clear()

                def _toc_now_html():
                    """把当前目录 DOM 序列化为 HTML。"""
                    return toc["meta_src"]["soup"].encode(formatter="minimal")

                def _toc_restore(html):
                    """用给定 HTML 还原目录 DOM。"""
                    m = toc["meta_src"]
                    m["soup"] = BeautifulSoup(html, m["parser"])

                def _toc_normalize_ncx(meta):
                    """NCX轻量规格化: id/playOrder按文档序重排 dtb:depth按实际层级更新(不调用整本generator)"""
                    if meta.get("kind") != 'ncx': return
                    soup = meta["soup"]
                    host = soup.find('navMap') or soup
                    pts = host.find_all('navPoint')
                    depth = 0
                    for i, np in enumerate(pts, 1):
                        np.attrs['id'] = f"navPoint-{i}"
                        np.attrs['playOrder'] = str(i)
                        depth = max(depth, len(np.find_parents('navPoint')) + 1)
                    head = soup.find('head')
                    if head is not None:
                        d = head.find('meta', attrs={'name': 'dtb:depth'})
                        if d is None:
                            d = soup.new_tag('meta'); d['name'] = 'dtb:depth'; head.append(d)
                        d['content'] = str(max(1, depth))

                def _toc_beautify(meta):
                    """nav文件代码层级可视化: 给 li 加换行并按嵌套深度缩进(2空格/层), 整理容器尾部空白(仅nav)"""
                    if meta.get("kind") != 'nav': return
                    soup = meta["soup"]
                    root = soup.find('nav')
                    if root is None: return
                    units, containers, pt = root.find_all('li'), root.find_all(['ol', 'ul']), 'li'
                    for el in units:
                        prev = el.previous_sibling
                        while isinstance(prev, NavigableString) and not str(prev).strip():
                            p = prev.previous_sibling; prev.extract(); prev = p
                        el.insert_before(soup.new_string('\n' + '  ' * (len(el.find_parents(pt)) + 1)))
                    for cont in containers:
                        last = cont.contents[-1] if cont.contents else None
                        while isinstance(last, NavigableString) and not str(last).strip():
                            p = last.previous_sibling; last.extract(); last = p
                        cont.append(soup.new_string('\n' + '  ' * len(cont.find_parents(pt))))

                def _toc_commit():
                    """序列化soup写入modified_files 并重导出条目刷新显示(只写当前下拉选中的源)"""
                    meta = toc["meta_src"]
                    _toc_normalize_ncx(meta)
                    _toc_beautify(meta)
                    self.modified_files[meta["path"]] = meta["soup"].encode(formatter="minimal")
                    # 失效预览缓存: 同窗切到nav/ncx预览时立即反映新内容(原缓存旧内容致"修改不立即刷新")
                    if meta["path"] in state["html_cache"]:
                        state["html_cache"].pop(meta["path"], None)
                        if meta["path"] in state["cache_order"]: state["cache_order"].remove(meta["path"])
                    _derive_entries(); _render_toc()
                    # 当前正文就是nav/ncx时强制重载正文(清防重复守卫) 否则Text停留旧内容("在nav页面操作目录不反映")
                    if state.get("current_file") == meta["path"]:
                        state["current_file"] = None
                        load_content_to_text(meta["path"])
                    self._refresh_preview_files([meta["path"]], skip_win=win)  # 其他预览窗若停在nav/ncx也刷新 本窗已处理勿重载清撤销栈

                def _toc_undo():
                    """目录撤销。"""
                    if not toc["undo"] or not toc.get("meta_src"): return
                    toc["redo"].append(_toc_now_html())
                    _toc_restore(toc["undo"].pop())
                    _toc_commit()

                def _toc_redo():
                    """目录重做。"""
                    if not toc["redo"] or not toc.get("meta_src"): return
                    toc["undo"].append(_toc_now_html())
                    _toc_restore(toc["redo"].pop())
                    _toc_commit()

                def _toc_new_node(meta, title, href):
                    """按目录种类构造新条目节点: nav→li>a / ncx→navPoint>navLabel+content 返回插入单元"""
                    soup = meta["soup"]
                    if meta["kind"] == 'nav':
                        li = soup.new_tag('li'); a = soup.new_tag('a', href=href); a.string = title
                        li.append(a); return li
                    np_ = soup.new_tag('navPoint')
                    nl = soup.new_tag('navLabel'); t = soup.new_tag('text'); t.string = title; nl.append(t)
                    np_.append(nl); np_.append(soup.new_tag('content', src=href))
                    return np_

                def _toc_nl(meta):
                    """换行文本节点: 新条目插入后独立成行(与原文件逐行<li>格式一致 否则挤进相邻条目同一行)"""
                    return meta["soup"].new_string('\n')

                def _toc_playorder():
                    """ncx条目增删后重排playOrder(1起连续)"""
                    meta = toc["meta_src"]
                    if meta["kind"] != 'ncx': return
                    for i, np in enumerate((meta["soup"].find('navMap') or meta["soup"]).find_all('navPoint')):
                        np.attrs['playOrder'] = str(i + 1)

                def _toc_rel(href):
                    """完整zip路径 → 相对目录meta文件(nav/ncx)的相对路径: 条目href按相对格式存储
                    (曾直接存完整路径 _toc_resolve再join base致双重前缀OEBPS/OEBPS/... 跳转空预览)"""
                    meta = toc.get("meta_src")
                    if not meta: return href
                    try: return posixpath.relpath(href, posixpath.dirname(meta["path"]))
                    except Exception: return href

                def _toc_add(pos, title, href):
                    """添加条目: pos='above'/'below'相对选中条目 'end'追加末尾"""
                    if not toc.get("meta_src"): return
                    tree = toc["tree"]
                    _toc_snapshot()
                    meta = toc["meta_src"]
                    unit = _toc_new_node(meta, title, _toc_rel(href))
                    sel = tree.selection() if tree else ()
                    if pos == 'end':
                        if meta["kind"] == 'nav':
                            host = meta["soup"].find('nav') or meta["soup"]  # 顶层ol缺失时nav兜底
                        else:
                            host = meta["soup"].find('navMap') or meta["soup"]
                        host.append(unit); host.append(_toc_nl(meta))
                    else:
                        node = meta["nodes"][int(sel[0])]
                        anchor = node if meta["kind"] == 'ncx' else (node.parent if node.parent.name == 'li' else node)
                        if pos == 'above':
                            anchor.insert_before(unit); anchor.insert_before(_toc_nl(meta))
                        else:
                            anchor.insert_after(unit); anchor.insert_after(_toc_nl(meta))
                    _toc_playorder(); _toc_commit()

                def _toc_modify(idx, title, href):
                    """修改条目: nav改a标签文本+href / ncx改navLabel.text+content.src"""
                    meta = toc["meta_src"]
                    _toc_snapshot()
                    node = meta["nodes"][idx]
                    href = _toc_rel(href)
                    if meta["kind"] == 'nav':
                        node['href'] = href; node.string = title
                    else:
                        node.find('content')['src'] = href
                        (node.find('text') or node.find('navLabel')).string = title
                    _toc_commit()

                def _toc_delete(idx):
                    """删除条目: nav删父li / ncx删navPoint"""
                    meta = toc["meta_src"]
                    _toc_snapshot()
                    node = meta["nodes"][idx]
                    (node if meta["kind"] == 'ncx' else (node.parent if node.parent.name == 'li' else node)).decompose()
                    _toc_playorder(); _toc_commit()

                # ----- 顺序/层级调整(十字标浮窗): 只改当前下拉选中的源(nav 或 ncx) + 对应检查 -----
                def _toc_dom_unit(node, kind):
                    """条目节点 → 目录结构单元: nav 为 a 的父 li, ncx 为 navPoint 本身"""
                    if kind == 'ncx': return node
                    return node.parent if getattr(node.parent, 'name', None) == 'li' else node

                def _toc_dom_take_nl(unit):
                    """取出单元后面的纯空白文本节点 随单元一起搬移 保持逐行格式"""
                    nxt = unit.next_sibling
                    if isinstance(nxt, NavigableString) and not str(nxt).strip(): return nxt.extract()
                    return None

                def _toc_dom_put_nl(unit, nl):
                    """把换行节点插回 DOM 指定位置。"""
                    if nl is not None and unit.parent is not None:
                        try: unit.insert_after(nl)
                        except Exception: pass

                def _toc_dom_parent_unit(unit, kind):
                    """上一个层级单元: nav=外层li, ncx=外层navPoint; 顶层返回None(不可再升级)"""
                    if kind == 'ncx':
                        p = unit.parent
                        return p if getattr(p, 'name', None) == 'navPoint' else None
                    cont = unit.parent
                    if getattr(cont, 'name', None) not in ('ol', 'ul'): return None
                    gp = cont.parent
                    return gp if getattr(gp, 'name', None) == 'li' else None

                def _toc_dom_siblings(unit, kind):
                    """同级条目单元列表(不含更深层子项)"""
                    host = unit.parent
                    if host is None: return []
                    if kind == 'ncx':
                        return [c for c in host.find_all('navPoint', recursive=False)]
                    if getattr(host, 'name', None) not in ('ol', 'ul'): return []
                    return [c for c in host.find_all('li', recursive=False)]

                def _toc_dom_move(unit, kind, op, soup):
                    """目录DOM移动: up/down同级换位 left升级到父级之后 right降为前一个同级单元的子项。返回是否成功"""
                    sibs = _toc_dom_siblings(unit, kind)
                    if unit not in sibs: return False
                    i = sibs.index(unit)
                    if op in ('up', 'down'):
                        j = i + (-1 if op == 'up' else 1)
                        if not (0 <= j < len(sibs)): return False
                        tgt = sibs[j]
                        # 两个单元各自的尾随换行都取出, 交换后分别补回, 避免向下调整多出空行/两条目挤一行
                        u_nl = _toc_dom_take_nl(unit) or soup.new_string('\n')
                        t_nl = _toc_dom_take_nl(tgt) or soup.new_string('\n')
                        if op == 'up':
                            tgt.insert_before(unit); _toc_dom_put_nl(unit, u_nl); _toc_dom_put_nl(tgt, t_nl)
                        else:
                            tgt.insert_after(unit); _toc_dom_put_nl(tgt, t_nl); _toc_dom_put_nl(unit, u_nl)
                        return True
                    if op == 'right':
                        if i == 0: return False
                        prev = sibs[i - 1]
                        if kind == 'ncx':
                            container = prev
                        else:
                            conts = prev.find_all(['ol', 'ul'], recursive=False)
                            container = conts[-1] if conts else None
                            if container is None:
                                container = soup.new_tag('ol')
                                tail = prev.contents[-1] if prev.contents else None
                                if not (isinstance(tail, NavigableString) and not str(tail).strip()):
                                    prev.append(soup.new_string('\n'))
                                prev.append(container)
                                prev.append(soup.new_string('\n'))  # </ol> 与 </li> 之间换行
                        tail = container.contents[-1] if container.contents else None
                        if not (isinstance(tail, NavigableString) and not str(tail).strip()):
                            container.append(soup.new_string('\n'))
                        nl = _toc_dom_take_nl(unit) or soup.new_string('\n')
                        container.append(unit)  # 新条目独立成行(前置换行已补)
                        _toc_dom_put_nl(unit, nl)
                        return True
                    if op == 'left':
                        parent = _toc_dom_parent_unit(unit, kind)
                        if parent is None: return False
                        # parent 的尾随换行与 unit 的尾随换行都取出, 升级后分别补回, 避免多空行/挤行
                        p_nl = _toc_dom_take_nl(parent) or soup.new_string('\n')
                        u_nl = _toc_dom_take_nl(unit) or soup.new_string('\n')
                        parent.insert_after(unit); _toc_dom_put_nl(parent, p_nl); _toc_dom_put_nl(unit, u_nl)
                        return True
                    return False

                def _toc_apply_move(meta, idx, op):
                    """在当前源里按idx执行目录移动 返回移动后的节点(同一DOM对象) 失败None"""
                    _, nodes = _meta_entries(meta)
                    if not (0 <= idx < len(nodes)): return None
                    node = nodes[idx]
                    unit = _toc_dom_unit(node, meta["kind"])
                    return node if _toc_dom_move(unit, meta["kind"], op, meta["soup"]) else None

                def _toc_order_apply(op):
                    """十字标调整: up/down同级顺序 left/right层深 仅改当前源并立即刷新"""
                    tree = toc.get("tree")
                    if not tree: return
                    sel = tree.selection()
                    if not sel or not str(sel[0]).isdigit(): return
                    idx = int(sel[0]); src = toc.get("meta_src")
                    if not src or not (0 <= idx < len(toc["entries"])): return
                    _toc_snapshot()
                    node = _toc_apply_move(src, idx, op)
                    if node is None:
                        toc["undo"].pop()  # 无实际移动(已到边界): 快照作废
                        toc["order_warn"] = "已到边界，无法移动"
                        _toc_order_refresh()
                        return
                    toc["order_warn"] = ""
                    _derive_entries()
                    _toc_commit()  # 只写当前下拉选中的源
                    new_idx = next((i for i, n in enumerate(src.get("nodes") or []) if n is node), None)
                    if new_idx is not None:
                        try:
                            tree.selection_set(str(new_idx)); tree.focus(str(new_idx)); tree.see(str(new_idx))
                        except Exception: pass
                        state["_toc_manual"] = new_idx
                    # 调整后浮窗(固定态)保持显示并置顶, 不因目录树重建而消失
                    pop = toc.get("order_popup")
                    if pop is not None and pop.winfo_exists():
                        try: pop.lift()
                        except tk.TclError: pass
                    _toc_order_refresh()

                def _toc_src_counts():
                    """各目录源 (条数, href计数) 用于检查两源对应"""
                    out = {}
                    for k, m in (toc.get("meta") or {}).items():
                        ents = _meta_entries(m)[0]
                        d = {}
                        for e in ents: d[e['href']] = d.get(e['href'], 0) + 1
                        out[k] = (len(ents), d)
                    return out

                def _toc_check_text():
                    """检查nav/ncx是否都有对应条目 返回浮窗状态行文本"""
                    metas = toc.get("meta") or {}
                    if not metas: return "未解析到 nav/ncx"
                    if len(metas) == 1:
                        k = next(iter(metas)); c = len(_meta_entries(metas[k])[0])
                        return f"仅 {k}（{c}条）· 缺 {('ncx' if k == 'nav' else 'nav')}"
                    cnts = _toc_src_counts(); ks = list(metas)
                    parts = [f"{k} {cnts[k][0]}条" for k in ks]
                    a, b = ks[0], ks[1]
                    ca, cb = cnts[a][1], cnts[b][1]
                    diff = [h for h in set(ca) | set(cb) if ca.get(h, 0) != cb.get(h, 0)]
                    return " · ".join(parts) + (" · 双源一致" if not diff else f" · 差{len(diff)}条 点此查看")

                def _toc_check_report(parent=None):
                    """检查nav/ncx条目对应关系: 弹出各源条数与仅在一边存在的href"""
                    parent = parent or win
                    metas = toc.get("meta") or {}
                    if not metas:
                        return messagebox.showinfo("nav/ncx 检查", "未解析到 nav/ncx", parent=parent)
                    lines = []
                    for k, m in metas.items():
                        lines.append(f"{k}: {m['path']}（{len(_meta_entries(m)[0])}条）")
                    ks = list(metas)
                    if len(ks) == 1:
                        lines.append(f"\n仅找到 {ks[0]}，缺少 {('ncx' if ks[0] == 'nav' else 'nav')}；调整只能写当前源。")
                    else:
                        cnts = _toc_src_counts()
                        for i in range(len(ks)):
                            for j in range(i + 1, len(ks)):
                                a, b = ks[i], ks[j]
                                ca, cb = cnts[a][1], cnts[b][1]
                                only_a = [h for h in ca if ca[h] > cb.get(h, 0)]
                                only_b = [h for h in cb if cb[h] > ca.get(h, 0)]
                                lines.append(f"\n{a} 有而 {b} 无: {len(only_a)}")
                                lines.extend(f"  {h}" for h in only_a[:10])
                                lines.append(f"{b} 有而 {a} 无: {len(only_b)}")
                                lines.extend(f"  {h}" for h in only_b[:10])
                                if len(only_a) > 10 or len(only_b) > 10: lines.append("（仅列前10条）")
                    messagebox.showinfo("nav/ncx 检查", "\n".join(lines), parent=parent)

                def _toc_dialog(title0, file0, on_ok, label):
                    """条目编辑对话框: 标题输入+文件下拉(文件树全序正文文件)"""
                    dlg = tk.Toplevel(win); dlg.title(f"目录{label}"); dlg.transient(win); dlg.grab_set()
                    dlg.geometry(f"+{win.winfo_rootx() + 150}+{win.winfo_rooty() + 150}")
                    frm = ttk.Frame(dlg); frm.pack(fill="both", expand=True, padx=10, pady=10)
                    frm.columnconfigure(1, weight=1)
                    ttk.Label(frm, text="标题:").grid(row=0, column=0, sticky="w")
                    te = ttk.Entry(frm, width=42); te.grid(row=0, column=1, sticky="ew", pady=3); te.insert(0, title0)
                    ttk.Label(frm, text="文件:").grid(row=1, column=0, sticky="w")
                    fcb = ttk.Combobox(frm, values=_toc_text_files(), width=40)
                    fcb.grid(row=1, column=1, sticky="ew", pady=3); fcb.set(file0)
                    def _ok(_e=None):
                        """目录编辑对话框确认: 校验并提交。"""
                        f = fcb.get().strip()
                        if not f: return messagebox.showwarning("提示", "请选择文件", parent=dlg)
                        t = te.get().strip()
                        dlg.destroy()
                        on_ok(t, f)  # 先取值后销毁(曾先destroy再get致TclError: invalid command name 编辑未写入)
                    btns = ttk.Frame(frm); btns.grid(row=2, column=0, columnspan=2, sticky="e", pady=(6, 0))
                    ttk.Button(btns, text="确定", command=_ok).pack(side="left", padx=2)
                    ttk.Button(btns, text="取消", command=dlg.destroy).pack(side="left")
                    te.bind("<Return>", _ok); te.focus_set()

                def _on_toc_menu(e):
                    """目录树右键菜单: 条目上→上方/下方添加+修改+删除; 空白→末尾添加"""
                    tree = toc.get("tree")
                    if not tree: return "break"
                    iid = tree.identify_row(e.y)
                    if iid: tree.selection_set(iid); tree.focus(iid)
                    m = tk.Menu(tree, tearoff=0)
                    if iid:
                        m.add_command(label="在上方添加条目", command=lambda: _toc_add_ui('above'))
                        m.add_command(label="在下方添加条目", command=lambda: _toc_add_ui('below'))
                        m.add_separator()
                        m.add_command(label="修改条目", command=_toc_modify_ui)
                        m.add_command(label="删除条目", command=_toc_delete_ui)
                        m.add_separator()
                        m.add_command(label="顺序层级调整", command=_toc_order_ui)
                        m.add_separator()
                    m.add_command(label="末尾添加条目", command=lambda: _toc_add_ui('end'))
                    m.post(e.x_root, e.y_root)
                    return "break"

                def _toc_add_ui(pos):
                    """目录添加条目对话框。"""
                    idx = int(toc["tree"].selection()[0]) if toc["tree"].selection() else None
                    base = toc["entries"][idx]['href'].split('#')[0] if idx is not None else ""
                    _toc_dialog("", base, lambda t, f: _toc_add(pos, t or f, f), "添加条目")

                def _toc_modify_ui():
                    """目录修改条目对话框。"""
                    idx = int(toc["tree"].selection()[0])
                    en = toc["entries"][idx]
                    # 用raw(源文件href)取锚点: href可能含推导出的显示锚点 不得写回nav/ncx
                    raw = en.get('raw') or en['href']
                    fp, _, anch = _toc_resolve(raw).partition('#')
                    def on_ok(t, f):
                        """目录修改提交回调。"""
                        _toc_modify(idx, t or en['title'], f + (f"#{anch}" if anch and f == fp else ""))
                    _toc_dialog(en['title'], fp, on_ok, "修改条目")

                def _toc_delete_ui():
                    """目录删除条目(确认后生效)。"""
                    idx = int(toc["tree"].selection()[0])
                    en = toc["entries"][idx]
                    if messagebox.askyesno("确认", f"删除目录条目「{en['title']}」?(点「保存」后生效)", parent=win):
                        _toc_delete(idx)

                # ----- 十字标浮窗: 无标题栏 默认固定 调整选中条目的顺序(↑↓)与层深(←→) -----
                def _toc_order_refresh():
                    """刷新十字标浮窗的目标条目与双源检查状态"""
                    pop = toc.get("order_popup")
                    if pop is None or not pop.winfo_exists(): return
                    tree = toc.get("tree")
                    try: sel = tree.selection() if tree else ()
                    except tk.TclError: sel = ()
                    idx = int(sel[0]) if sel and str(sel[0]).isdigit() else -1
                    lbl = toc.get("order_tgt_lbl")
                    if not (0 <= idx < len(toc["entries"])):
                        if lbl is not None and lbl.winfo_exists(): lbl.config(text="无选中条目", fg="#999999")
                    else:
                        en = toc["entries"][idx]
                        title = (en.get("title") or "")[:16]
                        if lbl is not None and lbl.winfo_exists():
                            lbl.config(text=f"第{idx + 1}条  L{en.get('depth', 0) + 1}  {title}", fg="#333333")
                    st = toc.get("order_status_lbl")
                    if st is not None and st.winfo_exists():
                        warn = toc.get("order_warn")
                        txt = warn or _toc_check_text()
                        st.config(text=txt, fg="#666666" if txt.endswith("双源一致") else "#C06000")

                def _toc_close_order():
                    """关闭十字标浮窗并恢复目录单击跳转"""
                    pop = toc.get("order_popup")
                    toc["order_mode"] = False
                    toc["order_popup"] = None
                    toc["order_tgt_lbl"] = None; toc["order_status_lbl"] = None
                    if pop is not None:
                        try: pop.destroy()
                        except tk.TclError: pass

                def _toc_order_ui():
                    """无标题栏十字标浮窗: ↑↓调顺序 ←→调层深 默认固定, 点目录条目不跳转只切换目标"""
                    tree = toc.get("tree")
                    if not tree: return
                    old = toc.get("order_popup")
                    if old is not None and old.winfo_exists():
                        old.lift(); _toc_order_refresh(); return
                    if not toc.get("meta_src"):
                        return messagebox.showwarning("提示", "未找到目录", parent=win)
                    sel = tree.selection()
                    if not sel:
                        if not toc["entries"]: return
                        tree.selection_set("0"); tree.focus("0"); sel = ("0",)
                    iid = sel[0]
                    toc["order_mode"] = True; toc["order_warn"] = ""
                    popup = tk.Toplevel(win)
                    popup.overrideredirect(True)
                    popup.configure(bg=IMG_POP_BG)
                    host = tk.Frame(popup, bg=IMG_POP_BG, highlightthickness=1, highlightbackground="#909090")
                    host.pack(fill="both", expand=True)
                    st = tk.Label(host, text="", bg=IMG_POP_BG, fg="#666666", anchor="w", cursor="hand2")
                    st.pack(fill="x", padx=6, pady=(4, 0))
                    st.bind("<Button-1>", lambda e: _toc_check_report(popup))
                    toc["order_status_lbl"] = st
                    tgt = tk.Label(host, text="", bg=IMG_POP_BG, fg="#333333", anchor="w")
                    tgt.pack(fill="x", padx=6)
                    toc["order_tgt_lbl"] = tgt
                    pad = tk.Frame(host, bg=IMG_POP_BG); pad.pack(padx=8, pady=2)
                    def _ob(text, cmd, row, col):
                        """创建目录调整浮窗的操作按钮。"""
                        b = tk.Button(pad, text=text, relief="flat", bd=0, padx=6, pady=1, width=2,
                                      bg=IMG_POP_BG, fg="#333333", activebackground="#0078D4",
                                      activeforeground="white", command=cmd)
                        b.grid(row=row, column=col, padx=1, pady=1)
                        return b
                    _ob("↑", lambda: _toc_order_apply("up"), 0, 1)
                    _ob("←", lambda: _toc_order_apply("left"), 1, 0)
                    tk.Label(pad, text="层", width=2, bg=IMG_POP_BG, fg="#777777").grid(row=1, column=1)
                    _ob("→", lambda: _toc_order_apply("right"), 1, 2)
                    _ob("↓", lambda: _toc_order_apply("down"), 2, 1)
                    brow = tk.Frame(host, bg=IMG_POP_BG); brow.pack(fill="x", padx=4, pady=(0, 4))
                    pinned = {"on": True}
                    def _apply_top():
                        """固定态置顶(始终压在主窗之上); 取消固定则恢复普通层级"""
                        _float_pin_set(popup, pinned, "on", pinned["on"])
                    def _toggle_pin():
                        """切换目录浮窗置顶。"""
                        _float_pin_toggle(popup, pinned, "on", pin)
                    pin = tk.Button(brow, text="固定", relief="flat", bd=0, padx=4, pady=1,
                                    bg="#0078D4", fg="white", command=_toggle_pin)
                    tk.Button(brow, text="×", relief="flat", bd=0, padx=6, pady=1, bg=IMG_POP_BG,
                              fg="#555555", activebackground="#D04040", activeforeground="white",
                              command=_toc_close_order).pack(side="right")
                    pin.pack(side="right", padx=(0, 2))
                    # 定位: 选中行右缘再往右150px(夹在屏幕内即可), 不遮目录
                    popup.update_idletasks()
                    w, h = popup.winfo_reqwidth(), popup.winfo_reqheight()
                    sw, sh = popup.winfo_screenwidth(), popup.winfo_screenheight()
                    bb = tree.bbox(iid, "t")
                    px = tree.winfo_rootx() + (bb[0] + bb[2] if bb else 0) + 150
                    py = tree.winfo_rooty() + (bb[1] if bb else 0)
                    x = max(0, min(px, sw - w - 4))
                    y = max(0, min(py, sh - h - 4))
                    popup.geometry(f"+{x}+{y}")
                    popup.deiconify(); popup.update_idletasks()  # 确保位置立即生效(overrideredirect 首帧)
                    # 浮窗可自由拖动(按住非按钮区域); 「固定」只控制是否自动关闭 与位置无关
                    _drag = {"x": 0, "y": 0, "on": False}
                    def _drag_start(ev):
                        """记录目录浮窗拖动起点。"""
                        _drag["x"] = ev.x_root - popup.winfo_x()
                        _drag["y"] = ev.y_root - popup.winfo_y()
                        _drag["on"] = True
                    def _drag_move(ev):
                        """按拖动位移移动目录浮窗。"""
                        if _drag["on"]:
                            popup.geometry(f"+{ev.x_root - _drag['x']}+{ev.y_root - _drag['y']}")
                    def _drag_end(ev):
                        """结束目录浮窗拖动。"""
                        _drag["on"] = False
                    def _bind_drag(w):
                        """递归给浮窗控件绑定拖动。"""
                        if not isinstance(w, tk.Button) and not hasattr(w, "_cmd") and w is not st:
                            w.bind("<Button-1>", _drag_start, add="+")
                            w.bind("<B1-Motion>", _drag_move, add="+")
                            w.bind("<ButtonRelease-1>", _drag_end, add="+")
                        for c in w.winfo_children(): _bind_drag(c)
                    _bind_drag(host)
                    def _on_focusout(ev):
                        """目录浮窗失焦时按指针判断是否关闭。"""
                        if pinned["on"]: return
                        try: wdg = popup.winfo_containing(ev.x_root, ev.y_root)
                        except tk.TclError:
                            try: wdg = popup.winfo_containing(popup.winfo_pointerx(), popup.winfo_pointery())
                            except tk.TclError: return
                        while wdg is not None:
                            if wdg is popup: return
                            try: wdg = wdg.master
                            except Exception: return
                        _toc_close_order()
                    popup.bind("<FocusOut>", _on_focusout, add="+")
                    popup.bind("<Escape>", lambda e: _toc_close_order())
                    toc["order_popup"] = popup
                    _toc_order_refresh()
                    _apply_top(); popup.lift()  # 默认固定: 立即置顶
                    popup.after(50, _toc_order_refresh)

                # 搜索行左侧色块入口(折叠标志): 展开或收起目录侧边栏
                toc_btn = tk.Label(sf, text="☰", width=2, font=("Segoe UI Symbol", 9),
                                   bg="#909090", fg="#DDDDDD", cursor="hand2")
                toc_btn.pack(side="left", padx=(2, 4), before=se)
                toc_btn.bind("<Button-1>", lambda e: _toggle_sidebar())
                _update_colorblock()

                def _restore_toc():
                    """还原记忆的目录状态: 停靠态恢复停靠; 记忆为独立浮窗时打开默认收起(不自动弹窗)"""
                    if toc["mode"] == "docked":
                        if not _load_toc():
                            toc["mode"] = "collapsed"; _update_colorblock(); return
                        _build_dock(left); _dock_left()
                        _update_colorblock()
                    elif toc["mode"] == "float":  # 不改记忆: 下次仍知道曾是独立浮窗
                        toc["mode"] = "collapsed"; _update_colorblock(sync=False)
                # 不再延迟80ms: 目录/图片骨架在正文加载前先布局渲染

                # 撤销/重做 (Tk Text undo栈; 载入时edit_reset清栈 故仅本文件内可撤销; 标签操作已包入undo分隔符为一组; 只读态下临时解锁)
                def _ra_cross(is_undo):
                    """全部替换跨文件撤销/重做: txt越过该批次边界(内容与快照吻合)时 同步还原/重应用其余文件"""
                    pair = state.get("ra_pair")
                    if not pair or state.get("loading") or is_undo == state.get("ra_undone"): return
                    snap = (pair[0] if is_undo else pair[1])
                    if txt.get("1.0", "end-1c") != snap.get(state.get("current_file")): return  # 未越过批次边界(可能仅撤销了手工编辑)
                    _commit_current()  # 当前文件已还原/重应用 同步缓存与modified_files
                    for f, v in snap.items():
                        if f == state["current_file"]: continue
                        self.modified_files[f] = v.encode("utf-8")
                        state["html_cache"].pop(f, None)  # 失效缓存 下次经modified_files重读
                        if f in state["cache_order"]: state["cache_order"].remove(f)
                        state["by_file"].pop(f, None); state["scanned_files"].discard(f)
                        state["color_cache"].pop(f, None)
                    state["ra_undone"] = is_undo
                    do_find(reset=True, force=True, navigate=False)
                def _undo():
                    """源码撤销(补插期间拦截)。"""
                    if state.get("loading"): return  # 补插中: undo栈尚未就绪 拦截防撤掉补插内容
                    unlocked = _ensure_editable()
                    try: txt.edit_undo()
                    except tk.TclError: pass
                    if unlocked: txt.config(state="disabled")
                    _ra_cross(True)
                    _sync_dirty_mark()
                def _redo():
                    """源码重做。"""
                    if state.get("loading"): return
                    unlocked = _ensure_editable()
                    try: txt.edit_redo()
                    except tk.TclError: pass
                    if unlocked: txt.config(state="disabled")
                    _ra_cross(False)
                    _sync_dirty_mark()
                win.bind("<Control-z>", lambda e: (_undo(), "break")[1])
                win.bind("<Control-y>", lambda e: (_redo(), "break")[1])
                win.bind("<Control-Z>", lambda e: (_redo(), "break")[1])  # Ctrl+Shift+Z 重做

                # 关窗前提交未保存编辑+记忆分割线位置
                def _cleanup_tk_images():
                    """主线程显式释放PhotoImage: 防止窗口销毁后由后台GC触发__del__去调Tk(会卡顿/报main thread is not in main loop)"""
                    try:
                        pc = imgv.get("pcanvas")
                        if pc is not None: pc._photo = None
                        for c in imgv.get("floats", []):
                            cv = c.get("cv")
                            if cv is not None: cv._photo = None
                    except Exception: pass
                    try:
                        photos.clear()
                        photos_full.clear()
                        photos_ink.clear()
                    except Exception: pass
                def _on_win_close():
                    """窗口关闭时的保存与清理。"""
                    try: _save_sash_pos(); _save_sash_v()
                    except Exception: pass
                    try: _toc_close_order()
                    except Exception: pass
                    try: self._toc_float_wins[:] = [x for x in self._toc_float_wins if x.winfo_exists()]  # 清理随预览窗销毁的浮窗
                    except Exception: self._toc_float_wins[:] = []
                    _commit_current()
                    # 预览窗正在关闭: 不让_destroy_reader_host里的_resume_main_dock把弹出态主窗
                    # 回贴到这个即将销毁的预览窗(回贴后Destroy回调会把主窗一并关掉)。
                    # 弹出态主窗应保持独立窗口; 停靠态仍由_close_with_preview一并关闭
                    try:
                        _dock['reader_suspend_count'] = 0
                        reader_dock_state.pop('main_was_docked', None)
                    except Exception: pass
                    try: _destroy_reader_host()
                    except Exception: pass
                    # 清多窗上下文: 否则复用会指向已销毁窗口/词条刷新回调泄漏
                    self._preview_ctxs[:] = [c for c in self._preview_ctxs if c["win"] is not win]
                    self._preview_on_terms_changed[:] = [cb for cb in self._preview_on_terms_changed if cb is not on_terms_changed]
                    if getattr(self, "preview_window", None) is win:
                        self.preview_window = self._preview_ctxs[-1]["win"] if self._preview_ctxs else None
                    _cleanup_tk_images()  # 主线程先放掉PhotoImage引用
                    _safe_destroy(win)  # 注销Tcl命令登记后再销毁, 防重复deletecommand中断销毁
                win.protocol("WM_DELETE_WINDOW", _on_win_close)

                # --- 异步多线程颜色高亮：调用 workers_cfg 设置线程数并分块并行处理长文 ---
                _color_q = queue.Queue()
                _prefetched = set()  # 已预取相邻文件的防重复标记 (词条变更时随之清空)
                _color_cache_lock = threading.Lock()  # 预取线程与当前文件任务并发写color_cache, 加锁防驱逐竞争
                def _merge_color_ranges(matches):
                    """相邻/重叠的同tag区间合并 不同tag(色号或角色不同)绝不合并 降区间数"""
                    matches.sort(key=lambda x: (x[0], x[2]))
                    merged = []
                    for s, e, c in matches:
                        if merged and merged[-1][2] == c and s <= merged[-1][1]:
                            if e > merged[-1][1]: merged[-1] = (merged[-1][0], e, c)
                        else: merged.append((s, e, c))
                    return merged
                def _compute_color_ranges(content, compiled):
                    """后台计算染色区间: 短文本单线程 长文本线程池分块并行检索(带重叠区防跨行截断) 返回合并后区间"""
                    mw = getattr(self, 'workers_cfg', None)
                    if callable(mw): mw = mw()
                    try: max_workers = int(mw)
                    except (TypeError, ValueError):  # 'Auto'/空: 与解析阶段同口径(自适应2~8), 原int('Auto')直接抛异常致标色整个失败
                        max_workers = max(2, min(os.cpu_count() or 2, 8))
                    length = len(content)
                    pt_tags = [(ct.pattern, self._color_tag_name(ct.color, ct.role or 'fg')) for ct in compiled]
                    if length < 3000 or max_workers <= 1:
                        matches = []
                        for pat, tag in pt_tags:
                            matches.extend((m.start(), m.end(), tag) for m in pat.finditer(content))
                    else:
                        chunk_len = length // max_workers
                        overlap = 2000  # 重叠区长度, 防止跨行截断
                        ranges = [(max(0, i * chunk_len - (overlap if i > 0 else 0)),
                                   min(length, (i + 1) * chunk_len + (overlap if i < max_workers - 1 else 0)))
                                  for i in range(max_workers)]
                        def search_chunk(sub_range):
                            """单块内依次跑全部词条正则: 块只切片一次, 避免按词条数重复复制大字符串"""
                            sub_start, sub_end = sub_range
                            sub_str = content[sub_start:sub_end]
                            found = []
                            for pat, tag in pt_tags:
                                found.extend((sub_start + m.start(), sub_start + m.end(), tag) for m in pat.finditer(sub_str))
                            return found
                        matches = []
                        with ThreadPoolExecutor(max_workers=max_workers) as executor:
                            futures = [executor.submit(search_chunk, r) for r in ranges]
                            for f in futures:
                                try: matches.extend(f.result())
                                except Exception as ex: logger.error(f"颜色词条匹配失败: {ex}")
                    return _merge_color_ranges(matches)
                def _paint_color_ranges(merged, fpath, content):
                    """主线程分批渲染 (文件/词条变化则丢弃过期批)"""
                    if not merged or state.get("current_file") != fpath: return
                    terms_key = state.get("color_terms_key")
                    painted_key = (fpath, terms_key)
                    def apply_batch(idx=0, step=250):
                        """分批应用搜索匹配高亮。"""
                        if state.get("current_file") != fpath or state.get("color_terms_key") != terms_key or idx >= len(merged): return
                        batch = merged[idx:idx+step]
                        by_tag = {}
                        for s, e, tag in batch:
                            by_tag.setdefault(tag, []).extend((to_tk_idx(s, content), to_tk_idx(e, content)))
                        for tag, idxs in by_tag.items():
                            txt.tag_add(tag, *idxs)
                        if idx + step < len(merged): win.after(15, apply_batch, idx + step)
                        else:
                            state["color_painted"] = painted_key
                            state["color_merged"] = merged
                            state["color_content"] = content
                            _fix_fg_contrast()
                    win.after(0, apply_batch)

                _FG_DARKEN = 0.45  # 浅底上前景自动加深的系数(#7E7A7A -> #383737, 黄底上恢复可读)
                _fg_on_bg_tags = {}  # (fg色, bg色) -> 组合tag名(加深前景, 浅底可读)

                def _fix_fg_contrast():
                    """浅色底(标色BG词条/目录锚点黄行)与前景标色重叠处: 前景自动加深。

                    灰字(opacity段落标灰等浅前景)叠在黄底(tocline/浅色BG词条)上是
                    "标黄段字体看不清"的根源: 两层tag各自生效(底归底字归字), Tk不做混色调和。
                    这里在相交区间套一层"加深前景"的组合tag并抬到标色之上 —— 底色/标记语义都不变, 只保证字读得清。"""
                    merged = state.get("color_merged")
                    content = state.get("color_content")
                    if not merged or not content:
                        return
                    starts = _line_starts(content)

                    def _tk_off(idx):
                        """tk "line.col" -> content线性偏移。"""
                        ln, _, col = str(idx).partition('.')
                        i = int(ln) - 1
                        return (starts[i] + int(col)) if 0 <= i < len(starts) else 0

                    def _lum(hex_color):
                        c = hex_color.lstrip('#')
                        if len(c) >= 6:
                            return (0.299 * int(c[0:2], 16) + 0.587 * int(c[2:4], 16)
                                    + 0.114 * int(c[4:6], 16)) / 255.0
                        return 0.0

                    def _hex_dark(hex_color):
                        c = hex_color.lstrip('#')
                        if len(c) < 6:
                            return hex_color
                        return '#%02X%02X%02X' % tuple(
                            max(0, min(255, int(int(c[i:i + 2], 16) * _FG_DARKEN))) for i in (0, 2, 4))

                    # 浅色底集合: BG角色标色词条(浅色才需要) + 目录锚点黄行
                    bg_ranges = []  # (s, e, bg色)
                    for tag, (color, role) in (state.get("color_tags") or {}).items():
                        if (role or 'fg') != 'bg' or _lum(color) <= 0.6:
                            continue
                        for s, e, t in merged:
                            if t == tag:
                                bg_ranges.append((s, e, color))
                    try:
                        tr = txt.tag_ranges('tocline')
                    except tk.TclError:
                        tr = ()
                    for k in range(0, len(tr) - 1, 2):
                        bg_ranges.append((_tk_off(tr[k]), _tk_off(tr[k + 1]), _TOC_HL_BG))
                    if not bg_ranges:
                        return
                    # 前景标色与每个浅底区间求交(区间表都已合并有序, 双指针足够; 量级<2千)
                    fgs = [(s, e, tag) for (s, e, tag) in merged
                           if (state.get("color_tags") or {}).get(tag, ('', 'fg'))[1] in (None, '', 'fg')]
                    if not fgs:
                        return
                    fgs.sort()
                    add_by_tag = {}
                    raised = set()
                    for bs, be, bcolor in bg_ranges:
                        for s, e, tag in fgs:
                            if s >= be:
                                break
                            if e <= bs:
                                continue
                            fcolor = (state.get("color_tags") or {}).get(tag, ('', 'fg'))[0]
                            if not fcolor:
                                continue
                            key = (fcolor.upper(), bcolor.upper())
                            cname = _fg_on_bg_tags.get(key)
                            if cname is None:
                                cname = _fg_on_bg_tags[key] = \
                                    'color_fg%s_on%s' % (fcolor.lstrip('#'), bcolor.lstrip('#'))
                                try:
                                    txt.tag_config(cname, foreground=_hex_dark(fcolor))
                                except tk.TclError:
                                    continue
                            is0, ie0 = max(s, bs), min(e, be)
                            if ie0 <= is0:
                                continue
                            add_by_tag.setdefault(cname, []).extend(
                                (to_tk_idx(is0, content), to_tk_idx(ie0, content)))
                    for tag, idxs in add_by_tag.items():
                        try:
                            txt.tag_add(tag, *idxs)
                            txt.tag_raise(tag)
                            raised.add(tag)
                        except tk.TclError:
                            pass
                    if raised:
                        # 组合tag抬到最上后, 把选区/搜索命中/图片src标记抬回去(它们优先级更高)
                        try:
                            txt.tag_raise("m"); txt.tag_raise("cur")
                            _raise_img_tags()
                        except tk.TclError:
                            pass
                def _poll_color_render():
                    """主线程轮询后台渲染结果队列执行绘制 (Tk非线程安全 后台线程直调win.after会在主线程忙碌时偶发丢失→切文件染色失效)"""
                    try:
                        try:
                            while True:
                                fpath, merged, snap_content = _color_q.get_nowait()
                                _paint_color_ranges(merged, fpath, snap_content)
                        except queue.Empty: pass
                        win.after(25, _poll_color_render)
                    except tk.TclError: pass  # 窗口已销毁 停止轮询
                win.after(25, _poll_color_render)
                def _color_task(fpath, content, compiled, paint_it):
                    """后台计算染色区间: 当前文件经队列交主线程绘制 相邻预取仅预热缓存(切换时命中缓存近零延迟)"""
                    try:
                        merged = _compute_color_ranges(content, compiled)
                        with _color_cache_lock:
                            state["color_cache"][fpath] = (content, merged)
                            while len(state["color_cache"]) > 24:  # FIFO上限 防长会话内存膨胀(被挤出的文件下次重算)
                                state["color_cache"].pop(next(iter(state["color_cache"])))
                        if paint_it: _color_q.put((fpath, merged, content))
                    except Exception as ex:
                        logger.error(f"异步多线程渲染颜色失败: {ex}")
                def _prefetch_neighbors(fpath, compiled):
                    """后台预取spine相邻文件的染色结果到缓存 使首次切换到新文件即命中缓存 (file_pos由do_find构建 为空时跳过)"""
                    if not state["file_pos"]: return
                    fs = sorted(state["file_pos"], key=lambda f: state["file_pos"][f])
                    if fpath not in fs: return
                    i = fs.index(fpath)
                    for nf in ([fs[i - 1]] if i > 0 else []) + ([fs[i + 1]] if i + 1 < len(fs) else []):
                        if nf in state["color_cache"] or nf in _prefetched: continue
                        _prefetched.add(nf)
                        try:
                            with zipfile.ZipFile(self.epub_path, 'r') as z: nc = get_cached_content(nf, z)
                        except Exception: continue
                        threading.Thread(target=_color_task, args=(nf, nc, compiled, False), daemon=True).start()

                def async_render_colors(content, fpath):
                    """异步渲染搜索词颜色高亮。"""
                    terms_key = tuple(self.text_search_terms)
                    if state["color_terms_key"] != terms_key:
                        state["color_terms_key"] = terms_key
                        state["color_compiled"] = [ct for t in self.text_search_terms
                                                   if t.strip().startswith('[') and (ct := self._parse_color_term(t.strip())) is not None]
                        with _color_cache_lock:
                            state["color_cache"].clear()
                        state["color_painted"] = None
                        _prefetched.clear()
                        # 主线程按色号与角色去重注册tag (仅词条变更时重建)
                        tags = {}
                        for ct in state["color_compiled"]:
                            role = ct.role or 'fg'  # 预览默认前景色
                            tag = self._color_tag_name(ct.color, role)
                            tags[tag] = (ct.color, role)
                        state["color_tags"] = tags
                        for tag, (color, role) in tags.items():
                            txt.tag_config(tag, **({'foreground': color} if role == 'fg' else {'background': color}))
                        # 标色tag重建后会压在m/cur之上(BG色整标签底盖住橙色当前匹配→序号变却看不见跳转), 先把搜索标黄/橙抬回标色之上
                        txt.tag_raise("m"); txt.tag_raise("cur")
                        # 再抬imgsrc/imgsel/sel: 当前src浅黄底与手动选区仍保持最上
                        _raise_img_tags()
                    compiled = state["color_compiled"]
                    if not compiled: return

                    painted_key = (fpath, terms_key)
                    if state["color_painted"] == painted_key: return

                    if fpath in state["color_cache"]:
                        snap_content, merged = state["color_cache"][fpath]
                        _paint_color_ranges(merged, fpath, snap_content)
                    else:
                        threading.Thread(target=_color_task, args=(fpath, content, compiled, True), daemon=True).start()
                    _prefetch_neighbors(fpath, compiled)  # 预取相邻文件 切换到新文件时命中缓存近零延迟

                # 显示/搜索共用的换行预处理:两边对同一内容做同一变换,保证字符偏移一致
                def prettify(c):
                    """归一化换行并做轻量格式化。"""
                    c = c.replace('\r\n', '\n').replace('\r', '\n')  # 归一化换行,防止Tk折叠\r\n导致偏移漂移
                    #【换char所以目前不需要 注释掉】为极长的标签块换行:标签各自独立成行,word wrap不再从标签内部的空格处断行
                    #c = re.sub(r'(</(?:div|p|h[1-6]|ul|ol|li|section|html|body|table)>)\s*', r'\1\n', c, flags=re.I)
                    # 保护措施：强制切分超长单行，防止 Tkinter 在 wrap="word" 下因单行字符过多而直接卡死
                    #c = re.sub(r'([^\n]{1000}[^\s]*)\s+', r'\1\n', c)
                    #c = re.sub(r'([^\n]{3000})', r'\1\n', c)
                    return c

                # 内存读取与缓存函数 (LRU双上限: 最多50个文件 或 总字符1000万≈20-40MB 先到先逐出 防个别超大文件撑爆内存)
                _CACHE_MAX_FILES, _CACHE_MAX_CHARS = 50, 10_000_000
                def get_cached_content(fpath, z):
                    """取文件内容缓存(LRU 式更新顺序)。"""
                    if fpath in state["html_cache"]:
                        if fpath in state["cache_order"]: state["cache_order"].remove(fpath)  # 加固: 孤儿条目不再崩溃
                        state["cache_order"].append(fpath)
                        return state["html_cache"][fpath]

                    names = self._zip_names(z)  # namelist每次调用都重建列表, 这里按缓存签名复用
                    modified = self.modified_files.get(fpath)
                    raw = (modified if modified is not None
                           else z.read(fpath) if fpath in names else b"")
                    content = prettify(raw.decode('utf-8', 'ignore'))

                    state["html_cache"][fpath] = content
                    state["cache_order"].append(fpath)
                    while state["cache_order"]:
                        if (len(state["cache_order"]) <= _CACHE_MAX_FILES
                                and sum(len(state["html_cache"][f]) for f in state["cache_order"]) <= _CACHE_MAX_CHARS):
                            break
                        state["html_cache"].pop(state["cache_order"].pop(0), None)
                    return content

                # 加载文件内容到文本预览框并同步文件树选中状态
                # after_load: 分批补插全部完成后回调(跨文件翻图需等全文就绪才能选中目标img)
                # jump_span: 搜索命中在目标文件里的源码偏移区间: 阅读窗直接画到命中处, 不等代码窗补插完
                def load_content_to_text(fpath, after_load=None, skip_chapter_preview=False, jump_span=None):
                    """把文件内容加载到源码文本框。"""
                    if state.get("current_file") == fpath and txt.index("end-1c") != "1.0":
                        if reader_mode_var.get(): _render_reader(reset_scroll=False)  # 同文件重开也补渲染阅读视图
                        if after_load: after_load()  # 同文件已完整加载: 直接执行定位回调
                        return # 防止左右切换或搜索时重复渲染相同的已读文件
                    _commit_current()  # 切换前把上一文件的编辑提交到 modified_files
                    _clear_tagsel()
                    state["current_file"] = fpath; win.title(fpath)
                    with zipfile.ZipFile(self.epub_path, 'r') as z: content = get_cached_content(fpath, z)
                    if imgv.get("chapter_only") and not skip_chapter_preview:
                        # 章内模式: 正文一读到就先把面板切到当前html首图(与_fill_done同规则), 不等全文补插完
                        # 否则面板会先停在封面/上一章图再跳过来; 只改显示不跳转(可视定位仍留给_fill_done)
                        try:
                            changed = True; new_info = new_f = None
                            local_ents = _img_entries(content)
                            if local_ents:
                                t = local_ents[0]
                                new_info = (t[2], _resolve_img_zip(t[2], fpath), t[0]); new_f = fpath
                            else:
                                cur, cur_f = state.get("img_info"), state.get("img_info_file") or ""
                                if cur and cur_f and cur_f in _chapter_files():
                                    changed = False  # 当前html无图且上一张仍在本章内: 沿用, 不跳回章首
                                else:
                                    ce = (_chapter_ents() or [None])[0]
                                    new_info = (ce[2], _resolve_img_zip(ce[2], ce[5]), -1) if ce else None
                                    new_f = ce[5] if ce else None
                            if changed:
                                state["img_info"] = new_info; state["img_info_file"] = new_f
                                state["img_active"] = False
                                state["img_deleted"] = False; state["img_deleted_seq"] = ""
                                _img_repaint()
                        except Exception as ex:
                            logger.debug(f"面板首图预置失败: {ex}")

                    state["loaded_content"] = content  # 载入态基准 供撤销到最前时清●比对
                    state["loading"] = True  # 载入期间禁止提交/重绘
                    state["fill_token"] = state.get("fill_token", 0) + 1  # 作废旧文件补插链
                    token = state["fill_token"]
                    _reveal_pending['span'] = None  # 换文件: 上一文件的挂起定位作废(偏移属于旧正文)
                    _reveal_pending['src'] = None
                    txt.config(state="normal"); txt.delete("1.0", "end")
                    # 首屏先插60行立即绘出(可视区约48行, 60行已铺满): 冷启动每批新字符要走一次
                    # 字体回退查找(Consolas无CJK字形), 首屏字数越少首帧越快; 其余行由_fill随后补齐
                    # (全量insert时Tk首帧要测量全文档wrap布局 39万字节实测~0.4s; 分批后每批只测增量)
                    pos = -1
                    for _ in range(60):
                        pos = content.find("\n", pos + 1)
                        if pos < 0: break
                    # 首屏只放一屏字数(60行/上限1800字): 冷启动新字符要走一次字体回退查找
                    # (Consolas无CJK字形), 首屏字数越少首帧越快; 其余由 _fill 在5ms后一次补齐
                    if pos < 0 or pos > 1800:
                        pos = 1800 if len(content) > 1800 else -1
                    head, tail = (content, "") if pos < 0 else (content[:pos], content[pos:])
                    _preload_font_cache()  # 首屏字形冷 I/O 预热: 阅读窗打开前的空档后台把字体文件读进 OS 缓存
                    _preload_font_cache(_reader_latin_family(reader_font_var.get()))
                    # 阅读窗首次打开: 代码窗首屏插入让位。Text 首帧要为这1800个CJK字符做字体回退查找+
                    # 断行布局(实测155ms), 而阅读窗建窗/排版/尺寸传播走同一条主线程 —— 此刻呈现的是阅读窗。
                    # 先把正文直接交给阅读窗(它只排首屏几十行), 显形之后再插代码窗首屏并续插全文
                    _code_started = {'v': False}
                    def _start_code_text():
                        """开始向源码文本框插入内容(仅一次)。"""
                        if _code_started['v']: return  # 显形钩子与兜底定时器都可能调到: 只插一次
                        _code_started['v'] = True
                        reader_dock_state['content_override'] = None
                        if token != state.get("fill_token") or not txt.winfo_exists(): return
                        txt.insert("1.0", head)  # 首屏一次性插入: 与旧版观感一致(不逐段长出)
                        if tail: win.after(5, _fill, 0)
                        else: _fill_done()
                    # 只有"本次开预览窗时还没建出阅读窗"那一次才把正文直供阅读窗、把代码窗首屏让给显形钩子。
                    # 判据必须用 await_content(开窗时置位、正文直供后立刻清掉), 不能用 reader_win is None ——
                    # 浮窗形态下 reader_win 恒为 None, 每次切文件都会把代码窗首屏挂到阅读窗的显形钩子上,
                    # 而浮窗并不会重新显形, 代码区只能等 1.5s 兜底定时器才出字(切文件"极其慢")
                    _reader_first = (bool(reader_mode_var.get()) and bool(reader_dock_state.get('await_content'))
                                     and reader_host is None and reader_float is None)
                    if _reader_first:
                        # 直供首屏(60行)而不是全文: 阅读窗只画视口内的行, 首屏用不到后面的正文,
                        # 而全文排版(1万显示字/46个注音子窗)要132ms, 首屏只排60行约50ms
                        reader_dock_state['content_override'] = head
                        reader_dock_state['await_content'] = False
                    else:
                        # 阅读窗已建好(切文件/切章节): 直供正文作废, 阅读窗改从代码窗取新正文;
                        # 连发两次加载时上一轮遗留的 content_override 会把它画成旧文件, 这里顺手清掉
                        reader_dock_state['content_override'] = None
                        # 阅读窗的正文自己有(刚读到的 content), 不必等代码窗把全文补插完再渲染:
                        # Tk 为新增 CJK 正文做整篇换行布局要数百毫秒(期间阅读窗只能停在旧文件),
                        # 跨文件搜索跳转"阅读窗明显滞后"的根因就在这里。先把整份正文直供阅读窗并
                        # 直接画在命中处(见 _render_reader 的 jump_span), 代码窗随后插入首屏并续插全文
                        if reader_mode_var.get() and cview is not None \
                                and not reader_dock_state.get('busy'):
                            reader_dock_state['content_override'] = content
                            try:
                                _render_reader(reset_scroll=True, jump_span=jump_span)
                                # 记下"本文件已直接渲染并定位": _fill_done 不再整篇重排重画(那会把刚定位好的
                                # 画面整屏重绘一次, 冷字形 ~100ms, 表现为跳转后还要再顿一下)
                                state['reader_pre_render'] = (fpath, token)
                                # 把阅读窗这一帧先刷上屏: 紧接着代码窗要插入整屏 CJK 正文, Tk 的换行布局
                                # 会独占后续 idle 队列(冷字形 ~200ms), 阅读窗的绘制请求排在它后面就表现为
                                # "代码窗已跳到新文件, 阅读窗还停在旧文件"。只跑 idle(不取输入事件/定时器),
                                # 不打断代码窗后续的分批补插
                                try: cview.canvas.update_idletasks()
                                except Exception: pass
                            except Exception as ex:
                                logger.debug(f"阅读窗预渲染失败: {ex}")
                            finally:
                                reader_dock_state['content_override'] = None
                        txt.insert("1.0", head)  # 首屏一次性插入: 与旧版观感一致(不逐段长出)
                    # 浏览态(默认): 方向键走原逻辑(切文件/导航结果) F2进入编辑态; 正文始终normal可编辑/可复制 不变色
                    state["edit_mode"] = False
                    txt.config(state="normal")
                    # 不在这里标脏: 此刻Text只有前120行 与loaded_content(全文)不等 会被误判为已修改(标题●)
                    def _fill_done():
                        """分批补插完成后的收尾。"""
                        if token != state.get("fill_token"): return  # 已切走: 过期链丢弃
                        txt.edit_reset(); txt.edit_modified(False)  # 清undo栈: 切换文件不应跨文件撤销(补插产生的undo一并清)
                        state.pop("ra_pair", None)  # 撤销栈已清 全部替换跨文件快照随之作废
                        state["color_painted"] = None  # delete+insert已清空全部tag(含染色) 重置染色去重标记 否则重进已染文件被去重拦截致切换不染色
                        state["loading"] = False
                        view_scroll.update({'source_off': None, 'reader_disp': None})  # 换文件: 位置记忆作废(回到新文件开头)
                        view_sel.update({'source': None, 'reader': None})  # 换文件后旧选中作废
                        if reader_mode_var.get():
                            _pre = state.pop('reader_pre_render', None)
                            if _pre and _pre[0] == fpath and _pre[1] == token:
                                # 本文件已从 content 直接渲染并定位(见 load_content_to_text): 不再重排重画
                                reader_state['src_rev'] = state.get('src_rev', 0)
                            else:
                                _render_reader()  # 源码全文就绪后同步刷新阅读视图
                            _reader_apply_page_edge()  # 跨文件翻页: 向前翻要停到新文件末页
                        else:
                            state.pop('reader_pre_render', None)
                            reader_dock_state.pop('page_edge', None)
                        _t0 = time.perf_counter()
                        _pr = os.environ.get('READER_PROF')
                        _mark_all_imgsrc()  # 全部img src常驻下划线(全文补插完成后才能按完整content定位)
                        _t1 = time.perf_counter()
                        try: sv.set(*txt.yview())  # 补插期跳过了滚动条同步: 全文就绪后一次性归位
                        except Exception: pass
                        _t2 = time.perf_counter()
                        _sync_dirty_mark()  # 全文补插完毕后再比对: 未编辑则清除首屏阶段误标的●
                        _t3 = time.perf_counter()
                        # 触发异步多线程颜色高亮
                        if not os.environ.get('READER_NOTHREADS'):
                            async_render_colors(content, fpath)
                            # 传入当前文本上下文供坐标极速转换
                            paint_m_async(content)
                        _t4 = time.perf_counter()
                        if _pr:
                            print(f'[prof]   tail imgsrc={(_t1-_t0)*1000:.0f}ms '
                                  f'yview={(_t2-_t1)*1000:.0f}ms '
                                  f'dirty={(_t3-_t2)*1000:.0f}ms '
                                  f'colors={(_t4-_t3)*1000:.0f}ms')
                        for n in self.n_map.values():
                            if n and ftree.exists(n) and ftree.item(n, "tags")[0] == fpath: ftree.selection_set(n); ftree.see(n)
                        try: _toc_sync_select()  # 目录树选中跟随当前html(切图/切文件/跳转后)
                        except Exception: pass
                        if imgv.get("chapter_only") and not skip_chapter_preview:  # 章内普通切文件: 显示当前html首图 不再闪章首图
                            try:
                                local_ents = _img_entries(content)
                                if local_ents:  # 当前html自带图片: 显示其首图
                                    _show_img_nojump(local_ents[0])
                                else:
                                    # 当前html无图(章节常是"正文html+独立插图页html"): 本章上次显示的那张若仍在本章内就继续显示,
                                    # 不跳回章首(如上一页是第2张插图, 翻到下一页正文仍应停在第2张); 本章还没显示过才取章内首图
                                    cur, cur_f = state.get("img_info"), state.get("img_info_file") or ""
                                    if not (cur and cur_f and cur_f in _chapter_files()):
                                        _show_img_nojump((_chapter_ents() or [None])[0])
                                win.after(120, lambda: _auto_select_visible_html_first(fpath))
                            except Exception: pass
                        if after_load:
                            try: after_load()
                            except Exception as ex: logger.warning(f"load after回调失败: {ex}")
                    def _fill(off, step=65536):  # 每批6.5万字符 纯字符串切片接缝天然正确(tail以\n开头)
                        # 大批次一次铺满(旧版行为): 18k字章节一批即完, 视觉上瞬间全出;
                        # 拆成1k小批看似单次更短, 实际每批都要走一趟完整idle布局(18批合计反而更慢)
                        # 且屏幕上会看到文字一段段往下长出来, 观感差
                        """分批把剩余内容插入文本框。"""
                        if token != state.get("fill_token"): return
                        # 阅读窗首屏正在挂载(alpha=0, 尚不可见)时让路: 这一批1.6万字符插进Text会产生
                        # 成百上千条窗口消息(重绘/几何), Tk 按优先级先派发窗口事件, 定时器与阅读窗自身的
                        # Configure 被压在洪峰之后 —— 实测阅读窗显形被拖到 800~1100ms。
                        # 代码窗首屏(60行)此刻已可见, 余下正文晚几十毫秒插入没有任何视觉代价
                        if reader_dock_state.get('busy'):
                            if os.environ.get('FILLDBG'): print(f'[fill] defer off={off} n={len(tail)}', flush=True)
                            win.after(8, _fill, off, step)
                            return
                        if os.environ.get('FILLDBG'): print(f'[fill] insert off={off} n={len(tail)} busy={reader_dock_state.get("busy")}', flush=True)
                        txt.insert("end", tail[off:off + step])
                        if off + step < len(tail): win.after(5, _fill, off + step)
                        else: _fill_done()
                    if _reader_first:
                        # 阅读窗还没建好: 正文已交给它(见 _start_code_text), 由显形钩子回来插代码窗首屏
                        _q = reader_dock_state.get('after_show')
                        _lst = _q if isinstance(_q, list) else ([_q] if _q else [])
                        _lst.append(_start_code_text)
                        reader_dock_state['after_show'] = _lst
                        # 兜底: 阅读窗没能显形(最大化/预览窗未映射等)也不能让代码窗一直空着
                        try: win.after(1500, _start_code_text)
                        except tk.TclError: pass
                    elif tail: win.after(5, _fill, 0)
                    else: _fill_done()


                # 高亮异步分批渲染: 接收传入的 content 文本以供行列计算
                def paint_m_async(content):
                    """异步绘制匹配项高亮。"""
                    key = (state.get("last_q"), state["current_file"])
                    spans = state.get("by_file", {}).get(state["current_file"], ())
                    # 同文件同查询且已有匹配:已刷/正在刷,不重复
                    if spans and state.get("painted") == key and txt.tag_ranges("m"): return
                    if not spans:
                        # 无匹配仅清黄标不记录painted: 若提前记录, 后续扫描出的匹配会被去重守卫拦截致黄标画不上
                        txt.tag_remove("m", "1.0", "end")
                        return
                    state["painted"] = key
                    txt.tag_remove("m", "1.0", "end")
                    state["paint_token"] = token = state.get("paint_token", 0) + 1
                    def batch(i=0, step=400):  # 400个匹配项一批 分批渲染
                        """分批把匹配项标黄。"""
                        if state.get("paint_token") != token: return  # 文件已切换,丢弃过期批次
                        # 调用 to_tk_idx()，完全隔离 Tkinter 死循环计算
                        idx = [v for s, e in spans[i:i+step] for v in (to_tk_idx(s, content), to_tk_idx(e, content))]
                        if idx: txt.tag_add("m", *idx)
                        if i + step < len(spans): win.after(15, batch, i + step)
                    if spans: win.after(0, batch)

                # 执行正则搜索定位，支持全局匹配与高亮
                def do_find(rev=False, reset=False, navigate=True, force=False):
                    """执行搜索并导航到匹配。"""
                    raw = se.get()
                    ct = ClassList._parse_color_term(raw) if raw.strip().startswith('[') else None
                    q = ct.raw if ct else ClassList._split_term_repl(raw)[0]  # 去掉[色号]前缀/~>替换串 仅按搜索正则匹配
                    hist_term = q
                    if q:  # 历史用对应固定词条的完整形式(含~>后半), 避免选中后只记前半
                        for _t in self.text_search_terms:
                            _dt = self._dropdown_term(_t.strip())
                            if _dt and ClassList._split_term_repl(_dt)[0] == q:
                                hist_term = _dt; break
                    if not q:
                        # 清空查询: 取消挂起记录 清除高亮
                        hid = state.pop('hist_id', None)
                        if hid is not None:
                            try: win.after_cancel(hid)
                            except Exception: pass
                        txt.tag_remove("m", "1.0", "end"); _clear_cur()
                        state.pop("keep_pos", None)  # 彻底清空查询:位置记忆一并作废
                        state.update({"last_q": None, "results": [], "by_file": {}, "search_index": -1, "painted": None, "scanned_files": set()})
                        return sl.config(text="0/0")

                    # 仅查询变化时取消旧挂起并重置缓存(导航同查询不碰计时器 避免连续导航永不记录)
                    is_new = force or q != state["last_q"]
                    keep = None  # 必须先初始化: 非新查询的导航调用也会走后续同步分支
                    if is_new:
                        # 记忆当前匹配(文件+起点)到state: 中间态会重置index致记忆丢失, 跨调用存keep_pos续接
                        if 0 <= state["search_index"] < len(state["results"]):
                            state["keep_pos"] = state["results"][state["search_index"]]
                        keep = state.get("keep_pos")  # 局部变量续接上次有效位置(可能来自多轮删除前)
                        hid = state.pop('hist_id', None)
                        if hid is not None:
                            try: win.after_cancel(hid)
                            except Exception: pass
                        state.update({"last_q": q, "results": [], "by_file": {}, "search_index": -1, "painted": None, "scanned_files": set()})
                    # 仅新查询/强制/当前文件未扫描时才扫描; 纯导航复用既有结果, 跳过zip打开与finditer
                    need_scan = is_new or state["current_file"] not in state["scanned_files"]
                    if need_scan:
                        try:
                            with zipfile.ZipFile(self.epub_path, "r") as z:
                                nl = z.namelist()
                                nl_set = set(nl)  # 集合判定: 文件多时避免逐个O(F)线性查找
                                # 文件顺序跟随左侧文件树显示序(spine列表; 走缓存避免每次新查询都递归走树)
                                if not state["file_pos"]:
                                    _order = list(_file_order())
                                    seen = set(_order)
                                    # 兜底: 运行期新增、建树后未出现的html文件 按名称排序追加到末尾
                                    _order += sorted(f for f in nl_set | set(self.modified_files.keys())
                                                        if f.endswith((".html", ".xhtml")) and f not in seen)
                                    state["file_pos"] = {f: i for i, f in enumerate(_order) if f.endswith((".html", ".xhtml"))}
                                # 非全局: 针对当前文件扫描(已扫描则复用by_file 跳过finditer)
                                if not global_search_var.get():
                                    cf = state["current_file"]
                                    if cf and cf.endswith((".html", ".xhtml")) and (cf in nl_set or self.modified_files.get(cf) is not None):
                                        if cf not in state["scanned_files"]:
                                            state["by_file"][cf] = [m.span() for m in re.finditer(q, get_cached_content(cf, z))]
                                            state["scanned_files"].add(cf)
                                        state["results"] = [(cf, s) for s in state["by_file"].get(cf, [])]
                                    else:
                                        state["results"] = []
                                else:
                                    # 全局: 仅扫描尚未扫描的文件; 结束后从by_file一次性重建并排序, 避免O(F·R)逐文件剔除
                                    cand = nl_set | set(self.modified_files.keys())
                                    new_files = [f for f in cand if f.endswith((".html", ".xhtml"))
                                                 and (f in nl_set or self.modified_files.get(f) is not None)
                                                 and f not in state["scanned_files"]]
                                    if new_files:
                                        for f in new_files:
                                            state["by_file"][f] = [m.span() for m in re.finditer(q, get_cached_content(f, z))]
                                            state["scanned_files"].add(f)
                                        state["results"] = [(f, s) for f, spans in state["by_file"].items() for s in spans]
                                        state["results"].sort(key=lambda x: (state["file_pos"].get(x[0], 9999), x[1]))
                                # 全局逐文件扫描挤占LRU缓存(50个/1000万字符) 当前文件可能被逐出致content取空、高亮落1.0, 扫描后回读当前文件
                                if state["current_file"] and state["current_file"] not in state["html_cache"]:
                                    get_cached_content(state["current_file"], z)
                        except Exception as e:
                            logger.error(f"正则搜索失败: {e}")
                            # 中间态正则(如[^未闭合)报错直接返回, 清除过期高亮并重置绘制状态
                            txt.tag_remove("m", "1.0", "end"); _clear_cur()
                            state.update({"results": [], "by_file": {}, "search_index": -1, "painted": None, "scanned_files": set()})
                            return sl.config(text="Err")
                    
                    res = state["results"]
                    content = state["html_cache"].get(state["current_file"], "")

                    # 仅新查询时挂起记录(导航不重置计时 1秒后照常记录)
                    if is_new:
                        state['hist_id'] = win.after(1000, lambda term=hist_term: self._record_history(
                            term, self.text_search_history,
                            fixed={dt for t in self.text_search_terms if (dt := self._dropdown_term(t.strip())) is not None}))
                    # 重扫后同步记忆位置: 同文件取起点最近邻(span删改后漂移精确相等常失配); 比较取span[0]起点; 无匹配则置-1回落定位模式; 仅锚定到当前文件(否则min()会选中跨文件任意远处匹配致计数乱跳)
                    if keep is not None and keep[0] == state["current_file"]:
                        cands = [(i, r[1][0]) for i, r in enumerate(res) if r[0] == keep[0]]
                        state["search_index"] = min(cands, key=lambda t: abs(t[1] - keep[1][0]))[0] if cands else -1
                    elif keep is not None:  # 记忆命中在其它文件不锚定,交给下方定位模式取当前文件第一条
                        state["search_index"] = -1
                    # 无匹配出口: 显式清掉cur橙标与m黄标(原只靠paint_m_async清m, cur从不清理致残留)
                    if not res:
                        _clear_cur(); txt.tag_remove("m", "1.0", "end")
                        paint_m_async(content)
                        return sl.config(text="0/0")
                        
                    # ↑↓导航:只移动索引(O(1)),不再tag_remove全文重刷、不再重新finditer
                    if navigate:
                        if state["search_index"] < 0:
                            # 当前文件自身有匹配时优先落在本文件(↓取首条 ↑取末条): 原file_pos严格比较会跳过当前文件
                            same = [i for i, (f, _) in enumerate(res) if f == state["current_file"]]
                            if same:
                                state["search_index"] = same[-1] if rev else same[0]
                            else:
                                cur_pos = state["file_pos"].get(state["current_file"], -1)
                                if cur_pos < 0:  # 当前文件不在扫描范围(如非html文件):直接取首/尾
                                    state["search_index"] = len(res) - 1 if rev else 0
                                elif rev:  # ↑: 从后往前找第一条位于当前文件之前的结果,没有则回绕到最后一条
                                    state["search_index"] = next((i for i in range(len(res) - 1, -1, -1)
                                                                  if state["file_pos"].get(res[i][0], -1) < cur_pos), len(res) - 1)
                                else:      # ↓: 从前往后找第一条位于当前文件之后的结果,没有则回绕到第一条
                                    state["search_index"] = next((i for i, (f, _) in enumerate(res)
                                                                  if state["file_pos"].get(f, -1) > cur_pos), 0)
                        else:
                            state["search_index"] = (state["search_index"] + (-1 if rev else 1)) % len(res)
                    elif not (0 <= state["search_index"] < len(res)) or res[state["search_index"]][0] != state["current_file"]:
                        # 定位模式:索引无效(未初始化/已越界)或未落在当前文件时,找当前文件的第一条结果(找不到就不跳)
                        state["search_index"] = next((i for i, (f, _) in enumerate(res) if f == state["current_file"]), -1)
                    if state["search_index"] < 0:  # 当前文件无匹配:显示总数但不强行跳走,同时清掉过期高亮
                        _clear_cur(); txt.tag_remove("m", "1.0", "end")
                        paint_m_async(content)
                        return sl.config(text=f"-/{len(res)}")
                        
                    target_path, (gs, ge) = res[state["search_index"]]
                    # 非全局禁止跨文件跳转(结果域已限定当前文件,此分支双保险拦截残留跨文件条目)
                    if not global_search_var.get() and target_path != state["current_file"]:
                        _clear_cur(); txt.tag_remove("m", "1.0", "end")
                        paint_m_async(content)
                        return sl.config(text=f"-/{len(res)}")
                    hit, total = state["search_index"], len(res)
                    def _mark_cur(path=target_path, gs=gs, ge=ge, hit=hit, total=total):
                        """等正文分批补插完成后再按全文坐标标黄定位: 目标在第120行以后时提前see/标黄会被夹到末尾,
                        表现为"序号变了但视口/橙标不动"(跨文件跳转且大文件必现)"""
                        if state.get("current_file") != path: return  # 已切走: 过期回调
                        if not (0 <= state["search_index"] < len(state["results"])): return
                        if state["results"][state["search_index"]][0] != path: return  # 已导航到别的匹配: 过期回调
                        content = state["html_cache"].get(path, "")
                        # 仅清旧cur/curimg区间(非全文) 避免大文本tag_remove全文卡顿
                        for _t in ("cur", "curimg"):
                            _r = txt.tag_ranges(_t)
                            if _r: txt.tag_remove(_t, _r[0], _r[-1])
                        txt.tag_add("cur", (s_idx := to_tk_idx(gs, content)), to_tk_idx(ge, content))
                        _sync_curimg_overlap()  # 当前匹配落在图片src上时叠混色, 防止imgsel浅黄吞掉橙标
                        txt.see(s_idx)
                        _sync_reader_from_source(gs, ge)  # 搜索当前匹配同步阅读窗(带命中区间)
                        # 图片预览跟随: 命中落在img/img src内就显示那张图; 章内模式无命中图时按章内规则跟随
                        # 这里只改面板状态不调_show_img_nojump, 避免它排的_auto_select_visible_html_first把视口拽回图片
                        try:
                            ents = _img_entries(content)
                            hit_img = next((t for t in ents if t[0] <= gs < t[1] or t[3] <= gs < t[4]), None)
                            def _panel_show(t, fp=path):
                                """显示图片面板信息。"""
                                if not t:
                                    state.update(img_info=None, img_info_file=None, img_active=False); _img_repaint(); return
                                src2 = t[2]; f2 = t[5] if len(t) > 5 else fp
                                in_cur = f2 == state.get("current_file")
                                state["img_info"] = (src2, _resolve_img_zip(src2, f2), t[0] if in_cur else -1)
                                state["img_info_file"] = f2
                                state["img_active"] = False  # 只跟随显示 不算主动选中(不弹独立预览窗)
                                state["img_deleted"] = False; state["img_deleted_seq"] = ""
                                _img_repaint()
                            if hit_img:
                                _panel_show(hit_img)
                            elif imgv.get("chapter_only"):
                                cur_i, cur_f = state.get("img_info"), state.get("img_info_file") or ""
                                if not (cur_i and cur_f and cur_f in _chapter_files()):
                                    _panel_show((_chapter_ents() or [None])[0])
                        except Exception: pass
                        paint_m_async(content)  # 黄底分批异步渲染
                        sl.config(text=f"{state['search_index'] + 1}/{total}")
                    def _mark_when_ready(n=0):
                        """文本就绪后标记当前匹配。"""
                        if state.get("loading") and n < 50:  # 同文件仍在分批补插: 轮询等全文就绪
                            win.after(40, lambda: _mark_when_ready(n + 1)); return
                        _mark_cur()
                    if target_path != state["current_file"]:
                        # skip_chapter_preview: 搜索跳转定位到匹配行, 不让章内图片首图自动选中把视口拽回图片处
                        # jump_span: 让阅读窗在换文件时就直接画到命中处(不等代码窗补插完)
                        load_content_to_text(target_path, skip_chapter_preview=True, after_load=_mark_cur,
                                             jump_span=(gs, ge))
                    else:
                        _mark_when_ready()

                # ===== 正则替换(替换模板沿用regex_manager的re.sub语法: \1 \g<name> 等) =====
                def _replace_query():
                    """取当前搜索正则(去[色号]前缀)与替换串 编译失败返回None"""
                    raw = se.get()
                    ct = ClassList._parse_color_term(raw) if raw.strip().startswith('[') else None
                    q = ct.raw if ct else ClassList._split_term_repl(raw)[0]
                    if not q: return None
                    try: return re.compile(q), re_box.get()
                    except re.error as e:
                        logger.error(f"替换正则错误: {e}"); sl.config(text="Err"); return None

                def _record_replace_hist(repl):
                    """替换串入独立历史(去重 追加末尾 上限10) 并刷新替换下拉"""
                    if not repl: return
                    if repl in self.replace_history: self.replace_history.remove(repl)
                    self.replace_history.append(repl)
                    if len(self.replace_history) > 10: del self.replace_history[:-10]
                    self._refresh_replace_boxes()

                def do_replace_cur():
                    """单个替换: 仅替换当前目标匹配(_apply_splices单撤销单元 重扫后索引自然落位下一条)"""
                    pr = _replace_query()
                    if not pr or not (0 <= state["search_index"] < len(state["results"])): return
                    pat, repl = pr
                    target_path, (gs, ge) = state["results"][state["search_index"]]
                    if target_path != state["current_file"]:
                        load_content_to_text(target_path)  # 全局模式跨文件: 先载入目标文件再替换
                    content = state["html_cache"].get(state["current_file"], "")
                    try:
                        m = pat.match(content, gs)  # 锚定重放finditer匹配 以支持\g<name>等分组展开
                        seg = m.expand(repl) if m else repl
                    except re.error as e:
                        logger.error(f"替换表达式错误: {e}"); return sl.config(text="Err")
                    if seg == content[gs:ge]: return  # 替换前后相同不动作(不产生撤销单元/不记历史)
                    _apply_splices([(gs, ge, seg)], content)
                    _record_replace_hist(repl)

                def do_replace_all():
                    """全部替换: 作用域=当前文件(非全局)/全部有匹配文件(全局); 其他文件直写modified_files(不走txt撤销栈)"""
                    pr = _replace_query()
                    if not pr: return
                    pat, repl = pr
                    cf = state["current_file"]
                    scope = sorted(state["by_file"], key=lambda f: state["file_pos"].get(f, 9999)) if global_search_var.get() else [cf]
                    olds, news = {}, {}  # 全部替换快照: 供跨文件撤销/重做
                    try:
                        with zipfile.ZipFile(self.epub_path, "r") as z:
                            for f in scope:
                                if f not in state["by_file"]: continue  # 无匹配文件跳过
                                content = get_cached_content(f, z)
                                if f == cf:
                                    splices = [(m.start(), m.end(), m.expand(repl)) for m in pat.finditer(content)]
                                    if splices:
                                        olds[f] = content
                                        news[f] = pat.sub(repl, content)  # 与逐匹配expand等价 供重做快照
                                        _apply_splices(splices, content)  # 当前文件: 单撤销单元+重渲染重扫
                                else:
                                    new = pat.sub(repl, content)
                                    if new != content:
                                        olds[f] = content; news[f] = new
                                        self.modified_files[f] = new.encode("utf-8")
                                        state["html_cache"].pop(f, None)  # 失效缓存(下次经modified_files重读)
                                        if f in state["cache_order"]: state["cache_order"].remove(f)
                                        state["by_file"].pop(f, None); state["scanned_files"].discard(f)
                                        state["color_cache"].pop(f, None)
                    except re.error as e:
                        logger.error(f"替换表达式错误: {e}"); return sl.config(text="Err")
                    if olds: state["ra_pair"] = (olds, news); state["ra_undone"] = False
                    _record_replace_hist(repl)
                    do_find(reset=True, force=True, navigate=False)  # 强制全量重扫刷新计数/高亮(结果与扫描缓存已随替换失效)

                # 快捷键: ←→切换文件 ↑↓切换结果 输入防抖搜索; 焦点沿master链判定(下拉展开时焦点在弹层Toplevel), 仅判focus_get() is se会漏判致方向键误触
                def focus_in_search():
                    """判断焦点是否在搜索框。"""
                    w = win.focus_get()
                    while w is not None:
                        if w is se: return True
                        try: w = w.master
                        except Exception: return False
                    return False
                def focus_in_replace():
                    """判断焦点是否在替换框。"""
                    w = win.focus_get()
                    while w is not None:
                        if w is re_box: return True
                        try: w = w.master
                        except Exception: return False
                    return False
                def on_switch(rev, _e):
                    """方向键切换文件(非输入态)。"""
                    if focus_in_search() or focus_in_replace(): return  # 搜索/替换框内: 放行方向键给光标移动(不影响匹配与标黄)
                    if state.get("edit_mode"): return  # 编辑态: 放行方向键给光标移动
                    nxt = get_next_text(rev)
                    ftree.selection_set(nxt); ftree.see(nxt)
                    load_content_to_text(ftree.item(nxt, "tags")[0])
                    do_find(reset=True, navigate=False)  # 只定位不高跳
                    return "break"  # 浏览态: 拦截Text class默认光标移动(防方向键误滚)
                # 弹层(combobox下拉)是否展开: 用Tk内部PopdownWindow判定
                def _popdown_mapped():
                    """判断搜索下拉是否展开。"""
                    try:
                        return bool(int(se.tk.call('winfo', 'ismapped',
                                    se.tk.call('::ttk::combobox::PopdownWindow', str(se)))))
                    except Exception:
                        return False
                # ↑↓导航结果: 下拉展开时放行给combobox列表移动; 否则导航+break阻止combobox↓误触发popdown
                def on_nav(rev, _e=None):
                    """上下键导航匹配项。"""
                    if _popdown_mapped(): return
                    if focus_in_replace(): return  # 替换框内: 放行方向键(IME选词/光标移动) 不导航不重扫 不动匹配标黄
                    if state.get("edit_mode"): return  # 编辑态: 放行方向键给光标移动
                    do_find(rev=rev)
                    if focus_in_search(): _focus_txt()
                    return "break"
                win.bind("<Left>",  lambda e, r=1: on_switch(r, e))
                win.bind("<Right>", lambda e, r=0: on_switch(r, e))
                win.bind("<Up>",    lambda e, r=1: on_nav(r, e))
                win.bind("<Down>",  lambda e, r=0: on_nav(r, e))
                # 正文级绑定: widget标签先于Text class标签执行 故break可拦截class默认光标移动/滚动(修复无匹配时↑↓滚到底)
                txt.bind("<Left>",  lambda e, r=1: on_switch(r, e))
                txt.bind("<Right>", lambda e, r=0: on_switch(r, e))
                txt.bind("<Up>",    lambda e, r=1: on_nav(r, e))
                txt.bind("<Down>",  lambda e, r=0: on_nav(r, e))
                # se同绑: widget级break拦截combobox↓自动popdown
                se.bind("<Up>",   lambda e: on_nav(True), add="+")
                se.bind("<Down>", lambda e: on_nav(False), add="+")
                # 夺焦到正文便于↑↓导航; Unpost后异步抢回防焦点丢失
                def _grab_txt():
                    """把焦点给源码文本框。"""
                    try:
                        if txt.winfo_exists(): txt.focus_set()
                    except tk.TclError: pass
                def _focus_txt(delays=(10, 60, 150)):
                    """延时多次把焦点给文本框。"""
                    _grab_txt()
                    for d in delays: win.after(d, _grab_txt)
                def on_unpost(_e=None):
                    """下拉收起后的回调。"""
                    try:
                        if not win.winfo_exists(): return
                    except tk.TclError: return
                    mx, my = win.winfo_pointerxy()
                    # 仅指针在正文区才夺焦(点文件树等外部时让焦点跟随点击目标)
                    if sf.winfo_rooty() + sf.winfo_height() <= my < win.winfo_rooty() + win.winfo_height() \
                       and win.winfo_rootx() <= mx < win.winfo_rootx() + win.winfo_width():
                        _focus_txt()
                se.bind("<<Unpost>>", on_unpost, add="+")
                # 兜底:部分Tk版本点击外部关闭弹层不产生<<Unpost>> 轮询弹层mapped状态转移捕捉关闭时刻
                def _poll_popdown():
                    """轮询下拉展开状态。"""
                    try:
                        if not win.winfo_exists(): return
                    except tk.TclError: return
                    mapped = _popdown_mapped()
                    if getattr(_poll_popdown, 'was', False) and not mapped: on_unpost(None)
                    _poll_popdown.was = mapped
                    win.after(100, _poll_popdown)
                _poll_popdown()
                # 输入防抖: 200ms停顿后刷新高亮定位
                (ft := [0]) and se.bind(
                    "<KeyRelease>",
                    lambda e: (win.after_cancel(ft[0]) if ft[0] else None,
                               ft.__setitem__(0, win.after(200, lambda: do_find(reset=True, navigate=False)))))
                
                # 打开窗口默认焦点强行切到 txt(文本预览区域)
                txt.focus_set()
                win.after(100, lambda: txt.focus_set())

                # 词条变更刷新回调: 供 edit_search_cfg 保存后触发(样式重标 + 正文失效重渲染)
                def on_terms_changed():
                    """搜索词变化后刷新颜色高亮。"""
                    paint_class_color()
                    try:
                        if not win.winfo_exists(): return
                    except tk.TclError: return
                    state.update(color_terms_key=None, color_compiled=None, color_painted=None)
                    state["color_cache"].clear()
                    for tag in state.get("color_tags", {}):
                        try: txt.tag_remove(tag, "1.0", "end")
                        except tk.TclError: pass
                    state["color_tags"] = {}
                    if (cf := state.get("current_file")) and cf in state["html_cache"]:
                        async_render_colors(state["html_cache"][cf], cf)
                self._on_color_terms_changed = on_terms_changed

                def _refresh_files(paths):
                    """文件树/目录编辑改动OPF/nav/ncx后: 刷新目录解析与当前正文(无需手动重开)"""
                    try:
                        if not win.winfo_exists(): return
                        changed = set(paths or ())
                        with zipfile.ZipFile(self.epub_path, 'r') as z:
                            opf_p = (BeautifulSoup(z.read("META-INF/container.xml"), "xml").find("rootfile") or {}).get("full-path")
                        toc_paths = {m.get("path") for m in toc.get("meta", {}).values() if isinstance(m, dict) and m.get("path")}
                        toc_touched = bool(changed & (toc_paths | ({opf_p} if opf_p else set())))
                        for f in changed:  # 内存缓存失效(get_cached_content会优先读modified_files)
                            state["html_cache"].pop(f, None)
                            if f in state["cache_order"]: state["cache_order"].remove(f)
                        if toc_touched:
                            toc["meta"] = {}  # 强制重新解析nav/ncx(旧soup不会反映modified_files新内容)
                            _load_toc(); _render_toc()
                            imgv["reading_imgs"] = None  # OPF spine/目录变了 阅读序缓存失效
                        cf = state.get("current_file")
                        if cf in changed:  # 当前正文就是变更文件: 绕过同文件早退 强制重读
                            state["current_file"] = None
                            load_content_to_text(cf)
                        elif toc_touched: _img_repaint()
                    except Exception as ex:
                        logger.warning(f"预览文件变更刷新失败: {ex}")

                # 多预览窗上下文: 默认复用最近一个, 右键"打开新窗口"另建独立窗
                ctx = {"win": win, "load": load_content_to_text, "refresh": _refresh_files, "on_terms_changed": on_terms_changed,
                       "open_img_float": _open_img_float_for,  # class文件树图片→浮窗(兼容入口)
                       "cleanup": _cleanup_tk_images,  # 主窗关闭时逐个预览窗显式释放Tk图片
                       "reading_imgs": _reading_imgs, "img_nav": _img_nav, "img_state": state}  # 独立图片窗链接时联动用
                self._preview_ctxs.append(ctx)
                # 自动测试挂钩(与_preview_opener同款): 图片浮窗上下文/入口/重绘
                self._imgv_hook = imgv
                self._img_popup_hook = _popup_image_popup
                self._img_open_float_hook = _img_open_float
                self._img_repaint_hook = _img_repaint
                self._reader_cleanup = _destroy_reader_host  # class窗关闭时解绑阅读窗回调/定时器
                self._preview_on_terms_changed.append(on_terms_changed)
                self.preview_window = win

                # 渲染顺序: 窗口骨架先映射上屏 → 目录/正文在事件循环里逐批补内容
                # (旧版同步跑完_restore_toc+update_idletasks(实测~130ms)窗口才上屏 体感左侧栏+代码窗一起"卡一下")
                if reader_mode_var.get():
                    reader_dock_state['await_content'] = True  # 正文到位前不建窗(见 _show_reader)
                    _toggle_reader_mode()  # 记忆为阅读模式时先切布局 再由正文加载把内容交给阅读窗
                def _toc_after_show():
                    """目录还原: 幂等(只做一次)"""
                    if reader_dock_state.get('toc_restored'): return
                    reader_dock_state['toc_restored'] = True
                    try: _restore_toc()
                    except Exception as ex: logger.warning(f"目录还原失败: {ex}")
                def _open_preview_content():
                    # 侧边栏先建: 目录构建实测仅~90ms(开zip解析52+建dock34+插行7), 数量/量宽都不是瓶颈;
                    # 之前把它排在阅读窗渲染之后才做, 导致左侧栏要等阅读窗首帧(实测~700ms)才出现
                    """预览打开时先构建侧边栏目录。"""
                    _toc_after_show()
                    # 正文其次: 阅读窗的首屏要等正文插入才能渲染
                    load_content_to_text(p)  # 首屏一次性插入, 其余行5ms后一次补齐
                win.after(1, _open_preview_content)
                # 不强制win.update(): 首屏由主事件循环自然绘制(强制update会吞掉补插timer 变回全量布局~0.7s)
            except Exception as ex: 
                logger.exception(f"预览文件时发生错误: {ex}")
                messagebox.showerror("错误", str(ex), parent=cw)
        self._preview_opener = preview_file  # 供自动冒烟直接触发真实预览逻辑
        ftree.bind("<Double-1>", preview_file)

        # 文本级删除OPF引用(保留原换行 避免bs4重序列化时相邻空白被合并/吞掉)
        def _sync_opf(deleted_paths):
                """从OPF文本中剔除被删文件的item/itemref引用"""
                try:
                    with zipfile.ZipFile(self.epub_path, 'r') as z:
                        if not (opf_p := (BeautifulSoup(z.read("META-INF/container.xml"), "xml").find("rootfile") or {}).get("full-path")): return
                        opf_dir = os.path.dirname(opf_p)
                        data = self.modified_files.get(opf_p)
                        if data is None: data = z.read(opf_p)
                    opf_text = data.decode('utf-8', 'ignore') if isinstance(data, bytes) else data
                    rel_ps = {os.path.relpath(p, opf_dir).replace("\\", "/") for p in deleted_paths}

                    def _attr(tag, name):
                        """从标签字符串中提取指定属性值。"""
                        m = re.search(r'\b' + re.escape(name) + r'\s*=\s*(["\'])(.*?)\1', tag, re.I | re.S)
                        return unquote(m.group(2)) if m else None

                    removed_ids = set()
                    def _drop_item(m):
                        """删除匹配的相对路径目录条目。"""
                        tag = m.group(0)
                        if _attr(tag, 'href') in rel_ps:
                            if rid := _attr(tag, 'id'): removed_ids.add(rid)
                            return ''  # 只删标签 原行换行保留为该位置的空行
                        return tag
                    opf_text = re.sub(r'<item\b[^>]*>', _drop_item, opf_text)
                    opf_text = re.sub(r'<itemref\b[^>]*>',
                                      lambda m: '' if _attr(m.group(0), 'idref') in removed_ids else m.group(0),
                                      opf_text)
                    self.modified_files[opf_p] = opf_text.encode('utf-8')
                    self._refresh_preview_files([opf_p] + list(deleted_paths))  # 当前预览若是OPF/被删文件 立即刷新
                    logger.info(f"内存同步：OPF已剔除 {len(removed_ids)} 个引用")
                except Exception as e: logger.error(f"OPF同步失败: {e}")

        # Bs4获取OPF Spine顺序、nav名 解析XML并构建映射
        def get_opf_spine_order(z):
            """解析OPF得到spine阅读顺序映射与nav文件集合(按缓存签名复用)"""
            sig = self._epub_cache_sig()
            hit = self._meta_cache.get("spine")
            if hit and hit[0] == sig: return dict(hit[1]), set(hit[2])
            try:
                bs = BeautifulSoup(z.read("META-INF/container.xml").decode("utf-8"), "xml")
                opf_full_path = (bs.find("rootfile") or {}).get("full-path", "")
                if not opf_full_path: return {}, set()
                opf_dir = (lambda d: f"{d.replace(chr(92), '/')}/" if d else "")(os.path.dirname(opf_full_path))
                opf_soup = BeautifulSoup(self.modified_files.get(opf_full_path) or z.read(opf_full_path), "xml")
                manifest = {it.get("id"): it.get("href", "") for it in opf_soup.find_all("item") if it.get("id")}
                spine = {f"{opf_dir}{manifest[idref]}": idx
                        for idx, itemref in enumerate(opf_soup.find_all("itemref"))
                        if (idref := itemref.get("idref")) and idref in manifest}
                navs = {f"{opf_dir}{it.get('href', '')}" for it in opf_soup.find_all("item") if "nav" in (it.get("properties") or "")}
                self._meta_cache["spine"] = (sig, dict(spine), tuple(navs))
                return spine, navs
            except: return {}, set()

        # 解析单个HTML文件的函数（子线程执行：纯计算，无UI操作）
        def _parse_html_file(file_content_bytes, filename):
            """子线程解析单个HTML: 统计class/img并收集每个class前15条实例"""
            results = {'counts': {}, 'samples': {}, 'class_tags': [], 'img_counts': {}}
            try:
                root = lxml.html.fromstring(file_content_bytes)
                base_dir = posixpath.dirname(filename)
                # XPath 一次遍历提取class、img、svg、image的标签
                for el in root.xpath('//*[@class] | //img | //*[(local-name()="image")]'):
                    tag = el.tag.rsplit('}', 1)[-1].lower()
                    # 处理图片路径
                    if tag in ('img', 'image'):
                        # 兼容src、href、xlink:href等属性
                        src = el.get('src') or el.get('href') or el.get('xlink:href') or el.get('{http://www.w3.org/1999/xlink}href')
                        if src and not src.startswith(('http', 'data:')):
                            # 规范化路径，处理 ../ 符号并去掉 URL 参数/锚点
                            clean_src = src.split('#')[0].split('?')[0]
                            abs_p = posixpath.normpath(posixpath.join(base_dir, clean_src))
                            results['img_counts'][abs_p] = results['img_counts'].get(abs_p, 0) + 1
                    # 处理包含class的节点（这里不使用elif，因为img也可能带有class）
                    if cls_str := el.get('class'):
                        cls_list = cls_str.split()
                        s_raw = ""
                        # 性能优化：在子线程预先判断是否需要提取实例字符串
                        if any(len(self.samples_data.get(c, [])) < 15 for c in cls_list):
                            s_raw = lxml.html.tostring(el, encoding='unicode', method='html', with_tail=False).strip()
                        for c in cls_list:
                            results['counts'][c] = results['counts'].get(c, 0) + 1
                            results['class_tags'].append((c, tag))
                            if s_raw and len(results['samples'].get(c, [])) < 15: # 每个class仅收集前15个实例，避免过度内存占用
                                results['samples'].setdefault(c, []).append((filename, re.sub(r'\s+', ' ', s_raw)[:150]))
            except Exception as e:
                logger.error(f"解析 {filename} 出错: {e}")
            return results

        # 合并解析结果到主数据结构（主线程执行：包含UI更新）
        def _merge_results(results):
            # 同步更新左侧文件树的图片计数
            """主线程合并解析结果到类表/文件树(每个分类本批只排序一次)"""
            for p, cnt in results.get('img_counts', {}).items():
                self.img_counts[p] = self.img_counts.get(p, 0) + cnt
                if p in self.n_map and ftree.exists(self.n_map[p]):
                    ftree.item(self.n_map[p], values=(f"{self.img_counts[p]}",))

            # 每个class只需首个出现标签决定归属分类: 预建映射, 避免对每个class扫描全部class_tags(O(C·T))
            first_tag = {}
            for c, tag in results['class_tags']:
                first_tag.setdefault(c, tag)
            categories = ('Class列表', 'Span列表', '图片Class列表', '非P标签列表', '非P、img、body标签列表')
            dirty_cats = set()
            for c, cnt in results['counts'].items():
                self.counts_data[c] = self.counts_data.get(c, 0) + cnt
                tag = first_tag.get(c)
                if tag is None: continue
                belongs = (True, tag == 'span', tag == 'img', tag != 'p', tag not in ('p', 'img', 'body'))
                for cat_name, hit in zip(categories, belongs):
                    if not hit: continue
                    self.cats[cat_name].add(c)
                    key = (cat_name, c)
                    if key in class_to_iid:
                        tree.item(class_to_iid[key], values=(self.counts_data[c],))
                        continue
                    iid = tree.insert(nodes[cat_name], "end", text=c, values=(self.counts_data[c],))
                    class_to_iid[key] = iid
                    self.all_items_refs.append((cat_name, c, iid))
                    dirty_cats.add(cat_name)
            # 每个分类本批结束只排序一次: 原实现每插一个class就整表重排, 大量class时是O(C² log C)
            for cat_name in dirty_cats:
                children = sorted(tree.get_children(nodes[cat_name]), key=lambda x: tree.item(x, 'text').lower())
                for idx, child in enumerate(children):
                    tree.move(child, nodes[cat_name], idx)
            for c, s_list in results['samples'].items():
                if len(self.samples_data.get(c, [])) < 15: # 仅在样本不足时合并，避免过度覆盖
                    self.samples_data.setdefault(c, []).extend(s_list[:15 - len(self.samples_data.get(c, []))])

        # 文件清单+文件树同步建出: 首帧即完整可见
        # (若放在生成器首步, 首帧绘制会整轮阻塞事件循环, 把列表推迟到首帧之后才出现)
        def build_file_tree():
            """按语义权重排序文件清单并建出文件树(首帧即完整可见)"""
            _sp = os.environ.get('SIDEPROF')
            _t_gen = time.perf_counter()
            try:
                with zipfile.ZipFile(self.epub_path, 'r') as z:
                    spine, navs = get_opf_spine_order(z)
                    def sort_key(p):
                        """文件排序键(按语义权重)。"""
                        ext = os.path.splitext(p)[1].lower()
                        # 语义权重：HTML(0) > CSS(1) > ncx/opf(2) > 图片(3) > 其他(4)
                        w = {'html': 0, 'xhtml': 0, 'css': 1, 'ncx': 2, 'opf': 2}.get(
                            ext[1:],
                            3 if ext in ('.jpg', '.jpeg', '.png', '.gif', '.svg', '.webp', '.bmp') else 4)
                        # HTML组内细分：spine正文(0)在前按阅读顺序，nav及非spine文档(1)在后按文件名排
                        return (w, ((0 if p in spine and p not in navs else 1), spine.get(p, 0), p.lower()) if w == 0 else (1, p.lower()))
                    nl = sorted(z.namelist(), key=sort_key)
            except Exception:
                logger.exception("读取EPUB文件清单失败")
                return []
            if _sp: print(f'[side] spine+namelist {(time.perf_counter()-_t_gen)*1e3:.0f}ms files={len(nl)}', flush=True)
            # 构建文件树: 逐条插入(替代原单行海象推导式, 行为一致但可读可调试)
            for p in nl:
                parts = p.split('/')
                depth = len(parts) - (1 if p.endswith('/') else 0)
                for i in range(depth):
                    cur = "/".join(parts[:i + 1])
                    pre = "/".join(parts[:i])
                    if cur not in self.n_map:
                        is_file = (i == len(parts) - 1 and not p.endswith('/'))
                        self.n_map[cur] = ftree.insert(self.n_map[pre], "end", text=cur,
                                                       tags=(cur if is_file else cur + "/",))
                    if i < len(parts) - 1:
                        ftree.item(self.n_map[cur], open=True)  # 目录默认展开
            self._invalidate_file_order()  # 建树完成: 全序缓存从本次新树重算
            if _sp: print(f'[side] file-tree {(time.perf_counter()-_t_gen)*1e3:.0f}ms nodes={len(self.n_map)}', flush=True)
            return nl

        nl = build_file_tree()

        # 提取样式和实例数据(分步生成器: 每步之间交还事件循环, 边解析边填充)
        def parse_gen():
            """分步生成器: 先解析CSS再分批多线程解析HTML, 每步让出事件循环"""
            _sp = os.environ.get('SIDEPROF')
            _t_gen = time.perf_counter()
            with zipfile.ZipFile(self.epub_path, 'r') as z:
                css_files = [f for f in nl if f.endswith('.css')]
                html_files = [f for f in nl if f.endswith(('.html', '.xhtml'))]
                # 提取css样式
                _t_css = time.perf_counter()
                for f in css_files:
                    if not self._running: return
                    b_txt = z.read(f).decode('utf-8', 'ignore')
                    [[self.style_data.setdefault(c, {}).setdefault(f, []).append({'selector': p, 'content': re.sub(r';\s*', ';\n  ', b.strip())})
                      for p in [s.strip() for s in sel.split(',')]
                      for m in re.findall(r'(?:\.([\w-]+))|(?:\b([a-zA-Z1-6]+)\b)', p)
                      for c in m if c] for sel, b in re.findall(r'([^{]+)\{([^}]+)\}', re.sub(r'/\*.*?\*/', '', b_txt, flags=re.DOTALL))]
                    yield
                if _sp: print(f'[side] css {(time.perf_counter()-_t_css)*1e3:.0f}ms files={len(css_files)}', flush=True)

                # 多线程动态分发处理html: 主线程分批预读字节(规避ZipFile线程锁)并复用同一线程池
                w = self.workers_cfg
                if callable(w): w = w()
                try: max_workers = int(w)
                except (TypeError, ValueError): max_workers = max(2, min(os.cpu_count() or 2, 8))  # Auto/空: 自适应2~8
                _t_parse = time.perf_counter()
                _t_merge = 0.0
                _batch_size = max(4, max_workers * 4)  # 批大小: 保持线程吃饱的同时限制峰值内存
                with ThreadPoolExecutor(max_workers=max_workers) as executor:
                    for _start in range(0, len(html_files), _batch_size):
                        if not self._running: return
                        batch = []
                        for f in html_files[_start:_start + _batch_size]:
                            try: batch.append((z.read(f), f))
                            except Exception: pass
                        fs = {executor.submit(_parse_html_file, data, name): name for data, name in batch}
                        count = 0
                        for future in as_completed(fs):
                            if not self._running: break
                            _tm = time.perf_counter()
                            res = future.result()
                            if res: _merge_results(res)  # 回主线程合并数据并更新UI
                            _t_merge += time.perf_counter() - _tm
                            count += 1
                            if count % 10 == 0: yield
                        yield  # 每批交还UI: 大书不再一次性把全部HTML读进内存
                if _sp: print(f'[side] html-parse+merge {(time.perf_counter()-_t_parse)*1e3:.0f}ms '
                              f'files={len(html_files)} workers={max_workers} '
                              f'merge={_t_merge*1e3:.0f}ms '
                              f'total={(time.perf_counter()-_t_gen)*1e3:.0f}ms', flush=True)

        # 样式筛选词条标色: 仅带[色号]前缀的词条参与标色 无前缀词条仅用于筛选
        def paint_class_color():
            """按带色号词条给类表打颜色标签并重排"""
            terms = [ct for t in self.style_filter_terms
                     if t.strip().startswith('[') and (ct := self._parse_color_term(t)) is not None]
            for ct in terms:
                role = ct.role or 'bg'  # 类列表默认背景色
                tree.tag_configure(self._color_tag_name(ct.color, role), **({'foreground': ct.color} if role == 'fg' else {'background': ct.color}))
            for _, cls, iid in self.all_items_refs:
                color = crole = None
                if terms:
                    css_texts = [rule['selector'] + rule['content'] for rules in self.style_data.get(cls, {}).values() for rule in rules]
                    full_text = cls + ("\n" + "\n".join(css_texts) if css_texts else "")
                    for ct in terms:
                        if ct.pattern.search(cls if ct.name_only else full_text):
                            color, crole = ct.color, ct.role or 'bg'; break
                tree.item(iid, tags=(self._color_tag_name(color, crole),) if color else ())
            apply_sort()
        self._paint_tree_colors = paint_class_color  # 供词条编辑器保存后无预览窗时也立即重标类表颜色

        gen = parse_gen()
        def run_step(): # 递归调用生成器分步处理
            """驱动parse_gen每1ms推进一步(只保留最新定时器id)"""
            if self._running:
                try: next(gen); self._after_id = cw.after(1, run_step) # 只记录最新一个定时器id：链式调度下任意时刻仅一个存活
                except StopIteration: paint_class_color() # 解析完成 全量标色
                except Exception: logger.exception("class_list run_step 发生异常")
        run_step()

        # 记忆为停靠态时: 等文件树建出条目(含spine首个html)后再贴靠, 避免开不了预览而误清状态
        def _apply_dock_on_open(n=0):
            """记忆为停靠态时, 等文件树建好后再贴靠预览窗"""
            if _closing['on'] or not cw.winfo_exists(): return
            if not _dock["on"] or _dock["win"] is not None: return
            first = _first_spine_file()
            if first and first not in self.n_map and n < 60:
                cw.after(100, lambda: _apply_dock_on_open(n + 1)); return
            _set_dock(True)
        cw.after(300, _apply_dock_on_open)

        # 显示样式详情+实例
        def show_details(event=None):
            """双击类名弹详情窗: 上栏CSS规则, 下栏实例, 支持左右键切换"""
            if not (item := (tree.identify_row(event.y) if event else (tree.selection() or [None])[0])) or item in nodes.values(): return
            win = tk.Toplevel(cw)
            rec = self.win_size.setup(win, "class_list_details", f"500x480+{self.root.winfo_x()+320}+{self.root.winfo_y()-20}", mode='cascade')
            win.bind('<Configure>', rec, add='+')
            win.protocol("WM_DELETE_WINDOW", win.destroy); win.focus_force()
            # 获取下一个节点的 lambda，用于左右键切换
            get_nxt = lambda r: (b := tree.get_children(tree.parent(tree.selection()[0])))[(b.index(tree.selection()[0]) + (-1 if r else 1)) % len(b)]

            pw = ttk.PanedWindow(win, orient="vertical"); pw.pack(fill="both", expand=True, padx=5, pady=5)
            ts = [tk.Text(f := ttk.Frame(pw), height=1,
                          font=('Consolas', 10 if i==0 else 9),
                          bg="#ffffff" if i==0 else "#f9f9f9", wrap="word") for i in range(2)]
            [ (pw.add(t.master, weight=w), (v := ttk.Scrollbar(t.master, command=t.yview)).pack(side="right", fill="y"), 
               t.config(yscrollcommand=v.set), t.pack(side="left", fill="both", expand=True)) for t, w in zip(ts, [6, 10]) ]
            if _sash := ClassList._sash_cache.get('class_list_details'):
                win.after(100, lambda: pw.sashpos(0, int(_sash)))
            pw.bind('<ButtonRelease-1>', lambda e: ClassList._sash_cache.update({'class_list_details': str(pw.sashpos(0))}) if pw.winfo_exists() else None)
            def update_view():
                """按当前选中类刷新详情窗标题与两栏文本"""
                name = tree.item(tree.selection()[0], "text"); win.title(name)
                rules = [f"文件: {p}\n{r['selector']} {{\n" + "\n".join(f"  {l.strip()}" for l in r['content'].split('\n') if l.strip()) + "\n}" 
                         for p, rs in self.style_data.get(name, {}).items() for r in rs]
                # 组装实例数据：利用 setdefault 进行分组
                gps = {}; [gps.setdefault(f, []).append(s) for f, s in self.samples_data.get(name, [])]
                samples = [f"【文件: {f}】\n" + "\n\n".join(ss) for f, ss in gps.items()]
                for t, cnt in zip(ts, ["\n\n".join(rules) or f"/* 未找到 {name} */", "\n\n".join(samples)]):
                    t.config(state="normal"); t.delete("1.0", "end"); t.insert("end", cnt); t.config(state="disabled")
            # 文本框右键复制：有选中复制选中，否则复制全部
            def txt_copy(t, sel):
                """复制详情文本: 有选中复制选中, 否则复制全文"""
                txt = t.get("sel.first", "sel.last") if sel else t.get("1.0", "end").rstrip("\n")
                if txt:
                    win.clipboard_clear(); win.clipboard_append(txt)
            dmenu = tk.Menu(win, tearoff=0)
            def on_det_right_click(event):
                """详情窗右键菜单: 复制样式名/选中/全部"""
                t = event.widget; has_sel = bool(t.tag_ranges("sel"))
                dmenu.delete(0, "end")
                dmenu.add_command(label="复制样式名", command=lambda: (win.clipboard_clear(), win.clipboard_append(win.title())))
                dmenu.add_command(label="复制选中", state="normal" if has_sel else "disabled", command=lambda: txt_copy(t, True))
                dmenu.add_command(label="复制全部", command=lambda: txt_copy(t, False))
                dmenu.post(event.x_root, event.y_root)
            [t.bind("<Button-3>", on_det_right_click) for t in ts]
            # 绑定键盘和关闭协议
            [win.bind(
                k, lambda e, r=v: [tree.selection_set(get_nxt(r)),
                                   tree.see(tree.selection()[0]), update_view()])
             for k, v in [("<Left>", 1), ("<Right>", 0)]]
            win.protocol("WM_DELETE_WINDOW", lambda: [win.destroy(), tree.focus_set() if tree.winfo_exists() else None]); update_view()
        tree.bind("<Double-1>", show_details)

        def copy_names():
            """复制选中条目的样式名到剪贴板"""
            names = [tree.item(i, "text") for i in tree.selection()]
            self.root.clipboard_clear()
            self.root.clipboard_append('\n'.join(names))
            logger.info(f"已复制 {len(names)} 个样式名到剪贴板")
            tree.focus_set()

        def copy_selected():
            """复制选中条目对应的详细CSS规则到剪贴板"""
            items = tree.selection()
            details_list = []
            for i in items:
                name = tree.item(i, "text")
                if name in self.style_data:
                    for _, rules in self.style_data[name].items():  # 将 path 改为 _，表示不读取文件路径
                        for rule in rules:
                            lines = [f"  {line.strip()}" for line in rule['content'].split('\n') if line.strip()]
                            details_list.append(f"\n{rule['selector']} {{\n" + '\n'.join(lines) + "\n}")
                else:
                    details_list.append(f"{name}\n未找到CSS定义\n")
            self.root.clipboard_clear()
            self.root.clipboard_append('\n'.join(details_list))
            logger.info(f"已复制 {len(items)} 个条目的详细样式到剪贴板")
            tree.focus_set()

        def write_selected_to_style_mem():
            """把选中条目的CSS规则追加到内存临时style"""
            items = tree.selection()
            style_lines = []
            for i in items:
                name = tree.item(i, "text")
                if name in self.style_data:
                    for _, rules in self.style_data[name].items():
                        for rule in rules:
                            lines = [line.strip() for line in rule['content'].split('\n') if line.strip()]
                            style_lines.append(f"{rule['selector']} {{\n" + '\n'.join(lines) + "\n}\n")
            if style_lines:
                self.append_temp_style_content('\n'.join(style_lines) + "\n")
                logger.info(f"已追加 {len(style_lines)} 条详细样式到内存（临时style）")  # 成功仅日志提示 不弹窗
            else:
                logger.info("选中的条目没有找到对应的CSS定义")
                messagebox.showinfo("写入", "选中的条目没有找到对应的CSS定义", parent=cw)  # 无追加才弹窗提示
            tree.focus_set()

        menu = tk.Menu(tree, tearoff=0)
        menu.add_command(label="复制选中条目样式名", command=copy_names)
        menu.add_command(label="复制选中条目详细样式", command=copy_selected)
        menu.add_command(label="临时追加到自定义style", command=write_selected_to_style_mem)
        def on_right_click(event):
            """类表右键: 选中该行后弹出菜单"""
            iid = tree.identify_row(event.y)
            if iid:
                tree.selection_add(iid)
                menu.post(event.x_root, event.y_root)
        tree.bind("<Button-3>", on_right_click)

        # 筛选功能：支持正则表达式（忽略大小写），输入非法正则时回退为普通子串匹配
        _filter_hist_id = [None]; _last_filter_q = [None]
        def do_filter(*_):
            """按筛选框正则(或色号词条)筛选类表并重标颜色"""
            keyword = filter_var.get()  # 保留首尾空格(词条空格有效) 仅纯空白视为空
            if not keyword.strip(): keyword = ""
            ct = ClassList._parse_color_term(keyword) if keyword.strip().startswith('[') else None
            regex = ct.raw if ct else keyword
            name_only = bool(ct and ct.name_only)
            try: match = (lambda s: re.search(regex, s, re.IGNORECASE)) if regex else None
            except re.error: match = lambda s: regex.lower() in s.lower()
            tree.selection_remove(tree.selection())
            for group, cls, iid in self.all_items_refs:
                tree.detach(iid)
                css_texts = [] if name_only else [rule['selector'] + rule['content'] for rules in self.style_data.get(cls, {}).values() for rule in rules]
                if not keyword or match(cls) or any(match(t) for t in css_texts):
                    tree.reattach(iid, nodes[group], "end")
            paint_class_color()  # 筛选/清空后重标颜色+排序(paint_class_color末尾调apply_sort)
            # 延迟记录筛选历史(新查询1秒后记录 与正文搜索一致)
            if keyword != _last_filter_q[0]:
                _last_filter_q[0] = keyword
                if _filter_hist_id[0] is not None:
                    try: cw.after_cancel(_filter_hist_id[0])
                    except Exception: pass
                _filter_hist_id[0] = cw.after(1000, lambda q=keyword: self._record_history(
                    q, self.style_filter_history,
                    fixed={dt for t in self.style_filter_terms if (dt := self._dropdown_term(t.strip())) is not None})) if keyword else None

        # 临时样式：单按钮始终可打开编辑窗(可手动编写内容) 窗内底部 确定=保存关闭 清空=原清空功能(有内容才执行 无内容不弹info)
        def edit_temp_style():
            """打开临时样式编辑窗(确定保存/清空编辑区/X不保存)"""
            win = tk.Toplevel(cw)
            win.title("编辑临时样式")
            win.geometry(f"400x280+{cw.winfo_x()+60}+{cw.winfo_y()+60}"); win.focus_force()
            row = ttk.Frame(win); row.pack(side="bottom", fill="x", padx=5, pady=(0, 5))  # 先pack底部按钮区 保证任意窗口尺寸下按钮可见
            frame = ttk.Frame(win)
            frame.pack(fill="both", expand=True, padx=5, pady=5)
            text = tk.Text(frame, wrap="word", font=('Consolas', 10))
            text.insert("end", self.get_temp_style_content())
            vsb = ttk.Scrollbar(frame, command=text.yview)
            text.config(yscrollcommand=vsb.set)
            vsb.pack(side="right", fill="y")
            text.pack(side="left", fill="both", expand=True)
            def on_confirm():
                """保存临时样式内容并关闭编辑窗"""
                self.set_temp_style_content(text.get("1.0", "end-1c"))
                logger.info("临时样式编辑已保存")
                win.destroy()
                tree.focus_set()
            def on_clear():
                """仅清空编辑区, 不写入暂存"""
                text.delete("1.0", "end")  # 仅清空编辑区 不写入暂存不记日志 保存由"确定"手动执行 X关闭不落盘
            ttk.Button(row, text="确定", width=6, command=on_confirm).pack(side="right")
            ttk.Button(row, text="清空", width=6, command=on_clear).pack(side="right", padx=(0, 5))
            def on_x_close():
                """关闭编辑窗且不保存"""
                win.destroy()  # 按X/标题栏关闭: 不保存直接退出 仅确定按钮才写入
                tree.focus_set()
            win.protocol("WM_DELETE_WINDOW", on_x_close)
        ttk.Button(filter_frame, text="临时样式", command=edit_temp_style, width=8).pack(side="left", padx=2, pady=2)

        # 主窗置顶延到 idle: 构建末尾立刻 lift 会强制 Windows 把全部已映射的子窗(预览/阅读/停靠)重新排序,
        # 实测单次 281ms(本进程最大的单点阻塞); 延到本拍绘制与首屏补插之后再做, 不与首帧铺排抢同一拍。
        # 没有预览窗时(刚启动主程序)本就没有窗口压在 cw 之上: lift 只是白白强制一次整窗同步重绘(实测199ms),
        # 所以只在确有预览窗时置顶
        def _lift_main(_tries=0):
            """延到idle把主窗提到最前(无预览窗时跳过, 避免整窗同步重绘)"""
            try:
                if not cw.winfo_exists(): return
                pv = getattr(self, 'preview_window', None)
                if pv is None or not pv.winfo_exists():
                    return
                cw.lift()
            except Exception:
                pass
        try: cw.after_idle(_lift_main)
        except Exception: pass
        cw.focus_force()
        tree.focus_set()

        # 在窗口关闭时清理旧的缓存目录 用于atexit没触发的情况下
        def clean_old_epub_cache():
            """清理sesame_root下超过24小时的旧缓存目录"""
            limit = time.time() - 86400
            # 清理sesame_root下修改时间超过24小时的旧目录
            count = sum(1 for p in self.sesame_root.iterdir() if p.is_dir() and p.stat().st_mtime < limit and not shutil.rmtree(p, True))
            if count > 0: logger.info(f"清理了 {count} 个过期的临时缓存目录")