"""EPUB源码的轻量阅读视图变换。

纯阅读模式: body内外源码标签全部剥离(图片标签仅保留供渲染时替换成图片, 不显示源码);
ruby拆成base+rt区间供内嵌窗口上标渲染, h1-h6记录为粗体区间。
返回显示文本、源码偏移映射、ruby窗口信息、标题粗体区间、图片位置、分隔线位置。

换行规则(与正文一致): 块级元素之间空一行, <br>只换行(续行不缩进), <hr>画一条分隔线,
源码里的排版空白(缩进/换行)按HTML规则折叠, 不会变成多余的空行。
"""

import bisect
import html
import os as _os
import re
import time as _time
from collections import namedtuple
from dataclasses import dataclass, field
from typing import Dict, List, Optional, Sequence, Tuple

_PROF = bool(_os.environ.get('RV_PROF'))  # 性能日志开关(RV_PROF=1), 进程内只读一次


# 东亚"全角"字符(汉字/假名/全角标点/全角符号): 在 CJK 字体里 advance 都是 1em,
# 同一样式下宽度相同。批量测宽就靠这个性质把 N 次 font.measure 压成个位数次。
_WIDE_RANGES = (
    (0x1100, 0x115F), (0x2E80, 0x303E), (0x3041, 0x33FF),
    (0x3400, 0x4DBF), (0x4E00, 0x9FFF), (0xA000, 0xA4CF),
    (0xAC00, 0xD7A3), (0xF900, 0xFAFF), (0xFE30, 0xFE4F),
    (0xFF00, 0xFF60), (0xFFE0, 0xFFE6), (0x20000, 0x3FFFD),
)


def _is_wide(ch: str) -> bool:
    """全角(CJK/假名/全角标点)判定: 这类字符在同一样式下宽度都是1em, 可批量按同一值填缓存。"""
    o = ord(ch)
    for lo, hi in _WIDE_RANGES:
        if lo <= o <= hi:
            return True
    return False


# 零宽度字符(控制符/换行/变体选择符/双向控制/零宽连接符等): advance 恒为 0,
# 但走一次 Tcl measure 仍要触发字体回退查找。排版里只需宽度 0, 直接填缓存, 不发 Tcl 调用。
_ZERO_W = frozenset(
    list(range(0x00, 0x09)) + list(range(0x0A, 0x20)) + [0x7F, 0xAD] +
    list(range(0x200B, 0x2010)) + list(range(0x2028, 0x202F)) +
    list(range(0x2060, 0x2065)) + list(range(0xFE00, 0xFE10)) + [0xFEFF]
)


def _is_zero_w(ch: str) -> bool:
    """零宽字符判定(控制符/换行/变体选择符等): 宽度恒为0, 直接填缓存, 不发起Tcl measure。"""
    return ord(ch) in _ZERO_W


# 西文样式预填只填可打印 ASCII: 拉丁字体缺字形的字符逐字量会触发系统字体回退查找。
# ASCII 是固定的小集合, 过滤与判断都用 C 级正则/集合运算完成, 不逐字符跑 Python 循环。
_ASCII_PRINTABLE = frozenset(chr(_i) for _i in range(0x20, 0x7F))
_NONASCII_RE = re.compile('[^\x20-\x7e]')

RubyUnit = namedtuple('RubyUnit', 'start base rt src src_end')


@dataclass
class ReaderView:
    """一章正文的解析结果: 显示文本、源码映射、注音、标题、图片与分隔线等。"""
    text: str = ''
    src_map: List[int] = field(default_factory=list)
    rubies: List[RubyUnit] = field(default_factory=list)
    headings: List[Tuple[int, int, int]] = field(default_factory=list)
    images: List[Tuple[int, str]] = field(default_factory=list)
    rules: List[int] = field(default_factory=list)
    img_inline: set = field(default_factory=set)  # 行内图(同行还有其它文字)的显示偏移
    # 字体样式区间: (start, end, 'bold'/'italic'/'bold_italic'); 标题已并入 bold
    styles: List[Tuple[int, int, str]] = field(default_factory=list)
    # 装饰区间: (start, end, 'underline'/'strike')
    deco: List[Tuple[int, int, str]] = field(default_factory=list)
    # 傍点区间(字上方标重点): (start, end)
    emph: List[Tuple[int, int]] = field(default_factory=list)


# headings: [(start, end, level)] 显示文本区间, 1<=level<=6 对应 h1-h6
# images: [(start, src)] 显示文本偏移处的图片(渲染时替换成图片, 文本里不留<img>源码)
# rules: [start] 显示文本偏移处的分隔线(渲染时替换成一条横线)

_RB_START = '\x02'
_RB_END = '\x03'
_RT_START = '\x04'
_RT_END = '\x05'
_H_CHARS = tuple(chr(0x0e + i) for i in range(6))  # h1..h6 开始标记(避开\n=\x0a)
_H_END = '\x14'
_IMG_MARK = '\x15'  # 图片占位标记(最后剥离, 不进入显示文本)
_PARA_MARK = '\x16'  # 块级元素边界(渲染成空行)
_BR_MARK = '\x17'    # <br> 硬换行(渲染成一次换行, 续行不缩进)
_HR_MARK = '\x18'    # <hr> 水平分隔线(渲染成一条线)
_SOFT_BREAK = '\x19'  # 归一化后的软换行(行首不加缩进, 输出时换成\n)
# 行内样式标记(粗体/斜体/下划线/删除线)与傍点标记: 和ruby标记一样用控制字符包住区间,
# 之后统一剥离成样式区间(显示文本里不保留)。开/闭各用不同码位, 便于配对与"未闭合"兜底。
_SO_OPEN = {'bold': '\x1a', 'italic': '\x1c', 'underline': '\x1e', 'strike': '\x07', 'emph': '\x06'}
_SO_CLOSE = {'bold': '\x1b', 'italic': '\x1d', 'underline': '\x1f', 'strike': '\x08', 'emph': '\x01'}
_SO_OPEN_BY_CH = {ch: k for k, ch in _SO_OPEN.items()}
_SO_CLOSE_BY_CH = {ch: k for k, ch in _SO_CLOSE.items()}
_SO_CHARS = frozenset(_SO_OPEN.values()) | frozenset(_SO_CLOSE.values())
_SO_SPLIT_RE = re.compile('[' + ''.join(sorted(_SO_CHARS)) + ']')
# 标题样式名: 字号随级别递减(h1最大), 都按粗体渲染
_HEADING_STYLE_NAMES = frozenset(('h1', 'h2', 'h3', 'h4', 'h5', 'h6'))
# 粗体类样式: 注音在粗体(含标题)上要跟着变粗
_BOLD_STYLE_NAMES = frozenset(('bold', 'bold_italic')) | _HEADING_STYLE_NAMES
_IMG_PH = '\uFFFC'    # 图片占位符(1个索引位)
_RULE_PH = '\uFFFD'   # 分隔线占位符(1个索引位)
# 判断"这行除了图片还有没有文字"时不算作文字的内容:
# 排版空白/全角空格/其它图片与分隔线占位/未处理的分隔线标记/行内样式标记
_LINE_BLANK_CHARS = frozenset(' \t\r\n\u3000\xa0' + _IMG_PH + _RULE_PH + _HR_MARK + ''.join(_SO_CHARS))

_TOKEN_RE = re.compile(
    r'<!--.*?-->'
    r'|\<\?.*?\?>'
    r'|<!\[CDATA\[.*?\]\]>'
    r'|<!DOCTYPE[^>]*>'
    r'|<(script|style)\b[^>]*>.*?</\1\s*>'
    r'|<[^>]*>',
    re.I | re.S,
)
_ENTITY_RE = re.compile(r'&(?:#\d+|#x[0-9a-fA-F]+|[A-Za-z][\w.-]*);')
_BODY_OPEN_RE = re.compile(r'<body\b[^>]*>', re.I)
_BODY_CLOSE_RE = re.compile(r'</body\s*>', re.I)
_TAG_HEAD_RE = re.compile(r'<\s*(/?)\s*([A-Za-z][\w:.-]*)\b')

_BLOCK_TAGS = frozenset((
    'p', 'div', 'section', 'article', 'blockquote', 'pre',
    'h1', 'h2', 'h3', 'h4', 'h5', 'h6',
    'ul', 'ol', 'li', 'dl', 'dt', 'dd',
    'table', 'thead', 'tbody', 'tfoot', 'tr', 'td', 'th',
    'figure', 'figcaption', 'details', 'summary', 'main', 'header', 'footer',
    'html', 'head', 'body',
))
_VOID_TAGS = frozenset((
    'img', 'image', 'br', 'hr', 'meta', 'link', 'input', 'source', 'area',
    'base', 'col', 'embed', 'param', 'track', 'wbr', 'path', 'use', 'circle',
    'rect', 'line', 'polygon', 'polyline', 'ellipse',
))
_KEEP_TAGS = frozenset(('img', 'image'))  # 图片标签保留(渲染时替换成图片, 不是显示源码)
_SUPPRESS_TAGS = frozenset(('rp', 'title'))  # title文本也整段剥离(头部纯阅读)
_HEADING_TAGS = frozenset(('h1', 'h2', 'h3', 'h4', 'h5', 'h6'))
# 段落级块元素: 前后各空一行(正文段落/标题/区块的排版规则)
_PARAGRAPH_TAGS = frozenset((
    'p', 'div', 'section', 'article', 'blockquote', 'pre',
    'h1', 'h2', 'h3', 'h4', 'h5', 'h6',
    'li', 'dd', 'dt', 'figure', 'figcaption', 'details', 'summary',
    'main', 'header', 'footer',
))
_KNOWN_TAGS = (_BLOCK_TAGS | _VOID_TAGS | _KEEP_TAGS | _SUPPRESS_TAGS |
               frozenset(('ruby', 'rb', 'rt', 'title', 'script', 'style')))

# 标签名自带的行内样式(HTML语义标签)
_TAG_STYLE = {'b': ('bold',), 'strong': ('bold',), 'i': ('italic',), 'em': ('italic',),
              'cite': ('italic',), 'u': ('underline',), 'ins': ('underline',),
              's': ('strike',), 'del': ('strike',), 'strike': ('strike',)}
# 傍点(字上方标重点)的常见class名: 日文EPUB多用 em-sesame/em-dot/kenten/dot
_EMPH_CLASS = frozenset(('em-sesame', 'em-dot', 'em-kenten', 'emph', 'emphasis', 'kenten',
                         'sesame', 'bouten', 'dot', 'dots', 'dotted', 'sesame-dot'))
_CLASS_ATTR_RE = re.compile(r'\bclass\s*=\s*(?:"([^"]*)"|\'([^\']*)\')', re.I)
_STYLE_ATTR_RE = re.compile(r'\bstyle\s*=\s*(?:"([^"]*)"|\'([^\']*)\')', re.I)
# 兼容模式(主程序把傍点转成 ruby + rt 挂点)识别: 注音整段只有点就是傍点, 不是真注音
_KENTEN_RT_RE = re.compile('^[・･•●\u00b7\u2022\u25cf\\s]+$')


def emph_dot_radius(linespace):
    """傍点半径: 随正文行高微调(12pt 正文行高16px -> 半径约2.2px, 直径约4px)。

    排版与绘制共用。直径约为字宽的1/4(常规傍点比例), 过大(直径7px)会盖住半个字;
    绘制端用独立字体的圆点字形(GDI 抗锯齿), 3px 以上直径都不会出方块边缘。"""
    return max(1.6, float(linespace) * 0.14)


def _class_styles(cls):
    """按 class 名推断行内样式(粗体/斜体/下划线/删除线/傍点); 样式名很自由, 只做关键字匹配。"""
    out = set()
    for tok in re.split(r'[ \t\r\n]+', (cls or '').lower().replace('_', '-')):
        if not tok:
            continue
        if tok in _EMPH_CLASS or 'sesame' in tok or 'kenten' in tok or tok.endswith('-dot'):
            out.add('emph')
        if 'bold' in tok:
            out.add('bold')
        if 'italic' in tok or 'oblique' in tok:
            out.add('italic')
        if 'underline' in tok:
            out.add('underline')
        if 'strike' in tok or 'line-through' in tok:
            out.add('strike')
    return out


def _style_attr_styles(value):
    """按内联 style 属性推断行内样式(font-weight/font-style/text-decoration)。"""
    out = set()
    low = (value or '').lower().replace(' ', '')
    if any(v in low for v in ('font-weight:bold', 'font-weight:600', 'font-weight:700',
                              'font-weight:800', 'font-weight:900', 'font-weight:bolder')):
        out.add('bold')
    if 'font-style:italic' in low or 'font-style:oblique' in low:
        out.add('italic')
    if 'underline' in low:
        out.add('underline')
    if 'line-through' in low:
        out.add('strike')
    return out


def _tag_styles(name, token):
    """标签名 + class/style 属性 -> 行内样式元组(同一样式只加一次)。"""
    styles = set(_TAG_STYLE.get(name, ()))
    m = _CLASS_ATTR_RE.search(token)
    if m:
        styles |= _class_styles(m.group(1) or m.group(2))
    m = _STYLE_ATTR_RE.search(token)
    if m:
        styles |= _style_attr_styles(m.group(1) or m.group(2))
    if 'emph' in styles:
        styles.discard('italic')  # 傍点类的 em/i 是"字上加点", 不是斜体
    return tuple(sorted(styles))


def _append(text_buf, map_buf, ch, src_pos):
    """追加一个显示字符及其对应的源码偏移。"""
    text_buf.append(ch)
    map_buf.append(src_pos)


def _append_span(text_buf, map_buf, text, src_pos):
    """逐字符追加一段文本(每个字符都映射到同一源码起点)。"""
    for ch in text:
        _append(text_buf, map_buf, ch, src_pos)


def _append_text(text_buf, map_buf, text, base, decode_entities=True):
    """文本段写入；CRLF合并为一个换行，实体解码后所有字符映射到实体起点。"""
    if '\r' not in text and ('&' not in text or not decode_entities):
        # 快路径: 无CRLF/无实体 -> 整段拷贝(逐字符循环在10万字章节上要几十毫秒)
        text_buf.append(text)
        map_buf.extend(range(base, base + len(text)))
        return
    i, n = 0, len(text)
    while i < n:
        if text[i] == '\r' and i + 1 < n and text[i + 1] == '\n':
            _append(text_buf, map_buf, '\n', base + i)
            i += 2
            continue
        if decode_entities and text[i] == '&':
            m = _ENTITY_RE.match(text, i)
            if m:
                _append_span(text_buf, map_buf, html.unescape(m.group(0)), base + i)
                i = m.end()
                continue
        _append(text_buf, map_buf, text[i], base + i)
        i += 1


def _tag_info(token):
    """解析标签token, 返回(小写标签名, 是否闭标签, 是否自闭合); 非标签返回(None, False, False)。"""
    m = _TAG_HEAD_RE.match(token)
    if not m:
        return None, False, False
    closing = bool(m.group(1))
    name = m.group(2).lower()
    selfclose = token.rstrip().endswith('/>')
    return name, closing, selfclose


def _transform(body, body_start, keep_unknown=False):
    """剥离源码标签, 产出显示文本+源码偏移映射; 图片留占位标记, ruby/标题/段落边界转成控制字符。"""
    out, out_map = [], []
    ruby_depth = 0
    rt_depth = 0
    suppress_depth = 0
    suppress_kind = None
    heading_depth = 0
    style_stack = []
    pos = 0

    def _style_open(tag, token, at):
        """给标签内容加行内样式标记(入栈, 由对应闭标签出栈)。"""
        if tag in _VOID_TAGS or token.rstrip().endswith('/>'):
            return
        styles = _tag_styles(tag, token)
        if not styles:
            return
        for st in styles:
            _append(out, out_map, _SO_OPEN[st], at)
        style_stack.append((tag, styles))

    def _style_close(tag, at):
        """按同名标签闭合最近一层样式(其内未闭合的样式一并闭合)。"""
        for k in range(len(style_stack) - 1, -1, -1):
            if style_stack[k][0] == tag:
                for (_t, _styles) in reversed(style_stack[k:]):
                    for st in _styles:
                        _append(out, out_map, _SO_CLOSE[st], at)
                del style_stack[k:]
                return

    for m in _TOKEN_RE.finditer(body):
        if m.start() > pos:
            text = body[pos:m.start()]
            if not suppress_depth:
                if ruby_depth:
                    text = text.strip()
                if text:
                    _append_text(out, out_map, text, body_start + pos)
        token = m.group(0)
        low = token.lstrip().lower()
        pos = m.end()

        if low.startswith(('<!--', '<?', '<![cdata[', '<!doctype')) or low.startswith(('<script', '<style')):
            continue

        name, closing, selfclose = _tag_info(token)
        if not name:
            if keep_unknown:
                _append_span(out, out_map, token, body_start + m.start())
            continue

        if suppress_depth:
            if closing:
                suppress_depth -= 1
                if suppress_depth == 0 and name == suppress_kind:
                    suppress_kind = None
            elif not selfclose and name not in _VOID_TAGS:
                suppress_depth += 1
            continue

        if name in _SUPPRESS_TAGS:
            if not closing:
                suppress_kind, suppress_depth = name, 1
            continue

        if name == 'rt':
            if closing:
                if rt_depth:
                    _append(out, out_map, _RT_END, body_start + m.start())
                    rt_depth -= 1
            else:
                _append(out, out_map, _RT_START, body_start + m.start())
                rt_depth += 1
            continue

        if name == 'ruby':
            if closing:
                if ruby_depth:
                    _append(out, out_map, _RB_END, body_start + m.start())
                    ruby_depth -= 1
            else:
                _append(out, out_map, _RB_START, body_start + m.start())
                ruby_depth += 1
            continue

        if name == 'rb':
            continue

        # h1-h6: 用控制字符包住内容, 后面统一提取成粗体区间(显示层按区间设样式)
        if name in _HEADING_TAGS:
            if closing:
                if heading_depth:
                    _append(out, out_map, _H_END, body_start + m.start())
                    _append(out, out_map, _PARA_MARK, body_start + m.start())
                    heading_depth -= 1
                _style_close(name, body_start + m.start())
            elif not selfclose:
                level = int(name[1])
                _style_open(name, token, body_start + m.start())
                _append(out, out_map, _PARA_MARK, body_start + m.start())
                _append(out, out_map, _H_CHARS[level - 1], body_start + m.start())
                heading_depth += 1
            continue

        if name in _KEEP_TAGS and not closing:
            # 只放1个占位标记: 阅读窗按位置替换成图片, 不显示<img>源码
            _append(out, out_map, _IMG_MARK, body_start + m.start())
            continue

        if name == 'br':
            _append(out, out_map, _BR_MARK, body_start + m.start())
            continue

        if name == 'hr':
            # 分隔线单独占一行, 前后各空一行
            _append(out, out_map, _PARA_MARK, body_start + m.start())
            _append(out, out_map, _HR_MARK, body_start + m.start())
            _append(out, out_map, _PARA_MARK, body_start + m.start())
            continue

        if name in _PARAGRAPH_TAGS:
            if closing:
                _append(out, out_map, _PARA_MARK, body_start + m.start())
                _style_close(name, body_start + m.start())
            else:
                if not selfclose:
                    _style_open(name, token, body_start + m.start())
                _append(out, out_map, _PARA_MARK, body_start + m.start())
            continue

        if name in _BLOCK_TAGS and (closing or selfclose):
            _append(out, out_map, _BR_MARK, body_start + m.start())
            if closing:
                _style_close(name, body_start + m.start())
            continue

        # 其余标签(已知的行内标签 / 未知标签): 标签本身不显示, 但 class/style 里的样式要作用到内容
        if closing:
            _style_close(name, body_start + m.start())
        else:
            _style_open(name, token, body_start + m.start())
        if keep_unknown and name not in _KNOWN_TAGS:
            _append_span(out, out_map, token, body_start + m.start())

    if pos < len(body) and not suppress_depth:
        text = body[pos:]
        if ruby_depth:
            text = text.strip()
        if text:
            _append_text(out, out_map, text, body_start + pos)
    return ''.join(out), out_map


_NORM_SPLIT_RE = re.compile('[' + _PARA_MARK + _BR_MARK + ']|[ \\t\\r\\n]+')


def _normalize_breaks(text, mapping):
    """按HTML规则折叠源码排版空白, 并归一化换行标记。

    * 块级元素边界(_PARA_MARK) -> 空行(\\n\\n), 连续边界折叠成1个空行
    * <br>(_BR_MARK) -> 软换行(_SOFT_BREAK): 只换行, 续行不缩进
    * 连续N个br(N>=2) -> N个空行(一个br就是那一行, 不与前后空白折叠)
    * 其它源码空白(空格/制表/CR/LF) -> 1个半角空格(不会变成多余的空行)

    实现: 只在"标记/空白"处停下, 普通文本整段拷贝(逐字符扫10万字要400ms+)。
    """
    out, out_map = [], []
    pos = 0
    pending = None      # None | 'space' | 'break'
    pend_src = 0
    pend_para = False
    pend_brs = 0

    def _emit_break(src):
        """把待定的块边界/<br>折算成准确的换行数(连续边界折叠、连续br各占一行)。"""
        while out and out[-1] in (' ', '\t'):
            out.pop()
            out_map.pop()
        # 块级边界=1个空行(2个换行); 边界内若还有<br>, 每个<br>再占1行(它本身就是那一行)
        # 例: 连续三个 <p><br/></p> = 3个空行(而不是被段落边界折叠成1个)
        # 行内连续br: 1个br=软换行(续行不缩进); N个br=N个空行(N>=2时每个br就是那一行)
        if pend_para:
            want = 1 + pend_brs if pend_brs else 2
        elif pend_brs > 1:
            want = pend_brs + 1
        else:
            want = max(1, pend_brs)
        have = 0
        k = len(out) - 1
        while k >= 0 and out[k] in ('\n', _SOFT_BREAK):
            have += 1
            k -= 1
        for _ in range(max(0, want - have)):
            out.append(_SOFT_BREAK if want == 1 else '\n')
            out_map.append(src)

    def _flush_pending():
        """输出待定的空白或换行(普通源码空白折叠成1个半角空格)。"""
        nonlocal pending
        if pending is None:
            return
        if pending == 'space':
            out.append(' ')
            out_map.append(pend_src)
        else:
            _emit_break(pend_src)
        pending = None

    for m in _NORM_SPLIT_RE.finditer(text):
        s = m.start()
        if s > pos:
            _flush_pending()
            out.append(text[pos:s])
            out_map.extend(mapping[pos:s])
            pos = s
        tok = m.group(0)
        if tok[0] == _PARA_MARK or tok[0] == _BR_MARK:
            if pending != 'break':
                pending, pend_para, pend_brs = 'break', False, 0
            pend_para = pend_para or _PARA_MARK in tok
            pend_brs += tok.count(_BR_MARK)
        elif pending is None:
            pending = 'space'
        pend_src = mapping[s]
        pos = m.end()
    if pos < len(text):
        _flush_pending()
        out.append(text[pos:])
        out_map.extend(mapping[pos:])
    while out and out[0] in (' ', '\t', '\n', _SOFT_BREAK):
        out.pop(0)
        out_map.pop(0)
    while out and out[-1] in (' ', '\t', '\n', _SOFT_BREAK):
        out.pop()
        out_map.pop()
    return ''.join(out), out_map


_BREAK_SPLIT_RE = re.compile('([\n' + _SOFT_BREAK + '])')


def _indent_lines(raw_text, raw_map):
    """非空行首行缩进1个全角空格(1汉字宽)；软换行的续行不缩进。
    空行个数由_normalize_breaks决定(它已经把标记折算成准确的换行数), 这里不再折叠,
    否则连续<br>/连续空段落会被压成1个空行。返回显示文本和映射。"""
    display, mapping = [], []
    tokens = _BREAK_SPLIT_RE.split(raw_text)
    cursor = 0
    for ti in range(0, len(tokens), 2):
        line = tokens[ti]
        end = cursor + len(line)
        line_map = raw_map[cursor:end]
        sep = tokens[ti + 1] if ti + 1 < len(tokens) else ''
        soft_before = ti > 0 and tokens[ti - 1] == _SOFT_BREAK
        stripped = line.lstrip(' \t\u3000')
        is_blank = not stripped
        if is_blank:
            display.append('')
        else:
            skipped = len(line) - len(stripped)
            lead = line_map[skipped] if skipped < len(line_map) else (line_map[0] if line_map else 0)
            # 独占一行的图片/分隔线、以及<br>续行都不加段首缩进
            add_indent = (not soft_before and stripped != _IMG_MARK
                          and stripped != _HR_MARK)
            display.append(('\u3000' + stripped) if add_indent else stripped)
            if add_indent: mapping.append(lead)  # 缩进字符数必须与mapping新增数一致(否则src_map整体错位)
            mapping.extend(line_map[skipped:])
        if sep:
            display.append('\n')
            if end < len(raw_map):
                mapping.append(raw_map[end])
            elif line_map:
                mapping.append(line_map[-1])
            else:
                mapping.append(raw_map[-1] if raw_map else -1)
        cursor = end + len(sep)
    return ''.join(display), mapping


_H_SPLIT_RE = re.compile('[' + ''.join(_H_CHARS) + _H_END + ']')


def _extract_headings(text, mapping, rubies):
    """去掉h1-h6标记字符, 返回 [(start, end, level)] 显示区间; 同步平移ruby显示索引。"""
    out, out_map, headings = [], [], []
    level = 0
    start = None
    outlen = 0
    deleted_positions = []
    pos = 0
    for m in _H_SPLIT_RE.finditer(text):
        s = m.start()
        if s > pos:
            chunk = text[pos:s]
            out.append(chunk)
            out_map.extend(mapping[pos:s])
            outlen += len(chunk)
            pos = s
        deleted_positions.append(s)
        if m.group(0) == _H_END:
            if start is not None and start < outlen:
                headings.append((start, outlen, level))
            start, level = None, 0
        else:
            level = _H_CHARS.index(m.group(0)) + 1
            start = outlen
        pos = s + 1
    if pos < len(text):
        chunk = text[pos:]
        out.append(chunk)
        out_map.extend(mapping[pos:])
        outlen += len(chunk)
    # ruby.start是原text偏移: 减去其前面被删掉的标记字符数
    new_rubies = [u._replace(start=u.start - bisect.bisect_left(deleted_positions, u.start))
                  for u in rubies]
    return ''.join(out), out_map, new_rubies, headings


def _extract_inline_styles(text, mapping, rubies, headings):
    """剥离行内样式标记, 返回(文本, 映射, ruby, 标题, 字体样式区间, 装饰区间, 傍点区间)。

    字体样式区间: (start, end, 'bold'/'italic'/'bold_italic')
    装饰区间:     (start, end, 'underline'/'strike')
    傍点区间:     (start, end)
    全部为剥离标记后的显示偏移; ruby/标题偏移同步平移。
    """
    if not _SO_SPLIT_RE.search(text):
        return text, mapping, rubies, headings, [], [], []
    out, out_map = [], []
    deleted = []
    stack = []
    font_ranges, deco_ranges, emph_ranges = [], [], []
    outlen = 0

    def _emit(style, start):
        """按样式种类把 [start, outlen) 记入对应区间表。"""
        if outlen <= start:
            return
        if style == 'emph':
            emph_ranges.append((start, outlen))
        elif style in ('underline', 'strike'):
            deco_ranges.append((start, outlen, style))
        else:
            font_ranges.append((start, outlen, style))

    def _close(style):
        """闭合最近一层同名样式(其内未闭合的样式一并闭合)。"""
        for k in range(len(stack) - 1, -1, -1):
            if stack[k][0] == style:
                for (_st, _start) in reversed(stack[k:]):
                    _emit(_st, _start)
                del stack[k:]
                return

    pos = 0
    for m in _SO_SPLIT_RE.finditer(text):
        s = m.start()
        if s > pos:
            chunk = text[pos:s]
            out.append(chunk)
            out_map.extend(mapping[pos:s])
            outlen += len(chunk)
        deleted.append(s)
        st_open = _SO_OPEN_BY_CH.get(m.group(0))
        if st_open is not None:
            stack.append((st_open, outlen))
        else:
            _close(_SO_CLOSE_BY_CH[m.group(0)])
        pos = s + 1
    if pos < len(text):
        chunk = text[pos:]
        out.append(chunk)
        out_map.extend(mapping[pos:])
        outlen += len(chunk)
    for (st, start) in reversed(stack):  # 未闭合的样式: 一直延到文本末尾
        _emit(st, start)

    def _shift(v):
        """原偏移 -> 去掉标记字符后的偏移。"""
        return v - bisect.bisect_left(deleted, v)

    if deleted:
        rubies = [u._replace(start=_shift(u.start)) for u in rubies]
        headings = [(_shift(a), _shift(b), lv) for (a, b, lv) in headings]
    return (''.join(out), out_map, rubies, headings,
            font_ranges, deco_ranges, emph_ranges)


def _merge_font_ranges(ranges):
    """把重叠/相邻的粗体/斜体/标题区间合并成互不重叠的字体样式区间。

    标题样式(h1-h6)自带字号与粗体: 标题内的<b>/<i>不再另算(合并结果保持标题样式)。"""
    if not ranges:
        return []
    events = []
    for (s, e, st) in ranges:
        if e > s:
            events.append((s, 1, st))
            events.append((e, -1, st))
    events.sort(key=lambda ev: (ev[0], ev[1]))
    out, active, prev = [], set(), None
    for (off, delta, st) in events:
        if prev is not None and off > prev and active:
            head = None
            for st_a in active:
                if st_a in _HEADING_STYLE_NAMES:
                    head = st_a
                    break
            if head is not None:
                name = head
            elif 'bold' in active and 'italic' in active:
                name = 'bold_italic'
            elif 'bold' in active:
                name = 'bold'
            else:
                name = 'italic'
            out.append((prev, off, name))
        if delta > 0:
            active.add(st)
        else:
            active.discard(st)
        prev = off
    return out


def _kenten_to_emph(text, mapping, rubies, headings, font_ranges, deco, emph):
    """把"注音整段只是点"的 ruby(主程序兼容模式生成的傍点)还原成普通文字 + 傍点区间。

    兼容模式给每个字挂一个 rt='・' 的 ruby: 小字号注音位画出来的点又小又浮在正文上方,
    与原生傍点(clss=em-dot 等)的圆点位置也不一致。这里统一成普通文字 + 傍点区间,
    两种来源的傍点就都由同一套圆点绘制(尺寸、行内高度完全一致)。"""
    hits = [u for u in rubies
            if u.base and u.rt and u.base.strip('\xa0 \t') and _KENTEN_RT_RE.match(u.rt)]
    if not hits:
        return text, mapping, rubies, headings, font_ranges, deco, emph
    out, out_map = [], []
    prev = 0
    pos_list = []
    converted = set()
    for u in sorted(hits, key=lambda x: x.start):
        p = int(u.start)
        if p < prev or p >= len(text) or text[p] != _IMG_PH:
            continue  # 占位符位置对不上(被前面的ruby占掉): 保持原样, 不动偏移
        out.append(text[prev:p])
        out_map.extend(mapping[prev:p])
        base = u.base
        src0 = mapping[p]
        out.append(base)
        out_map.append(src0)
        out_map.extend(src0 + k for k in range(1, len(base)))
        pos_list.append((p, len(base)))
        converted.add(id(u))
        prev = p + 1
    out.append(text[prev:])
    out_map.extend(mapping[prev:])
    new_text = ''.join(out)
    positions = [p for (p, _ln) in pos_list]
    prefix = []
    acc = 0
    for (_p, ln) in pos_list:
        acc += ln - 1
        prefix.append(acc)

    def _shift(off):
        """原偏移 -> 展开底字后的偏移(替换点之前的不动, 之后整体右移)。"""
        k = bisect.bisect_left(positions, off)
        return off + (prefix[k - 1] if k else 0)

    rubies = [u._replace(start=_shift(u.start)) for u in rubies if id(u) not in converted]
    headings = [(_shift(a), _shift(b), lv) for (a, b, lv) in headings]
    font_ranges = [(_shift(a), _shift(b), st) for (a, b, st) in font_ranges]
    deco = [(_shift(a), _shift(b), st) for (a, b, st) in deco]
    emph = [(_shift(a), _shift(b)) for (a, b) in emph]
    for (p, ln) in pos_list:
        start = _shift(p)
        emph.append((start, start + ln))
    return new_text, out_map, rubies, headings, font_ranges, deco, emph


def _extract_images(text, mapping, source, rubies, headings):
    """图片占位标记留在文本里(替换成对象替换符, 保持1个索引位), 返回 [(start, src)]。
    占位字符在渲染时被图片替换, 这样文本长度与Text索引位一致, 点击偏移换算不会错。

    同时标出"行内图"(同一行除图片外还有文字): 这类图多半是gaiji字形/脚注图标,
    渲染时按行内小字规格(1.3em), 不能按阅读窗整宽缩放。"""
    out, out_map, images = [], [], []
    pos = 0
    outlen = 0
    while True:
        s = text.find(_IMG_MARK, pos)
        if s < 0:
            break
        chunk = text[pos:s]
        if chunk:
            out.append(chunk)
            out_map.extend(mapping[pos:s])
            outlen += len(chunk)
        src_pos = mapping[s]
        tok = source[src_pos:src_pos + 4096]
        m = re.match(r'<(?:img|image)\b[^>]*>', tok, re.I)
        pm = re.search(r'(?:\bsrc|xlink:href)\s*=\s*["\']([^"\']+)["\']', m.group(0), re.I) if m else None
        src = pm.group(1).strip() if pm else ''
        if src:
            images.append((outlen, src))
            out.append(_IMG_PH)  # 对象替换符: 1个索引位, 渲染时删除并换成图片
            out_map.append(src_pos)
            outlen += 1
        pos = s + 1
    if pos < len(text):
        chunk = text[pos:]
        out.append(chunk)
        out_map.extend(mapping[pos:])
    full = ''.join(out)
    img_inline = set()
    if images:
        # 行边界只扫一遍(按图片数逐行扫在大图上会退化成 O(图数*正文长度))
        starts = [0]
        ends = []
        nl = full.find('\n')
        while nl >= 0:
            ends.append(nl)
            starts.append(nl + 1)
            nl = full.find('\n', nl + 1)
        ends.append(len(full))
        # 按行分组后逐行扫: 同一行有多张图时只扫一遍行内容(原实现按图扫整行, 是O(图数×行宽))
        per_line = {}
        for off, _src in images:
            per_line.setdefault(bisect.bisect_right(starts, off) - 1, []).append(off)
        for li, offs in per_line.items():
            for i in range(starts[li], ends[li]):
                if full[i] not in _LINE_BLANK_CHARS:  # 图片/分隔线占位符本身已在空白集合里
                    img_inline.update(offs)
                    break
    return full, out_map, rubies, headings, images, img_inline


def _extract_rules(text, mapping):
    """分隔线标记 -> 1个占位符(保持1个索引位), 返回 [显示偏移]。"""
    out, out_map, rules = [], [], []
    pos = 0
    outlen = 0
    while True:
        s = text.find(_HR_MARK, pos)
        if s < 0:
            break
        chunk = text[pos:s]
        if chunk:
            out.append(chunk)
            out_map.extend(mapping[pos:s])
            outlen += len(chunk)
        rules.append(outlen)
        out.append(_RULE_PH)
        out_map.append(mapping[s])
        outlen += 1
        pos = s + 1
    if pos < len(text):
        out.append(text[pos:])
        out_map.extend(mapping[pos:])
    return ''.join(out), out_map, rules


def _ruby_src_end(source, src):
    """`</ruby`起始偏移 → 结束标签之后的源码偏移(用于把整个ruby标签纳入选区映射)。"""
    if source:
        gt = source.find('>', src)
        if gt >= src:
            return gt + 1
    return src + 1


_RUBY_MARK_RE = re.compile('[' + _RB_START + _RB_END + _RT_START + _RT_END + ']')


def _rt_space_ok(prev, nxt):
    """注音里的空格只保留在拉丁文/数字之间(如 High-speed rail),
    假名/汉字之间的源码缩进、全角空格一律丢弃(ruby本身不支持用空格分隔)。"""
    return prev.isascii() and nxt.isascii()


def _extract_rubies(text, mapping, source=''):
    """去掉ruby标记; 每个base+rt配对单独生成窗口(支持一个ruby里多组rt)。

    base的四种形态:
      * 文字: 占1个显示位(注音窗口锚在这个占位符上); rt为空时注音位留白, 底字照常显示
      * 图片: 图片标记留在文本里正常渲染(保住gaiji字形), 注音跟在图片后面按自身宽度占位
      * 空白占位(如&#160;): 原样保留为base, rt挂在这段空白上方
      * 空: 只画注音(小字), 盒子宽度按注音宽度占位

    只在注音标记处停下, 注音外的正文整段拷贝(逐字符扫10万字要几十毫秒)。
    """
    if _RB_START not in text and _RT_START not in text \
            and _RT_END not in text and _RB_END not in text:
        return text, mapping, []  # 无注音: 原样返回
    out, out_map, rubies = [], [], []
    outlen = 0
    in_ruby = False
    base_buf = []
    base_map = []
    rt_buf = []
    rt_mode = False
    rt_pend_space = False
    ruby_src = 0
    group_idx = []
    pos = 0

    def _flush_text(chunk, map_slice):
        """把一段文本及其映射追加到输出(空段直接跳过)。"""
        nonlocal outlen
        if not chunk:
            return
        out.append(chunk)
        out_map.extend(map_slice)
        outlen += len(chunk)

    for m in _RUBY_MARK_RE.finditer(text):
        s = m.start()
        if s > pos:
            chunk = text[pos:s]
            if in_ruby:
                if rt_mode:
                    # rt内的空白: 只保留拉丁文/数字之间的空格(High-speed rail),
                    # 源码缩进/换行/全角空格都不属于注音内容, 保留会把base撑宽导致内嵌窗口渲染异常
                    for ch in chunk:
                        if ch in _SO_CHARS:
                            continue  # 行内样式标记不进入注音文本
                        if ch.isspace():
                            rt_pend_space = True
                            continue
                        if rt_pend_space:
                            if rt_buf and _rt_space_ok(rt_buf[-1], ch):
                                rt_buf.append(' ')
                            rt_pend_space = False
                        rt_buf.append(ch)
                else:
                    # base只丢排版空白(空格/制表/全角空格); &#160;占位符要留下(它本身就是占位)
                    for k, ch in enumerate(chunk):
                        if ch in _SO_CHARS:
                            continue  # 行内样式标记不进入底字文本
                        if ch.isspace() and ch != '\xa0':
                            continue
                        base_buf.append(ch)
                        base_map.append(mapping[pos + k])
            else:
                _flush_text(chunk, mapping[pos:s])
            pos = s
        ch = m.group(0)
        src = mapping[s]
        if ch == _RB_START:
            in_ruby, base_buf, base_map, rt_buf, rt_mode = True, [], [], [], False
            ruby_src = src
            group_idx = []
        elif ch == _RT_START:
            rt_mode, rt_buf, rt_pend_space = True, [], False
        elif ch == _RT_END:
            rt_text = ''.join(rt_buf)
            b = ''.join(base_buf)
            if base_buf and _IMG_MARK not in b:
                # 底字是文字: 注音窗口挂在底字占位符上
                # rt为空也要生成注音单元(注音位留白): 与"空白占位底字"一样渲染,
                # 否则 <ruby>底<rt></rt></ruby> 会退化成普通文字(丢注音位/丢选中范围)
                rubies.append(RubyUnit(outlen, b, rt_text, ruby_src, ruby_src + 1))
                group_idx.append(len(rubies) - 1)
                # 注音占 1 个显示位(和图片一样用占位符):
                # 若把底字整个删掉, 注音的锚点会和它后面那个字撞在同一个偏移上 ->
                # 点注音/选注音都会落到后一个字上(看着就是"选区和跳转对不上")
                out.append(_IMG_PH)
                # 占位符映射到底字自己的源码位置(而不是ruby起点): src_map必须单调递增,
                # 否则源码区间→显示区间的二分查找会错位(选区和跳转就"对不上")
                out_map.append(base_map[0])
                outlen += 1
            elif rt_text:
                # base是图片, 或只有注音没有base(或base只有排版空白):
                # 图片按正常图片盒留在文本里(保住gaiji字形), 注音跟在它后面按自身宽度占位
                _flush_text(b, base_map)
                rubies.append(RubyUnit(outlen, '', rt_text, ruby_src, ruby_src + 1))
                group_idx.append(len(rubies) - 1)
                out.append(_IMG_PH)
                # 图片底字/无底字时前面的图已映射到更靠后的源码位置: 取rt结束位置保证src_map单调
                out_map.append(max(src, out_map[-1]) if out_map else src)
                outlen += 1
            elif base_buf:  # 空rt: base原样输出
                _flush_text(b, base_map)
            base_buf, base_map, rt_buf, rt_mode, rt_pend_space = [], [], [], False, False
        else:  # _RB_END
            if base_buf:  # 没有rt的裸base: 原样输出(按真实源码位置映射, 图片才能找到自己的src)
                _flush_text(''.join(base_buf), base_map)
            if group_idx:
                end = _ruby_src_end(source, src)
                for i in group_idx:
                    rubies[i] = rubies[i]._replace(src_end=end)
            in_ruby, base_buf, base_map, rt_buf, rt_mode, group_idx = False, [], [], [], False, []
        pos = s + 1
    if pos < len(text):
        chunk = text[pos:]
        if in_ruby:  # 未闭合: 剩余内容原样输出
            if base_buf:
                _flush_text(''.join(base_buf), base_map)
            _flush_text(chunk, mapping[pos:])
        else:
            _flush_text(chunk, mapping[pos:])
    return ''.join(out), out_map, rubies


def build_reader_view(source):
    """生成阅读模式显示文本；src_map[i]为display[i]对应的源码偏移。"""
    if not source:
        return ReaderView('', [], [], [], [])

    m_open = _BODY_OPEN_RE.search(source)
    parts = []

    if not m_open:
        parts.append(_transform(source, 0, keep_unknown=False))
    else:
        # 纯阅读: body外(含head/头部)也全部剥离, 不再保留未知标签
        parts.append(_transform(source[:m_open.end()], 0, keep_unknown=False))
        m_close = _BODY_CLOSE_RE.search(source, m_open.end())
        body_end = m_close.start() if m_close else len(source)
        parts.append(_transform(source[m_open.end():body_end], m_open.end(), keep_unknown=False))
        if m_close:
            parts.append(_transform(source[body_end:], body_end, keep_unknown=False))

    raw = ''.join(t for t, _ in parts)
    raw_map = [p for _, m in parts for p in m]
    raw, raw_map = _normalize_breaks(raw, raw_map)
    text, src_map = _indent_lines(raw, raw_map)
    text, src_map, rubies = _extract_rubies(text, src_map, source)
    text, src_map, rubies, headings = _extract_headings(text, src_map, rubies)
    text, src_map, rubies, headings, font_ranges, deco, emph = _extract_inline_styles(
        text, src_map, rubies, headings)
    # 兼容模式傍点(rt 只有点)还原成普通文字 + 傍点区间: 与原生傍点共用同一套圆点渲染
    text, src_map, rubies, headings, font_ranges, deco, emph = _kenten_to_emph(
        text, src_map, rubies, headings, font_ranges, deco, emph)
    # 标题按级别用 h1-h6 样式(字号递减、均粗体): 与<b>/<strong>等区间合并成不重叠的样式区间
    styles = _merge_font_ranges(font_ranges + [(a, b, 'h%d' % lv) for (a, b, lv) in headings])
    text, src_map, rubies, headings, images, img_inline = _extract_images(text, src_map, source, rubies, headings)
    text, src_map, rules = _extract_rules(text, src_map)
    return ReaderView(text, src_map, rubies, headings, images, rules, img_inline,
                      styles=styles, deco=deco, emph=emph)


# =============================================================================
# 阅读窗排版引擎(纯 Python, 不依赖 Tk)
# 把"显示文本 + 注音单元 + 图片占位 + 标题区间"排成行盒, 并提供命中测试/选区矩形。
# 由 class_list.py 的 Canvas 阅读区调用。
#
# 性能要点:
#   * 单趟扫描: 切 token -> 套样式 -> 断行 -> 同段文本合并成一个 cell
#     (旧实现一字一个 cell: 2.6 万字的章节会产生 2.6 万个对象)
#   * 度量缓存: (样式, 片段) 只测一次; 改宽度只重算断行, 不重新测字
#   * 注音/图片是原子盒, 不会被行尾劈开
# =============================================================================

EPS = 0.5
NL = chr(10)

# 行首禁则: 这些字符不应出现在行首, 破行时宁可让本行轻微溢出
_NO_START = set("、。，．,.!?！？：；:;)]}）〕】》」』〉”’々〻…―ー～%‰℃")
# 行尾禁则: 这些字符不应留在行尾
_NO_END = set("([{（〔【《「『〈“‘")
# 西文词尾可并入词块的 ASCII 标点(不含已是 KIND_WORD 的 "'-_"): 并进去后按拉丁字体量宽/绘制,
# 否则 'Hello, World!' 的逗号/叹号会退回中文字体(半角8px), 西文词距被撑开
_ASCII_PUNCT = frozenset(chr(i) for i in range(0x21, 0x7f)
                         if not chr(i).isalnum() and chr(i) not in "'-_")


# 字符分类码: 0=换行 1=空白 2=西文词 3=其它(逐字排)
KIND_BR, KIND_SPACE, KIND_WORD, KIND_CHAR = 0, 1, 2, 3
_KIND_CACHE: Dict[str, int] = {}
_KIND_FILL = (b'\x00', b'\x01', b'\x02')
# 特殊段(换行/空白/西文词)连续命中; [^\S\n] 与 ch.isspace() and ch != '\n' 等价,
# [0-9A-Za-z'-_] 与 ch.isascii() and (ch.isalnum() or ch in "'-_") 等价, 已全码位验证。
_RE_KIND = re.compile(r"\n+|[^\S\n]+|[0-9A-Za-z'\-_]+")
# 纯ASCII文本走 bytes.translate(全C层, 比逐字分类快两个数量级)
_KIND_ASCII_TBL = bytes(
    (KIND_BR if i == 10 else KIND_SPACE if chr(i).isspace()
     else KIND_WORD if (chr(i).isalnum() or chr(i) in "'-_") else KIND_CHAR)
    for i in range(128)) + bytes([KIND_CHAR]) * 128


def _kind_seq(text):
    """整段文本一次分类成 0=换行/1=空白/2=西文词/3=其它 的码表。

    排版热循环里直接按下标取值, 省掉逐字函数调用(原先每字1~2次调用)。
    三种填法按文本构成自动选, 各自取最快的:
      纯ASCII        -> bytes.translate(C层)
      西文/空白稀疏  -> 正则只填特殊段(日文/中文正文走这里, C层扫描)
      西文/空白密集  -> 逐字查缓存填 bytearray(混排/半英文走这里)
    """
    if text.isascii():
        return text.encode('ascii').translate(_KIND_ASCII_TBL)
    n = len(text)
    out = bytearray(b'\x03') * n
    if n >= 1024 and len(text[:1024].encode('ascii', 'ignore')) * 3 <= 1024:
        for m in _RE_KIND.finditer(text):
            s, e = m.span()
            c0 = text[s]
            if c0 == NL:
                code = KIND_BR
            elif c0.isascii() and (c0.isalnum() or c0 in "'-_"):
                code = KIND_WORD
            else:
                code = KIND_SPACE
            out[s:e] = _KIND_FILL[code] * (e - s)
        return out
    cache = _KIND_CACHE
    i = 0
    for ch in text:
        c = cache.get(ch)
        if c is None:
            if ch == NL:
                c = KIND_BR
            elif ch.isspace():
                c = KIND_SPACE
            elif ch.isascii() and (ch.isalnum() or ch in "'-_"):
                c = KIND_WORD
            else:
                c = KIND_CHAR
            cache[ch] = c
        out[i] = c
        i += 1
    return out


class StyleMetrics:
    """一种样式(正文/粗体/注音)的度量。

    宽度缓存挂在度量对象上(而不是排版引擎上): 引擎会随阅读窗重建, 缓存放这里才能跨窗口复用。
    冷启动逐字量宽是排版的主要成本(Windows Tk 单次 font measure 约0.2ms, 一万字章节约1000个
    唯一字符 -> 200ms+), 复用到第二次开窗就几乎免费。
    """

    __slots__ = ('measure', 'ascent', 'descent', 'linespace', 'char_w', 'str_w', 'tk_w',
                 'wide_ok', 'wide_w')

    def __init__(self, measure, ascent, descent, linespace):
        """保存度量函数与行高参数, 并初始化字符/字符串宽度缓存。"""
        self.measure = measure
        self.ascent = ascent
        self.descent = descent
        self.linespace = linespace
        self.char_w: Dict[str, float] = {}   # 单字 -> 宽度(热循环直接查)
        self.str_w: Dict[str, float] = {}    # 多字串 -> 宽度(词/注音)
        self.tk_w: set = set()               # 真正走过一次 Tcl measure 的字符(字体回退缓存已焐热)
        self.wide_ok = None                  # None=未复核 / True=全角等宽(wide_w) / False=比例字体
        self.wide_w = 0.0


@dataclass
class InlineBox:
    """插在文本流里的原子盒(注音或图片)。"""

    kind: str
    offset: int
    span: int
    width: float = 0.0
    payload: dict = field(default_factory=dict)
    base_text: str = ''
    base_width: float = 0.0
    rt_text: str = ''
    rt_width: float = 0.0
    rt_height: float = 0.0
    height: float = 0.0


@dataclass
class Cell:
    """行内的一个绘制单元: 一段同样式文本, 或一个原子盒。"""

    kind: str
    x: float = 0.0
    width: float = 0.0
    start: int = 0
    end: int = 0
    style: str = ''
    text: str = ''
    box: Optional[InlineBox] = None
    top: float = 0.0
    bottom: float = 0.0
    rt_baseline: float = 0.0
    _xs: Optional[List[float]] = field(default=None, repr=False, compare=False)


@dataclass
class Line:
    """排版后的一行: 行高、基线、显示偏移区间与行内绘制单元。"""
    index: int = 0
    y_top: float = 0.0
    baseline: float = 0.0
    height: float = 0.0
    cells: List[Cell] = field(default_factory=list)
    start: int = 0
    end: int = 0
    emph_y: float = -1.0    # 傍点圆心 y(负数=本行没有傍点), 排版时与注音带同高算好, 绘制端直接用
    emph_r: float = 0.0     # 傍点半径(与排版预留的带宽同源, 绘制端不另算)


def _push_rect(out, rect):
    """把矩形并入列表: 同行且水平相邻的矩形合并成一条(少画 item, 选区更干净)。"""
    if out:
        px, py, pw, ph = out[-1]
        x, y, w, h = rect
        if abs(py - y) < 0.6 and abs(ph - h) < 0.6 and abs((px + pw) - x) < 0.6:
            out[-1] = (px, py, pw + w, ph)
            return
    out.append(rect)


def disp_to_src_span(src_map, span, rubies=None):
    """显示偏移区间 -> 源码偏移区间。

    src_map: 显示偏移 -> 源码偏移(与 build_reader_view 的 src_map 同义)
    rubies: [{'start': 显示偏移, 'src': 源码起, 'src_end': 源码止}]
             命中注音时把区间扩展到整段 ruby 源码(否则选不中注音区)
    """
    if not span or not src_map:
        return None
    n = len(src_map)
    s = src_map[min(max(span[0], 0), n - 1)]
    e = src_map[min(max(span[1] - 1, 0), n - 1)] + 1
    for u in rubies or ():
        if u['start'] >= span[0] and u['start'] < span[1]:
            s = min(s, u['src'])
            e = max(e, u['src_end'])
    return (s, e) if e > s else None


def src_to_disp_span(src_map, span, rubies=None):
    """源码偏移区间 -> 显示偏移区间(与 disp_to_src_span 互逆)。"""
    if not span or not src_map:
        return None
    n = len(src_map)
    s = min(bisect.bisect_left(src_map, span[0]), n - 1)
    e = min(bisect.bisect_left(src_map, span[1]), n)  # 末尾字符的源码区间可能越过最后一个映射值: 上限取n
    for u in rubies or ():
        if u['src'] < span[1] and u['src_end'] > span[0]:
            s = min(s, u['start'])
            e = max(e, u['start'] + 1)
    return (s, e) if e > s else None


class Layout:
    """一次排版的结果(不可变几何 + 可查询结构)。"""

    def __init__(self, lines: List[Line], width: float, default_style: str,
                 pad_x: float = 0.0):
        """保存行盒与几何参数, 预计算各行y_top供二分查找。"""
        self.lines = lines
        self.width = width
        self.default_style = default_style
        self.pad_x = float(pad_x)
        self.total_height = (lines[-1].y_top + lines[-1].height) if lines else 0.0
        self._tops = [ln.y_top for ln in lines]
        self._char_xs_fn = None
        self._page_cache = None  # (页高, 页首y表): 同页高重复查页复用, 免整篇重扫

    def line_index_at_y(self, y: float) -> int:
        """按画布y坐标二分定位所在行(越界钳到首行/末行)。"""
        if not self.lines:
            return -1
        if y <= 0:
            return 0
        i = bisect.bisect_right(self._tops, y) - 1
        if i < 0:
            i = 0
        if i >= len(self.lines):
            i = len(self.lines) - 1
        return i

    def line_of_offset(self, offset: int) -> int:
        """按显示偏移二分定位所在行(空行也占一个区间)。"""
        if not self.lines:
            return -1
        lo, hi = 0, len(self.lines) - 1
        ans = 0
        while lo <= hi:
            mid = (lo + hi) // 2
            ln = self.lines[mid]
            if offset < ln.start:
                hi = mid - 1
            elif offset >= ln.end and mid < len(self.lines) - 1:
                lo = mid + 1
            else:
                ans = mid
                break
        return ans

    def visible_range(self, top: float, bottom: float) -> Tuple[int, int]:
        """返回覆盖[top,bottom]可见范围的行下标区间(上下各留1行余量)。"""
        if not self.lines:
            return (0, -1)
        a = self.line_index_at_y(top)
        b = self.line_index_at_y(bottom)
        return (max(0, a - 1), min(len(self.lines) - 1, b + 1))

    def offset_at(self, x: float, y: float) -> int:
        """画布坐标 -> 显示偏移。"""
        if not self.lines:
            return 0
        li = self.line_index_at_y(y)
        ln = self.lines[li]
        best = ln.start
        for cell in ln.cells:
            if x < cell.x:
                return best
            if x <= cell.x + cell.width:
                if cell.kind == 'text':
                    return self._offset_in_text(cell, x)
                return cell.start
            best = cell.end
        return best

    def _xs_of(self, cell: Cell) -> List[float]:
        """取cell内每个字符边界的x坐标(首次访问时按需计算并缓存到cell上)。"""
        if cell._xs is None and self._char_xs_fn is not None:
            self._char_xs_fn(cell)
        return cell._xs or []

    def _offset_in_text(self, cell: Cell, x: float) -> int:
        """在一段文本cell内按x二分定位字符偏移。"""
        xs = self._xs_of(cell)
        if len(xs) < 2:
            return cell.start
        i = bisect.bisect_right(xs, x) - 1
        if i < 0:
            i = 0
        if i > len(xs) - 2:
            i = len(xs) - 2
        return cell.start + i

    def cell_at(self, x: float, y: float) -> Optional[Cell]:
        """返回(x,y)命中的cell(行内按x顺序查找, 超出末尾取最后一个)。"""
        if not self.lines:
            return None
        ln = self.lines[self.line_index_at_y(y)]
        for cell in ln.cells:
            if x <= cell.x + cell.width:
                return cell
        return ln.cells[-1] if ln.cells else None

    def rects_for_range(self, start: int, end: int) -> List[Tuple[float, float, float, float]]:
        """显示偏移区间 -> 选区矩形列表 (x, y, w, h)。同行相邻的矩形会合并。"""
        out = []
        if end <= start or not self.lines:
            return out
        # 从选区起点所在行开始扫(之前的行必然不含选区), 越过选区末尾即停(拖选时只扫可见范围)
        for li in range(self.line_of_offset(start), len(self.lines)):
            ln = self.lines[li]
            if ln.start > end:
                break
            if ln.end < start:
                continue
            if not ln.cells:
                # 空行: 没有 cell 可量, 画一小段游标(选区起点也能看见)
                if start <= ln.start < end:
                    h = ln.height or 1.0
                    _push_rect(out, (self.pad_x, ln.y_top, 3.0, h))
                continue
            for cell in ln.cells:
                if cell.kind == 'text':
                    s = max(start, cell.start)
                    e = min(end, cell.end)
                    if e <= s:
                        continue
                    x0 = self._x_of_offset_in_cell(cell, s)
                    x1 = self._x_of_offset_in_cell(cell, e)
                    if x1 - x0 < 0.5:
                        x1 = x0 + 1.0
                    _push_rect(out, (x0, cell.top, x1 - x0, cell.bottom - cell.top))
                else:
                    b = cell.box
                    if b is None:
                        continue
                    if b.kind == 'ruby':
                        if start <= cell.start <= end:
                            _push_rect(out, (cell.x, cell.top, cell.width,
                                             cell.bottom - cell.top))
                    else:
                        if cell.start < end and cell.start + 1 > start:
                            _push_rect(out, (cell.x, cell.top, cell.width,
                                             cell.bottom - cell.top))
        return out

    def _x_of_offset_in_cell(self, cell: Cell, offset: int) -> float:
        """取cell内指定偏移的x坐标(越界钳到两端)。"""
        xs = self._xs_of(cell)
        if len(xs) < 2:
            return cell.x
        i = max(0, min(offset - cell.start, len(xs) - 1))
        return xs[i]

    def _page_pad(self, height: float, pad: float = 0.0) -> float:
        """页边距: 页首上方与页底下方各留 pad(不超过页高 1/4)。"""
        return max(0.0, min(float(pad or 0.0), height / 4.0))

    def _paginate(self, height: float, pad: float = 0.0):
        """切页核心: 返回 [(行首下标, 行尾下标(不含))]。每页只放整行, 页首页底各留 pad。"""
        if height <= 1 or not self.lines:
            return []
        pad = self._page_pad(height, pad)
        limit_h = max(1.0, height - 2.0 * pad)   # 页首上方 pad + 页底下方 pad
        cache = getattr(self, '_page_cache', None)
        if cache is not None and cache[0] == (height, pad):
            return cache[1]
        ranges = []
        n = len(self.lines)
        i = 0
        while i < n:
            base = self.lines[i].y_top
            limit = base + limit_h    # 页底行必须整体落在页底 pad 以内
            j = i + 1
            # 后续行整行装得下才并入本页; 至少放一行(单行高于一页时独占一页, 不卡死循环)
            while j < n and (self.lines[j].y_top + self.lines[j].height) <= limit:
                j += 1
            ranges.append((i, j))
            i = j
        self._page_cache = ((height, pad), ranges)
        return ranges

    def page_line_ranges(self, height: float, pad: float = 0.0):
        """各页的行下标区间(页模式只绘制当前页的行, 下一页首行不会露进上一页视口)。"""
        return self._paginate(height, pad)

    def page_tops(self, height: float, pad: float = 0.0) -> List[float]:
        """按行顶切页, 返回每页的滚动位置(= 页首行顶上方 pad)。

        每页只放整行(行盒/注音/傍点带完整); 页首上方与页底下方各留 pad:
        页底留白避免字形 descent overhang 贴视口底被裁断, 页首留白避免
        ascent/注音/傍点带(甚至字墨上缘)贴视口顶被裁断。"""
        p = self._page_pad(height, pad)
        return [max(0.0, self.lines[r[0]].y_top - p) for r in self._paginate(height, pad)]

    def page_of_y(self, y: float, height: float, pad: float = 0.0) -> int:
        """按画布y坐标定位所在页(按行下标归属, 与 page_tops 的滚动位置同口径)。"""
        if not self.lines:
            return 0
        ranges = self._paginate(height, pad)
        if not ranges:
            return 0
        li = self.line_index_at_y(float(y))
        p = bisect.bisect_right([r[0] for r in ranges], li) - 1
        return max(0, min(len(ranges) - 1, p))

    def offset_y(self, offset: int) -> float:
        """返回指定显示偏移所在行的顶部y。"""
        if not self.lines:
            return 0.0
        return self.lines[self.line_of_offset(offset)].y_top


class LayoutEngine:
    """把 (文本, 原子盒, 样式区间) 排成行盒。"""

    def __init__(self, styles: Dict[str, StyleMetrics],
                 latin: Optional[Dict[str, str]] = None):
        """保存样式度量表; 宽度缓存挂在样式度量上, 可跨引擎/窗口复用。
        latin: 样式名 -> 西文样式名映射, 西文词块改用独立拉丁字体的度量量宽(空表=不区分)。"""
        self.styles = styles
        self.latin = dict(latin or {})
        # 西文样式名集合: 判断"当前run是否西文"(拉丁字体的词间空格只有中文半角空格的一半宽,
        # 8px 的间隔会把 'Hello World' 撑成两个词的间距)
        self._latin_names = frozenset(self.latin.values())
        # 西文样式 -> 还没填字宽的 ASCII 字符(空集=不用再预填); 只减不增, 已缓存的字符
        # 由 measure() 顺带填进来时留着也无妨, 下一块相交时会一并清掉
        self._latin_pend: Dict[str, set] = {}
        self._kind_cache = (None, None)  # (文本, 分类码表): 同一文本重排(拖宽/换字号)免去重扫

    def measure(self, style: str, text: str) -> float:
        """量取(样式, 文本)宽度: 单字查缓存, 多字在字符宽度齐全时直接求和, 否则整串measure并缓存。"""
        if not text:
            return 0.0
        st = self.styles[style]
        if len(text) == 1:
            w = st.char_w.get(text)
            if w is None:
                # 零宽字符不量: Tcl measure 会触发字体回退查找
                w = st.char_w[text] = 0.0 if _is_zero_w(text) else float(st.measure(text))
                st.tk_w.add(text)
            return w
        # 多字符串: Tk 的 font.measure 按逐字 advance 相加(不做 kerning), 字符宽度都已预填时
        # 直接求和即可, 省掉整串 Tcl 调用(注音底字/注音串里常有主字体缺失的字)。
        w = st.str_w.get(text)
        if w is not None:
            return w
        cw = st.char_w
        total = 0.0
        for ch in text:
            w = cw.get(ch)
            if w is None:
                break
            total += w
        else:
            # 求和结果也存进串缓存: 西文词块会随正文反复出现, 存一次后整词只需一次字典查找
            if len(st.str_w) > 40000:
                st.str_w.clear()
            st.str_w[text] = total
            return total
        w = float(st.measure(text))
        if len(st.str_w) > 40000:   # 长文档累积过多串时整体丢弃, 避免无界增长
            st.str_w.clear()
        st.str_w[text] = w
        return w

    # ---- 批量测宽: 把"逐字 N 次 Tcl measure"压到个位数次 ----
    # Tcl 调用受 CPU/GIL 竞争影响, 多字符串 measure 还会逐字做字体回退(fallback)查找。
    # CJK 字体里全角字符通常等宽, 按一个代表值批量填, 只对少量窄字符(数字/西文/符号)逐字量;
    # 再用第二个全角字符复核, 万一字体对全角字符不等宽(比例字体)就保守逐字量。
    # 复核只做一次(度量对象与字体一一对应, 字体不变则结论不变), 避免每轮排版重复真量缺字字符。
    def prewarm_chars(self, style: str, chars) -> None:
        """同步预填样式字符宽度缓存(消费迭代版, 不还事件循环)。"""
        for _ in self.prewarm_chars_iter(style, chars):
            pass

    def prewarm_chars_iter(self, style: str, chars):
        """同 prewarm_chars, 但每次 Tcl measure 之后 yield 一次让调用方还事件循环。
        主字体缺字的字符首次要走系统字体回退查找, 拆开后单轮只付一次 measure 的代价。"""
        st = self.styles[style]
        cw = st.char_w
        todo = []
        seen = set()
        for c in chars:
            if c in cw or c in seen:
                continue
            seen.add(c)
            todo.append(c)
        if not todo:
            return
        # 单趟分类(原三趟推导式各扫一遍todo, 且判定函数被重复调用)
        zero, wide, narrow = [], [], []
        for c in todo:
            if _is_zero_w(c):
                zero.append(c)
            elif _is_wide(c):
                wide.append(c)
            else:
                narrow.append(c)
        for c in zero:                 # 零宽字符: 宽度 0, 不花一次 Tcl 调用
            cw[c] = 0.0
        if wide:
            if st.wide_ok:
                w0 = st.wide_w         # 已确认全角等宽: 一个 Tcl 调用都不用
                for c in wide:
                    cw[c] = w0
            elif st.wide_ok is None:
                # 代表字符取"文本里出现最多的全角字": 主字体必然收录, measure 只有微秒级。
                # 若直接用文本里第一个全角字, 可能是主字体缺字的生僻字, 触发字体回退查找
                if len(wide) > 1:
                    _cnt = {}
                    for c in chars:
                        _cnt[c] = _cnt.get(c, 0) + 1
                    wide.sort(key=lambda c: -_cnt.get(c, 0))
                w0 = float(st.measure(wide[0]))
                yield None
                equal = True
                if len(wide) > 1:
                    equal = abs(float(st.measure(wide[1])) - w0) <= 0.5
                    yield None
                if equal:
                    st.wide_ok = True; st.wide_w = w0
                    for c in wide:            # 全角字符等宽: 整批按主宽填
                        cw[c] = w0
                else:
                    st.wide_ok = False
                    cw[wide[0]] = w0
                    for c in wide[1:]:        # 比例字体: 保守逐字量
                        cw[c] = float(st.measure(c))
                        yield None
            else:                      # 比例字体: 保守逐字量
                for c in wide:
                    cw[c] = float(st.measure(c))
                    yield None
        # 窄字符(数字/西文/符号): emoji/生僻符号首次要走系统字体回退查找, 所以按 8ms 预算
        # 分块 yield: 便宜时整批一次过(不额外付事件循环往返), 贵时一次回调只付几个字
        _pn = _PROF
        _tn = _time.perf_counter() if _pn else 0
        _b0 = _time.perf_counter()
        for c in narrow:
            _t1 = _time.perf_counter()
            cw[c] = float(st.measure(c))
            if _pn:
                _d = _time.perf_counter() - _t1
                if _d > 0.002:
                    print('[rv]   slow narrow %r %.1fms U+%04X' % (c, _d * 1e3, ord(c)))
            if (_time.perf_counter() - _b0) >= 0.008:
                yield None
                _b0 = _time.perf_counter()   # 让出期间的耗时不算进下一块预算
        if _pn:
            print('[rv] prewarm narrow=%d %.0fms wide=%d' % (
                len(narrow), (_time.perf_counter() - _tn) * 1e3, len(wide)))

    def warm_tk_iter(self, style: str, chars):
        """绘制前把一串字符整串真量一次, 只为焐热系统字体回退缓存(按字体族+字号全局共享, 与 Font 实例无关)。

        prewarm_chars_iter 用"全角等宽"批量填 char_w, 省掉了逐字 Tcl 调用, 但 Tk 的回退缓存
        也就没焐热: Canvas create_text 首次遇到该字符仍要当场查一次系统回退。
        这里补上这次真量 —— 必须整串一次 measure, 不能逐字: 每次 measure 都是一趟 Tcl 往返,
        整串一次内部逐字累加 advance, 回退查找一趟做完, 绘制时只剩字形缓存命中。
        宽度沿用 char_w 里的批量估计值, 不改成真量值, 避免同一行里字符宽度前后不一致。"""
        st = self.styles[style]
        tk_w = st.tk_w
        todo = [c for c in chars if c not in tk_w]
        if not todo:
            return
        # 分段真量: 段大小按上一段耗时自适应, 段间 yield 让出事件循环,
        # 既避免单次阻塞过长, 又不过度拆分热字符
        _t = _time.perf_counter
        i = 0
        size = 6
        while i < len(todo):
            piece = todo[i:i + size]
            tk_w.update(piece)
            t0 = _t()
            st.measure(''.join(piece))
            d = _t() - t0
            i += len(piece)
            if d > 0.012 and size > 2:
                size = 2
            elif d < 0.004 and size < 16:
                size += 2
            yield None

    def prewarm_latin_iter(self, style: str, text: str):
        """预填西文样式的 ASCII 字符宽度(字宽齐全后整串 measure 直接求和, 不再逐词走 Tcl)。

        只量可打印 ASCII: 拉丁字体缺字形的都是其它字符, 逐字量要触发系统字体回退查找(单字 20~90ms)。
        排版每块都会调一次, 所以"这块还有没有没量过的字符"用 C 级正则+集合运算判断:
        逐字符跑 Python 循环扫 1400 字, 热排版一轮几十块就要白花十几毫秒。"""
        if not self.latin:
            return
        st_name = self.latin.get(style, style)
        if st_name == style or st_name not in self.styles:
            return
        pend = self._latin_pend.get(st_name)
        if pend is None:
            # 样式度量跨窗口共享, char_w 里可能已有别的文本量过的字符, 这里只补差集
            pend = self._latin_pend[st_name] = set(_ASCII_PRINTABLE) - self.styles[st_name].char_w.keys()
        if not pend:
            return
        chunk = _NONASCII_RE.sub('', text)
        if not chunk:
            return
        todo = pend & set(chunk)
        if not todo:
            return
        pend -= todo   # 先摘掉: 生成器中途被丢弃也不会重复量(剩下的字符 measure() 会逐个补上)
        for _ in self.prewarm_chars_iter(st_name, todo):
            yield

    def layout_iter(self, text: str, boxes: Sequence[InlineBox] = (),
                    style_ranges: Sequence[Tuple[int, int, str]] = (),
                    width: float = 600.0, default_style: str = 'base',
                    rt_style: str = 'rt', ruby_gap: float = 1.0,
                    pad_x: float = 0.0, pad_y: float = 0.0,
                    line_spacing: float = 1.0,
                    emph_ranges: Sequence[Tuple[int, int]] = ()):
        """分块排版生成器: 每排一块yield一次当前行盒, 调用方可边排边显示(窗口先出, 内容再补); 纯计算, 不碰Tk。

        emph_ranges: 傍点区间 [(start, end)]; 傍点像ruby注音一样单独占一条行顶带宽, 不压上一行。"""
        boxes = list(boxes)
        box_map = {b.offset: b for b in boxes}
        box_offsets = sorted(box_map)
        ranges = sorted(style_ranges, key=lambda r: r[0])

        base = self.styles[default_style]
        ascent = float(base.ascent)
        descent = float(base.descent)
        linespace = float(base.linespace)
        spacing = float(line_spacing or 1.0)
        if spacing < 0.8:
            spacing = 0.8
        elif spacing > 3.0:
            spacing = 3.0

        limit = max(1.0, float(width) - pad_x)
        lines: List[Line] = []
        cells: List[Cell] = []
        x = pad_x
        y = pad_y
        last_char = ''

        # 傍点区间按偏移打点成标记表: 收行时按cell区间查一次, 有傍点的行在行顶多留一条带宽
        n = len(text)
        emph_flags = None
        if emph_ranges:
            emph_flags = bytearray(n)
            for (_a, _b) in emph_ranges:
                _a = max(0, int(_a))
                _b = min(n, int(_b))
                if _b > _a:
                    emph_flags[_a:_b] = b'\x01' * (_b - _a)

        run_parts: List[str] = []
        run_start = 0
        run_style = default_style
        run_w = 0.0

        ri = 0

        def _style_at(off):
            """返回偏移off处的样式名(ri指针单调前进, 不回头扫描; 未知样式退回正文样式)。"""
            nonlocal ri
            while ri < len(ranges) and ranges[ri][1] <= off:
                ri += 1
            if ri < len(ranges) and ranges[ri][0] <= off:
                st = ranges[ri][2]
                return st if st in self.styles else default_style
            return default_style

        def _range_end(off):
            """返回当前样式区间的结束偏移(当前位置不在区间内时返回None)。"""
            if ri < len(ranges) and ranges[ri][0] <= off:
                return ranges[ri][1]
            return None

        def flush_run():
            """把累积的同样式文本run合并成一个text cell。"""
            nonlocal run_parts, run_start, run_style, run_w
            if not run_parts:
                return
            txt = ''.join(run_parts)
            cells.append(Cell(kind='text', x=x - run_w, width=run_w,
                              start=run_start, end=run_start + len(txt),
                              style=run_style, text=txt))
            run_parts = []
            run_w = 0.0

        def flush_line(blank_at=None):
            """收掉当前行: 有cell就成行, 空行按blank_at记一个可点击偏移。"""
            nonlocal cells, x, y, run_w
            flush_run()
            if not cells:
                # 空行(<p><br/></p> / 段落间的空行): 也要占一行高, 否则两段会粘在一起
                if blank_at is None:
                    return
                y = self._finish_line(lines, [], len(lines), y, ascent, descent,
                                      linespace, ruby_gap, spacing, blank_at)
                x = pad_x
                run_w = 0.0
                return
            y = self._finish_line(lines, cells, len(lines), y, ascent, descent,
                                  linespace, ruby_gap, spacing,
                                  emph_flags=emph_flags)
            cells = []
            x = pad_x
            run_w = 0.0

        i = 0
        # 逐字分类码(热循环按下标取值, 不走函数调用); 同一文本重排(拖宽/换字号)直接复用码表
        if self._kind_cache[0] is text:
            kinds = self._kind_cache[1]
        else:
            kinds = _kind_seq(text)
            self._kind_cache = (text, kinds)
        bi = 0
        nb = len(box_offsets)
        _yield_at = 0
        _prof = _PROF
        _noresume = _os.environ.get('RV_NORESUME')  # 进程内固定: 不再在逐字循环里查环境变量
        _tp = {'measure': 0.0, 'n': 0}
        _t_start = _time.perf_counter() if _prof else 0
        # 让出节拍按耗时预算而非固定字数: 冷启动(字体回退查找未缓存)时单字 ~1ms,
        # 1200 字一块会一次占住主线程上百ms; 缓存热了之后同样的字数几乎不耗时,
        # 按时间切块才能做到"冷时小块、热时大块", 主线程单次占用稳定在 8ms 量级
        _chunk_t = _time.perf_counter()
        _resumed = [True]   # 让出后恢复: 预算计时必须从恢复点重算
        def _yield_due(pos):
            """判断是否该让出事件循环: 按8ms时间预算或1200字上限切块(不足12字不读时钟)。"""
            nonlocal _yield_at, _chunk_t
            span = pos - _yield_at
            if _resumed[0] and not _noresume:
                # 上一块让出后事件循环里的耗时(其它 after/idle 回调)不能算进本块预算,
                # 否则恢复后 12 字就再次超预算, 每块只排 12 字, 全文补排退化上百倍
                _resumed[0] = False
                _yield_at = pos
                _chunk_t = _time.perf_counter()
                return False
            # 冷字符首次 measure 可达 10ms+/字: 下限压到 12 字, 让单块最坏也只剩几十 ms;
            # 热缓存时 12 字几乎不耗时, 由 8ms 预算/1200 字上限决定块大小
            if span >= 12:
                now = _time.perf_counter()
                if span >= 1200 or (now - _chunk_t) >= 0.008:
                    _yield_at = pos
                    _chunk_t = now
                    _resumed[0] = True
                    return True
            return False
        # 首块量宽预填充: 只覆盖第一屏范围, 让窗口尽快出内容; 后续块在 yield 后接力
        # 每测一个字就 yield: 冷字符(主字体缺字)单次回退查找 20~90ms, 攒在一次回调里会卡住主线程
        _tw = _time.perf_counter() if _prof else 0
        _wc = [0]
        for _ in self.prewarm_chars_iter(default_style, text[:1400]):
            _wc[0] += 1
            yield lines
        if _prof:
            print('[rv] prewarm1 yields=%d %.0fms wide_ok=%s' % (
                _wc[0], (_time.perf_counter() - _tw) * 1e3,
                self.styles[default_style].wide_ok))
        # 标题/粗体等非正文样式命中率不走 default 的缓存: 按样式区间把该样式的字符也批量填掉
        for (_hs, _he, _st) in ranges:
            if _st != default_style and _st in self.styles:
                for _ in self.prewarm_chars_iter(_st, text[_hs:_he]):
                    yield lines
        # 注音底字/注音串也要预填: 注音字符多半不在正文里(rt 尤其), 不预填则每个注音盒
        # 都要走一次整串 Tcl measure(含字体回退查找, 单次 10ms+); 全角字符批量填只花个位数次调用
        if boxes:
            _base = [b.base_text for b in boxes if b.kind == 'ruby' and b.base_text]
            _rt = [b.rt_text for b in boxes if b.kind == 'ruby' and b.rt_text]
            if _base:
                for _ in self.prewarm_chars_iter(default_style, ''.join(_base)):
                    yield lines
            if _rt:
                for _ in self.prewarm_chars_iter(rt_style, ''.join(_rt)):
                    yield lines
        latin_on = bool(self.latin)
        while i < n:
            while bi < nb and box_offsets[bi] < i:
                bi += 1
            if bi < nb and box_offsets[bi] == i:
                b = box_map[i]
                flush_run()
                if b.kind == 'hr':
                    # 分隔线独占一行: 先收掉本行, 再按可用宽度铺满
                    if cells:
                        flush_line()
                    b.width = max(1.0, limit - pad_x)
                # 注音底字的量宽要用"该偏移处的字体样式"(标题/粗体里的注音底字按粗体量),
                # 否则绘制时底字变粗、版面仍按常规字宽排, 会出现字符重叠
                w = self._box_width(b, _style_at(i), rt_style)
                if cells and x + w > limit + EPS:
                    flush_line()
                cell = Cell(kind='box', x=x, width=w, start=b.offset,
                            end=b.offset + b.span, box=b, style=_style_at(i))
                cells.append(cell)
                x += w
                i += b.span
                bi += 1
                continue

            k = kinds[i]
            if k == KIND_BR:
                flush_run()
                if cells:
                    cells.append(Cell(kind='text', x=x, width=0.0,
                                      start=i, end=i + 1,
                                      style=default_style, text=''))
                    flush_line()
                else:
                    flush_line(blank_at=i)   # 空行: 记一个偏移, 让点击/选区能落在这一行
                i += 1
                last_char = ''
                continue

            if k == KIND_WORD:
                j = i
                while j < n and kinds[j] == KIND_WORD:
                    if bi < nb and box_offsets[bi] == j:
                        break
                    j += 1
                if latin_on:
                    # 词尾 ASCII 标点并进同一个词块: 标点随词块按拉丁字体量宽(全 C 层查表, 每词几次)
                    while j < n and text[j] in _ASCII_PUNCT:
                        if bi < nb and box_offsets[bi] == j:
                            break
                        j += 1
            elif k == KIND_SPACE:
                j = i
                while j < n and kinds[j] == KIND_SPACE:
                    if bi < nb and box_offsets[bi] == j:
                        break
                    j += 1
            else:
                # 连续CJK字符合成一段: 逐字排, 但样式解析/宽度取值按段做一次
                j = i + 1
                while j < n and kinds[j] == KIND_CHAR:
                    if bi < nb and box_offsets[bi] == j:
                        break
                    j += 1

            pos = i
            while pos < j:
                st = _style_at(pos)
                nxt = j
                re_ = _range_end(pos)
                if re_ is not None and re_ < nxt:
                    nxt = re_
                if k == KIND_CHAR:
                    st_m = self.styles[st]
                    cw = st_m.char_w   # 宽度缓存挂在样式度量上: 跨引擎复用
                    p = pos
                    while p < nxt:
                        piece = text[p]
                        w = cw.get(piece)
                        if w is None:
                            if _prof:
                                _tm0 = _time.perf_counter()
                                w = float(st_m.measure(piece))
                                _tp['measure'] += _time.perf_counter() - _tm0
                                _tp['n'] += 1
                            else:
                                w = float(st_m.measure(piece))
                            cw[piece] = w
                        if (cells or run_parts) and x + w > limit + EPS:
                            if piece not in _NO_START and last_char not in _NO_END:
                                flush_run()
                                flush_line()
                        if run_parts and run_style != st:
                            flush_run()
                        if not run_parts:
                            run_start = p
                            run_style = st
                        run_parts.append(piece)
                        run_w += w
                        x += w
                        last_char = piece
                        p += 1
                        if _yield_due(p):
                            # 长段CJK(整段是一个连续字符run)里也要让出: 否则首块等于整段,
                            # 冷启动一次量完整段所有唯一字符才出首帧, 故先让出事件循环显形
                            if _prof:
                                print('[rv] yield(cjk) at %d/%d elapsed=%.0fms measure=%d/%.0fms' % (
                                    p, n, (_time.perf_counter() - _t_start) * 1e3,
                                    _tp['n'], _tp['measure'] * 1e3))
                            yield lines
                            for _ in self.prewarm_chars_iter(st, text[p:p + 1400]):
                                yield lines
                            for _ in self.prewarm_latin_iter(st, text[p:p + 1400]):
                                yield lines
                    pos = nxt
                    continue
                piece = text[pos:nxt]
                if not piece:
                    break
                # 西文词块(ASCII 连续字母数字)换用独立的拉丁字体度量: 中文字体的拉丁字形多为
                # 半角等宽(宋体 12pt 下 i/l 与 W 同为 8px), 混排既不好看也浪费宽度
                if k == KIND_WORD and latin_on:
                    st = self.latin.get(st, st)
                elif k == KIND_SPACE and run_parts and run_style in self._latin_names:
                    # 西文词之间的空格沿用西文样式: 宋体半角空格 8px, Cambria 词间空格 4px,
                    # 混排时用 8px 会把 "Hello World" 拆成两个词的观感
                    st = run_style
                w = self.measure(st, piece)
                if (cells or run_parts) and x + w > limit + EPS:
                    if not piece.strip():
                        # 空格不另起一行: 留在本行末尾, 然后换行
                        flush_run()
                        cells.append(Cell(kind='text', x=x, width=w, start=pos,
                                          end=pos + len(piece), style=st, text=piece))
                        x += w
                        flush_line()
                        pos = nxt
                        continue
                    if piece[0] not in _NO_START and last_char not in _NO_END:
                        flush_run()
                        flush_line()
                if run_parts and run_style != st:
                    flush_run()
                if not run_parts:
                    run_start = pos
                    run_style = st
                run_parts.append(piece)
                run_w += w
                x += w
                last_char = piece[-1]
                pos = nxt
            i = j
            if _yield_due(i):   # 一块约一屏: 冷启动首块越快, 阅读窗越早可见
                if _prof:
                    print('[rv] yield at %d/%d elapsed=%.0fms measure=%d/%.0fms' % (
                        i, n, (_time.perf_counter() - _t_start) * 1e3, _tp['n'], _tp['measure'] * 1e3))
                yield lines
                for _ in self.prewarm_chars_iter(default_style, text[i:i + 1400]):
                    yield lines
                for _ in self.prewarm_latin_iter(default_style, text[i:i + 1400]):
                    yield lines

        flush_line()
        yield lines

    def layout(self, text: str, boxes: Sequence[InlineBox] = (),
               style_ranges: Sequence[Tuple[int, int, str]] = (),
               width: float = 600.0, default_style: str = 'base',
               rt_style: str = 'rt', ruby_gap: float = 1.0,
               pad_x: float = 0.0, pad_y: float = 0.0,
               line_spacing: float = 1.0,
               emph_ranges: Sequence[Tuple[int, int]] = ()) -> Layout:
        """一次性排完全文并合成Layout(内部消费layout_iter, 不还事件循环)。"""
        lines = []
        for lines in self.layout_iter(text, boxes, style_ranges, width,
                                      default_style, rt_style, ruby_gap, pad_x, pad_y,
                                      line_spacing, emph_ranges):
            pass
        return self.merge(lines, width, default_style, pad_x)

    def merge(self, lines: List[Line], width: float, default_style: str = 'base',
              pad_x: float = 0.0) -> Layout:
        """把(分块)排版得到的行盒合成Layout, 并挂上字符x坐标计算器。"""
        lay = Layout(lines, width, default_style, pad_x)
        lay._char_xs_fn = self._char_positions
        return lay

    def _char_positions(self, cell: Cell) -> List[float]:
        """计算并缓存cell内每个字符边界的x坐标(按字符宽度比例缩放到cell宽度)。"""
        if cell._xs is not None:
            return cell._xs
        widths = [self.measure(cell.style, ch) for ch in cell.text]
        total = sum(widths)
        xs = [cell.x]
        if total > 0:
            k = cell.width / total
            for w in widths:
                xs.append(xs[-1] + w * k)
        else:
            xs = [cell.x] * (len(widths) + 1)
        cell._xs = xs
        return xs

    def _box_width(self, b: InlineBox, default_style: str, rt_style: str) -> float:
        """取原子盒(注音/图片)宽度: 首次计算后缓存到盒子上(重排换字体时由调用方清空)。"""
        if default_style not in self.styles:
            default_style = 'base'
        # 底字是粗体(含标题)时注音也画粗体, 量宽必须同字体, 否则注音会超出盒宽
        if default_style in _BOLD_STYLE_NAMES and 'rt_bold' in self.styles:
            rt_style = 'rt_bold'
        if rt_style not in self.styles:
            rt_style = 'rt' if 'rt' in self.styles else 'base'
        if b.width:
            return b.width
        if b.kind == 'ruby':
            b.base_width = b.base_width or self.measure(default_style, b.base_text)
            b.rt_width = b.rt_width or self.measure(rt_style, b.rt_text)
            # 空rt(注音留白): 不占注音行高, 底字照常显示
            b.rt_height = (b.rt_height or float(self.styles[rt_style].linespace)) if b.rt_text else 0.0
            b.width = max(b.base_width, b.rt_width)
        return b.width

    def _finish_line(self, lines: List[Line], cells: List[Cell], index: int,
                     y: float, ascent: float, descent: float, linespace: float,
                     ruby_gap: float, spacing: float = 1.0,
                     blank_at: Optional[int] = None,
                     emph_flags=None) -> float:
        """收尾一行: 定基线/行高/注音上浮空间, 写入Line并返回下一行的y(行距对半分到行上下)。

        标题行(h1-h6)按标题样式自己的字号抬升基线, 行高随字号走;
        傍点行像ruby注音一样在内容顶上再留一条带宽, 圆点不会压到上一行或注音。"""
        # 行内有更大的字号(标题)时, 基线/行高按最大字号的样式算: 正文行不受影响
        # 西文变体(latin*)不参与: 拉丁字体(如 Segoe UI)的行高比中文正文字体高 3~5px,
        # 若按它算, 同一段里凡有英文的行都会突然变高, 行距参差; 西文按正文基线对齐,
        # 字面高度接近, 行框沿用正文即可
        for cell in cells:
            if cell.style and cell.style.startswith('latin'):
                continue
            m = self.styles.get(cell.style) if cell.style else None
            if m is None:
                continue
            if m.ascent > ascent:
                ascent = float(m.ascent)
            if m.descent > descent:
                descent = float(m.descent)
            if m.linespace > linespace:
                linespace = float(m.linespace)
        extra_gap = max(0.0, linespace * spacing - linespace)
        half_gap = extra_gap / 2.0
        extra_top = half_gap
        extra_bottom = half_gap
        for cell in cells:
            if (cell.kind == 'box' and cell.box is not None
                    and cell.box.kind == 'ruby'
                    and cell.box.rt_text):
                need = cell.box.rt_height + ruby_gap
                if need > extra_top:
                    extra_top = need
        baseline = y + extra_top + ascent
        # 行内图/插图盒可能比正文行高: 统一按"图底对齐行底(基线+下伸)"摆放。
        # 先用最高一张算出整行需要的下移量, 一次性挪baseline, 同行的多张图底边才能齐平;
        # 逐个cell边算边挪baseline, 连续的gaiji字形图会依次下沉排成阶梯。
        top_shift = 0.0
        for cell in cells:
            if cell.kind != 'box':
                continue
            b = cell.box
            if b is None or b.kind == 'ruby' or b.height <= 0:
                continue
            over = (y + extra_top) - (baseline + descent - b.height)
            if over > top_shift:
                top_shift = over
        if top_shift > 0.0:
            baseline += top_shift
            extra_top += top_shift
        bottom_edge = baseline + descent
        for cell in cells:
            if cell.kind == 'text':
                cell.top = baseline - ascent
                cell.bottom = baseline + descent
                cell._xs = None
                continue
            b = cell.box
            if b is None:
                continue
            if b.kind == 'ruby':
                if not b.rt_text:
                    # 空rt(注音位留白): 只显示底字, 不额外抬高行高
                    cell.rt_baseline = baseline
                    cell.top = baseline - ascent
                    cell.bottom = baseline + descent
                else:
                    # 有注音就挂在底字上方(没有底字的纯注音也一样挂上去, 与空白占位底字同款渲染)
                    rt_top = baseline - ascent - ruby_gap - b.rt_height
                    cell.rt_baseline = rt_top + self._rt_ascent(b)
                    cell.top = rt_top
                    cell.bottom = baseline + descent
            else:
                cell.top = bottom_edge - b.height
                cell.bottom = bottom_edge
        # 傍点定位: 无注音的行贴字面顶部(圆点下缘与字顶留1px), 不再整条注音带空悬在字上方;
        # 有注音的行仍落在注音带中心(与注音同层, 不压注音)。行顶按需留出这段高度。
        emph_y = -1.0
        emph_r = 0.0
        if emph_flags is not None:
            has_emph = False
            for cell in cells:
                if emph_flags.find(b'\x01', cell.start, cell.end) >= 0:
                    has_emph = True
                    break
            if has_emph:
                emph_r = emph_dot_radius(linespace)
                has_ruby = any(c.kind == 'box' and c.box is not None
                               and c.box.kind == 'ruby' and c.box.rt_text
                               for c in cells)
                if has_ruby:
                    rt_ls = float(self.styles.get('rt', self.styles['base']).linespace)
                    # 文本顶(基线-ascent)往上要留够 注音间隔 + 半个注音带 + 半径 + 1px 余量
                    need = y + ruby_gap + rt_ls / 2.0 + emph_r + 1.0
                    dot_off = ruby_gap + rt_ls / 2.0
                else:
                    # 圆点占 2r 高, 上面留 1px 与上一行行底隔开
                    need = y + emph_r * 2.0 + 2.0
                    dot_off = emph_r + 1.0
                cur = baseline - ascent
                if cur < need:
                    shift = need - cur
                    baseline += shift
                    extra_top += shift
                    for c in cells:
                        c.top += shift
                        c.bottom += shift
                        if c.kind == 'box':
                            c.rt_baseline += shift
                emph_y = baseline - ascent - dot_off
        height = extra_top + linespace + extra_bottom
        if cells:
            start = cells[0].start
            end = cells[-1].end
        else:
            start = int(blank_at or 0)
            end = start + 1
        lines.append(Line(index=index, y_top=y, baseline=baseline, height=height,
                          cells=list(cells), start=start, end=end,
                          emph_y=emph_y, emph_r=emph_r))
        return y + height

    def _rt_ascent(self, b: InlineBox) -> float:
        """取注音样式的ascent(注音盒按它定位注音基线)。"""
        return float(self.styles.get('rt', self.styles['base']).ascent)