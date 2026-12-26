import atexit
import os
import re
import sys
import copy
import zipfile
import tempfile
import time
import subprocess
import shutil
from pathlib import Path
from urllib.parse import unquote
import configparser

# 多线程并发导入
import threading
import multiprocessing
import concurrent.futures

import psutil
import tkinter as tk
from tkinter import filedialog, messagebox, ttk
from tkinterdnd2 import DND_FILES, TkinterDnD
from bs4 import BeautifulSoup, NavigableString # bs4需要lxml库 会优先自动使用
from loguru import logger

from Image import icon_base64
from tooltip import ToolTip
from epub_ncx_generator import EpubNCXGenerator
from regex_manager import RegexManager, AutoScrollbar
from class_list import ClassList, _safe_destroy

# ===================================================================== #
# 多进程工作函数 (提取到模块层级，脱离GUI依赖，实现纯数据流转)

def mp_fmt(soup):
    """格式化 BeautifulSoup 对象为 HTML 字符串"""
    from bs4.formatter import HTMLFormatter, EntitySubstitution
    sub_func = getattr(EntitySubstitution, 'substitute_xml', 
                       getattr(EntitySubstitution, 'substitute_xml_entities', None))
    return soup.decode(formatter=HTMLFormatter(entity_substitution=lambda s: 
        sub_func(s).replace('\u00A0', '&#160;')))

def mp_process_ruby(soup):
    """Ruby标签规格化处理 合并连续的ruby标理"""
    ruby_tags, i = soup.find_all('ruby'), 0
    while i < len(ruby_tags) - 1:
        c, n = ruby_tags[i], ruby_tags[i + 1]
        # 检查两个ruby标签是否相邻
        s = c.next_sibling
        while s and (not getattr(s, 'name', None)) and not s.strip(): s = s.next_sibling
        if s is n:
            [c.append(x) for x in list(n.contents)]  # 合并两个ruby标签
            n.decompose()
            ruby_tags.pop(i + 1)  #  性能优化：更新本地列表
        else: i += 1
    for ruby_tag in ruby_tags:  # 遍历所有ruby标签
        rt_tags = ruby_tag.find_all('rt')
        if rt_tags and rt_tags[0].get_text(strip=True).startswith('・'):continue  # 跳过rt标签后以・开头则跳过的ruby
        img_tags = ruby_tag.find_all('img')  # 查找ruby内所有img标签
        merged_content = ''.join(t for t in [rt.get_text(strip=True) for rt in rt_tags] if t)  # 合并 <rt> 标签 忽略所有的嵌套标签
        for rt in rt_tags: rt.extract()  # 删除残留的原rt标签
        for rb in ruby_tag.find_all('rb'): rb.unwrap() # 删除全部rb标签
        if img_tags:  # ruby内含图片的处理
            for child in list(ruby_tag.contents):  # 遍历ruby内所有子节点
                if getattr(child, 'name', None) != 'rt':  # 除rt标签内容
                    ruby_tag.insert_before(child.extract() if hasattr(child, 'extract') else child)  # 搬到ruby前面
            new_ruby = soup.new_tag('ruby')  # 创建新ruby标签
            new_ruby.string = '\u00A0'  # 空占位符 预防空标签不显示内容
            rt = soup.new_tag('rt')  # 创建新rt标签
            rt.string = merged_content if merged_content else '\u00A0'  # rt内容或空占位
            new_ruby.append(rt)  # 添加rt到ruby
            ruby_tag.replace_with(new_ruby)  # 用新ruby替换原ruby
        else:  # 正常ruby标签处理
            original_content = ruby_tag.get_text().replace('\n', '')  # 获取原内容并去除换行
            new_ruby = soup.new_tag('ruby')  # 创建新ruby标签
            new_ruby.string = original_content  # 设置ruby正文
            rt = soup.new_tag('rt')  # 创建新rt标签
            rt.string = merged_content  # 设置rt内容
            new_ruby.append(rt)  # 添加rt到ruby
            ruby_tag.replace_with(new_ruby)  # 用新ruby替换原ruby

def mp_modify_html(soup, class_names):
    """傍点转Ruby"""
    classes = [c.strip() for c in class_names.split('|') if c.strip()]
    for class_name in classes:
        # 使用 soup.select 替代 re 匹配，更准确且快
        for span in soup.select(f'span[class~="{class_name}"], em[class~="{class_name}"]'): 
            # 获取纯文本，防止 span 内部有其他标签导致 .string 为空
            text_content = span.get_text() 
            if text_content:
                ruby = soup.new_tag('ruby')
                for char in text_content:
                    ruby.append(soup.new_string(char))
                    rt_tag = soup.new_tag('rt')
                    rt_tag.append(soup.new_string("・"))
                    ruby.append(rt_tag)
                span.replace_with(ruby)

def mp_rewrite_tags(soup, dom_rules):
    """DOM标签结构改写(unwrap拆包/rename改名/decompose删除)"""
    if not dom_rules:  # 未配置DOM条目零开销直返
        return
    # 预处理规则: (compiled, (action, tag, keep_attrs), 是否匹配完整开标签) 避免循环内重复判定
    rules = [(rx, act, p.startswith('<')) for rx, act, p in dom_rules]
    has_full = any(f for _, _, f in rules)  # '<'开头=匹配完整开标签串
    has_cls = any(not f for _, _, f in rules)  # 否则仅匹配class属性
    skip_names = frozenset(('html', 'head', 'body'))  # 文档骨架保护
    counts = {}
    for tag in soup.find_all(True):  # 单次全量快照: 后续decompose/unwrap不影响本轮迭代
        if tag.name in skip_names or tag.parent is None:
            continue  # 骨架标签 / 已随祖先decompose销毁(守卫O(1)跳过 不做无效正则搜索)
        # 匹配串懒构建: 仅存在对应规则组才构建 且每标签每介质只构建一次供全部规则复用
        hay_full = hay_cls = None
        if has_full:
            parts = []
            for k, v in tag.attrs.items():  # 重建完整开标签串: list属性展开空格串 空list退化布尔属性写法
                if isinstance(v, list):
                    v = ' '.join(v) if v else None
                parts.append(f'{k}="{v}"' if v else k)
            hay_full = f"<{tag.name}{' ' + ' '.join(parts) if parts else ''}>"
        if has_cls:
            hay_cls = ' '.join(tag.get('class', []))
        for rx, act, is_full in rules:
            hay = hay_full if is_full else hay_cls
            if hay is None or not rx.search(hay):
                continue
            action, new_name, keep_attrs, inject = act
            if action == 'decompose':  # 连内容整块删除 其子树由快照parent守卫自然跳过
                tag.decompose()
            elif action == 'rename':  # O(1)改名 配对闭包由bs4同步 默认丢属性 @保留 [属性段]注入同名覆盖
                tag.name = new_name
                if not keep_attrs:
                    tag.attrs.clear()
                if inject:
                    tag.attrs.update(inject)
            else:  # unwrap: 删开标签+自动删配对闭包 内容原位上提
                tag.unwrap()
            counts[action] = counts.get(action, 0) + 1
            break  # 命中即断: 单标签单轮仅首个命中动作生效(动作后对象已消费/匹配串已过期)
    #if counts: logger.debug(f"DOM标签结构改写: {counts}")

def mp_post_process_images(soup):
    """
    图片标签多看交互规格化
    合并处理div和p标签处理逻辑 改成遍历所有img标签
    删除img标签内style 如果没有alt则填充空白alt 排除span标签跟class=gaiji的标签
    """
    for img in soup.find_all('img'):
        if 'gaiji' in img.get('class', []): continue
        parent = img.parent
        # 快照遍历时外层可能已被替换: 父节点已脱离文档树就跳过 避免replace_with抛"not part of a tree"
        if parent is None or parent.parent is None: continue
        if parent.name in ('div', 'p'): # 仅当父标签是div或p时才考虑规格化，且排除span标签跟class=gaiji的标签
            if all(
                c is img or  # 必须身份比较: bs4的Tag.__eq__按HTML串比较, 3个相同img标签分在一个P标签内会被误判成同一个
                (getattr(c, 'name', None) == 'br') or
                (isinstance(c, str) and not c.strip())
                for c in parent.contents
            ):
                img.attrs.pop('style', None)
                img['alt'] = img.get('alt', '')
                new_div = soup.new_tag('div', attrs={'class': 'illus duokan-image-single'})
                img.extract()
                new_div.append(img)
                if parent.parent is not None: parent.replace_with(new_div)
    # 处理 svg 和 ops:switch
    for tag in soup.find_all(['svg', 'ops:switch']):
        if tag.parent is None: continue
        if tag.name == 'svg' and tag.find_parent(lambda t: getattr(t, 'name', None) == 'ops:switch'): continue
        if tag.name == 'svg' or (tag.name == 'ops:switch' and tag.find('svg')):
            image_tag = tag.find('image')
            if image_tag:
                href = image_tag.get('xlink:href') or image_tag.get('{http://www.w3.org/1999/xlink}href')
                if href:
                    new_div = soup.new_tag('div', attrs={'class': 'illus duokan-image-single'})
                    new_img = soup.new_tag('img', src=href, alt='')
                    new_div.append(new_img)
                    # 如果是 ops:switch 标签，直接替换整个标签
                    if tag.name == 'ops:switch':
                        tag.replace_with(new_div)
                    else:  # 如果是 svg，替换 svg
                        tag.replace_with(new_div)

def mp_process_blank_lines(soup, remove_blank, limit_blank, remove_head_blank=False):
    """全局空行清理与连续空行限制、首部空行清理"""
    def is_blank_tag(tag):
        # 判定空行的条件:1.<br>标签 2.<p>无文本且仅含<br>或空白 3.<div>无文本且子节点仅为br跟空白p标签
        if tag.name == 'br': return True
        if tag.name == 'p':
            children = [c for c in tag.children if isinstance(c, (str, type(tag)))]
            if len(children) == 1 and getattr(children[0], 'name', None) == 'br': return True
            if not tag.get_text(strip=True) and all((getattr(c, 'name', None) == 'br' or (isinstance(c, str) and not c.strip())) for c in tag.contents): return True
            return False
        if tag.name == 'div':
            for c in tag.contents:
                if isinstance(c, str) and c.strip(): return False
                if hasattr(c, 'name'):
                    if c.name == 'br': continue
                    if c.name == 'p' and is_blank_tag(c): continue
                    return False
            return True
        return False
    def flatten_nodes(parent):
        for node in parent.children:
            if isinstance(node, str):
                if not node.strip(): continue
                yield node
            elif node.name in ['br', 'p', 'div']:
                if node.name == 'div': yield from flatten_nodes(node)
                else: yield node
            else: yield node

    body = soup.body if soup.body else soup
    all_nodes = list(flatten_nodes(body))  # DOM树扁平化采样
    if not all_nodes: return
    to_delete_ids = set() # 存放需要删除节点的内存地址
    cursor = 0
    # 1. 计算清理首部空行 通过游标快速定位第一个实质内容
    if remove_head_blank:
        for node in all_nodes:
            if hasattr(node, 'name') and is_blank_tag(node):
                to_delete_ids.add(id(node))
                cursor += 1
            else: break # 遇到第一个非空行节点停止
    # 2.计算连续空行的删除与限制
    if remove_blank != '-' or limit_blank != '-':
        del_limit = (int(remove_blank) if remove_blank != '-' else 0, 
                     int(limit_blank) if limit_blank != '-' else float('inf'))
        group = []
        # 接受连续空行列表，按照删除数量和限制数量标记需要删除的节点
        def process_group(target_group):
            d, l = del_limit
            for idx, g_node in enumerate(target_group):
                if idx < d or idx >= (d + l): to_delete_ids.add(id(g_node))
        # 遍历剩余节点，按照连续空行分组，处理每组内的删除与限制逻辑
        for node in all_nodes[cursor:]:
            if hasattr(node, 'name') and is_blank_tag(node):
                group.append(node)
            elif group:
                process_group(group); group.clear()
        if group: process_group(group) # 收尾最后一组
    # 3. 统一执行物理删除
    for node in all_nodes:
        if id(node) in to_delete_ids: node.decompose()

def mp_normalize_xhtml_header(soup, lang_val, rel_css):
    """xhtml规格化头部信息与CSS重建"""
    html = soup.find('html') or soup.append(soup.new_tag('html')) or soup.find('html')
    # 规格化 HTML 属性
    html.attrs = {'xmlns': "http://www.w3.org/1999/xhtml", 'xmlns:epub': "http://www.idpf.org/2007/ops", 'xml:lang': lang_val}
    # 重建 Head 信息
    title_str = soup.title.string.strip() if soup.title and soup.title.string else ""
    head = soup.head or html.insert(0, soup.new_tag('head')) or soup.head
    head.clear()
    for node in [NavigableString('\n'), soup.new_tag('title'), NavigableString('\n'), 
                    soup.new_tag('link', rel='stylesheet', type='text/css', href=rel_css), NavigableString('\n')]:
        if node.name == 'title': node.string = title_str
        head.append(node)
    if soup.body: [s.decompose() for s in soup.body.select('script')]

def set_low_priority():
    """调用psutil设置低优先度"""
    try:
        level = psutil.BELOW_NORMAL_PRIORITY_CLASS if os.name == 'nt' else 10
        psutil.Process(os.getpid()).nice(level)
    except Exception as e:
        logger.warning(f"无法设置低优先级: {e}")

def mp_process_single_file_pipeline(args):
    """
    多进程单文件核心流水线函数
    完全独立于主进程的 GUI 和 TKinter。纯数据驱动。
    可调整执行顺序
    """
    (xf_str, rel_css, lang_val, class_name, flags, regex_rules, dom_rules) = args
    
    try:
        with open(xf_str, 'r', encoding='utf-8') as f:
            content = f.read()

        # ==============================================================
        # 1: 首次 BS4 解析 (DOM标签结构改写、修正头部、执行 Ruby 与傍点转换)
        soup = BeautifulSoup(content, 'html.parser')
        if dom_rules: mp_rewrite_tags(soup, dom_rules) # 单标签匹配DOM条目进行改写(一般用于清理复杂的代码标签)
        if flags.get('is_style'): mp_normalize_xhtml_header(soup, lang_val, rel_css)
        if flags.get('is_process_ruby'): mp_process_ruby(soup)
        if flags.get('is_modify_html'): mp_modify_html(soup, class_name)

        content = mp_fmt(soup) # 将修整后的 HTML 转换回文本

        # ==============================================================
        # 2: 正则替换 如果正则破坏了结构(例如出现孤立的</span>)，将在步骤3被自动修复
        if regex_rules:
            for pattern, repl in regex_rules:
                try:
                    content = re.sub(pattern, repl, content)
                except Exception:
                    pass # 忽略编写错误的正则，防止整书崩溃

        # ==============================================================
        # 3: 二次BS4解析 (兜底纠错、处理图片交互与空行)
        soup = BeautifulSoup(content, 'html.parser')

        if flags.get('is_process_images'): mp_post_process_images(soup)
        if flags.get('remove_blank') != '-' or flags.get('limit_blank') != '-' or flags.get('remove_head_blank'):
            mp_process_blank_lines(soup, flags.get('remove_blank'), flags.get('limit_blank'), flags.get('remove_head_blank'))

        # ==============================================================
        # 4: XML声明与保存
        if flags.get('is_style') and (html_tag := soup.find('html')): # 只输出html标签内的内容 强制规格化xml声明跟DOCTYPE信息
            content = f'<?xml version="1.0" encoding="UTF-8"?>\n<!DOCTYPE html>\n\n{mp_fmt(html_tag)}'
        else: # 如果没勾选样式修改，则直接导出整个soup 
            content = mp_fmt(soup)

        Path(xf_str).write_text(content, 'utf-8')
        return (True, xf_str, "")
    except Exception as e:
        return (False, xf_str, str(e))
# ===================================================================== #

class EpubProcessor:
    def __init__(self, root):
        self.root = root
        bg_target = '#F9F9F9'
        # 只对特定的类生效，避免污染根窗口或其他
        self.root.configure(bg=bg_target) # 1. 改变主窗口自身背景
        self.root.option_add('*Frame.background', bg_target)
        self.root.option_add('*Label.background', bg_target)
        self.root.option_add('*Checkbutton.background', bg_target)
        self.root.option_add('*Radiobutton.background', bg_target)
        self.root.option_add('*Button.background', "#F8F8F8") # 按钮分出个色差
        self.regex_entries = []
        self.excluded_toc_entries = []
        self._exclude_tempdirs = set()
        self.sesame_root = Path(tempfile.gettempdir(), "sesame_cache"); self.sesame_root.mkdir(parents=True, exist_ok=True)
        FONT = ("宋体", 12)

        # 设置窗口图标
        icon_data = icon_base64
        icon_img = tk.PhotoImage(data=icon_data)
        root.iconphoto(True, icon_img)
        root.title("EPUB傍点转Ruby")

        # 主容器
        main_frame = tk.Frame(root)
        main_frame.pack(padx=5, pady=5)

        # 按钮配置：(文本, 命令, grid(row, col), tooltip)
        btn_cfgs = [
            ('读取Epub ', self.open_file_dialog, (0, 0), "加载单个epub文件\n支持拖拽epub进UI窗口"),
            ('开始转换', self.start_conversion, (0, 1), "转换加载的单个epub文件"),
            ('批量转换', self.batch_convert_epubs, (0, 2), "批量转换\n支持epub拖拽到按钮\n原名文件保存至output文件夹"),
            ('class列表', self.show_class_list, (1, 0), "epub内所使用的class列表\nspan列表\n图片class列表"),
            ('排除合并', self.show_exclude_dialog, (1, 1), "优先显示nav后ncx.偏移仅对ncx生效\n章节合并功能批量排除选定的条目进行合并\n右键管理排除列表\n*正则追加条目执行在图片转换后(图片格式变化会影响条目匹配)"),
            ('重置设置', self.reset_app_settings, (1, 2), "重置所有设置为默认状态\n右键重置内存winsize值"),
        ]
        for text, cmd, (row, col), tip in btn_cfgs:
            btn = tk.Button(main_frame, text=text, command=cmd, font=FONT)
            btn.grid(row=row, column=col, padx=5, pady=2, sticky='w')
            ToolTip(btn, text=tip)
            if text == '批量转换':
                btn.drop_target_register(DND_FILES)
                btn.dnd_bind('<<Drop>>', lambda e, self=self: self.root.after(100, lambda: self.batch_convert_epubs(
                    [f for f in self.root.tk.splitlist(e.data) if f.lower().endswith('.epub')])))
            elif text == '重置设置':
                btn.bind('<Button-3>', lambda e: self.win_size.clear())
            elif text == '排除合并':
                btn.bind('<Button-3>', lambda e: self.show_exclude_list_dialog() if e.num == 3 else None)

        # 处理选项 滚动条区域
        self._settings_vars_dict = {}  # 自动收集所有设置变量
        MAX_SHOW = 8  
        self.CFG = [
            ('modify_html_enabled', '傍点转ruby', '需要检查class', [('class_name_var', 'em-sesame|em-dot|kenten', tk.Entry, {'w': 25, 'sticky': 'ew'}, '一般class名:\nem-sesame|em-dot|kenten')]),
            ('process_ruby_enabled', 'Ruby格式规格化', '格式奇怪跟包含gaiji图片的标签规格化兼容处理', []),
            ('process_images_enabled', '图片标签多看交互规格化', '将奇怪的图片标签全部规格化成多看格式\n排除span跟gaiji', []),
            ('merge_xhtml_enabled', 'Xhtml章节间合并', '根据目录合并章节间文件\n优先使用nav,没有则使用ncx', [
                ('merge_separator_var', '3br', ttk.Combobox, {'w': 5, 'val': ['-','hr+br']+[f'{i}br' for i in range(1, 9)]}, '章节合并时插入的分隔符样式'),
                ('merge_remove_blank_lines_var', '-', ttk.Combobox, {'w': 2, 'val': ['-']+[str(i) for i in range(1, 10)], 'px': (13,0)}, 
                 '删除指定的空行数量\n\n指代码上的空行(阅读器一般只渲染br标签)\n简单例子:\n<br/>\n<p><br/></p>\n<p class="calibre"></p>\n<p> </p>\n<div><br/></div>\n<div><p></p></div>\n<div><p><br/></p></div>'),
                ('merge_limit_blank_lines_var', '3', ttk.Combobox, {'w': 2, 'val': ['-']+[str(i) for i in range(1, 10)], 'px': (3,0)}, 
                 '限制连续空行数\n\n空行判定(满足其一):\n1.<br/>或<br>\n2.<p>无文本且仅含<br>或空白\n3.<div>无文本且子节点仅为br跟空白p标签')]),
            ('delete_style_enabled', '删除自带Style并添加自定义样式表', '清理原有样式跟opf竖排属性\n添加css文件及更新引用\n规格化头部信息', []),
            ('generate_ncx_enabled', '生成ncx', '没有则自动生成ncx\n确保OPF内引用和spine正确', [
                ('ncx_path_fix_enabled', 'src修正', tk.Checkbutton, {'px': (0, 0)}, '对照opf列表自动修正ncx内src路径'),
                ('ncx_offset_enabled', '偏移', tk.Checkbutton, {'px': (0, 0)}, '最后一条目录文件不存在时进行-1顺序修正\n自动偏移开关,不影响强制偏移\n只用于ncx nav没写'),
                ('ncx_manual_offset_val', '0', tk.Entry, {'w': 3, 'px': (0, 0)}, '强制目录偏移+ -，0不执行操作\n优先于自动偏移\n只用于ncx nav没写'),
                ('ncx_atokagi_enabled', '补全条目', tk.Checkbutton, {'px': (2, 0)}, '自动补全ncx/nav缺失的あとがき条目\n前20行含あとがき关键词全书唯一html\n附带补全封面功能,懒得写多个选项')]),
            ('convert_epub_version_enabled', '转Epub2.0并删除nav.xhtml', '将EPUB版本转换为2.0\n移除nav.xhtml\n生成cover声明', []),
            ('convert_images_var', '转换图片', '图片转换设置', [
                ('image_params_var', '-f webp -q80 -H1300 -s1 -w8 -A', tk.Entry, {'w': 10, 'sticky': 'ew'}, 
                 ('-f 可选webp,jpg,png\n-q 质量\n-H -W 高宽按比例缩小,小图不放大\n'
                  '-s 锐化 默认1.0不处理\n-A 保留透明通道Alpha\n-w 线程数\n-m WebP压缩等级 1-6'))]),
            ('auto_override_enabled', '旋转图片', '用于 飾り罫線 自动旋转\n超过阈值追加覆盖成新的转换参数\n需要触发阈值、没被排除、-R参数命中才会旋转', [
                ('override_count_var', '10', tk.Entry, {'w': 3}, '触发追加参数的最低出现次数阈值'),
                ('override_skip_var', 'gaiji', tk.Entry, {'w': 13, 'px': (2,0), 'sticky': 'ew'}, 
                 '正则匹配class或src,可用|隔开多条规则\n默认排除:命中的图片跳过处理(例:gaiji|cover)\n强制包含:+无视阈值强制追加(例:+gaiji|+cover.jpg)\n排他模式:!+仅追加命中的图片,其余全忽略(例:!+001.*?.jpg'),
                ('override_param_var', '-r -90 -R 1:2', tk.Entry, {'w': 25, 'px': (2,0), 'sticky': 'ew'}, 
                 '追加覆盖的参数\n-r-90 [旋转方向(+90,-90,180,270)默认0不旋转]\n-R1:2 [触发旋转的比例(1.5, 128x1366, 1:2)，为空则不限制]')]),
            ('set_lang_enabled', '语言标识', 'opf跟head的头部语言标识参数', [
                ('set_lang_var', 'ja', tk.Entry, {'w': 10}, 'ja\nzh-CN'),
                ('max_workers_var', 'Auto', ttk.Combobox, {'w': 4, 'px': (110,0), 'val': ['Auto']+[str(i) for i in range(1, 33)]}, '多线程/进程并发数\nAuto限制最高为8')]),
            ('remove_head_blank_enabled', '清理首部空行', '自动删除顶部空行 遇到非空节点停止\n(属于全局空行删除与限制的附加功能)', []),
        ]
        # 1.变量初始化
        for k, _, _, ex in self.CFG:
            v = tk.BooleanVar(value=True); self._settings_vars_dict[k] = v; setattr(self, k, v)
            for ek, ev, cls, _, _ in ex:
                var = (tk.BooleanVar(value=True) if cls == tk.Checkbutton else tk.StringVar(value=ev))
                self._settings_vars_dict[ek] = var; setattr(self, ek, var)
        # 2.布局
        f_scroll = tk.Frame(root); f_scroll.pack(fill=tk.X, padx=(1, 0), pady=0)
        cvs = tk.Canvas(f_scroll, highlightthickness=0)
        vsb = AutoScrollbar(f_scroll, canvas=cvs, orient="vertical", command=cvs.yview)
        cvs.configure(yscrollcommand=vsb.set)
        cvs.pack(side=tk.LEFT, fill=tk.BOTH, expand=True)
        self.inner = tk.Frame(cvs); win = cvs.create_window((0, 0), window=self.inner, anchor='nw')
        # 高度自适应绑定
        _u = lambda e=None: [
            self.inner.update_idletasks(),
            cvs.configure(height=sum(c.winfo_reqheight() for c in self.inner.winfo_children()[:MAX_SHOW]), 
                          scrollregion=cvs.bbox("all")),
            cvs.itemconfig(win, width=cvs.winfo_width())]
        cvs.bind('<Configure>', _u); root.after(10, _u)
        # 3.渲染逻辑
        for k, txt, tip, extras in self.CFG:
            row = tk.Frame(self.inner); row.pack(fill=tk.X, anchor='w')
            cb = tk.Checkbutton(row, text=txt, variable=self._settings_vars_dict[k], font=FONT)
            cb.pack(side=tk.LEFT); ToolTip(cb, text=tip)
            for ek, et, cls, kw, etp in extras:
                cfg = {'variable' if cls==tk.Checkbutton else 'textvariable': self._settings_vars_dict[ek], 'font': FONT}
                if cls == tk.Checkbutton: cfg['text'] = et
                else: cfg.update({'width': kw.get('w'), **({'values': kw.get('val'), 'state': 'readonly'} if cls==ttk.Combobox else {})})
                w = cls(row, **cfg); ToolTip(w, text=etp)
                w.pack(side=tk.LEFT, fill=(tk.X if kw.get('sticky')=='ew' else None), expand=(kw.get('sticky')=='ew'), padx=kw.get('px', 0))

        # 配置路径与读写
        base_dir = Path(getattr(sys, '_MEIPASS', os.path.dirname(os.path.abspath(sys.argv[0]))))
        self.config_file = base_dir / "config.ini"
        self.win_size = WinSize(self.config_file)
        # 搜索框下拉词条: 内存记忆为主 不自动保存 仅手动保存(自定义搜索对话框或主程序保存按钮)时写入config
        self.text_search_terms, self.style_filter_terms = [], []
        self.text_search_history, self.style_filter_history = [], []
        self.replace_history = []  # 替换框独立历史(关class窗口局部落盘[ClassListState].replace_history)
        self._search_state = {'replace_mode': False, 'global_match': False, 'toc_mode': 'collapsed',
                              'chapter_only': False, 'toc_anchor': False}  # class_list预览状态记忆
        self._reader_settings = {'reader_mode': False, 'theme': 'light', 'size': 12, 'font': '宋体',
                                 'layout': 'float', 'img_ratio': 0.8}  # 阅读模式共享设置(主题/字体/字号/形态/置顶/图片高度占比; pinned缺失=未切换过)
        self.log_level_var = self._settings_vars_dict.setdefault('log_level', tk.StringVar(value="info"))
        self.load_app_settings()
        recorder = self.win_size.setup(root, "main", "350x620+600+160")
        root.bind('<Configure>', recorder, add='+')

        self.regex_manager = RegexManager(root, self.config_file, self.log_level_var, self)
        self._save_config()

        # 拖拽支持
        self.root.drop_target_register(DND_FILES)
        self.root.dnd_bind('<<Drop>>', self._on_drop_epub)

    def _save_config(self):
        """将正则管理器的保存按钮绑定为主程序保存方法"""
        [btn.config(command=self.save_app_settings)
        for child in self.regex_manager.frame.winfo_children() if isinstance(child, tk.Frame)
        for btn in child.winfo_children() if isinstance(btn, tk.Button) and btn.cget("text") == "保存设置"]

    def _on_drop_epub(self, event):
        # 只处理epub拖拽加载
        self.epub_path = next((f for f in self.root.tk.splitlist(event.data) if f.lower().endswith('.epub')), None)
        if self.epub_path: logger.info(f"拖拽载入epub: {self.epub_path}")

    def open_file_dialog(self):
        self.epub_path = filedialog.askopenfilename(filetypes=[('EPUB文件', '*.epub')])
        logger.info(f"载入epub: {self.epub_path}")

    def start_conversion(self):
        if not hasattr(self, 'epub_path'): return messagebox.showwarning('警告', '请先选择EPUB文件')
        if not (fn := filedialog.asksaveasfilename(defaultextension='.epub', filetypes=[('EPUB文件', '*.epub')])): return
        # 单文件转换仍在后台线程中，防UI假死
        threading.Thread(target=lambda: logger.opt(exception=True).catch(lambda: self.process_epub(fn))(), daemon=True).start()

    def batch_convert_epubs(self, epub_paths=None):
        if not (ps := epub_paths or filedialog.askopenfilenames(filetypes=[('EPUB文件', '*.epub')])): return
        out = Path(ps[0]).parent / 'output'; out.mkdir(exist_ok=True)
        def _batch_worker():
            counts = {'ERROR': 0, 'WARNING': 0}
            logger_id = logger.add(lambda r: counts.__setitem__(r.record["level"].name, counts[r.record["level"].name]+1) or None, level='WARNING')
            for p in ps:
                try:
                    self.epub_path = p
                    self.process_epub(str(out / Path(p).name))
                except Exception:
                    logger.opt(exception=True).error(f"文件处理失败: {Path(p).name}")
            logger.remove(logger_id)
            logger.success(f"批量转换完成: 共{len(ps)}，ERROR:{counts['ERROR']}，WARNING:{counts['WARNING']}")
        # 启动后台线程执行批量循环，避免卡住 Tkinter 界面
        threading.Thread(target=_batch_worker, daemon=True).start()

    def process_epub(self, output_filename):
        """实际开始处理流程，分为结构处理、内容并发、打包三个阶段"""
        logger.info(f"开始处理epub文件: {self.epub_path}")

        with tempfile.TemporaryDirectory(dir=self.sesame_root) as temp_dir:
            logger.info(f"解压临时目录: {temp_dir}")
            with zipfile.ZipFile(self.epub_path, 'r') as zip_ref:
                zip_ref.extractall(temp_dir)
            # 解析 container.xml，找到 .opf 文件路径
            opf_full_path = self._get_opf_path(temp_dir)
            logger.debug(f"OPF文件路径: {opf_full_path}")

            # ================= Phase 1: 结构级操作 (单线程) ================= #
            # 图片转换 调用外部程序处理图片
            if self.convert_images_var.get():
                self.convert_epub_images(temp_dir)

            # 清理OPF样式、添加CSS文件及更改语言标识[规格化头部信息与CSS重建移至多进程逻辑]
            self.process_opf_and_styles(temp_dir)

            opf_path = self._get_opf_path(temp_dir)
            # 生成ncx并更新opf
            if self.generate_ncx_enabled.get():
                success, msg = EpubNCXGenerator.generate_ncx(opf_path)
                if not success: logger.warning(f"NCX生成警告: {msg}")

            # 调用fix_ncx_paths并传递 路径修复、目录偏移、强制偏移、补全あとが 开关状态
            EpubNCXGenerator.fix_ncx_paths(opf_path, self.ncx_path_fix_enabled.get(), self.ncx_offset_enabled.get(), self.ncx_atokagi_enabled.get(), self.ncx_manual_offset_val.get())

            # 转换epub版本并删除nav
            if self.convert_epub_version_enabled.get():
                success, msg = EpubNCXGenerator.convert_to_epub2(opf_path)
                if not success: logger.warning(f"版本转换警告: {msg}")

            # 重新解析目录 正则匹配追加、分割章节
            opf_path = self._get_opf_path(temp_dir)
            toc_data = self._parse_toc(BeautifulSoup(opf_path.read_text('utf-8'), 'xml'), opf_path)
            self._apply_regex_split(temp_dir, toc_data)

            # 章节间合并
            if self.merge_xhtml_enabled.get():
                self.merge_xhtml_files(temp_dir)

            # ================= Phase 2: 单页内容级操作 (多进程逻辑) ================= #

            # 1. 抽取正则/DOM规则 (纯数据列表，规避 GUI 组件 pickling 问题)
            regex_rules, dom_rules = [], []
            try:
                regex_rules = self.regex_manager.get_rules()
                dom_rules = self.regex_manager.get_dom_rules()
            except Exception as e:
                logger.warning(f"提取内存正则/DOM规则失败: {e}")

            # 2. 抽取布尔开关和变量为纯字典
            flags_dict = {
                'is_lang': self.set_lang_enabled.get(),
                'is_style': self.delete_style_enabled.get(),
                'is_process_ruby': self.process_ruby_enabled.get(),
                'is_modify_html': self.modify_html_enabled.get(),
                'is_process_images': self.process_images_enabled.get(),
                'remove_blank': self._settings_vars_dict['merge_remove_blank_lines_var'].get(),
                'limit_blank': self._settings_vars_dict['merge_limit_blank_lines_var'].get(),
                'remove_head_blank': self._settings_vars_dict['remove_head_blank_enabled'].get()
            }
            lang_val = self.set_lang_var.get().strip() if flags_dict['is_lang'] else "ja"
            class_name = self.class_name_var.get()

            css_dir = opf_path.parent / 'css'
            html_files = [str(xf) for xf in Path(temp_dir).rglob("*") if xf.suffix.lower() in ('.xhtml', '.html')]

            # 3. 组装数据包裹
            mp_args = []
            for xf_str in html_files:
                rel_css = os.path.relpath(css_dir / 'style.css', Path(xf_str).parent).replace('\\', '/')
                mp_args.append((
                    xf_str, rel_css, lang_val, class_name, flags_dict, regex_rules, dom_rules
                ))

            logger.info(f"启动多进程流水线处理 {len(html_files)} 个文件")

            # 读取UI配置，Auto则计算2-8动态核心数，否则使用指定数值
            wk = int(uw) if (uw := self._settings_vars_dict['max_workers_var'].get()) != 'Auto' else max(2, min(os.cpu_count() or 2, 8))
            # 使用ProcessPoolExecutor低优先级进程并行处理xhtml 限制自动最大进程数为8 防止内存占用过高
            with concurrent.futures.ProcessPoolExecutor(max_workers=wk, initializer=set_low_priority) as executor:
                for future in concurrent.futures.as_completed([executor.submit(mp_process_single_file_pipeline, arg) for arg in mp_args]):
                    success, xf_str, err = future.result()
                    if not success:
                        logger.error(f"处理文件崩溃 [{Path(xf_str).name}]: {err}")

            # 汇报日志输出 使用flags_dict和regex_rules 避免重复调用get
            f = flags_dict.get
            [logger.info(msg) for cond, msg in [
                (dom_rules, "DOM标签结构改写 √"),
                (f('is_style'), "xhtml头部信息规格化与css重建 √"),
                (f('is_process_ruby'), "Ruby标签规格化 √"),
                (f('is_modify_html'), "傍点转换ruby格式 √"),
                (regex_rules, "正则替换 √"),
                (f('is_process_images'), "图片标签规格化 √")
            ] if cond]

            # 空行处理移至多线程逻辑 这里只显示个日志
            if flags_dict['remove_blank'] != '-' or flags_dict['limit_blank'] != '-':
                logger.info("空行数量限制清理 √")

            # ================= Phase 3: 收尾与重打包 ================= #
            with zipfile.ZipFile(output_filename, "w", zipfile.ZIP_DEFLATED) as zip_ref:
                for root, dirs, files in os.walk(temp_dir):
                    for file in files:
                        file_path = Path(root) / file
                        arcname = str(file_path.relative_to(temp_dir))
                        zip_ref.write(file_path, arcname)
            logger.info(f"EPUB文件处理完成，保存到: {output_filename}")

    def process_opf_and_styles(self, temp_dir):
        """清理OPF样式、添加CSS文件及更改语言标识(XHTML处理已移交多进程)"""
        temp_dir, opf_path = Path(temp_dir), self._get_opf_path(Path(temp_dir))
        opf_soup = BeautifulSoup(opf_path.read_text('u8'), 'xml')
        # 获取开关状态
        is_lang_enabled, is_style_enabled = self.set_lang_enabled.get(), self.delete_style_enabled.get()
        # 获取并修改语言标识
        set_var = self._settings_vars_dict.get('set_lang_var')
        lang_val = set_var.get().strip() if set_var and hasattr(set_var, 'get') and set_var.get().strip() else "ja"

        if is_lang_enabled:
            tag = opf_soup.find('dc:language') or (opf_soup.metadata.append(opf_soup.new_tag('dc:language')) or opf_soup.find('dc:language'))
            orig = ' '.join(tag.string.split()) if tag.string else "未定义"
            tag.string = lang_val; logger.info(f"语言标识：{orig} -> {lang_val}")

        if is_style_enabled:
            # 1. 清理 OPF 属性与 CSS 引用
            if (spine := opf_soup.find('spine')) and 'page-progression-direction' in spine.attrs: del spine['page-progression-direction']
            [item.decompose() for item in opf_soup.find_all('item', attrs={'media-type': 'text/css'})]
            css_dir = opf_path.parent / 'css'
            if not css_dir.exists(): 
                css_dir.mkdir(parents=True, exist_ok=True); logger.debug(f"确保 CSS 目标目录存在: {css_dir}")
            if manifest := opf_soup.find('manifest'):
                manifest.append(opf_soup.new_tag('item', href='css/style.css', id='style-css', **{'media-type': 'text/css'}))
            # 2. 删除原 CSS 并添加自定义 style.css 文件
            deleted = sum(1 for f in temp_dir.rglob('*.css') if not f.unlink())
            logger.debug(f"已删除 {deleted} 个原 CSS 文件")
            base_path = Path(getattr(sys, '_MEIPASS', os.path.dirname(os.path.abspath(sys.argv[0]))))
            if (custom_src := base_path / 'style.css').exists():
                shutil.copy2(custom_src, css_dir / 'style.css')
                try:
                    temp_s = getattr(self, 'temp_style_content', '').strip()
                    if temp_s:
                        with open(css_dir / 'style.css', "a", encoding="u8") as f: f.write(f"\n{temp_s}")
                        logger.info("已追加临时样式到 style.css")
                    else: logger.debug("临时样式为空，未追加")
                    logger.success("添加style.css 完成")
                except Exception as e: logger.error(f"获取临时样式失败: {e}")
        # 去除metadata下子标签文本首尾的换行跟空格
        if opf_soup.metadata: [setattr(t, 'string', t.string.strip()) for t in opf_soup.metadata.find_all() if t.string]
        if is_lang_enabled or is_style_enabled:
            opf_path.write_text(str(opf_soup), 'u8')

    def merge_xhtml_files(self, temp_dir):
        logger.info("章节间Xhtml合并(基于目录)")
        temp_dir, opf_path = Path(temp_dir), self._get_opf_path(Path(temp_dir))
        opf_soup = BeautifulSoup(opf_path.read_text('utf-8'),'xml')
        spine = opf_soup.spine or (_ for _ in ()).throw(ValueError("OPF 文件缺少 spine 定义"))
        opf_dir = opf_path.parent

        # 构建 spine 列表 (按opf属性定位排除nav)
        nav_paths = {p for p in EpubNCXGenerator.find_nav_path(opf_path).values() if p}
        spine_files = [(opf_dir/itm.get('href')).resolve() for ref in spine.find_all('itemref')
                    if (idr:=ref.get('idref')) and (itm:=opf_soup.find('item',id=idr))
                    and itm.get('media-type') in ['application/xhtml+xml', 'text/html']
                    and (href:=itm.get('href')) and (opf_dir/href).resolve() not in nav_paths]
        logger.debug(f"Spine文件列表: {spine_files}")

        toc = self._parse_toc(opf_soup,opf_path) # parse_toc决定优先使用nav
        logger.debug(f"目录条目: {toc}")
        toc_anchors=[]
        for e in toc:
            href = e.get('href') or ''
            title = e.get('title', '无标题')
            # 排除逻辑：1.标题和href严格相同 2.标题相同且去锚点后href相同 3.标题相同
            is_ex = (title, href) in (ex := self.excluded_toc_entries) or (title, href.split('#')[0]) in ex or any(title == t for t, _ in ex)
            if is_ex: logger.debug(f"跳过排除的目录条目: {title} | ({href})")
            f = (opf_dir / href.split('#', 1)[0]).resolve()
            if not f.exists(): logger.warning(f"目录条目文件不存在，已跳过: {title} | ({href})"); continue
            try: idx = spine_files.index(f)
            except ValueError: logger.warning(f"目录条目路径对照spine列表异常: {title} | ({href})"); continue
            toc_anchors.append((idx, title, f, is_ex)) # 将标记存入
        if not toc_anchors: return logger.warning("未找到有效目录，跳过合并")

        toc_anchors.sort(key=lambda x:x[0])
        sep=(self._settings_vars_dict.get('merge_separator_var') or type('',(),{'get':lambda s:'hr+br'})()).get()
        tags=[]if sep=='-'else(['p','hr','p']if sep=='hr+br'else['p']*(int(sep[0])if sep.endswith('br')and sep[0].isdigit()else 2))

        modified=False
        for i,(s,_,m,is_ex) in enumerate(toc_anchors):
            if is_ex: continue # 仅作为合并边界 不作为发起者合并后续章节
            g=spine_files[s:(toc_anchors[i+1][0] if i+1<len(toc_anchors) else len(spine_files))]
            if len(g)<2: continue
            logger.debug(f"合并于: {g[0].relative_to(temp_dir).as_posix()} 已合并: {[x.relative_to(temp_dir).as_posix() for x in g[1:]]}")
            ms=BeautifulSoup(m.read_text('utf-8'),'html.parser')
            for sub in g[1:]:
                if not sub.exists(): logger.warning(f"合并目标文件不存在，已跳过: {sub}"); continue
                mg = BeautifulSoup(sub.read_text('utf-8'), 'html.parser')
                if not getattr(mg, 'body', None): logger.warning(f"缺失body: {sub}"); continue
                for t in tags: el=ms.new_tag(t); t=='p' and el.append(ms.new_tag('br')); ms.body.append(el); ms.body.append(ms.new_string('\n'))
                [ms.body.append(copy.copy(c)) for c in mg.body.children if c.name!='script']
                sub.unlink(missing_ok=True)
                rel=sub.relative_to(opf_dir).as_posix()
                if (it:=opf_soup.find('item',href=rel)):
                    [tg.decompose() for tg in [*spine.find_all('itemref',idref=it.get('id')),it]]; modified=True
            m.write_text(str(ms),'utf-8')
        (opf_path.write_text(str(opf_soup),'utf-8'),logger.info("章节间Xhtml合并 完成")) if modified else logger.info("无需更新 OPF，无章节被合并")

    def _get_opf_path(self, temp_dir):
        """解析container.xml 准确获取opf名字路径"""
        container_path = Path(temp_dir) / 'META-INF' / 'container.xml'
        with container_path.open('r', encoding='utf-8') as f:
            container_content = f.read()
        soup = BeautifulSoup(container_content, 'xml')
        rootfile = soup.find('rootfile')
        if not rootfile or not rootfile.get('full-path'):
            raise ValueError("未找到 .opf 文件路径")
        return Path(temp_dir) / rootfile['full-path']

    def _parse_toc(self, opf_soup, opf_path, priority='nav'):
        """解析目录结构 优先nav 后解析ncx"""
        nav_res, ncx_res = [], []
        # 路径解析函数:处理nav ncx不同路径的问题,分别返回以opf为基准的相对路径，并保留可能有的锚点信息
        def _resolve_href(base_path, raw_href):
            # 安全分离:file_path接收纯路径.*anchors接收可能存在的锚点列表
            file_path, *anchors = raw_href.split('#', 1)
            # 获取绝对路径，并转为相对于opf根目录的posix规范路径
            rel_path = (base_path.parent / file_path).resolve().relative_to(opf_path.parent.resolve()).as_posix()
            # 结果拼接：如果有锚点则带上#拼回，否则直接返回纯路径
            return f"{rel_path}#{anchors[0]}" if anchors else rel_path
        # nav
        if (nav_item := opf_soup.find('item', properties='nav')) and (nav_path := (opf_path.parent / nav_item['href']).resolve()).exists():
            with nav_path.open('r', encoding='utf-8') as f:
                nav_soup = BeautifulSoup(f.read(), 'html.parser')
            if (nav_tag := nav_soup.find('nav', attrs={'epub:type': 'toc'}) or 
                        nav_soup.find('nav', attrs={'role': 'doc-toc'}) or
                        nav_soup.find('nav', id='toc')):
                nav_res = [
                    {'title': a.text.strip(), 
                     'href': _resolve_href(nav_path, a['href']),
                     'depth': len(a.find_parents('li')) - 1}
                    for a in nav_tag.find_all('a', href=True)]
        # ncx
        if (ncx_item := opf_soup.find('item', attrs={"media-type": "application/x-dtbncx+xml"})) and (ncx_path := (opf_path.parent / ncx_item['href']).resolve()).exists():
            with ncx_path.open('r', encoding='utf-8') as f:
                ncx_soup = BeautifulSoup(f.read(), 'xml')
            if nav_map := ncx_soup.find('navMap'):
                ncx_res = [
                    {'title': nav_point.find('navLabel').text.strip(),
                     'href': _resolve_href(ncx_path, nav_point.find('content')['src']),
                     'depth': len(nav_point.find_parents('navPoint'))}
                    for nav_point in nav_map.find_all('navPoint')]
        return (nav_res or ncx_res) if priority == 'nav' else (ncx_res or nav_res)

    def convert_epub_images(self, temp_dir):
        """集成图片转换、清理旧文件、更新引用"""
        logger.info("开始图片转换流程")
        if not self.convert_images_var.get():
            return
        try:
            # ===== 1. 配置初始化 =====
            logger.debug("初始化图片转换配置")
            media_map = {'webp':'image/webp', 'png':'image/png', 'jpg':'image/jpeg', 'jpeg':'image/jpeg'}
            # 从参数解析主输出格式
            _get_fmt = lambda ps, dlt: next((ps[i+1].lower() for i, p in enumerate(ps) if p == '-f' and i+1 < len(ps)), 
                                            next((p[2:].lower() for p in ps if p.startswith('-f') and len(p)>2), dlt))
            params = self.image_params_var.get().split()
            output_format = _get_fmt(params, 'webp')
            # 提取追加参数及追加覆盖格式
            override_str = self.override_param_var.get().strip() if hasattr(self, 'override_param_var') else ""
            override_params = override_str.split()
            override_format = _get_fmt(override_params, output_format)
            # ===== 2. 收集原始图片文件 =====
            original_images, temp_dir_path = [], Path(temp_dir)
            for file in temp_dir_path.rglob('*'):
                if file.is_file() and file.suffix.lower() in ('.png', '.jpg', '.jpeg', '.webp') and file.exists(): # 二次验证文件存在
                    original_images.append(str(file))
                    logger.debug(f"[扫描] 发现图片文件: {file.relative_to(temp_dir_path)}")
            if not original_images: return logger.warning("未找到需要转换的图片，跳过此流程")
            # ===== 3.分析统计图片使用次数=====
            high_freq_images = set()
            if hasattr(self, 'auto_override_enabled') and self.auto_override_enabled.get():
                try:
                    threshold, img_counts = int(self.override_count_var.get()), {}
                    excluded_paths = set()
                    included_paths = set()
                    # 解析包含与排除规则
                    rule_input = getattr(self, 'override_skip_var', tk.StringVar(value='gaiji')).get().strip()
                    skip_rules, include_rules = [], []
                    is_exclusive = False # 是否开启排他模式
                    if rule_input:
                        for part in rule_input.split('|'):
                            part = part.strip()
                            if not part: continue
                            if part.startswith('!+'):
                                include_rules.append(part[2:]) # 截取!+之后的内容
                                is_exclusive = True
                            elif part.startswith('+'):
                                include_rules.append(part[1:]) # 截取+之后的内容
                            else:
                                skip_rules.append(part) # 默认作为排除规则
                    skip_re = re.compile('|'.join(skip_rules)) if skip_rules else None
                    include_re = re.compile('|'.join(include_rules)) if include_rules else None
                    # 只处理 .xhtml/.html 文件,按opf属性定位排除nav, 正则排除图片(匹配class或src)
                    nav_paths = {p for p in EpubNCXGenerator.find_nav_path(self._get_opf_path(temp_dir_path)).values() if p}
                    for html_file in [f for f in temp_dir_path.rglob('*') if f.suffix.lower() in ('.xhtml', '.html') and f.resolve() not in nav_paths]:
                        soup = BeautifulSoup(html_file.read_text('utf-8', 'ignore'), 'html.parser')
                        # 兼容查找常规 img 标签与 svg 内的 image 标签
                        for img in soup.find_all(['img', 'image']):
                            # 兼容各种 src 属性写法
                            src = img.get('src') or img.get('xlink:href') or img.get('{http://www.w3.org/1999/xlink}href') or img.get('href')
                            if src and (abs_src := (html_file.parent / unquote(src)).resolve()).exists():
                                p_str = str(abs_src)
                                img_counts[p_str] = img_counts.get(p_str, 0) + 1
                                img_class_str = ' '.join(img.get('class', []))
                                # 命中排除正则记录到 excluded_paths
                                if skip_re and (skip_re.search(img_class_str) or skip_re.search(src)):
                                    excluded_paths.add(p_str)
                                # 命中包含正则记录到 included_paths
                                if include_re and (include_re.search(img_class_str) or include_re.search(src)):
                                    included_paths.add(p_str)
                    # 兜底检测：直接用文件名匹配正则，防止被包含在SVG内漏扫或仅存在于OPF的图片被忽略
                    for p_str in original_images:
                        if p_str not in img_counts:
                            img_counts[p_str] = 0 # 保证兜底图片也能进入后续的判断逻辑
                        file_name = Path(p_str).name
                        if skip_re and skip_re.search(file_name):
                            excluded_paths.add(p_str)
                        if include_re and include_re.search(file_name):
                            included_paths.add(p_str)
                    for p, c in img_counts.items():
                        img_name = Path(p).name
                        if p in included_paths and override_str:
                            high_freq_images.add(p)
                            logger.info(f"[追加参数候选] {img_name} 强制命中规则 将追加独立参数")
                        elif is_exclusive:
                            logger.debug(f"[追加参数候选] {img_name} 出现{c}次 【未命中强制规则(排他模式)】")
                        elif c >= threshold:
                            if p not in excluded_paths and override_str:
                                high_freq_images.add(p)
                                logger.info(f"[追加参数候选] {img_name} 出现{c}次 将追加独立参数")
                            else:
                                reason = "命中排除规则" if p in excluded_paths else "未配置追加参数"
                                logger.info(f"[追加参数候选] {img_name} 出现{c}次 【{reason}】")
                except Exception as e: logger.error(f"统计图片时出错: {e}")
            # ===== 4. 生成文件名映射 =====
            # 判断是否应用了覆盖参数，从而赋予正确的后缀
            image_mapping = {Path(p).name: f"{Path(p).stem}.{override_format if (p in high_freq_images and override_str) else output_format}" for p in original_images}
            for old_name, new_name in image_mapping.items():
                logger.debug(f"[映射] {old_name} → {new_name}")
            # ===== 5. 执行图片转换 (单次调用 传递追加覆盖参数) =====
            base_dir = Path(getattr(sys, '_MEIPASS', os.path.dirname(os.path.abspath(sys.argv[0]))))
            converter_path = base_dir / "image_converter.exe"
            if not converter_path.exists(): raise FileNotFoundError("图片转换器 image_converter.exe 未找到")
            # 构建带标记的列表，格式：绝对路径|覆盖参数
            list_lines = [f"{p}|{override_str}" if p in high_freq_images and override_str else p for p in original_images]
            with tempfile.NamedTemporaryFile(mode='w', delete=False, encoding='utf-8', dir=self.sesame_root) as list_file:
                list_file.write('\n'.join(list_lines)); list_path = list_file.name
            logger.debug(f"生成临时列表文件: {list_path}")
            # 给图片转换程序传递主命令
            cmd = [str(converter_path), "-i", f"@{list_path}"] + params
            try:
                logger.info(f"图片总数: {len(original_images)}|含{len(high_freq_images)}张 追加独立参数")
                logger.debug(f"图片转换主命令: {' '.join(cmd)}")
                result = subprocess.run(cmd, cwd=temp_dir, capture_output=True, check=True, encoding='utf-8', errors='replace')
                out = result.stdout or ""
                logger.debug("[转换] 输出日志:\n" + out)
                m = re.search(r"成功\s*(\d+)/(\d+)", out); success, total = m.groups() if m else ("0", "0")
                logger.success(f"图片转换成功: {success}/{total}")
            except subprocess.CalledProcessError as e:
                err = e.stderr.decode('utf-8', errors='replace') if isinstance(e.stderr, bytes) else (e.stderr or "")
                logger.error(f"[错误] 转换失败:\n{err}"); raise
            finally:
                os.remove(list_path)
                logger.debug(f"[清理] 已删除临时文件: {list_path}")
            # ===== 6. 清理旧图片文件 =====
            deleted_files = 0
            for old_path in original_images:
                old_file = Path(old_path)
                # 通过image_mapping获取真实后缀
                target_ext = Path(image_mapping[old_file.name]).suffix.lower()[1:]
                if old_file.suffix.lower()[1:] == target_ext:
                    logger.debug(f"[跳过] 格式相同不清理: {old_file.relative_to(temp_dir_path)}"); continue
                new_path = old_file.with_name(image_mapping[old_file.name])
                if new_path.exists():
                    try:
                        old_file.unlink(); deleted_files += 1
                        logger.debug(f"[清理] 已删除: {old_file.relative_to(temp_dir_path)}")
                    except Exception as e: logger.warning(f"[警告] 删除失败 {old_path}: {e}")
                else: logger.error(f"[错误] 新文件未生成: {new_path.relative_to(temp_dir_path)}")
            logger.info(f"共清理 {deleted_files}/{len(original_images)} 个旧图片文件")
            # ===== 7. 更新html内图片引用 =====
            updated_refs = 0
            for file in [f for f in temp_dir_path.rglob('*') if f.suffix.lower() in ('.xhtml', '.html')]:
                try:
                    content = original_content = file.read_text('utf-8')
                    for old, new in image_mapping.items():
                        if old in content: updated_refs += content.count(old); content = content.replace(old, new)
                    if content != original_content:
                        file.write_text(content, 'utf-8')
                        logger.debug(f"更新图片路径: {file.relative_to(temp_dir_path)}")
                except UnicodeDecodeError: logger.warning(f"[警告] 跳过二进制文件: {file}")
                except Exception as e: logger.error(f"[错误] 处理文件失败 {file}: {e}")
            logger.info(f"共更新 {updated_refs} 个图片路径引用")
            # ===== 8. 强制更新OPF媒体类型 =====
            logger.info("更新opf媒体类型和路径")
            try:
                # 定位OPF文件并解析
                opf_path = self._get_opf_path(temp_dir_path)
                logger.debug(f"[OPF] 定位到主文档: {opf_path.relative_to(temp_dir_path)}")
                # 解析并修改OPF
                soup, modified = BeautifulSoup(opf_path.read_text('utf-8'), 'xml'), False
                for item in soup.find_all('item'):
                    if not (href := item.get('href', '')): continue
                    # 规范化路径处理
                    decoded_href = unquote(href); normalized_href = Path(decoded_href).resolve()
                    file_name, ext = normalized_href.name, normalized_href.suffix[1:].lower()
                    # 检查是否为图片项且在映射表中存在对应项
                    if ext not in media_map or file_name not in image_mapping: continue
                    new_name = image_mapping[file_name]; target_ext = Path(new_name).suffix[1:].lower()
                    changes = []
                    #  更新路径
                    if file_name != new_name:
                        item['href'] = href.replace(file_name, new_name)
                        changes.append(f"路径: {file_name} → {new_name}"); modified = True
                    # 更新媒体类型
                    new_type = media_map.get(target_ext)
                    if new_type and item.get('media-type') != new_type:
                        old_type = item.get('media-type', '未知')
                        item['media-type'] = new_type
                        changes.append(f"类型: {old_type} → {new_type}"); modified = True
                    if changes:
                        logger.debug(f"[opf]更新:{' | '.join(changes)}")
                if modified:
                    opf_path.write_text(str(soup), 'utf-8')
                    logger.success("更新opf媒体类型和路径 √")
                else:
                    logger.info("opf媒体类型和路径 无需修改")
            except Exception as e: logger.error(f"[严重错误] OPF处理失败: {e}"); raise
        except Exception as e: logger.error(f"流程异常终止: {e}"); import traceback; traceback.print_exc()
        finally: logger.info("图片处理流程结束")

    def show_exclude_dialog(self):
        """章节合并排除/正则追加分割章节 对话框"""
        if not getattr(self, "epub_path", None): return messagebox.showwarning("警告", "请先选择EPUB文件")
        # 1. 环境准备与记忆初始化
        self._fcache, self._saved_hrefs = {}, {item[1] for item in getattr(self, "excluded_toc_entries", [])}
        # 使用文件修改时间和路径哈希生成唯一的临时目录，避免多次操作时的冲突
        st = Path(self.epub_path).stat()
        h_p = abs(hash(str(Path(self.epub_path).resolve())))
        ts = time.strftime("%y%m%d_%H%M%S", time.localtime(st.st_mtime))
        self._exclude_tempdir = self.sesame_root / f"epub_exclude_{h_p}_{ts}"
        self._exclude_tempdir.mkdir(parents=True, exist_ok=True)
        self._exclude_tempdirs.add(self._exclude_tempdir)
        temp_path = self._exclude_tempdir

        with zipfile.ZipFile(self.epub_path) as z: [z.extract(n, temp_path) for n in z.namelist() if n.lower().endswith(('.opf', '.ncx', '.xml', '.html', '.xhtml', '.htm'))]
        opf = self._get_opf_path(temp_path)
        # “生成NCX”选项控制,不存在则生成ncx，统一处理 nav/ncx 的修复与补全
        if self.generate_ncx_enabled.get(): EpubNCXGenerator.generate_ncx(str(opf))
        EpubNCXGenerator.fix_ncx_paths(opf, self.ncx_path_fix_enabled.get(), self.ncx_offset_enabled.get(), self.ncx_atokagi_enabled.get(), self.ncx_manual_offset_val.get())
        opf_soup = BeautifulSoup(opf.read_text("utf-8"), "xml")
        # 如果存在nav则优先显示nav 否则使用ncx
        has_nav = bool(opf_soup.find('item', properties='nav'))
        self._toc_source_var = tk.StringVar(value="nav" if has_nav else "ncx")
        self._init_toc, self._curr_toc = (t := self._parse_toc(opf_soup, opf, priority=self._toc_source_var.get())), t.copy()
        if not t: return messagebox.showwarning("警告", "未找到目录条目")

        # 2. UI 构建
        dialog = tk.Toplevel(self.root); dialog.title("选择不合并条目 / 正则追加分割章节")
        dialog.bind('<Configure>', self.win_size.setup(dialog, "show_exclude_dialog", f"605x600+{self.root.winfo_x()+50}+{self.root.winfo_y()+30}"), add='+'); dialog.focus_force()
        main_frame = ttk.Frame(dialog); main_frame.pack(fill="both", expand=True, padx=5, pady=5)
        tree = ttk.Treeview(main_frame, columns=("t", "h"), show="headings", selectmode="extended")
        sb = ttk.Scrollbar(main_frame, command=tree.yview); tree.configure(yscrollcommand=sb.set); sb.pack(side="right", fill="y")
        tree.pack(side="left", fill="both", expand=True)
        [tree.heading(c, text=t) or tree.column(c, width=w) for c, t, w in [("t", "目录 (选中不合并)", 350), ("h", "HTML文件", 150)]]

        def update_mem(): 
            # 通过绑定的iid(即索引)，直接从源数据获取原始href避免UI污染.添加边界避免数据更新与UI渲染不同步(时序冲突)的崩溃
            if tree.get_children(): self._saved_hrefs = {self._curr_toc[int(i)]['href'] for i in tree.selection() if int(i) < len(self._curr_toc)}
        def refresh():
            ttk.Style().map("Treeview", foreground=[e for e in ttk.Style().map("Treeview", query_opt="foreground") if e[:2] != ("!disabled", "!selected")]) #修复py3.8 Tk8.6.9树视图tag颜色失效Bug
            tree.delete(*tree.get_children())
            tree.tag_configure("mis", font=("", 10, "overstrike"), foreground="gray") # 定义删除线样式
            tree.tag_configure("warn", foreground="red")
            ex, sn = getattr(self, "excluded_toc_entries", []), {f.name for f in self._get_spine_ordered_files(opf)}
            for idx, e in enumerate(self._curr_toc):
                t, h = e.get('title', ''), e['href']
                fn = unquote(h.split('#')[0]).split('/')[-1]
                # 基于opf.parent(源自_parse_toc)判定文件是否存在
                p_ex = (opf.parent / unquote(h.split('#')[0])).exists()
                # 判定：路径不存在的文件用mis 不在spine内用warn
                tag = ("mis",) if "_spt_" not in h and not p_ex else (("warn",) if "_spt_" not in h and fn not in sn else ())
                pre = "[!路径文件不存在] " if tag == ("mis",) else ("[!spine列表内不存在] " if tag == ("warn",) else "")
                iid = tree.insert("", "end", iid=str(idx), values=(("\u3000"*e.get('depth', 0)) + pre + t, unquote(h)), tags=tag)
                # 匹配逻辑：1.记忆中的href 2.完整匹配 3.无锚点匹配 4.标题匹配
                if h in self._saved_hrefs or (t, h) in ex or (t, h.split('#')[0]) in ex or any(t == x[0] for x in ex): tree.selection_add(iid)
        def run_splits():
            update_mem(); self._curr_toc, self._split_rules = self._init_toc.copy(), []
            for cb, en in regex_entries:
                if (p := en.get().strip()): self._split_rules.append((p, '分割章节{idx}', 2 if cb.get() == "层级2(子章节)" else 1))
            patterns = [r[0] for r in self._split_rules]
            if patterns and (nt := self._internal_split_logic(patterns, self._curr_toc, temp_path, self._split_rules)): self._curr_toc = nt
            refresh()
        def reload_toc(): # 根据当前下拉框状态重新解析目录并刷新显示
            src = self._toc_source_var.get()
            soup = BeautifulSoup(opf.read_text("utf-8"), "xml")
            if (new_t := self._parse_toc(soup, opf, priority=src)): self._init_toc, self._curr_toc = new_t, new_t.copy(); run_splits()
            else: messagebox.showwarning("警告", f"未找到有效的 {src} 目录条目")

        # 正则输入区
        regex_entries, reg_frame = [], ttk.Frame(dialog); reg_frame.pack(fill="x", padx=5)
        def add_row(txt="", level=2):
            row = ttk.Frame(reg_frame); row.pack(fill="x", pady=1)
            cb = ttk.Combobox(row, values=("层级2(子章节)", "层级1(同级)"), state="readonly", width=12)
            cb.pack(side="left"); cb.set("层级2(子章节)" if level == 2 else "层级1(同级)")
            en = tk.Entry(row); en.pack(side="left", fill="x", expand=True, padx=3); en.insert(0, txt); regex_entries.append((cb, en))
            m = tk.Menu(dialog, tearoff=0); m.add_command(label="新增正则框", command=add_row)
            m.add_command(label="删除正则条目", command=lambda: [row.destroy(), regex_entries.remove((cb, en)), run_splits()] if len(regex_entries)>1 else [en.delete(0, 'end'), run_splits()])
            m.add_command(label="粘贴并预览", command=lambda: [en.delete(0, 'end'), en.insert(0, dialog.clipboard_get()), run_splits()])
            en.bind("<Button-3>", lambda e: m.post(e.x_root, e.y_root)); en.bind("<Return>", lambda e: run_splits()); cb.bind("<<ComboboxSelected>>", lambda e: run_splits())
        tree.bind("<Button-1>", lambda e: (i:=tree.identify_row(e.y)) and [tree.selection_remove(i) if i in tree.selection() else tree.selection_add(i), update_mem()] and "break")
        [add_row(r, getattr(self, "_saved_regex_levels", [])[i] if len(getattr(self, "_saved_regex_levels", [])) > i else 2) for i, r in enumerate(getattr(self, "_saved_regex_list", []) or [""])]; run_splits()
        # 底部按钮
        btn_frame = ttk.Frame(dialog); btn_frame.pack(side="bottom", fill="x", pady=10)
        # 使用 place 绝对定位下拉框，不占用 pack 的分配空间，确保 buttons 真正居中
        src_cb = ttk.Combobox(btn_frame, textvariable=self._toc_source_var, values=("nav", "ncx"), state="readonly", width=3)
        src_cb.place(x=5, rely=0.5, anchor="w"); src_cb.bind("<<ComboboxSelected>>", lambda e: reload_toc())
        
        inner_box = ttk.Frame(btn_frame); inner_box.pack(anchor="center")
        ttk.Button(inner_box, text="预览全部正则追加、分割章节", command=run_splits).pack(side="left", padx=5)
        def on_confirm():
            run_splits(); update_mem()
            self._saved_regex_list = [en.get().strip() for _, en in regex_entries if en.get().strip()] or [""]
            self._saved_regex_levels = [2 if cb.get() == "层级2(子章节)" else 1 for cb, en in regex_entries]
            exist = {i[1] for i in getattr(self, "excluded_toc_entries", [])}
            # 通过iid(索引)直接从_curr_toc提取原始title和href
            new_items = [(self._curr_toc[int(i)].get('title', ''), self._curr_toc[int(i)]['href']) for i in tree.selection()]
            self.excluded_toc_entries = getattr(self, "excluded_toc_entries", []) + [x for x in new_items if x[1] not in exist]
            self.toc_data = self._curr_toc; dialog.destroy()
        ttk.Button(inner_box, text="追加排除条目/正则追加&分割子章节", command=on_confirm).pack(side="left", padx=5)

    def _get_spine_ordered_files(self, opf_path):
        """获取按 Spine 顺序排列的 HTML 文件列表"""
        soup = BeautifulSoup(opf_path.read_text('utf-8'), 'xml')
        m = {it['id']: it['href'] for it in soup.find('manifest').find_all('item')}
        return [f for r in soup.find('spine').find_all('itemref') if (idr := r.get('idref')) and (href := m.get(idr)) and (f := opf_path.parent / href)
                and f.exists() and f.suffix.lower() in ['.html', '.xhtml', '.htm']]

    def _clean_title(self, html_fragment):
        """统一标题清洗 处理多余标签及空格"""
        soup = BeautifulSoup(html_fragment, 'html.parser')
        for img in soup.find_all('img'): img.decompose() # 移除所有图片标签，避免 alt 属性干扰标题
        t = soup.get_text().replace('\u3000', ' ').replace('\xa0', ' ').strip() # 直接取 text，并处理全角/半角空格
        return ' '.join(t.split()) # 将多个连续空格合并为一个

    @staticmethod
    def _anchor_of(href):
        """取href内的锚点(无锚点返回None)"""
        return href.split('#', 1)[1] if (href and '#' in href) else None

    @staticmethod
    def _split_dests(hf, opf_dir, count, is_empty_prefix, cur_h):
        """分段目标文件(OPF相对路径): 首段复用原文件时为原文件, 其余为 _spt_ 序列文件"""
        return [cur_h if (i == 0 and is_empty_prefix) else
                (hf.parent / f"{hf.stem}_spt_{(i if is_empty_prefix else i + 1):03d}.xhtml").relative_to(opf_dir).as_posix()
                for i in range(count)]

    def _map_split_anchors(self, raw, file_ents, starts, dests, cur_h):
        """既有目录条目的锚点 -> 分割后的目标文件(仅返回真正迁移到spt文件的锚点)
        分割后原文件不再包含这些id, 不迁移既会变成死链又会与新条目重复"""
        moved = {}
        for e in file_ents:
            if not (anc := self._anchor_of(e['href'])): continue
            pos = raw.find(f'id="{anc}"') if raw else -1
            if pos < 0 and raw: pos = raw.find(f"id='{anc}'")
            if pos < 0: continue # 锚点在正文里找不到(死锚点) 交给原有逻辑保留
            if not starts or pos < starts[0]: continue # 首个匹配条目前的首部留在原文件(无匹配时整份留在原文件), 锚点不迁移
            seg = max(i for i, s in enumerate(starts) if s <= pos) # 定位所属分段(上面已保证 pos >= starts[0])
            if seg < len(dests) and dests[seg] != cur_h: moved[anc] = dests[seg]
        return moved

    def _internal_split_logic(self, patterns, current_toc, temp_dir, split_rules=None):
        """章节分割预览逻辑"""
        try: rules = re.compile("|".join(f"(?:{p})" for p in patterns))
        except: return None
        if not hasattr(self, "_fcache"): self._fcache = {}
        opf, new_toc, dep, s_rules = self._get_opf_path(Path(temp_dir)), [], 0, split_rules or []
        # 按文件名归组保留全部条目: 同一xhtml常被多条锚点条目拆成多节, 按文件名建单值字典会丢掉其余条目
        by_file = {}
        for t in current_toc: by_file.setdefault(Path(t['href'].split('#')[0]).name, []).append(t)
        # nav/ncx为目录文档而非正文 排除避免正则命中landmarks等结构切坏nav(如里程碑标题)
        meta_files = {p for p in EpubNCXGenerator.find_nav_path(opf).values() if p}
        seen = set()  # (title, href)去重: 首行复用原文件时正则条目可能与既有条目(如あとがき自动补全)完全相同
        for hf in self._get_spine_ordered_files(opf):
            if hf.resolve() in meta_files: continue
            n = hf.name; file_ents = by_file.pop(n, [])
            added = [dict(e) for e in file_ents] # 副本入列, 不改调用方的_init_toc
            new_toc.extend(added)
            if added: dep = added[-1].get('depth', 0) # 以最后一条的层级为子级基准
            seen.update((e.get('title', ''), e['href']) for e in added)
            if not hf.exists(): continue
            if n not in self._fcache: self._fcache[n] = hf.read_text('utf-8', 'ignore')
            c = self._fcache[n]
            if not (ms := list(rules.finditer(c))): continue
            # 安全回退机制:找最近的\n或块级标签，且绝对不超越body的起点
            body_m = re.search(r'<body[^>]*>', c, re.I)
            body_end = body_m.end() if body_m else 0
            starts = []
            for m in ms:
                nl, blks = c.rfind('\n', 0, m.start()) + 1, list(re.finditer(r'<(?:p|div|h[1-6]|li|section|article)\b', c[:m.start()], re.I))
                starts.append(max(nl, blks[-1].start() if blks else 0, body_end))
            # 首行判定:剥离标签/实体/空白后无文本，且无图片标签，则视为首部
            pre = c[body_end:starts[0]]
            is_empty_prefix = not re.sub(r'&#?\w+;|\s+', '', re.sub(r'<[^>]+>', '', pre)) and not re.search(r'<(img|image|svg)\b', pre, re.I)
            cur_h = hf.relative_to(opf.parent).as_posix()
            dests = self._split_dests(hf, opf.parent, len(ms), is_empty_prefix, cur_h)
            moved = self._map_split_anchors(c, file_ents, starts, dests, cur_h)
            # 预览侧同步锚点迁移(仅改入列副本) 并统计已被既有条目覆盖的分段, 与_apply_regex_split保持一致
            for e in added:
                if (anc := self._anchor_of(e['href'])) in moved: e['href'] = f"{moved[anc]}#{anc}"
            covered = {(moved.get(a, cur_h) if (a := self._anchor_of(e['href'])) else cur_h) for e in file_ents}
            for i, m in enumerate(ms):
                # 匹配层级(1=同级, 2=子级)，计算相对深度
                matched = m.group()
                lvl = next((r[2] for r in s_rules if re.search(f"(?:{r[0]})", matched)), 2)
                # 支持正则多捕获组提取拼合成标题(区分有无捕获组)
                t_clean = self._clean_title(" ".join(g for g in m.groups() if g and g.strip())) if m.groups() else self._clean_title(matched)
                href = dests[i]
                if href in covered: continue # 该分段已有目录条目(锚点已迁移) 不再追加重复条目
                if (t_f := (t_clean or f"空条目 父级第{i+1}次分割", href)) not in seen:  # 跳过与既有条目完全相同的正则条目
                    seen.add(t_f)
                    new_toc.append({'title': t_f[0], 'href': href, 'depth': dep + lvl - 1})
        for remain in by_file.values(): new_toc.extend(remain) # 保留失效条目
        return new_toc

    def _apply_regex_split(self, temp_dir, current_toc=None):
        """正则匹配子章节追加分割逻辑"""
        if not (rules := getattr(self, '_split_rules', [])): return current_toc
        opf_p, total = self._get_opf_path(Path(temp_dir)), 0
        n_split = n_seg = n_moved = 0 # 分割文件数/分段数/目录条目重定向数(仅统计用, 便于日志区分"没新增条目"与"没分割")
        # nav/ncx为目录文档而非正文 排除避免正则命中landmarks等结构切坏nav(如里程碑标题)
        meta_files = {p for p in EpubNCXGenerator.find_nav_path(opf_p).values() if p}
        # 锚点按spine顺序向前寻找(命中条目才更新), 找不到保持None走目录头部插入
        last_href = None
        regex = re.compile("|".join(f"(?:{r[0]})" for r in rules if r))
        # 按文件名归组保留全部条目: 同一xhtml常被多条锚点条目拆成多节, 按文件名建单值字典会丢掉同文件的其余条目
        by_file = {}
        for t in (current_toc or []): by_file.setdefault(Path(t['href'].split('#')[0]).name, []).append(t)
        TPL = ('<?xml version="1.0" encoding="UTF-8"?>\n<!DOCTYPE html>\n\n'
               '<html xml:lang="{l}" xmlns="http://www.w3.org/1999/xhtml" xmlns:epub="http://www.idpf.org/2007/ops">\n'
               '<head>\n<title>{t}</title>\n<link href="../css/style.css" rel="stylesheet" type="text/css"/>\n</head>\n'
               '<body>\n{c}\n</body>\n</html>')
        for hf in self._get_spine_ordered_files(opf_p):
            if hf.resolve() in meta_files: continue
            n = hf.name; file_ents = by_file.get(n, [])
            raw = hf.read_text('utf-8', 'ignore') if hf.exists() else None
            ms = list(regex.finditer(raw)) if raw else []
            cur_h = hf.relative_to(opf_p.parent).as_posix()
            starts, dests, moved, is_empty_prefix = [], [], {}, False
            if ms:
                # 安全回退机制:找最近的\n或块级标签，且绝对不超越body的起点
                body_m = re.search(r'<body[^>]*>', raw, re.I)
                body_end = body_m.end() if body_m else 0
                for m in ms:
                    nl, blks = raw.rfind('\n', 0, m.start()) + 1, list(re.finditer(r'<(?:p|div|h[1-6]|li|section|article)\b', raw[:m.start()], re.I))
                    starts.append(max(nl, blks[-1].start() if blks else 0, body_end))
                # 首行判定:剥离标签/实体/空白后无文本，且无图片标签，则视为首部与章节重合 会跳过br跟空标签(判定跳过不代表会删除这些标签)
                pre = raw[body_end:starts[0]]
                is_empty_prefix = not re.sub(r'&#?\w+;|\s+', '', re.sub(r'<[^>]+>', '', pre)) and not re.search(r'<(img|image|svg)\b', pre, re.I)
                dests = self._split_dests(hf, opf_p.parent, len(ms), is_empty_prefix, cur_h)
                # 既有条目的锚点在分割后落到spt文件里: 先迁移目录, 否则旧锚点变死链且与新条目重复
                moved = self._map_split_anchors(raw, file_ents, starts, dests, cur_h)
            # 已被既有目录条目覆盖的分段(迁移前指向原文件, 迁移后指向spt文件), 这些分段不再追加重复条目
            covered = {(moved.get(a, cur_h) if (a := self._anchor_of(e['href'])) else cur_h) for e in file_ents}
            if file_ents:
                # 插入基准: 本文件最后一条目录条目; 锚点已迁移时基准同步到迁移后的href(insert_sub_chapters按完整href精确定位)
                pe = file_ents[-1]; anc = self._anchor_of(pe['href'])
                last_href = f"{moved[anc]}#{anc}" if anc in moved else pe['href']
                logger.opt(colors=True).debug(f"<e>父级起始锚点:</> {n} -> {last_href}")
            # 锚点为None不再跳过,允许目录为空,进行分割并以头部插入创建第一条条目
            if not ms: continue
            # 提取元数据：如果原文件有则用原文件的，没有则默认 ja
            title = (re.search(r'<title>(.*?)</title>', raw, re.I) or [0, "Chapter"])[1]
            lang = (re.search(r'xml:lang="(.*?)"', raw, re.I) or [0, "ja"])[1]
            if moved: EpubNCXGenerator.remap_anchor_hrefs(opf_p, cur_h, moved) # 目录锚点跟随内容迁移(ncx/nav各写一次)
            n_split, n_seg, n_moved = n_split + 1, n_seg + len(ms), n_moved + len(moved)
            logger.opt(colors=True).debug(f"<w>正在分割文件: {n} | 当前锚点: {last_href or '<y>(无锚点→目录头部)</y>'}</>")
            ivs, subs = starts + [len(raw)], []
            # 若首部为空 沿用原文件.否则仅保留匹配条目前的内容，匹配条目后的内容正常切割出新文件
            hf.write_text(raw[:ivs[1 if is_empty_prefix else 0]].split("</body>")[0] + "\n</body>\n</html>", 'utf-8')
            # 依规则原序提取子章节信息 (1=同级/父, 2=子级)
            created = [] # 新建的spt文件(与目录条目分开收集: 分段已有目录条目时条目跳过, 但文件仍要登记进OPF)
            for i, m in enumerate(ms):
                # 直接从 rules 匹配层级 (r[0]=pattern, r[2]=level)，匹配不到则默认为 2
                depth = next((r[2] for r in rules if re.search(f"(?:{r[0]})", m.group())), 2)
                # 支持正则多捕获组提取拼合成标题(区分有无捕获组)
                t_clean = self._clean_title(" ".join(g for g in m.groups() if g and g.strip())) if m.groups() else self._clean_title(m.group())
                t_clean = t_clean or f"空条目 父级第{i+1}次分割"
                # 判定：如果是首行重复则复用原文件路径，否则生成spt序列文件
                use_orig = (i == 0 and is_empty_prefix)
                spt_idx = i if is_empty_prefix else i + 1 # 动态调整spt序号
                sid = f"{hf.stem}_s0" if use_orig else f"{hf.stem}_spt_{spt_idx:03d}"
                shref = dests[i]
                if not use_orig:
                    (hf.parent / f"{sid}.xhtml").write_text(TPL.format(l=lang, t=title, c=raw[ivs[i]:ivs[i+1]].split("</body>")[0].strip()), 'utf-8')
                    created.append({'id': sid.replace('.', '_'), 'href': shref})
                # 该分段已有目录条目(原锚点条目, 已迁移到同一文件) 再追加就重复了
                if shref in covered:
                    logger.opt(colors=True).debug(f"<r>跳过重复条目(该分段已有目录条目):</r> <w>标题={t_clean}, 文件={shref}</w>")
                    continue
                s = {'id': sid.replace('.', '_'), 'href': shref, 'title': t_clean, 'depth': depth}
                subs.append(s)
                logger.debug(f"匹配条目{'(首行复用)' if use_orig else ''}: 标题={s['title']}, 层级={s['depth']}, 文件={shref.split('/')[-1]}")
            # OPF 原位插入(Manifest 紧跟原文件，Spine 保持顺序) 按创建的spt文件登记, 与目录条目是否追加无关
            if created:
                soup = BeautifulSoup(opf_p.read_text('utf-8'), 'xml')
                if (old_it := soup.find('item', href=cur_h)) and (old_rf := soup.find('itemref', idref=old_it['id'])):
                    for c in created:
                        if not soup.find('item', id=c['id']):
                            old_it.insert_after(ni := soup.new_tag('item', id=c['id'], href=c['href'], **{'media-type': 'application/xhtml+xml'}))
                            old_it = ni
                    for c in reversed(created):
                        old_rf.insert_after(soup.new_tag('itemref', idref=c['id']))
                    opf_p.write_text(str(soup), 'utf-8')
            if not subs: continue  # 无可追加条目时跳过目录插入(规避subs[-1]取默认值越界), 文件与OPF已在上方处理
            try:
                # last_href为None时insert_sub_chapters走无锚点头部插入
                if (added := EpubNCXGenerator.insert_sub_chapters(opf_p, last_href, subs)):
                    total += added
                    # 锚点更新逻辑：反向查找最后一个同级(depth=1)节点，规避全量列表生成跟层级塌陷.depth=2次级节点不更新，保持原父级锚点
                    # 兜底:无depth=1且无锚点(全2级已头部插为顶级)时取最后一条, 否则锚点恒为None每轮插头部顺序颠倒
                    l1_href = next((s['href'] for s in reversed(subs) if s.get('depth', 2) == 1), subs[-1]['href'] if not last_href else None)
                    if l1_href:
                        old_h, last_href = last_href, l1_href
                        logger.opt(colors=True).debug(f"<w>锚点更新(同级)</>: {old_h} -> {last_href} (新增 {added} 章节)")
            except Exception as e: logger.error(f"插入章节失败: {e}")
        if total > 0: logger.info(f"追加/分割章节完成: 共 {total} 条子章节")
        elif n_split: logger.info(f"分割章节完成: {n_split} 个文件切成 {n_seg} 段, 目录条目重定向 {n_moved} 条(该批分段已有目录条目, 未新增)")
        return current_toc

    def show_exclude_list_dialog(self):
        """章节合并排除的列表管理"""
        if not hasattr(self, '_exclude_initialized'):
            file_data = []
            try:
                with open(self.config_file, 'r', encoding='utf-8') as f:
                    content = f.read().split('[ExcludeTocEntries]', 1)[-1].split('[', 1)[0]
                    for line in (l.strip() for l in content.splitlines() if '|' in l):
                        parts = (line.split('=', 1)[-1] if '=' in line else line).split('|', 1)
                        file_data.append(tuple(p.strip() for p in parts))
            except: pass
            mem = getattr(self, 'excluded_toc_entries', []) or []
            # 初始合并去重（标题+href一致才去重）
            self.excluded_toc_entries = mem + [i for i in file_data if i not in mem]
            self._exclude_initialized = True

        d = tk.Toplevel(self.root); d.title("已排除的合并章节列表")
        d.bind('<Configure>', self.win_size.setup(d, "show_exclude_list", f"500x400+{self.root.winfo_x()+50}+{self.root.winfo_y()+30}"), add='+'); d.focus_force()
        f_tree = ttk.Frame(d); f_tree.pack(fill="both", expand=True, padx=5, pady=5)
        tree = ttk.Treeview(f_tree, columns=("t", "h"), show="headings", selectmode="extended")
        sb = ttk.Scrollbar(f_tree, orient="vertical", command=tree.yview); tree.configure(yscrollcommand=sb.set)
        sb.pack(side="right", fill="y"); tree.pack(side="left", fill="both", expand=True)
        [tree.heading(c, text=t) or tree.column(c, width=w) for c, t, w in [("t", "目录名称", 300), ("h", "HTML文件", 150)]]
        [tree.insert("", "end", values=v) for v in self.excluded_toc_entries]

        sync = lambda: setattr(self, 'excluded_toc_entries', [tuple(tree.item(i, 'values')) for i in tree.get_children()])
        #拽排序逻辑
        tree.bind("<ButtonPress-1>", lambda e: setattr(tree, 's', tree.identify_row(e.y)), add='+')
        tree.bind("<B1-Motion>", lambda e: (t := tree.identify_row(e.y)) and t != getattr(tree, 's', '') and (tree.move(tree.s, '', tree.index(t)), sync()))
        def edit(e):
            if not (item := tree.identify_row(e.y)) or not (col := tree.identify_column(e.x)): return
            idx, (x, y, w, h) = int(col[1:])-1, tree.bbox(item, col)
            ent = tk.Entry(tree, relief="flat", highlightthickness=1); ent.place(x=x, y=y, width=w, height=h)
            ent.insert(0, tree.item(item, 'values')[idx]); ent.focus()
            save = lambda *a: [tree.item(item, values=[(ent.get() if i==idx else v) for i,v in enumerate(tree.item(item,'values'))]), ent.destroy(), sync()]
            ent.bind('<Return>', save); ent.bind('<FocusOut>', save)
        menu = tk.Menu(d, tearoff=0)
        menu.add_command(label="添加空白条目", command=lambda: [tree.insert('', 'end', values=("1", "1")), sync()])
        menu.add_command(label="删除选中条目", command=lambda: [tree.delete(*tree.selection()), sync()])
        tree.bind('<Double-1>', edit); tree.bind('<Delete>', lambda e: menu.invoke(1))
        tree.bind('<Button-3>', lambda e: [tree.selection_set(r) if not tree.selection() and (r:=tree.identify_row(e.y)) else None, menu.post(e.x_root, e.y_root)])
        ttk.Button(d, text="关闭", command=d.destroy).pack(side="bottom", pady=5)

    def show_class_list(self):
        """class样式收集分析对话框"""
        if not getattr(self, 'epub_path', None): return messagebox.showwarning("警告", "请先选择EPUB文件")
        if not hasattr(self, 'temp_style_content'): self.temp_style_content = ""
        ClassList(self.root, self.epub_path, 
                  lambda: self.temp_style_content, 
                  lambda v: setattr(self, 'temp_style_content', v), 
                  lambda v: setattr(self, 'temp_style_content', self.temp_style_content + v),
                  self._settings_vars_dict['max_workers_var'].get(),
                  self.win_size,
                  self.text_search_terms, self.style_filter_terms,
                  self.config_file,
                  self.text_search_history, self.style_filter_history,
                  getattr(self, 'tag_menu_terms', None),
                  getattr(self, 'replace_history', None), getattr(self, '_search_state', None),
                  getattr(self, '_reader_settings', None))

    def save_app_settings(self, return_config=False):
        """保存到配置文件，或返回ConfigParser对象"""
        config = configparser.ConfigParser(interpolation=None)  # 关闭插值: 词条/正则值含%时__setitem__会抛invalid interpolation syntax(读取侧早已同款关闭)
        config['AppSettings'] = {k: str(v.get()) for k, v in self._settings_vars_dict.items()}
        if self.win_size._states: self.win_size.save(config)
        if entries := getattr(self, 'excluded_toc_entries', []):
            config['ExcludeTocEntries'] = {str(i): f"{t}|{h}" for i, (t, h) in enumerate(entries)}
        _ps = getattr(self, '_search_state', {})
        config['ClassListState'] = {'text_terms': ClassList.write_terms(self.text_search_terms),
                                    'style_terms': ClassList.write_terms(self.style_filter_terms),
                                    'style_history': ClassList.write_terms(getattr(self, 'style_filter_history', [])[-10:]),
                                    'tag_terms': ClassList.write_terms(getattr(self, 'tag_menu_terms', None) or ['h3','p','span']),
                                    'search_history': ClassList.write_terms(getattr(self, 'text_search_history', [])[-10:]),
                                    'replace_history': ClassList.write_terms(getattr(self, 'replace_history', [])[-10:]),
                                    'replace_mode': '1' if _ps.get('replace_mode') else '0',
                                    'global_match': '1' if _ps.get('global_match') else '0',
                                    'toc_mode': _ps.get('toc_mode') or 'collapsed',
                                    'image_scope': 'chapter' if _ps.get('chapter_only') else 'global',
                                    'toc_anchor': '1' if _ps.get('toc_anchor') else '0'}
        _rs = getattr(self, '_reader_settings', {})
        _pv = _rs.get('pinned')  # 缺失(从未切换)= '' 空值, 载入时据此恢复"未设置"状态(弹窗态默认置顶)
        config['ReaderSettings'] = {'reader_mode': '1' if _rs.get('reader_mode') else '0',
                                    'theme': _rs.get('theme') or 'light',
                                    'size': str(int(_rs.get('size') or 12)),
                                    'font': _rs.get('font') or '宋体',
                                    'layout': _rs.get('layout') if _rs.get('layout') in ('float', 'docked') else 'float',
                                    'img_ratio': f"{float(_rs.get('img_ratio', 0.8) or 0.8):g}",
                                    'pinned': '' if _pv is None else ('1' if _pv else '0')}
        if return_config: return config
        try:
            import io
            with io.StringIO() as buf:
                config.write(buf)
                content = f"{buf.getvalue().strip()}\n\n{self.regex_manager.get_rules_content()}\n"
            self.config_file.write_text(content, encoding='utf-8')
            logger.info(f"设置已保存到: {self.config_file}")
        except Exception as e: logger.error(f"保存设置失败: {e}")

    def load_app_settings(self):
        """用 configparser 读取配置（跳过正则段）"""
        if not self.config_file.exists(): return logger.warning(f"配置文件不存在: {self.config_file}")
        try:
            config = configparser.ConfigParser(interpolation=None)  # 关闭插值 防止词条含%时读取报错
            config.read_string(self.config_file.read_text('utf-8').split('[RegexRules]', 1)[0])
            if 'AppSettings' in config:
                sec = config['AppSettings']
                for name, var in self._settings_vars_dict.items():
                    if name in sec:
                        var.set(sec.getboolean(name) if isinstance(var, tk.BooleanVar) else sec[name])
            if 'ExcludeTocEntries' in config:
                self.excluded_toc_entries = [tuple(v.split('|', 1)) for _, v in config.items('ExcludeTocEntries') if '|' in v]
            if 'ClassListState' in config:
                sec = config['ClassListState']
                self.text_search_terms = ClassList.read_terms(sec.get('text_terms', ''))
                self.style_filter_terms = ClassList.read_terms(sec.get('style_terms', ''))
                self.style_filter_history = ClassList.read_terms(sec.get('style_history', ''))
                self.tag_menu_terms = ClassList.read_terms(sec.get('tag_terms', '')) or ['h3', 'p', 'span']
                self.text_search_history = ClassList.read_terms(sec.get('search_history', ''))
                self.replace_history = ClassList.read_terms(sec.get('replace_history', ''))
                self._search_state = {'replace_mode': sec.getboolean('replace_mode', False),
                                      'global_match': sec.getboolean('global_match', False),
                                      'toc_mode': sec.get('toc_mode', 'collapsed'),
                                      'chapter_only': sec.get('image_scope', 'global') == 'chapter',
                                      'toc_anchor': sec.getboolean('toc_anchor', False)}
            if 'ReaderSettings' in config:
                sec = config['ReaderSettings']
                try: rsize = sec.getint('size', 12)
                except Exception: rsize = 12
                try: rratio = float(sec.get('img_ratio', 0.8) or 0.8)  # 阅读窗图片高度占比
                except Exception: rratio = 0.8
                self._reader_settings = {'reader_mode': sec.getboolean('reader_mode', False),
                                         'theme': sec.get('theme', 'light') if sec.get('theme', 'light') in ('light', 'dark') else 'light',
                                         'size': max(8, min(24, rsize)),
                                         'font': sec.get('font', '宋体') or '宋体',
                                         'layout': sec.get('layout', 'float') if sec.get('layout', 'float') in ('float', 'docked') else 'float',
                                         'img_ratio': max(0.2, min(1.0, rratio))}
                _pv = (sec.get('pinned') or '').strip()  # 空/缺失 = 从未手动切换过置顶(保持"未设置", 弹窗态默认置顶)
                if _pv: self._reader_settings['pinned'] = sec.getboolean('pinned', False)
            if hasattr(self, 'regex_manager'): self.regex_manager.set_log_level(self.log_level_var.get())
            logger.info(f"加载配置:[{self.log_level_var.get()}] {self.config_file}")
        except Exception as e: logger.error(f"加载配置失败: {e}")

    def reset_app_settings(self):
        """重置所有设置为控件默认值，并重置正则规则"""
        [var.set(True) if isinstance(var, tk.BooleanVar)
        else var.set(
            'em-sesame|em-dot' if name == 'class_name_var' else
            "-f webp -q80 -H1300 -W1200 -s1.0 -A -w8" if name == 'image_params_var' else
            'hr+br' if name == 'merge_separator_var' else
            '-' if name == 'merge_remove_blank_lines_var' else
            '3' if name == 'merge_limit_blank_lines_var' else
            'Auto' if name == 'max_workers_var' else
            '')
        for name, var in self._settings_vars_dict.items()]
        self._reader_settings.update({'reader_mode': False, 'theme': 'light', 'size': 12, 'font': '宋体',
                                      'layout': 'float', 'img_ratio': 0.8})
        self._reader_settings.pop('pinned', None)  # 重置置顶为"未设置": 弹窗态回到默认置顶, 停靠态默认不置顶
        # 同步重置正则规则
        if hasattr(self, 'regex_manager'): self.regex_manager.reset_to_default()

class WinSize:
    def __init__(self, config_file=None):
        self._states = {}
        if config_file and config_file.exists():
            try:
                c = config_file.read_text('utf-8').split('[WinSize]', 1)[1].split('[', 1)[0]
                self._states = {k.strip(): v.strip() for l in c.splitlines() if '=' in l for k, v in [l.split('=', 1)]}
            except Exception: pass

    def clear(self):
        self._states = {}
        logger.info("已清空内存WinSize数值")

    def setup(self, window, key, default_geom, mode=None):
        """应用位置并返回专属防抖记录器。内部自动处理坐标纠偏与边界保底。"""
        geom = self._states.get(key) or default_geom
        if (m := __import__('re').match(r"(\d+)x(\d+)([-+]-?\d+)([-+]-?\d+)", geom)):
            w, h, x, y = [int(s.replace('+-', '-').replace('-+', '-').replace('--', '+')) for s in m.groups()]
            sw, sh = window.winfo_screenwidth(), window.winfo_screenheight()
            # 级联逻辑
            if mode == 'cascade':
                ex = {(t.winfo_x(), t.winfo_y()) for t in window.master.winfo_children() if isinstance(t, tk.Toplevel) and t != window}
                while any(abs(x - ex_x) < 10 and abs(y - ex_y) < 10 for ex_x, ex_y in ex): x, y = x + 30, y + 30
            # 3. 边界保底：强制回正，防止记录负值
            x, y = max(0, min(x, sw - w)), max(0, min(y, sh - h))
            try: window.geometry(f"{w}x{h}+{x}+{y}")
            except Exception: pass

        def recorder(e=None):
            # 闭包记录器 自带过滤和防抖
            if e and e.widget != window: return
            if hasattr(window, '_ds'): window.after_cancel(window._ds)
            window._ds = window.after(500, lambda: self._states.update({key: window.winfo_geometry()}) if window.winfo_exists() else None)
        return recorder

    def save(self, config):
        config['WinSize'] = self._states

if __name__ == "__main__":
    multiprocessing.freeze_support()
    logger.info("程序初始化")
    root = TkinterDnD.Tk()
    processor = EpubProcessor(root)
    def on_app_close():
        """主程序关闭: 先走各Toplevel(class窗口等)自身关闭协议(定时器清理/搜索历史局部保存),
        再递归解绑<Destroy>阻断tkdnd已删Tcl命令的二次deletecommand, 最后逐个容错销毁。
        直接root.destroy()级联销毁会在class窗口/预览窗的tkdnd组件处中途抛
        "can't delete Tcl command"中断销毁(同class_list.on_class_list_close的既有修复)"""
        for c in list(root.children.values()):
            if isinstance(c, tk.Toplevel):
                try:
                    h = c.tk.call('wm', 'protocol', c._w, 'WM_DELETE_WINDOW')  # 查询已注册的关闭协议处理器
                    if h: c.tk.call(h)  # class窗口等走自身清理流程(内部已容错 且会销毁自身)
                except Exception: pass
        def _unbind_destroy_recursive(w):
            for c in w.winfo_children():
                try: c.unbind('<Destroy>')
                except Exception: pass
                _unbind_destroy_recursive(c)
        try: root.unbind('<Destroy>')
        except Exception: pass
        _unbind_destroy_recursive(root)
        for c in list(root.children.values()):
            try: c.destroy()
            except tk.TclError: pass
        # root自身同样可能登记了已被回调自行删除的同名Tcl命令, 先注销登记再销毁, 否则报"can't delete Tcl command"
        try: _safe_destroy(root)
        except tk.TclError as e: logger.warning(f"主窗口销毁告警(可忽略): {e}")
    root.protocol("WM_DELETE_WINDOW", on_app_close)
    atexit.register(lambda: [shutil.rmtree(d, ignore_errors=True) for d in getattr(processor, '_exclude_tempdirs', set())])
    logger.info("进入主循环")
    root.mainloop()