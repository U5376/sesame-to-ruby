"""EPUB源码的轻量阅读视图变换。

纯阅读模式: body内外源码标签全部剥离(图片标签仅保留供渲染时替换成图片, 不显示源码);
ruby拆成base+rt区间供内嵌窗口上标渲染, h1-h6记录为粗体区间。
返回显示文本、源码偏移映射、ruby窗口信息、标题粗体区间、图片位置、分隔线位置。

换行规则(与正文一致): 块级元素之间空一行, <br>只换行(续行不缩进), <hr>画一条分隔线,
源码里的排版空白(缩进/换行)按HTML规则折叠, 不会变成多余的空行。
"""

import bisect
import html
import re
from collections import namedtuple
from dataclasses import dataclass, field
from typing import Dict, List, Optional, Sequence, Tuple

RubyUnit = namedtuple('RubyUnit', 'start base rt src src_end')


@dataclass
class ReaderView:
    text: str = ''
    src_map: List[int] = field(default_factory=list)
    rubies: List[RubyUnit] = field(default_factory=list)
    headings: List[Tuple[int, int, int]] = field(default_factory=list)
    images: List[Tuple[int, str]] = field(default_factory=list)
    rules: List[int] = field(default_factory=list)
    img_inline: set = field(default_factory=set)  # 行内图(同行还有其它文字)的显示偏移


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
_IMG_PH = '\uFFFC'    # 图片占位符(1个索引位)
_RULE_PH = '\uFFFD'   # 分隔线占位符(1个索引位)
# 判断"这行除了图片还有没有文字"时不算作文字的内容:
# 排版空白/全角空格/其它图片与分隔线占位/未处理的分隔线标记
_LINE_BLANK_CHARS = frozenset(' \t\r\n\u3000\xa0' + _IMG_PH + _RULE_PH + _HR_MARK)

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


def _append(text_buf, map_buf, ch, src_pos):
    text_buf.append(ch)
    map_buf.append(src_pos)


def _append_span(text_buf, map_buf, text, src_pos):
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
    m = _TAG_HEAD_RE.match(token)
    if not m:
        return None, False, False
    closing = bool(m.group(1))
    name = m.group(2).lower()
    selfclose = token.rstrip().endswith('/>')
    return name, closing, selfclose


def _transform(body, body_start, keep_unknown=False):
    out, out_map = [], []
    ruby_depth = 0
    rt_depth = 0
    suppress_depth = 0
    suppress_kind = None
    heading_depth = 0
    heading_level = 0
    pos = 0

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

        # h1-h6: 用控制字符包住内容, 后面统一提取成粗体区间(显示层按区间设tag)
        if name in _HEADING_TAGS:
            if closing:
                if heading_depth:
                    _append(out, out_map, _H_END, body_start + m.start())
                    _append(out, out_map, _PARA_MARK, body_start + m.start())
                    heading_depth -= 1
            elif not selfclose:
                level = int(name[1])
                if not heading_depth:  # 嵌套时只认最外层级别
                    heading_level = level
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
            _append(out, out_map, _PARA_MARK, body_start + m.start())
            continue

        if name in _BLOCK_TAGS and (closing or selfclose):
            _append(out, out_map, _BR_MARK, body_start + m.start())
            continue

        if name in _KNOWN_TAGS:
            continue

        if keep_unknown:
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
        for off, _src in images:
            li = bisect.bisect_right(starts, off) - 1
            for i in range(starts[li], ends[li]):
                if i != off and full[i] not in _LINE_BLANK_CHARS:
                    img_inline.add(off)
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
    text, src_map, rubies, headings, images, img_inline = _extract_images(text, src_map, source, rubies, headings)
    text, src_map, rules = _extract_rules(text, src_map)
    return ReaderView(text, src_map, rubies, headings, images, rules, img_inline)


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
    实测(4.3万字日文): 原逐字调用扫描约22ms -> 约6ms; 纯ASCII 39k: 约19ms -> 约8ms。"""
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
    """一种样式(正文/粗体/注音)的度量。"""

    __slots__ = ('measure', 'ascent', 'descent', 'linespace')

    def __init__(self, measure, ascent, descent, linespace):
        self.measure = measure
        self.ascent = ascent
        self.descent = descent
        self.linespace = linespace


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
    index: int = 0
    y_top: float = 0.0
    baseline: float = 0.0
    height: float = 0.0
    cells: List[Cell] = field(default_factory=list)
    start: int = 0
    end: int = 0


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
        self.lines = lines
        self.width = width
        self.default_style = default_style
        self.pad_x = float(pad_x)
        self.total_height = (lines[-1].y_top + lines[-1].height) if lines else 0.0
        self._tops = [ln.y_top for ln in lines]
        self._char_xs_fn = None

    def line_index_at_y(self, y: float) -> int:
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
        if cell._xs is None and self._char_xs_fn is not None:
            self._char_xs_fn(cell)
        return cell._xs or []

    def _offset_in_text(self, cell: Cell, x: float) -> int:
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
        for ln in self.lines:
            if ln.end < start or ln.start > end:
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
        xs = self._xs_of(cell)
        if len(xs) < 2:
            return cell.x
        i = max(0, min(offset - cell.start, len(xs) - 1))
        return xs[i]

    def offset_y(self, offset: int) -> float:
        if not self.lines:
            return 0.0
        return self.lines[self.line_of_offset(offset)].y_top


class LayoutEngine:
    """把 (文本, 原子盒, 样式区间) 排成行盒。"""

    def __init__(self, styles: Dict[str, StyleMetrics]):
        self.styles = styles
        self._mw: Dict[Tuple[str, str], float] = {}
        self._char_w: Dict[str, Dict[str, float]] = {}  # 样式 -> {单字: 宽度}

    def measure(self, style: str, text: str) -> float:
        if not text:
            return 0.0
        key = (style, text)
        w = self._mw.get(key)
        if w is None:
            w = float(self.styles[style].measure(text))
            self._mw[key] = w
        return w

    def layout_iter(self, text: str, boxes: Sequence[InlineBox] = (),
                    style_ranges: Sequence[Tuple[int, int, str]] = (),
                    width: float = 600.0, default_style: str = 'base',
                    rt_style: str = 'rt', ruby_gap: float = 1.0,
                    pad_x: float = 0.0, pad_y: float = 0.0,
                    line_spacing: float = 1.0):
        # 生成器版: 每排一段 yield 一次, 调用方可边排边显示(窗口先出来, 内容再补)
        # (排版本身纯计算, 只是在主线程跑, 不碰 Tk)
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

        run_parts: List[str] = []
        run_start = 0
        run_style = default_style
        run_w = 0.0

        ri = 0

        def _style_at(off):
            nonlocal ri
            while ri < len(ranges) and ranges[ri][1] <= off:
                ri += 1
            if ri < len(ranges) and ranges[ri][0] <= off:
                return ranges[ri][2]
            return default_style

        def _range_end(off):
            if ri < len(ranges) and ranges[ri][0] <= off:
                return ranges[ri][1]
            return None

        def flush_run():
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
                                  linespace, ruby_gap, spacing)
            cells = []
            x = pad_x
            run_w = 0.0

        i = 0
        n = len(text)
        kinds = _kind_seq(text)  # 逐字分类码(热循环按下标取值, 不走函数调用)
        bi = 0
        nb = len(box_offsets)
        _yield_at = 0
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
                w = self._box_width(b, default_style, rt_style)
                if cells and x + w > limit + EPS:
                    flush_line()
                cell = Cell(kind='box', x=x, width=w, start=b.offset,
                            end=b.offset + b.span, box=b)
                cells.append(cell)
                x += w
                i += b.span
                bi += 1
                continue

            ch = text[i]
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
                    cw = self._char_w.get(st)
                    if cw is None:
                        cw = self._char_w[st] = {}
                    p = pos
                    while p < nxt:
                        piece = text[p]
                        w = cw.get(piece)
                        if w is None:
                            w = float(self.styles[st].measure(piece))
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
                    pos = nxt
                    continue
                piece = text[pos:nxt]
                if not piece:
                    break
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
            if i - _yield_at >= 2000:
                _yield_at = i
                yield lines

        flush_line()
        yield lines

    def layout(self, text: str, boxes: Sequence[InlineBox] = (),
               style_ranges: Sequence[Tuple[int, int, str]] = (),
               width: float = 600.0, default_style: str = 'base',
               rt_style: str = 'rt', ruby_gap: float = 1.0,
               pad_x: float = 0.0, pad_y: float = 0.0,
               line_spacing: float = 1.0) -> Layout:
        # 一次性排完(内部消费生成器)
        lines = []
        for lines in self.layout_iter(text, boxes, style_ranges, width,
                                      default_style, rt_style, ruby_gap, pad_x, pad_y,
                                      line_spacing):
            pass
        return self.merge(lines, width, default_style, pad_x)

    def merge(self, lines: List[Line], width: float, default_style: str = 'base',
              pad_x: float = 0.0) -> Layout:
        # 把(分块)排版结果合成一个 Layout
        lay = Layout(lines, width, default_style, pad_x)
        lay._char_xs_fn = self._char_positions
        return lay

    def _char_positions(self, cell: Cell) -> List[float]:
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
                     blank_at: Optional[int] = None) -> float:
        # 行距: 把多出来的高度对半分到行上下, 字仍在视觉中线(而不是贴顶)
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
                center = baseline - (ascent - descent) / 2.0
                top = center - b.height / 2.0
                bottom = center + b.height / 2.0
                limit_top = y + extra_top
                if top < limit_top:
                    shift = limit_top - top
                    extra_top += shift
                    baseline += shift
                    top += shift
                    bottom += shift
                cell.top = top
                cell.bottom = bottom
                if bottom > baseline + descent + extra_bottom:
                    extra_bottom = bottom - (baseline + descent)
        height = extra_top + linespace + extra_bottom
        if cells:
            start = cells[0].start
            end = cells[-1].end
        else:
            start = int(blank_at or 0)
            end = start + 1
        lines.append(Line(index=index, y_top=y, baseline=baseline, height=height,
                          cells=list(cells), start=start, end=end))
        return y + height

    def _rt_ascent(self, b: InlineBox) -> float:
        return float(self.styles.get('rt', self.styles['base']).ascent)