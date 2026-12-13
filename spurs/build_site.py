# -*- coding: utf-8 -*-
"""
马刺新闻雷达 - 静态站点生成器 v2
=====================================
运行一次：抓取赛程 / 新闻 / 回放视频，增量写入本地 SQLite，再从数据库渲染 index.html。

用法：
  python build_site.py              # 刷新数据并重建 index.html
  python build_site.py --no-video   # 跳过回放抓取（只用库里已有链接）
  python build_site.py --seasons 6  # 指定回溯赛季数（默认 6）

数据源：
  - 赛程：腾讯体育 matchUnion/list（马刺 tid=24）
  - 回放/集锦：腾讯体育 kbs/matchVideoAll?mid=（回放链接由播放列表的 playUrl 提供）
  - 新闻：直播吧 NBA 资讯 news.zhibo8.com/nba/

本地数据：
  - data/spurs.db  SQLite：news(以 url 唯一) + matches(以 mid 唯一) + meta
  - 新闻只增不删：直播吧仅开放约 10 天窗口，脚本每次抓到的新链接做 upsert，旧记录永久保留。

GitHub Actions 定时运行本脚本，把 data.js、archive.js 和 data/spurs.db 提交回仓库。
已发布的页面直接读取仓库里的数据文件，因此更新数据不必重新发布界面。
"""
import argparse
import http.client
import json
import os
import re
import socket
import sqlite3
import ssl
import sys
import tempfile
import unicodedata
import time
import urllib.error
import urllib.request
from urllib.parse import urlsplit
from concurrent.futures import ThreadPoolExecutor
from datetime import date, datetime, timedelta, timezone

# 全站统一使用北京时间（固定 UTC+8）：不读运行机器/进程的时区设置，
# 保证脚本在 UTC、UTC+8 或任何其它时区的机器上跑出来的日期与时间都一致。
BJ_TZ = timezone(timedelta(hours=8))

BASE_DIR = os.path.dirname(os.path.abspath(__file__))
TEMPLATE = os.path.join(BASE_DIR, 'template.html')
OUTPUT = os.path.join(BASE_DIR, 'index.html')
# 数据外置：index.html 只留模板，数据由同目录的 data.js 以 <script src> 方式加载
# （file:// 下 script 标签可正常读取本地文件，fetch/XHR 则会被浏览器拦截）
DATA_JS = os.path.join(BASE_DIR, 'data.js')
ARCHIVE_JS = os.path.join(BASE_DIR, 'archive.js')
DATA_JS_GLOBAL = '__SPURS_DATA__'
ARCHIVE_JS_GLOBAL = '__SPURS_NEWS_ARCHIVE__'
DATA_DIR = os.path.join(BASE_DIR, 'data')
DB_PATH = os.path.join(DATA_DIR, 'spurs.db')

SPURS_ID = '24'
SPURS_KEYWORDS = ['马刺', '文班亚马']
NEWS_URL = 'https://news.zhibo8.com/nba/more.htm'
SCHEDULE_API = 'https://matchweb.sports.qq.com/matchUnion/list'
VIDEO_API = 'https://matchweb.sports.qq.com/kbs/matchVideoAll'
REFERER = 'https://sports.qq.com/kbsweb/teams.htm?cid=100000&tid=24'

NEWS_KEEP_DAYS = 10      # 直播吧页面可回溯天数
SEASONS_BACK = 6         # 默认回溯赛季数（含当前赛季）
# 赛季结束日已过、且库里已经有这么多场，就视为历史赛季，不再打赛程接口
FROZEN_SEASON_MIN_GAMES = 70
SCHEDULE_WORKERS = 4
# 首屏 data.js 至少带上「当前要展示的那场」开球日前 N 天的新闻，其余进 archive.js
FEATURED_NEWS_PAD_DAYS = 2
MAX_VIDEO_FETCH = 900    # 单次运行最多补抓多少场比赛的视频信息
VIDEO_WORKERS = 8
# 页面上内联多少天的新闻：新闻只挂到"同一天"的比赛，故与抓取窗口对齐（10 天）
RENDER_NEWS_DAYS = 10

# 新闻三段分类用的比赛时长估算（分钟）：结束时间 = 开球时间 + 该值
# 仅用于判断"赛中/赛后"的分界，NBA 一场含中场约 2.5 小时，属估算而非真实终场时间
MATCH_DURATION_MIN = 150

UA = ('Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 '
      '(KHTML, like Gecko) Chrome/120.0.0.0 Safari/537.36')

# ---- 伤病面板（数据源：ESPN 公开接口，无需 key，需带 UA）----
ESPN_BASE = 'https://site.api.espn.com/apis/site/v2/sports/basketball/nba'
ESPN_SPURS_ID = '24'
INJURY_FINISHED_RECENT = 9    # 最近已完赛取多少场
INJURY_UPCOMING_RECENT = 3    # 最近的未开赛取多少场（合计 12 场，含最近一场与下一场）
INJURY_CACHE_DAYS = 45        # 页面内联多少天内的伤病缓存（其余场次显示"未收录"）

# 库内对手中文名 -> ESPN displayName（用于赛程 events 匹配；夏季联赛等无对应队伍的留空）
TEAM_EN = {
    '76人': 'Philadelphia 76ers', '公牛': 'Chicago Bulls', '凯尔特人': 'Boston Celtics',
    '勇士': 'Golden State Warriors', '国王': 'Sacramento Kings', '太阳': 'Phoenix Suns',
    '奇才': 'Washington Wizards', '尼克斯': 'New York Knicks', '开拓者': 'Portland Trail Blazers',
    '快船': 'LA Clippers', '掘金': 'Denver Nuggets', '森林狼': 'Minnesota Timberwolves',
    '步行者': 'Indiana Pacers', '活塞': 'Detroit Pistons', '湖人': 'Los Angeles Lakers',
    '火箭': 'Houston Rockets', '灰熊': 'Memphis Grizzlies', '热火': 'Miami Heat',
    '爵士': 'Utah Jazz', '独行侠': 'Dallas Mavericks', '猛龙': 'Toronto Raptors',
    '篮网': 'Brooklyn Nets', '老鹰': 'Atlanta Hawks', '雄鹿': 'Milwaukee Bucks',
    '雷霆': 'Oklahoma City Thunder', '骑士': 'Cleveland Cavaliers', '魔术': 'Orlando Magic',
    '鹈鹕': 'New Orleans Pelicans', '黄蜂': 'Charlotte Hornets',
    '中国男篮': 'China', '广州龙狮': 'Guangzhou Loong Lions',
}
# ESPN displayName -> 中文队名（面板展示用）
TEAM_CN = {v: k for k, v in TEAM_EN.items()}
TEAM_CN['San Antonio Spurs'] = '圣安东尼奥马刺'

# 伤病状态中文映射（未命中的保留英文原文，绝不臆造）
STATUS_CN = {
    'out': '缺阵', 'day-to-day': '每日观察', 'gtd': '每日观察', 'game-time decision': '每日观察',
    'doubtful': '大概率缺阵', 'questionable': '出战待定', 'probable': '大概率出战',
    'probation': '禁赛', 'suspension': '禁赛', 'suspended': '禁赛', 'active': '可出战',
    'injured reserve': '伤病名单', 'il': '伤病名单',
}
# 部位中文映射
PART_CN = {
    'knee': '膝', 'ankle': '脚踝', 'foot': '足部', 'hip': '髋部', 'hamstring': '腿筋',
    'calf': '小腿', 'achilles': '跟腱', 'shoulder': '肩部', 'elbow': '肘部', 'wrist': '手腕',
    'hand': '手部', 'finger': '手指', 'thumb': '拇指', 'back': '背部', 'neck': '颈部',
    'groin': '腹股沟', 'quad': '股四头肌', 'quadriceps': '股四头肌', 'thigh': '大腿',
    'toe': '脚趾', 'heel': '脚跟', 'rib': '肋骨', 'ribs': '肋骨', 'concussion': '脑震荡',
    'head': '头部', 'illness': '疾病', 'leg': '腿部', 'arm': '手臂', 'chest': '胸部',
    'abdomen': '腹部', 'oblique': '腹斜肌', 'shin': '小腿前侧', 'glute': '臀部',
    'gluteal': '臀部', 'tailbone': '尾骨', 'eye': '眼部', 'face': '面部', 'jaw': '下颌',
    'personal': '个人原因', 'rest': '轮休', 'foot/ankle': '足踝', 'lower leg': '小腿',
}
# 具体伤势中文映射
DETAIL_CN = {
    'soreness': '酸痛', 'strain': '拉伤', 'sprain': '扭伤', 'surgery': '手术', 'fracture': '骨折',
    'plantar fasciitis': '足底筋膜炎', 'bruise': '挫伤', 'contusion': '挫伤', 'illness': '疾病',
    'inflammation': '炎症', 'tendinitis': '肌腱炎', 'tendonitis': '肌腱炎', 'tear': '撕裂',
    'torn': '撕裂', 'spasms': '痉挛', 'cramps': '抽筋', 'tightness': '紧张',
    'dislocation': '脱臼', 'concussion': '脑震荡', 'concussion protocol': '脑震荡保护程序',
    'stress fracture': '应力性骨折', 'stress reaction': '应力反应', 'bone bruise': '骨挫伤',
    'patella': '髌骨', 'meniscus': '半月板', 'acl': '前十字韧带', 'mcl': '内侧副韧带',
    'rest': '轮休', 'personal reasons': '个人原因', 'personal': '个人原因',
    'load management': '负荷管理', 'rehab': '康复', 'rehabilitation': '康复',
    'right knee surgery': '右膝手术', 'not injury related': '非伤病原因',
    'health and safety protocols': '健康与安全协议', 'suspension': '禁赛',
    'not specified': '未明确', 'infection': '感染', 'dislocated': '脱臼',
    'discomfort': '不适', 'sore': '酸痛', 'stiffness': '僵硬', 'swelling': '肿胀',
    'laceration': '裂伤', 'impingement': '撞击综合征', 'irritation': '刺激',
}
SIDE_CN = {'left': '左', 'right': '右', 'both': '双'}

# 常见球员中文名（马刺全队 + 联盟常见球星）；未命中保留英文原名，不做音译臆造
PLAYER_CN = {
    'Victor Wembanyama': '维克托·文班亚马', 'DeAaron Fox': '德阿隆·福克斯',
    "De'Aaron Fox": '德阿隆·福克斯', 'Stephon Castle': '斯蒂芬·卡斯尔',
    'Devin Vassell': '德文·瓦塞尔', 'Jeremy Sochan': '杰里米·索汉',
    'Keldon Johnson': '凯尔登·约翰逊', 'Harrison Barnes': '哈里森·巴恩斯',
    'Luke Kornet': '卢克·科内特', 'Kelly Olynyk': '凯利·奥利尼克',
    'Julian Champignie': '朱利安·尚帕涅', 'Julian Champagnie': '朱利安·尚帕涅',
    'Carter Bryant': '卡特·布莱恩特', 'Dylan Harper': '迪伦·哈珀',
    'Jayden Quaintance': '杰登·奎恩坦斯', 'Bismack Biyombo': '比斯马克·比约姆博',
    'Charles Bassey': '查尔斯·巴西', 'Sandro Mamukelashvili': '桑德罗·马穆凯拉什维利',
    'Malaki Branham': '马拉基·布兰纳姆', 'Blake Wesley': '布莱克·韦斯利',
    'Jordan McLaughlin': '乔丹·麦克劳克林', 'Harrison Ingram': '哈里森·英格拉姆',
    'Riley Minix': '莱利·米尼克斯', 'David Jones Garcia': '大卫·琼斯·加西亚',
    'LeBron James': '勒布朗·詹姆斯', 'Stephen Curry': '斯蒂芬·库里',
    'Kevin Durant': '凯文·杜兰特', 'James Harden': '詹姆斯·哈登',
    'Kawhi Leonard': '科怀·伦纳德', 'Anthony Davis': '安东尼·戴维斯',
    'Luka Doncic': '卢卡·东契奇', 'Donovan Mitchell': '多诺万·米切尔',
    'Jayson Tatum': '杰森·塔图姆', 'Jaylen Brown': '杰伦·布朗',
    'Nikola Jokic': '尼古拉·约基奇', 'Joel Embiid': '乔尔·恩比德',
    'Giannis Antetokounmpo': '扬尼斯·阿德托昆博', 'Damian Lillard': '达米安·利拉德',
    'Shai Gilgeous-Alexander': '谢伊·吉尔杰斯-亚历山大', 'Chet Holmgren': '切特·霍姆格伦',
    'Alex Caruso': '阿莱克斯·卡鲁索', 'Cason Wallace': '凯森·华莱士',
    'Nikola Topic': '尼古拉·托皮奇', 'Tobias Harris': '托拜亚斯·哈里斯',
    'Jalen Williams': '杰伦·威廉姆斯', 'Isaiah Hartenstein': '以赛亚·哈滕施泰因',
    'Anthony Edwards': '安东尼·爱德华兹', 'Devin Booker': '德文·布克',
    'Trae Young': '特雷·杨', 'Kyrie Irving': '凯里·欧文', 'Zion Williamson': '锡安·威廉姆森',
    'Ja Morant': '贾·莫兰特', 'Bam Adebayo': '巴姆·阿德巴约', 'Jimmy Butler': '吉米·巴特勒',
    'Paolo Banchero': '保罗·班凯罗', 'Cade Cunningham': '凯德·坎宁安',
    'Tyrese Haliburton': '泰瑞斯·哈利伯顿', 'LaMelo Ball': '拉梅洛·鲍尔',
    'Alperen Sengun': '阿尔佩伦·申京', 'Amen Thompson': '阿门·汤普森',
    'Jalen Green': '杰伦·格林', 'Scottie Barnes': '斯科蒂·巴恩斯',
    'Domantas Sabonis': '多曼塔斯·萨博尼斯', 'DeMar DeRozan': '德玛尔·德罗赞',
    'Jamal Murray': '贾马尔·穆雷', 'Aaron Gordon': '阿隆·戈登',
    'Karl-Anthony Towns': '卡尔-安东尼·唐斯', 'Jalen Brunson': '杰伦·布伦森',
    'Tyrese Maxey': '泰瑞斯·马克西', 'Paul George': '保罗·乔治',
    'Dejounte Murray': '德章泰·穆雷', 'Derrick White': '德里克·怀特',
    'Kristaps Porzingis': '克里斯塔普斯·波尔津吉斯', 'Zach LaVine': '扎克·拉文',
    'Michael Porter Jr.': '迈克尔·波特', 'Desmond Bane': '德斯蒙德·贝恩',
    'Jaren Jackson Jr.': '小贾伦·杰克逊', 'Walker Kessler': '沃克·凯斯勒',
    'Jabari Smith Jr.': '小贾巴里·史密斯', 'Dyson Daniels': '戴森·丹尼尔斯',
    'Deni Avdija': '德尼·阿夫迪亚', 'Jusuf Nurkic': '尤素福·努尔基奇',
    'Lauri Markkanen': '劳里·马尔卡宁', 'Draymond Green': '德雷蒙德·格林',
    'Bradley Beal': '布拉德利·比尔', 'Brandon Ingram': '布兰登·英格拉姆',
    'Ben Simmons': '本·西蒙斯', 'Dereck Lively II': '德里克·莱弗利二世',
    'P.J. Washington': 'PJ·华盛顿', 'Mark Williams': '马克·威廉姆斯',
    'Jalen Smith': '杰伦·史密斯', 'Taurean Prince': '托里恩·普林斯',
    'Bennedict Mathurin': '本内迪克特·马图林', 'Vit Krejci': '维特·克雷伊奇',
    'Jordan Miller': '乔丹·米勒', 'Ryan Dunn': '瑞安·邓恩',
    'Caleb Wilson': '卡莱布·威尔逊', 'Jonathan Kuminga': '乔纳森·库明加',
    'Moses Moody': '摩西·穆迪', 'Brandin Podziemski': '布兰丁·波杰姆斯基',
    'Austin Reaves': '奥斯汀·里夫斯', 'Rui Hachimura': '八村塁',
    'D\'Angelo Russell': '德安吉洛·拉塞尔', 'Norman Powell': '诺曼·鲍威尔',
    'Ivica Zubac': '伊维察·祖巴茨', 'Derrick Jones Jr.': '小德里克·琼斯',
    'Khris Middleton': '克里斯·米德尔顿', 'Brook Lopez': '布鲁克·洛佩斯',
    'Myles Turner': '迈尔斯·特纳', 'Pascal Siakam': '帕斯卡尔·西亚卡姆',
    'OG Anunoby': 'OG·阿努诺比', 'Mikal Bridges': '米卡尔·布里奇斯',
    'Jalen Johnson': '杰伦·约翰逊', 'Zach Collins': '扎克·科林斯',
}


def _name_key(name):
    """球员名归一化：去变音符、去标点、转小写、压缩空格。
    ESPN 同一个人可能写成 Vít Krejčí / Vit Krejci、Karl-Anthony Towns / Karl Anthony Towns，
    归一化后再查表可避免因拼写差异退回英文原名。"""
    s = unicodedata.normalize('NFKD', name or '')
    s = ''.join(ch for ch in s if not unicodedata.combining(ch))
    s = s.replace('.', '').replace("'", '').replace('-', ' ')
    return re.sub(r'[^0-9a-z ]', '', s.lower()).strip()


PLAYER_CN_IDX = {_name_key(k): v for k, v in PLAYER_CN.items()}


def player_cn(name):
    """英文名→中文名。查不到一律保留英文原名，宁缺不错配。"""
    name = (name or '').strip()
    return PLAYER_CN.get(name) or PLAYER_CN_IDX.get(_name_key(name)) or name

# 默认强制校验证书；只有显式 --insecure 时才降级（用于系统根证书异常的极端情况）
_SSL_MODE = {'insecure': False}


def log(msg):
    print(msg, flush=True)


def _ssl_context():
    ctx = ssl.create_default_context()
    if _SSL_MODE['insecure']:
        ctx.check_hostname = False
        ctx.verify_mode = ssl.CERT_NONE
    return ctx


def _prefer_ipv4_retry(exc):
    """True when the failure is an unreachable IPv6 route, not an HTTP or TLS error."""
    if isinstance(exc, urllib.error.HTTPError):
        return False
    reason = getattr(exc, 'reason', exc)
    err_no = getattr(reason, 'errno', None)
    # ENETUNREACH, ENETDOWN, EHOSTUNREACH. Windows WSAENETUNREACH is 10051.
    if err_no in (100, 101, 113, 10050, 10051, 10065):
        return True
    text = str(reason).lower()
    return 'unreachable' in text or 'network is unreachable' in text


def _https_get_ipv4(req, timeout):
    """Retry one HTTPS GET using an IPv4 address. Thread-safe: no process-wide socket patch."""
    parsed = urlsplit(req.full_url)
    if parsed.scheme != 'https' or not parsed.hostname:
        raise urllib.error.URLError('IPv4 fallback only supports https URLs')
    port = parsed.port or 443
    path = parsed.path or '/'
    if parsed.query:
        path += '?' + parsed.query
    infos = socket.getaddrinfo(parsed.hostname, port, socket.AF_INET, socket.SOCK_STREAM)
    if not infos:
        raise urllib.error.URLError('no IPv4 address for %s' % parsed.hostname)
    headers = {key: value for key, value in req.header_items()}
    last = None
    for family, socktype, proto, _, sockaddr in infos:
        sock = socket.socket(family, socktype, proto)
        conn = None
        try:
            sock.settimeout(timeout)
            sock.connect(sockaddr)
            ctx = _ssl_context()
            conn = http.client.HTTPSConnection(
                parsed.hostname, port, timeout=timeout, context=ctx)
            conn.sock = ctx.wrap_socket(sock, server_hostname=parsed.hostname)
            conn.request(req.get_method(), path, headers=headers)
            resp = conn.getresponse()
            body = resp.read()
            status = resp.status
            reason = resp.reason
            resp_headers = resp.headers
            if status >= 400:
                raise urllib.error.HTTPError(
                    req.full_url, status, reason, resp_headers, None)
            return body.decode('utf-8', 'ignore')
        except urllib.error.HTTPError:
            raise
        except Exception as exc:
            last = exc
        finally:
            if conn is not None:
                conn.close()
            else:
                try:
                    sock.close()
                except OSError:
                    pass
    raise urllib.error.URLError(last)


def http_get(url, referer=REFERER, timeout=25):
    """带 UA/Referer 的 GET，默认启用系统根证书校验（不再默认关闭 TLS 校验）。"""
    headers = {'User-Agent': UA, 'Accept': '*/*', 'Accept-Language': 'zh-CN,zh;q=0.9'}
    if referer:
        headers['Referer'] = referer
    req = urllib.request.Request(url, headers=headers)
    try:
        with urllib.request.urlopen(req, timeout=timeout, context=_ssl_context()) as r:
            return r.read().decode('utf-8', 'ignore')
    except ssl.SSLError as exc:
        raise RuntimeError(
            'TLS 证书校验失败：%s\n如确认是本机根证书缺失，可加 --insecure 参数临时跳过校验。' % exc)
    except urllib.error.URLError as exc:
        if not _prefer_ipv4_retry(exc):
            raise
        log('  [网络] %s 的 IPv6 不可达，改用 IPv4。' % urlsplit(url).hostname)
        try:
            return _https_get_ipv4(req, timeout)
        except ssl.SSLError as exc:
            raise RuntimeError(
                'TLS 证书校验失败：%s\n如确认是本机根证书缺失，可加 --insecure 参数临时跳过校验。' % exc)


# --------------------------------------------------------------------------
# 数据库
# --------------------------------------------------------------------------
SCHEMA = """
CREATE TABLE IF NOT EXISTS news (
    url        TEXT PRIMARY KEY,
    title      TEXT NOT NULL,
    news_date  TEXT,
    post_time  TEXT,
    source     TEXT,
    file_name  TEXT,
    first_seen TEXT,
    last_seen  TEXT
);
CREATE INDEX IF NOT EXISTS idx_news_date ON news(news_date);

CREATE TABLE IF NOT EXISTS matches (
    mid            TEXT PRIMARY KEY,
    season         TEXT,
    match_date     TEXT,
    start_time     TEXT,
    match_type     TEXT,
    match_desc     TEXT,
    stage          TEXT,
    is_nba_cup     INTEGER DEFAULT 0,
    round          TEXT,
    game_no        INTEGER,
    opponent       TEXT,
    home_away      TEXT,
    spurs_score    INTEGER,
    opp_score      INTEGER,
    spurs_win      INTEGER,
    badge          TEXT,
    finished       INTEGER,
    has_playback   INTEGER,
    has_highlights INTEGER,
    is_pay         INTEGER,
    replay_url     TEXT,
    replay_title   TEXT,
    replay_kind    TEXT,
    replay_pay     INTEGER,
    highlight_url  TEXT,
    highlight_title TEXT,
    video_checked  TEXT,
    updated_at     TEXT
);
CREATE INDEX IF NOT EXISTS idx_matches_season ON matches(season, match_date);

CREATE TABLE IF NOT EXISTS meta (
    k TEXT PRIMARY KEY,
    v TEXT
);

-- 伤病缓存：按 ESPN event id 缓存 summary.injuries 原始结构，重复刷新命中缓存不再请求
CREATE TABLE IF NOT EXISTS injuries (
    event_id   TEXT PRIMARY KEY,
    mid        TEXT,
    match_date TEXT,
    opponent   TEXT,
    fetched_at TEXT,
    payload    TEXT,
    note       TEXT
);
CREATE INDEX IF NOT EXISTS idx_injuries_mid ON injuries(mid);

-- 伤病每日快照（v3.6）：每运行一次构建，就把抓到的伤病状态按"抓取日（北京时间）"落库累积。
-- 同一抓取日 + 同一球队 + 同一球员只保留一条（ON CONFLICT 覆盖更新），重复运行不会产生脏数据。
-- 用途：某场比赛若存在"抓取日 == 该场日期"的快照，说明当天真有这次抓取，可直接用当时名单回溯，
--       不必再用"伤病记录时间早于开球"去推算；没有当日快照时才退回推算。
CREATE TABLE IF NOT EXISTS injury_snapshot (
    snap_date   TEXT NOT NULL,   -- 抓取日（北京时间 YYYY-MM-DD）
    event_id    TEXT,            -- 该次抓取对应的 ESPN event id
    team        TEXT NOT NULL,   -- 球队英文名（ESPN displayName）
    team_abbr   TEXT,            -- 球队缩写（SA = 马刺）
    player_en   TEXT NOT NULL,   -- 球员英文名
    player_cn   TEXT,            -- 球员中文名
    status_raw  TEXT,            -- 原始状态（ESPN 英文，如 Day-To-Day）
    status      TEXT,            -- 中文状态
    body        TEXT,            -- 伤情部位（英文原始值）
    desc_cn     TEXT,            -- 中/英文伤情描述
    return_date TEXT,            -- 预计复出（ESPN returnDate，YYYY-MM-DD）
    injury_date TEXT,            -- 该条伤病的记录时间（北京时间 YYYY-MM-DD HH:MM）
    fetched_at  TEXT,            -- 精确抓取时间（北京时间 YYYY-MM-DD HH:MM:SS）
    PRIMARY KEY (snap_date, team, player_en)
);
CREATE INDEX IF NOT EXISTS idx_injury_snapshot_event ON injury_snapshot(event_id);
CREATE INDEX IF NOT EXISTS idx_injury_snapshot_date ON injury_snapshot(snap_date);
"""


def db_connect():
    os.makedirs(DATA_DIR, exist_ok=True)
    conn = sqlite3.connect(DB_PATH, timeout=30)
    conn.row_factory = sqlite3.Row
    conn.executescript(SCHEMA)
    ensure_columns(conn)
    return conn


# 老库（v2 版）没有赛事类型字段，这里按需 ALTER TABLE 补齐，保证覆盖升级不丢历史
NEW_COLUMNS = [
    ('match_type', 'TEXT'),
    ('match_desc', 'TEXT'),
    ('stage', 'TEXT'),
    ('is_nba_cup', 'INTEGER DEFAULT 0'),
    ('round', 'TEXT'),
    ('game_no', 'INTEGER'),
]

# v3.4：新闻发布时间（直播吧列表的 <span class="postTime">），旧库按需补列
NEWS_NEW_COLUMNS = [
    ('post_time', 'TEXT'),
]


def ensure_columns(conn):
    have = {r['name'] for r in conn.execute('PRAGMA table_info(matches)')}
    added = []
    for name, ddl in NEW_COLUMNS:
        if name not in have:
            conn.execute('ALTER TABLE matches ADD COLUMN %s %s' % (name, ddl))
            added.append(name)
    conn.execute('CREATE INDEX IF NOT EXISTS idx_matches_stage ON matches(season, stage)')

    # v3.4：news 表新增 post_time（直播吧发布时间，北京时间，精确到秒）。旧行为空，不猜测填充。
    nadd = []
    nhave = {r['name'] for r in conn.execute('PRAGMA table_info(news)')}
    for name, ddl in NEWS_NEW_COLUMNS:
        if name not in nhave:
            conn.execute('ALTER TABLE news ADD COLUMN %s %s' % (name, ddl))
            nadd.append(name)
    conn.commit()
    if added:
        log('  [迁移] matches 表新增字段：%s' % ', '.join(added))
    if nadd:
        log('  [迁移] news 表新增字段：%s（旧行为空，页面归入"发布时间未知"段）' % ', '.join(nadd))
    return added + nadd


def meta_get(conn, key):
    row = conn.execute('SELECT v FROM meta WHERE k=?', (key,)).fetchone()
    return row['v'] if row else None


def meta_set(conn, key, value):
    conn.execute('INSERT INTO meta(k,v) VALUES(?,?) '
                 'ON CONFLICT(k) DO UPDATE SET v=excluded.v', (key, str(value)))


# --------------------------------------------------------------------------
# 基础工具
# --------------------------------------------------------------------------
def now_str():
    """当前北京时间（固定 UTC+8）的 'YYYY-MM-DD HH:MM'，与本机时区无关。"""
    return bj_now().strftime('%Y-%m-%d %H:%M')


def season_of(date_str):
    """2026-10-09 -> 2026-27；2026-03-01 -> 2025-26；2026-07-12(夏季联赛) -> 2026-27"""
    try:
        d = datetime.strptime(date_str, '%Y-%m-%d')
    except (ValueError, TypeError):
        return ''
    y = d.year if d.month >= 7 else d.year - 1
    return '%d-%02d' % (y, (y + 1) % 100)


def featured_news_cutoff(conn, today, season_now):
    """首屏新闻从这场开球日再往前留几天，盖住赛前窗口。"""
    row = conn.execute(
        """SELECT match_date FROM matches
           WHERE season=? AND finished=1 AND match_date<=?
           ORDER BY match_date DESC, start_time DESC LIMIT 1""",
        (season_now, today.isoformat())).fetchone()
    anchor = today
    if row and row['match_date']:
        try:
            anchor = datetime.strptime(row['match_date'], '%Y-%m-%d').date()
        except ValueError:
            anchor = today
    if anchor > today:
        anchor = today
    return (anchor - timedelta(days=FEATURED_NEWS_PAD_DAYS)).isoformat()


def season_ranges(n_back):
    today = bj_today()
    y0 = today.year if today.month >= 7 else today.year - 1
    out = []
    for i in range(n_back):
        sy = y0 - i
        sid = '%d-%02d' % (sy, (sy + 1) % 100)
        # 覆盖该赛季自己的夏季联赛(7 月)到总决赛(次年 6 月)
        out.append((sid, '%d-07-01' % sy, '%d-06-30' % (sy + 1)))
    return out  # 当前赛季在前


def slugify(title, news_date):
    """标题 -> 可读"文件名"字段（不落盘，仅作可追溯标识）。"""
    t = re.sub(r'[\r\n\t]+', ' ', title or '')
    t = re.sub(r'[\\/:*?"<>|]', '', t)
    t = re.sub(r'[\U0001F000-\U0001FAFF\u2600-\u27BF]', '', t)  # 去掉表情符号
    t = re.sub(r'\s+', '', t).strip('.-_')
    if not t:
        t = 'untitled'
    return '%s_%s.htm' % (news_date or 'nodate', t[:40])


def to_int(v):
    try:
        return int(str(v).strip())
    except (TypeError, ValueError):
        return 0


# --------------------------------------------------------------------------
# 赛事类型解析（口径见 README「赛事类型口径」）
# --------------------------------------------------------------------------
# matchDesc 实际取值示例：
#   NBA夏季联赛 / NBA加州经典夏季联赛 / NBA拉斯维加斯夏季联赛小组赛 / NBA夏季联赛安慰赛
#   NBA季前赛 / NBA常规赛 / NBA杯小组赛西部C组 / NBA杯1/4决赛 / NBA杯半决赛 / NBA杯决赛
#   NBA附加赛 / NBA季后赛西部首轮G1 / NBA季后赛西部半决赛G3 / NBA季后赛西部决赛G5 / NBA总决赛G2
STAGE_SUMMER = 'summer'
STAGE_PRESEASON = 'preseason'
STAGE_REGULAR = 'regular'
STAGE_PLAYOFF = 'playoff'
STAGE_PLAYIN = 'playin'
# NBA 杯决赛：单列，不计入常规赛战绩（页面仍展示，打"NBA杯决赛"角标）
STAGE_CUP = 'cup'

STAGE_LABEL = {
    STAGE_SUMMER: '夏季联赛',
    STAGE_PRESEASON: '季前赛',
    STAGE_REGULAR: '常规赛',
    STAGE_PLAYOFF: '季后赛',
    STAGE_PLAYIN: '附加赛',
    STAGE_CUP: 'NBA杯决赛',
}
# 可勾选的类型（杯赛决赛随"常规赛"一起展示，不单独占一个筛选按钮）
STAGE_ORDER = [STAGE_SUMMER, STAGE_PRESEASON, STAGE_REGULAR, STAGE_PLAYOFF]
# 夏季联赛兜底判定区间：matchDesc 只写 "NBA"、但日期落在 6~8 月的比赛
SUMMER_MONTHS = (6, 7, 8)

# 轮次排序：附加赛 < 首轮 < 半决赛 < 分区决赛 < 总决赛
ROUND_RANK = {'附加赛': 0, '首轮': 1, '半决赛': 2, '分区决赛': 3, '总决赛': 4}


def round_rank(round_name):
    r = round_name or ''
    if '附加赛' in r:
        return 0
    if '总决赛' in r:
        return 4
    if '决赛' in r:
        return 3
    if '半决赛' in r:
        return 2
    if '首轮' in r or '第一轮' in r:
        return 1
    return 5


def _month_of(match_date):
    """从 'YYYY-MM-DD' 取月份；取不到返回 0（视为未知，不参与夏季联赛兜底判定）。"""
    try:
        return int(str(match_date)[5:7])
    except (TypeError, ValueError):
        return 0


def parse_match_meta(desc, match_type, match_date=''):
    """把 matchDesc 解析为赛事类型字段。

    返回 None 表示该场应被排除（matchType=4 的 NBA 发布会）；
    返回 dict(stage, is_nba_cup, round, game_no)。

    口径（见 README「赛事类型口径」）：
      - 夏季联赛 = 含"夏季联赛"字样，或 matchDesc 无关键字但日期落在 6~8 月；
      - 常规赛 = NBA常规赛 + NBA杯小组赛 + NBA杯1/4决赛 + NBA杯半决赛；
      - NBA杯决赛单列 stage='cup'，不计入常规赛战绩。
    """
    d = (desc or '').strip()
    mt = str(match_type or '').strip()
    if mt == '4' or '发布会' in d:
        return None

    m = re.search(r'G\s*(\d+)', d)
    game_no = int(m.group(1)) if m else None

    if '附加赛' in d:
        return {'stage': STAGE_PLAYIN, 'is_nba_cup': 0,
                'round': '附加赛', 'game_no': game_no}

    if '总决赛' in d:
        return {'stage': STAGE_PLAYOFF, 'is_nba_cup': 0,
                'round': '总决赛', 'game_no': game_no}

    if '季后赛' in d:
        conf = '西部' if '西部' in d else ('东部' if '东部' in d else '')
        if '首轮' in d or '第一轮' in d:
            label = conf + '首轮'
        elif '半决赛' in d:
            label = conf + '半决赛'
        elif '决赛' in d:
            label = conf + '决赛'
        else:
            label = conf + '季后赛'
        return {'stage': STAGE_PLAYOFF, 'is_nba_cup': 0,
                'round': label, 'game_no': game_no}

    # NBA 杯（含旧称"季中锦标赛"）：小组赛/1/4决赛/半决赛计入常规赛，仅决赛单列
    if 'NBA杯' in d or '季中锦标赛' in d:
        is_final = ('决赛' in d) and ('半决赛' not in d) and ('1/4' not in d)
        return {'stage': STAGE_CUP if is_final else STAGE_REGULAR,
                'is_nba_cup': 1,
                'round': 'NBA杯决赛' if is_final else None,
                'game_no': game_no}

    if '夏季联赛' in d:
        return {'stage': STAGE_SUMMER, 'is_nba_cup': 0, 'round': None, 'game_no': None}
    if '季前赛' in d:
        return {'stage': STAGE_PRESEASON, 'is_nba_cup': 0, 'round': None, 'game_no': None}
    if '常规赛' in d:
        return {'stage': STAGE_REGULAR, 'is_nba_cup': 0, 'round': None, 'game_no': None}
    if not d:
        # 旧快照回填的历史记录没有 matchDesc：不做臆测，stage 留空待下次抓取补齐
        return {'stage': None, 'is_nba_cup': 0, 'round': None, 'game_no': None}

    # 兜底：matchDesc 只有 "NBA" 之类无关键字的写法——按日期判定夏季联赛（6~8 月），
    # 否则视为常规赛。历史上有 5 场/季的夏联比赛只写 "NBA"，靠这条规则归位。
    if _month_of(match_date) in SUMMER_MONTHS:
        return {'stage': STAGE_SUMMER, 'is_nba_cup': 0, 'round': None, 'game_no': None}
    return {'stage': STAGE_REGULAR, 'is_nba_cup': 0, 'round': None, 'game_no': None}


# --------------------------------------------------------------------------
# 抓取：赛程
# --------------------------------------------------------------------------
def _schedule_chunks(start, end):
    """把赛季区间切成 3 个月一段，避免单次响应过大。"""
    s = datetime.strptime(start, '%Y-%m-%d').date()
    e = datetime.strptime(end, '%Y-%m-%d').date()
    while s <= e:
        ce = min(s + timedelta(days=95), e)
        yield s.isoformat(), ce.isoformat()
        s = ce + timedelta(days=1)


def season_schedule_complete(conn, season, end_d):
    """赛季已经结束，且库里的赛程看起来是完整终场，才允许以后跳过。

    未完赛、场次太少、最后一场早于结束年 4 月，或常规赛期间出现超过 21 天的空洞
    （某一段请求失败），都不算完整，下次还会再抓。
    """
    row = conn.execute(
        """SELECT COUNT(*) n,
                  SUM(CASE WHEN finished=0 THEN 1 ELSE 0 END) open_n,
                  MAX(match_date) last_d
           FROM matches WHERE season=?""",
        (season,)).fetchone()
    n = row['n'] or 0
    open_n = row['open_n'] or 0
    last_d = row['last_d'] or ''
    if n < FROZEN_SEASON_MIN_GAMES or open_n or last_d < '%d-04-01' % end_d.year:
        return False
    dates = [r[0] for r in conn.execute(
        'SELECT match_date FROM matches WHERE season=? ORDER BY match_date', (season,))]
    prev = None
    for day in dates:
        if prev:
            gap = (datetime.strptime(day, '%Y-%m-%d') - datetime.strptime(prev, '%Y-%m-%d')).days
            # 夏季联赛到常规赛之间的空档是正常的；10 月之后再出现长空档就是缺段
            if gap > 21 and prev >= '%d-10-01' % (end_d.year - 1):
                return False
        prev = day
    return True


def seasons_to_refresh(conn, ranges, today=None):
    """已经结束、并且库里赛程完整的赛季不再请求。当前赛季和还不完整的赛季照常抓。"""
    today = today or bj_today()
    keep = []
    for season, start, end in ranges:
        end_d = datetime.strptime(end, '%Y-%m-%d').date()
        if end_d < today and season_schedule_complete(conn, season, end_d):
            count = conn.execute(
                'SELECT COUNT(*) c FROM matches WHERE season=?', (season,)
            ).fetchone()['c']
            log('  [跳过] %s 已结束且赛程完整（%d 场），不再重抓' % (season, count))
            continue
        keep.append((season, start, end))
    return keep


def _records_from_schedule_payload(payload, season):
    found = {}
    for day, games in (payload.get('data') or {}).items():
        for m in games:
            lid, rid = str(m.get('leftId') or ''), str(m.get('rightId') or '')
            if lid != SPURS_ID and rid != SPURS_ID:
                continue
            if not m.get('leftName') or not m.get('rightName'):
                continue
            mid = m.get('mid')
            if not mid:
                continue
            # NBA 发布会（matchType=4）等非比赛记录：不入库
            meta = parse_match_meta(m.get('matchDesc'), m.get('matchType'), day)
            if meta is None:
                continue
            is_home = (lid == SPURS_ID)
            lg, rg = to_int(m.get('leftGoal')), to_int(m.get('rightGoal'))
            # 修复：0-0 不再被当成"已完赛"，以比赛周期为准
            period = str(m.get('matchPeriod') or '')
            finished = (period == '2') or (str(m.get('livePeriod')) == '2'
                                           and period not in ('', '0'))
            # 修复：badge 取对手徽标（原三元优先级错误）
            away_badge = m.get('leftBadge') or ''
            home_badge = m.get('rightBadge') or ''
            badge = home_badge if is_home else away_badge
            spurs_score = lg if is_home else rg
            opp_score = rg if is_home else lg
            found[mid] = {
                'mid': mid,
                'season': season_of(day) or season,
                'match_date': day,
                'start_time': m.get('startTime') or '',
                'match_type': str(m.get('matchType') or ''),
                'match_desc': (m.get('matchDesc') or '').strip(),
                'stage': meta['stage'],
                'is_nba_cup': meta['is_nba_cup'],
                'round': meta['round'],
                'game_no': meta['game_no'],
                'opponent': (m.get('rightName') if is_home else m.get('leftName')) or '',
                'home_away': '主' if is_home else '客',
                'spurs_score': spurs_score,
                'opp_score': opp_score,
                'spurs_win': None if not finished else (1 if spurs_score > opp_score else 0),
                'badge': badge,
                'finished': 1 if finished else 0,
                'has_playback': 1 if str(m.get('ifHasPlayback')) == '1' else 0,
                'has_highlights': 1 if str(m.get('ifHasHighlights')) == '1' else 0,
                'is_pay': 1 if str(m.get('isPay')) == '1' else 0,
            }
    return found


def _fetch_schedule_chunk(season, cs, ce):
    url = (SCHEDULE_API + '?startTime=%s&endTime=%s&type=2&columnId=100000'
           '&tid=%s&pageIndex=0&pageSize=200' % (cs, ce, SPURS_ID))
    try:
        payload = json.loads(http_get(url))
    except Exception as exc:
        return season, cs, ce, None, str(exc)[:80]
    if payload.get('code') != 0:
        return season, cs, ce, None, 'code=%s' % payload.get('code')
    return season, cs, ce, _records_from_schedule_payload(payload, season), None


def fetch_schedule(ranges):
    """返回 {mid: record}，仅马刺场次。各时间段并发请求。"""
    jobs = [(season, cs, ce)
            for season, s, e in ranges
            for cs, ce in _schedule_chunks(s, e)]
    found = {}
    ok_by_season = {}
    if not jobs:
        return found
    workers = min(SCHEDULE_WORKERS, len(jobs))
    with ThreadPoolExecutor(max_workers=workers) as pool:
        futures = [pool.submit(_fetch_schedule_chunk, season, cs, ce)
                   for season, cs, ce in jobs]
        for fut in futures:
            season, cs, ce, rows, err = fut.result()
            if err:
                log('  [跳过] 赛程区间 %s~%s 失败：%s' % (cs, ce, err))
                continue
            ok_by_season[season] = ok_by_season.get(season, 0) + 1
            found.update(rows or {})
    log('  赛程抓取完成：%d 段成功，得到 %d 场（%s）' % (
        sum(ok_by_season.values()), len(found),
        '、'.join(s for s, _a, _b in ranges) or '无'))
    return found


UPSERT_MATCH = """
INSERT INTO matches(mid, season, match_date, start_time, match_type, match_desc,
                    stage, is_nba_cup, round, game_no,
                    opponent, home_away,
                    spurs_score, opp_score, spurs_win, badge, finished,
                    has_playback, has_highlights, is_pay, updated_at)
VALUES(:mid,:season,:match_date,:start_time,:match_type,:match_desc,
       :stage,:is_nba_cup,:round,:game_no,
       :opponent,:home_away,
       :spurs_score,:opp_score,:spurs_win,:badge,:finished,
       :has_playback,:has_highlights,:is_pay,:updated_at)
ON CONFLICT(mid) DO UPDATE SET
    season=excluded.season, match_date=excluded.match_date,
    start_time=excluded.start_time,
    match_type=COALESCE(NULLIF(excluded.match_type,''), matches.match_type),
    match_desc=COALESCE(NULLIF(excluded.match_desc,''), matches.match_desc),
    stage=COALESCE(NULLIF(excluded.stage,''), matches.stage),
    is_nba_cup=COALESCE(excluded.is_nba_cup, matches.is_nba_cup),
    round=COALESCE(excluded.round, matches.round),
    game_no=COALESCE(excluded.game_no, matches.game_no),
    opponent=excluded.opponent,
    home_away=excluded.home_away, spurs_score=excluded.spurs_score,
    opp_score=excluded.opp_score, spurs_win=excluded.spurs_win,
    badge=excluded.badge, finished=excluded.finished,
    has_playback=excluded.has_playback, has_highlights=excluded.has_highlights,
    is_pay=excluded.is_pay, updated_at=excluded.updated_at
WHERE matches.season IS NOT excluded.season
   OR matches.match_date IS NOT excluded.match_date
   OR matches.start_time IS NOT excluded.start_time
   OR matches.match_type IS NOT COALESCE(NULLIF(excluded.match_type,''), matches.match_type)
   OR matches.match_desc IS NOT COALESCE(NULLIF(excluded.match_desc,''), matches.match_desc)
   OR matches.stage IS NOT COALESCE(NULLIF(excluded.stage,''), matches.stage)
   OR matches.is_nba_cup IS NOT COALESCE(excluded.is_nba_cup, matches.is_nba_cup)
   OR matches.round IS NOT COALESCE(excluded.round, matches.round)
   OR matches.game_no IS NOT COALESCE(excluded.game_no, matches.game_no)
   OR matches.opponent IS NOT excluded.opponent
   OR matches.home_away IS NOT excluded.home_away
   OR matches.spurs_score IS NOT excluded.spurs_score
   OR matches.opp_score IS NOT excluded.opp_score
   OR matches.spurs_win IS NOT excluded.spurs_win
   OR matches.badge IS NOT excluded.badge
   OR matches.finished IS NOT excluded.finished
   OR matches.has_playback IS NOT excluded.has_playback
   OR matches.has_highlights IS NOT excluded.has_highlights
   OR matches.is_pay IS NOT excluded.is_pay
"""


def save_schedule(conn, records):
    """写入赛程。比分和其余字段都没变时不改 updated_at，数据库文件保持原样。"""
    ts = now_str()
    rows = []
    for rec in records.values():
        r = dict(rec)
        r['updated_at'] = ts
        rows.append(r)
    conn.executemany(UPSERT_MATCH, rows)
    conn.commit()
    return len(rows)


def backfill_stages(conn):
    """按 matchDesc 重新分类全部历史记录（幂等重算，可反复执行）。

    以前只补 stage 为空的记录，导致口径修正后旧分类无法纠正；现在每次都按
    当前规则重算并写回有差异的行，保证"改规则 -> 重跑 -> 分类即生效"。
    缺 matchDesc 的记录不做臆测，stage 留空。
    """
    rows = conn.execute("""SELECT mid, match_desc, match_type, match_date,
                                  stage, is_nba_cup, round, game_no
                           FROM matches""").fetchall()
    fixed = 0
    for r in rows:
        meta = parse_match_meta(r['match_desc'], r['match_type'], r['match_date'])
        if meta is None:
            continue
        if (meta['stage'] or '') == (r['stage'] or '') \
                and int(meta['is_nba_cup'] or 0) == int(r['is_nba_cup'] or 0) \
                and (meta['round'] or '') == (r['round'] or '') \
                and meta['game_no'] == r['game_no']:
            continue
        conn.execute("""UPDATE matches SET stage=?, is_nba_cup=?, round=?, game_no=?
                        WHERE mid=?""",
                     (meta['stage'], meta['is_nba_cup'], meta['round'], meta['game_no'],
                      r['mid']))
        fixed += 1
    conn.commit()
    left = conn.execute("""SELECT COUNT(*) c FROM matches
                           WHERE stage IS NULL OR stage=''""").fetchone()['c']
    log('  [类型回填] 按 matchDesc 重算并修正 %d 场；仍无赛事类型（缺 matchDesc）%d 场'
        % (fixed, left))
    return fixed, left


def log_stage_summary(conn):
    """按赛季打印各赛事类型场次，重点核对常规赛是否为 82 场（赛季进行中除外）。"""
    rows = conn.execute("""SELECT season, stage, COUNT(*) c FROM matches
                           WHERE season<>'' GROUP BY season, stage
                           ORDER BY season DESC""").fetchall()
    per = {}
    for r in rows:
        per.setdefault(r['season'], {})[r['stage'] or '(空)'] = r['c']
    log('  [口径核对] 各赛季场次分布：')
    for season in sorted(per, reverse=True):
        d = per[season]
        log('    %s：常规赛 %d / NBA杯决赛 %d / 夏季联赛 %d / 季前赛 %d / 季后赛 %d / 附加赛 %d'
            % (season, d.get(STAGE_REGULAR, 0), d.get(STAGE_CUP, 0), d.get(STAGE_SUMMER, 0),
               d.get(STAGE_PRESEASON, 0), d.get(STAGE_PLAYOFF, 0), d.get(STAGE_PLAYIN, 0)))
    return per


# --------------------------------------------------------------------------
# 抓取：新闻
# --------------------------------------------------------------------------
NEWS_PAT = re.compile(
    r'<span class="articleTitle">\s*<a href="(//news\.zhibo8\.com/nba/(20\d\d-\d\d-\d\d)/[^"]+)"[^>]*>(.*?)</a>\s*</span>'
    r'(?:\s*<span class="source">(.*?)</span>)?'
    r'(?:\s*<span class="postTime">\s*(20\d\d-\d\d-\d\d \d\d:\d\d:\d\d)\s*</span>)?', re.S)

POST_TIME_PAT = re.compile(r'^20\d\d-\d\d-\d\d \d\d:\d\d:\d\d$')


def fetch_news():
    """抓直播吧 NBA 列表：链接、标题、日期、发布时间（北京时间，精确到秒）。

    发布时间是赛前/赛中/赛后三段分类的唯一依据，缺了就只能归"发布时间未知"。
    个别条目若结构变动取不到时间，保持空串（页面照实标注），绝不猜测。
    """
    html = http_get(NEWS_URL, referer='https://news.zhibo8.com/')
    low = (bj_today() - timedelta(days=NEWS_KEEP_DAYS - 1)).isoformat()
    items, seen = [], set()
    no_time = 0
    for link, day, title, _src, post_time in NEWS_PAT.findall(html):
        t = re.sub(r'<[^>]+>', ' ', title)
        t = re.sub(r'\s+', ' ', t).strip()
        if not t or link in seen or day < low:
            continue
        seen.add(link)
        pt = (post_time or '').strip()
        if not POST_TIME_PAT.match(pt):
            pt = ''
            no_time += 1
        items.append({'url': 'https:' + link, 'title': t, 'news_date': day, 'post_time': pt})
    if no_time:
        log('    [提示] %d 条新闻未取到发布时间，页面归入"发布时间未知"段' % no_time)
    return items


# post_time 为空时保留库里原值，避免旧记录已有时间被空值覆盖
UPSERT_NEWS = """
INSERT INTO news(url, title, news_date, post_time, source, file_name, first_seen, last_seen)
VALUES(:url,:title,:news_date,:post_time,:source,:file_name,:first_seen,:last_seen)
ON CONFLICT(url) DO UPDATE SET
    title=excluded.title, news_date=excluded.news_date,
    post_time=CASE WHEN IFNULL(excluded.post_time,'')<>'' THEN excluded.post_time
                   ELSE news.post_time END,
    file_name=excluded.file_name, last_seen=excluded.last_seen
WHERE news.title IS NOT excluded.title
   OR news.news_date IS NOT excluded.news_date
   OR news.post_time IS NOT CASE WHEN IFNULL(excluded.post_time,'')<>'' THEN excluded.post_time
                                 ELSE news.post_time END
   OR news.file_name IS NOT excluded.file_name
"""


def save_news(conn, items, seen_at=None, source='直播吧'):
    """写入新闻。标题、日期、发布时间都没变时不改 last_seen，数据库文件保持原样。"""
    seen_at = seen_at or now_str()
    before = conn.execute('SELECT COUNT(*) c FROM news').fetchone()['c']
    conn.executemany(UPSERT_NEWS, [{
        'url': it['url'],
        'title': it['title'],
        'news_date': it['news_date'],
        'post_time': it.get('post_time') or '',
        'source': it.get('source') or source,
        'file_name': slugify(it['title'], it['news_date']),
        'first_seen': seen_at,
        'last_seen': seen_at,
    } for it in items])
    conn.commit()
    after = conn.execute('SELECT COUNT(*) c FROM news').fetchone()['c']
    return after - before


# --------------------------------------------------------------------------
# 回放 / 集锦
# --------------------------------------------------------------------------
def pick_links(video_payload):
    """从 matchVideoAll 返回中挑出：优先全场中文解说回放，其次分节回放，再集锦。"""
    data = (video_payload or {}).get('data') or {}
    plays = data.get('playbackList') or []
    vids = data.get('totalList') or []

    def is_cn(x):
        lang = x.get('language') or ''
        title = x.get('title') or ''
        return ('中文' in title or '国语' in title or '普通话' in lang)

    full = [x for x in plays if '全场' in (x.get('title') or '')]
    part = [x for x in plays if x not in full]

    replay = None
    kind = None
    for pool, k in ((full, 'full'), (part, 'part')):
        cn = [x for x in pool if is_cn(x)]
        if cn:
            replay, kind = cn[0], k
            break
        if pool:
            replay, kind = pool[0], k
            break

    highlight = None
    for x in vids:
        title = x.get('title') or ''
        if (x.get('cateDesc') or '') == '集锦' and ('精华' in title or '集锦' in title):
            highlight = x
            break
    if highlight is None:
        for x in vids:
            if (x.get('cateDesc') or '') == '集锦':
                highlight = x
                break
    if highlight is None and vids:
        highlight = vids[0]

    return {
        'replay_url': (replay or {}).get('playUrl') or None,
        'replay_title': (replay or {}).get('title', '').strip() or None,
        'replay_kind': kind,
        'replay_pay': 1 if str((replay or {}).get('isPay')) == '1' else 0,
        'highlight_url': (highlight or {}).get('playUrl') or None,
        'highlight_title': (highlight or {}).get('title', '').strip() or None,
    }


def _fetch_video(mid):
    try:
        return mid, pick_links(json.loads(http_get(VIDEO_API + '?mid=' + mid))), None
    except Exception as exc:
        return mid, None, str(exc)[:120]


def fill_videos(conn, limit=MAX_VIDEO_FETCH, workers=VIDEO_WORKERS):
    """按赛季分批补抓回放链接；失败或缺回放都不阻塞主流程。"""
    todo = conn.execute(
        """SELECT mid FROM matches
           WHERE finished=1
             AND (has_playback=1 OR has_highlights=1)
             AND (video_checked IS NULL OR video_checked='')
             AND (replay_url IS NULL OR highlight_url IS NULL)
           ORDER BY match_date DESC LIMIT ?""", (limit,)).fetchall()
    mids = [r['mid'] for r in todo]
    if not mids:
        log('  回放信息已是最新，无需补抓。')
        return 0, 0

    log('  待补抓回放/集锦的场次：%d 场（并发 %d）' % (len(mids), workers))
    ok = fail = 0
    ts = now_str()
    done = 0
    with ThreadPoolExecutor(max_workers=workers) as pool:
        futures = [pool.submit(_fetch_video, mid) for mid in mids]
        for fut in futures:
            mid, links, err = fut.result()
            done += 1
            if links:
                conn.execute(
                    """UPDATE matches SET
                         replay_url=COALESCE(replay_url, :replay_url),
                         replay_title=COALESCE(replay_title, :replay_title),
                         replay_kind=COALESCE(replay_kind, :replay_kind),
                         replay_pay=:replay_pay,
                         highlight_url=COALESCE(highlight_url, :highlight_url),
                         highlight_title=COALESCE(highlight_title, :highlight_title),
                         video_checked=:ts
                       WHERE mid=:mid""",
                    dict(links, mid=mid, ts=ts))
                ok += 1
            else:
                conn.execute('UPDATE matches SET video_checked=? WHERE mid=?', (ts, mid))
                fail += 1
            if done % 50 == 0:
                conn.commit()
                log('    ... 已处理 %d/%d' % (done, len(mids)))
    conn.commit()
    return ok, fail


# --------------------------------------------------------------------------
# 回填：把旧版 index.html 内联快照导入数据库（只做一次）
# --------------------------------------------------------------------------
LEGACY_CANDIDATES = [
    OUTPUT,
    os.path.join(BASE_DIR, 'temp', 'backup_20261121', 'index.html'),
]


def _parse_snapshot(path):
    """从旧版单文件页面里取出内联快照（新版页面走数据库，不再有 schedule 字段）。"""
    with open(path, 'r', encoding='utf-8') as f:
        html = f.read()
    decoder = json.JSONDecoder()
    for m in re.finditer(r'window\.__DATA__\s*=\s*(?=\{)', html):
        try:
            obj, _ = decoder.raw_decode(html, m.end())
            if isinstance(obj, dict):
                return obj
        except ValueError:
            continue
    raise ValueError('页面中未找到内联快照')


def backfill_from_legacy(conn):
    if meta_get(conn, 'backfill_v1') == 'done':
        log('  [回填] 已完成过，跳过。')
        return
    payload = None
    for path in LEGACY_CANDIDATES:
        if not os.path.exists(path):
            continue
        try:
            snap = _parse_snapshot(path)
        except Exception as exc:
            log('  [回填] %s 解析失败：%s' % (os.path.basename(path), str(exc)[:80]))
            continue
        if isinstance(snap, dict) and snap.get('schedule'):
            payload = snap
            log('  [回填] 使用旧快照：%s' % path)
            break
    if payload is None:
        log('  [回填] 未找到可用的旧版快照，跳过（不影响后续运行）。')
        meta_set(conn, 'backfill_v1', 'done')
        conn.commit()
        return

    stamp = payload.get('generated_at') or now_str()
    news = [{'url': n.get('url'), 'title': n.get('title') or '',
             'news_date': n.get('date') or '', 'source': '直播吧'}
            for n in payload.get('news') or [] if n.get('url')]
    added_news = save_news(conn, news, seen_at=stamp) if news else 0

    ts = now_str()
    rows = []
    for g in payload.get('schedule') or []:
        mid = g.get('mid')
        if not mid:
            # 旧快照无 mid：用日期+对手生成稳定伪键，后续真实抓取会补齐真实 mid
            mid = 'legacy:%s:%s' % (g.get('date'), g.get('opponent'))
        rows.append({
            'mid': mid, 'season': season_of(g.get('date')),
            'match_date': g.get('date'), 'start_time': g.get('start_time') or '',
            'match_type': '', 'match_desc': '',
            'stage': None, 'is_nba_cup': 0, 'round': None, 'game_no': None,
            'opponent': g.get('opponent') or '', 'home_away': g.get('home_away') or '',
            'spurs_score': to_int(g.get('spurs_score')), 'opp_score': to_int(g.get('opp_score')),
            'spurs_win': None if not g.get('finished') else
                         (1 if to_int(g.get('spurs_score')) > to_int(g.get('opp_score')) else 0),
            'badge': g.get('badge') or '', 'finished': 1 if g.get('finished') else 0,
            'has_playback': 0, 'has_highlights': 0, 'is_pay': 0, 'updated_at': ts,
        })
    if rows:
        conn.executemany(UPSERT_MATCH, rows)
    meta_set(conn, 'backfill_v1', 'done')
    meta_set(conn, 'backfill_stamp', stamp)
    conn.commit()
    log('  [回填] 旧快照导入：新闻 +%d，比赛 %d 场（快照时间 %s）' % (added_news, len(rows), stamp))


def dedupe_legacy_matches(conn):
    """真实抓取到同日期同对手的场次后，清掉回填阶段生成的伪 mid 记录。"""
    conn.execute("""DELETE FROM matches
                    WHERE mid LIKE 'legacy:%'
                      AND EXISTS (SELECT 1 FROM matches m2
                                  WHERE m2.mid NOT LIKE 'legacy:%'
                                    AND m2.match_date=matches.match_date
                                    AND m2.opponent=matches.opponent)""")
    conn.commit()


# --------------------------------------------------------------------------
# 伤病面板（ESPN 公开接口，无需 key，按 event_id 缓存）
# --------------------------------------------------------------------------
def espn_json(url, timeout=20):
    """ESPN 接口 JSON 拉取（ESPN 不校验 Referer，显式去掉腾讯 Referer）。"""
    txt = http_get(url, referer=None, timeout=timeout)
    return json.loads(txt)


def espn_season_year(season):
    """库内赛季 '2026-27' -> ESPN season 参数 2027（ESPN 用结束年份）。"""
    try:
        return int(str(season).split('-')[0]) + 1
    except (ValueError, IndexError):
        return None


def stage_seasontypes(stage):
    """赛事类型 -> ESPN seasontype 候选（1 季前赛 / 2 常规赛 / 3 季后赛）。"""
    if stage == STAGE_PLAYOFF:
        return [3]
    if stage == STAGE_PLAYIN:
        return [3, 2]
    if stage == STAGE_PRESEASON:
        return [1]
    return [2]


def _bj_date(utc_dt):
    """ESPN 的 UTC 时间 -> 北京日期（+8h），用于和库内比赛日期匹配。"""
    return (utc_dt + timedelta(hours=8)).date().isoformat()


def espn_schedule_events(year, seasontype, cache):
    """拉取马刺某赛季某赛事类型的赛程 events（同一次运行内按 (year, type) 缓存）。"""
    key = (year, seasontype)
    if key in cache:
        return cache[key]
    url = '%s/teams/%s/schedule?season=%d&seasontype=%d' % (
        ESPN_BASE, ESPN_SPURS_ID, year, seasontype)
    events = []
    try:
        data = espn_json(url)
    except Exception as exc:
        log('  [伤病] 赛程接口失败（season=%s type=%s）：%s' % (year, seasontype, exc))
        cache[key] = events
        return events
    for e in data.get('events') or []:
        raw_date = (e.get('date') or '').strip()
        try:
            utc_dt = datetime.strptime(raw_date, '%Y-%m-%dT%H:%MZ')
        except ValueError:
            continue
        comps = ((e.get('competitions') or [{}])[0] or {}).get('competitors') or []
        names, abbrs = [], []
        for c in comps:
            t = c.get('team') or {}
            if t.get('displayName'):
                names.append(t['displayName'].strip())
                abbrs.append((t.get('abbreviation') or '').strip())
        events.append({'id': str(e.get('id') or ''), 'utc': utc_dt,
                       'bj': _bj_date(utc_dt), 'teams': names, 'abbrs': abbrs})
    cache[key] = events
    return events


def _day_gap(a, b):
    try:
        return abs((date.fromisoformat(a) - date.fromisoformat(b)).days)
    except (ValueError, TypeError):
        return 99


def find_event(events, match_date, opponent_en):
    """在赛程 events 里按日期（允许 ±1 天跨时区）匹配对手，返回 event dict 或 None。

    优先匹配对手队名完全一致的 event；否则退化为"日期 ±1 天内且含马刺"的唯一 event。
    """
    best = None
    for ev in events:
        gap = _day_gap(ev['bj'], match_date)
        if gap > 1:
            continue
        teams_low = [t.lower() for t in ev['teams']]
        exact = opponent_en and opponent_en.lower() in teams_low
        rank = 0 if exact else 1
        cand = (rank, gap, ev)
        if best is None or cand[:2] < best[:2]:
            best = cand
    return best[2] if best else None


def fetch_espn_injuries(event_id):
    """拉取某场 summary 的 injuries 原始结构（两队分块）。"""
    data = espn_json('%s/summary?event=%s' % (ESPN_BASE, event_id))
    blocks = []
    for blk in data.get('injuries') or []:
        team = blk.get('team') or {}
        items = []
        for it in blk.get('injuries') or []:
            det = it.get('details') or {}
            items.append({
                'player': ((it.get('athlete') or {}).get('displayName') or '').strip(),
                'status': it.get('status') or '',
                'body': det.get('type') or '',
                'side': det.get('side') or '',
                'detail': det.get('detail') or '',
                'return_date': det.get('returnDate') or '',
                # ESPN 每条伤病记录自带的 UTC 记录时间（形如 2026-11-19T20:07Z），
                # 是这条伤病"何时被登记"的真实起点，与具体 event 无关，可用于按场过滤
                'date': (it.get('date') or '').strip(),
            })
        blocks.append({'team': (team.get('displayName') or '').strip(),
                       'abbr': (team.get('abbreviation') or '').strip(),
                       'items': items})
    return blocks


def injury_bj_datetime(raw):
    """ESPN injury.date（UTC，如 2026-11-19T20:07Z / 2026-11-20T20:20:36Z）-> 北京时间 datetime。

    统一按 UTC 解析后 +8 小时；无法解析返回 None（缺时间的条目一律视为"无法核实"）。
    """
    s = (raw or '').strip()
    if not s:
        return None
    s = s.replace('Z', '')
    s = re.sub(r'[+-]\d{2}:?\d{2}$', '', s)     # 去掉可能出现的时区后缀，统一视为 UTC
    s = re.sub(r'\.\d+$', '', s)                # 去掉毫秒小数
    s = s[:19]
    for fmt in ('%Y-%m-%dT%H:%M:%S', '%Y-%m-%dT%H:%M'):
        try:
            utc = datetime.strptime(s, fmt)
        except ValueError:
            continue
        return utc + timedelta(hours=8)
    return None


def match_start_datetime(row):
    """库内 matches.start_time（北京时间 'YYYY-MM-DD HH:MM:SS'）-> datetime；无效返回 None。"""
    raw = ((row['start_time'] if isinstance(row, sqlite3.Row) else row.get('start_time')) or '').strip()
    for cut, fmt in ((19, '%Y-%m-%d %H:%M:%S'), (16, '%Y-%m-%d %H:%M'), (10, '%Y-%m-%d')):
        if len(raw) < cut:
            continue
        try:
            return datetime.strptime(raw[:cut], fmt)
        except ValueError:
            continue
    return None


def filter_injury_blocks(blocks, start_dt, match_date):
    """只保留"该场当天仍未复出"的伤病条目（v3.8 口径）。

    ⚠ v3.5/v3.6 曾用 injury.date（UTC → 北京时间）与该场开球时刻比较，只留"开球前已登记"的条目。
    这个判据是错的：ESPN 的 injury.date 是这条伤病记录**最近一次被更新**的时间戳，
    不是受伤发生的起点，同一条伤情会被反复刷新：
      - 长期伤停的球员（如本赛季一直未出场的托拜亚斯·哈里斯）时间戳会随伤情描述刷新往后移，
        一旦落在比赛之后，之前所有场次就会被整段漏掉；
      - 球员在该场比赛中受伤、赛后才被登记（如 2026-11-24 的福克斯/文班亚马，时间戳 14:06
        晚于 11:00 开球），恰恰是这场比赛发生的事，却被当成"该场之后才受伤"剔除。
    因此该字段只用于页面展示"更新于何时"，准入判定改为：
      1) 该场开球时间可解析（否则不臆造名单）；
      2) returnDate 为空，或不早于该场日期（即该场当天尚未复出）。
    返回 (过滤后的 blocks, 保留数, 剔除数(赛前已复出), 缺时间数[不再作为剔除依据，恒 0])。
    """
    kept = dropped = 0
    out = []
    for blk in blocks or []:
        items = []
        for it in blk.get('items') or []:
            ret = (it.get('return_date') or '').strip()[:10]
            if ret and match_date and ret < match_date:
                dropped += 1
                continue
            kept += 1
            items.append(it)
        nb = dict(blk)
        nb['items'] = items
        out.append(nb)
    return out, kept, dropped, 0


def payload_has_injury_dates(payload):
    """判断缓存 payload 是否已含 injury.date（旧版缓存没有该字段，需要重新抓取）。"""
    try:
        blocks = json.loads(payload or '')
    except ValueError:
        return False
    if not isinstance(blocks, list):
        return False
    total = 0
    for blk in blocks:
        for it in (blk or {}).get('items') or []:
            total += 1
            if 'date' not in it:
                return False
    return total > 0


def cn_status(raw):
    s = (raw or '').strip()
    return STATUS_CN.get(s.lower(), s)


def cn_desc(det):
    """部位 + 左右 + 具体伤势 -> 中文短句，如 '左膝 · 手术'。"""
    side = SIDE_CN.get((det.get('side') or '').strip().lower(), '')
    part_raw = (det.get('body') or det.get('type') or '').strip()
    part = PART_CN.get(part_raw.lower(), part_raw)
    detail_raw = (det.get('detail') or '').strip()
    detail = DETAIL_CN.get(detail_raw.lower(), detail_raw)
    head = (side + part).strip()
    if head and detail and detail != part and detail != head:
        return '%s · %s' % (head, detail)
    return head or detail or '伤情未明确'


def cn_date(raw):
    """'2026-12-13' -> '12月13日'（跨年补年份：'2027年1月31日'）。"""
    raw = (raw or '').strip()[:10]
    try:
        d = date.fromisoformat(raw)
    except ValueError:
        return ''
    if d.year == bj_today().year:
        return '%d月%d日' % (d.month, d.day)
    return '%d年%d月%d日' % (d.year, d.month, d.day)


def localize_teams(blocks):
    """把 ESPN injuries 结构翻成中文展示结构（马刺排在最前）。"""
    teams = []
    for blk in blocks or []:
        name = (blk.get('team') or '').strip()
        abbr = (blk.get('abbr') or '').strip()
        items = []
        for it in blk.get('items') or []:
            player = (it.get('player') or '').strip()
            dt_bj = injury_bj_datetime(it.get('date'))
            items.append({
                'player': player_cn(player),
                'player_en': player,
                'date_bj': dt_bj.strftime('%Y-%m-%d %H:%M') if dt_bj else '',
                'status': cn_status(it.get('status')),
                'desc': cn_desc(it),
                'ret': cn_date(it.get('return_date')),
            })
        teams.append({'name': TEAM_CN.get(name, name), 'abbr': abbr,
                      'spurs': abbr.upper() == 'SA', 'items': items})
    teams.sort(key=lambda t: (0 if t['spurs'] else 1, -len(t['items'])))
    return teams


def bj_now():
    """当前北京时间（固定 UTC+8，naive datetime），用于"抓取日"和"精确抓取时间"。

    显式构造 UTC+8 时区后取"墙上时间"，不依赖 time.timezone / TZ / 系统区域设置：
    早期版本用 datetime.now() 会在 UTC 机器上比北京时间慢 8 小时，导致"抓取日"跨错日、
    generated_at 显示成前一天的时间。
    """
    return datetime.now(BJ_TZ).replace(tzinfo=None)


def bj_today():
    """当前北京时间的日期（date 对象），替代 date.today()，与本机时区无关。"""
    return datetime.now(BJ_TZ).date()


def local_to_bj(dt_local, conn=None):
    """把"历史上按本机时间写入"的字段（如旧缓存的 injuries.fetched_at）换算成北京时间。

    注意：这是唯一需要读本机时区的地方，且只用于换算**改造前写入的遗留值**；
    新写入的字段（generated_at / snap_date / fetched_at / 新闻时间戳）一律直接取北京时间，
    不再经过本函数。换算差值 = 北京时间偏移(+8) − 本机偏移。
    若已执行过 --migrate-bj-timestamps（meta 有 migrated_bj_v1 标记），库里已是北京时间，
    此时传入 conn 会直接原样返回，避免二次偏移。
    """
    if dt_local is None:
        return None
    if conn is not None and meta_get(conn, 'migrated_bj_v1') == 'done':
        return dt_local
    try:
        local_off = datetime.now().astimezone().utcoffset() or timedelta(0)
    except Exception:
        local_off = timedelta(0)   # 取不到本机偏移时按 UTC 处理（偏差 ≤ 一个时区）
    return dt_local + (timedelta(hours=8) - local_off)


_STAMP_FMTS = ('%Y-%m-%d %H:%M:%S', '%Y-%m-%d %H:%M')


def parse_stamp(raw):
    """解析 'YYYY-MM-DD HH:MM(:SS)'，失败返回 None。"""
    raw = (raw or '').strip()
    for f in _STAMP_FMTS:
        try:
            return datetime.strptime(raw, f)
        except ValueError:
            continue
    return None


def migrate_legacy_timestamps(conn):
    """把改造前"按本机时间"写入的历史时间戳一次性换算成北京时间。

    只在显式传 --migrate-bj-timestamps 时执行（不静默改历史数据）：
    - 涉及 injuries.fetched_at（页面"伤病更新时间"）、news.first_seen / last_seen（新闻入库时间戳）；
    - 不改写 injury_snapshot 的原始北京时间；本机已是东八区时，顺手收回 UTC 缓存命中多加的 8 小时；
    - meta 记 migrated_bj_v1，重复执行直接跳过，避免二次偏移；
    - 换算量 = 北京时间偏移(+8) − 本机偏移，本机本来就是东八区时为 0，等于什么都不做。
    """
    if meta_get(conn, 'migrated_bj_v1') == 'done':
        log('  [时区迁移] meta 标记为已完成，跳过。')
        repair_utc_shifted_snapshots(conn)
        return
    local_off = datetime.now().astimezone().utcoffset() or timedelta(0)
    delta = timedelta(hours=8) - local_off
    if not delta:
        meta_set(conn, 'migrated_bj_v1', 'done')
        conn.commit()
        log('  [时区迁移] 本机偏移 %s，与北京时间一致，历史时间戳无需换算。' % local_off)
        repair_utc_shifted_snapshots(conn)
        return
    n_inj = n_news = 0
    for r in conn.execute('SELECT rowid AS rid, fetched_at FROM injuries'):
        dt = parse_stamp(r['fetched_at'])
        if dt is None:
            continue
        conn.execute('UPDATE injuries SET fetched_at=? WHERE rowid=?',
                     ((dt + delta).strftime('%Y-%m-%d %H:%M'), r['rid']))
        n_inj += 1
    for r in conn.execute('SELECT rowid AS rid, first_seen, last_seen FROM news'):
        fs, ls = parse_stamp(r['first_seen']), parse_stamp(r['last_seen'])
        if fs is None and ls is None:
            continue
        conn.execute(
            'UPDATE news SET first_seen=?, last_seen=? WHERE rowid=?',
            ((fs + delta).strftime('%Y-%m-%d %H:%M') if fs is not None else r['first_seen'],
             (ls + delta).strftime('%Y-%m-%d %H:%M') if ls is not None else r['last_seen'],
             r['rid']))
        n_news += 1
    meta_set(conn, 'migrated_bj_v1', 'done')
    conn.commit()
    log('  [时区迁移] 已把 %d 条伤病抓取时间、%d 条新闻入库时间换算为北京时间（本机偏移 %s，换算量 %s）。'
        % (n_inj, n_news, local_off, delta))


def repair_utc_shifted_snapshots(conn):
    """把缓存命中时多加的 8 小时从伤病快照里收回来。

    injuries.fetched_at 已是北京时间。UTC 运行器上 local_to_bj 会再加 8 小时，
    于是同一次抓取被写成次日（或同日下午）的快照。只处理与某条 fetched_at
    精确相差 8 小时、且秒数为 00 的行：正确抓取日已有该球员则删除错日副本，
    否则把 snap_date 和 fetched_at 减回 8 小时。只做一次。
    """
    if meta_get(conn, 'repair_utc_shift_v1') == 'done':
        log('  [快照校正] 已完成过，跳过。')
        return 0, 0
    if meta_get(conn, 'migrated_bj_v1') != 'done':
        log('  [快照校正] 尚未确认时间戳是北京时间，跳过。')
        return 0, 0
    sources, seen = [], set()
    for r in conn.execute('SELECT fetched_at FROM injuries'):
        dt = parse_stamp(r['fetched_at'])
        if dt is None:
            continue
        dt = dt.replace(second=0, microsecond=0)
        if dt not in seen:
            seen.add(dt)
            sources.append(dt)
    deleted = moved = 0
    for src in sources:
        shifted = src + timedelta(hours=8)
        minute = shifted.strftime('%Y-%m-%d %H:%M')
        new_day = src.strftime('%Y-%m-%d')
        new_stamp = src.strftime('%Y-%m-%d %H:%M:%S')
        rows = conn.execute(
            'SELECT rowid AS rid, snap_date, team, player_en, fetched_at '
            'FROM injury_snapshot WHERE snap_date=? AND fetched_at LIKE ?',
            (shifted.strftime('%Y-%m-%d'), minute + ':%')).fetchall()
        for row in rows:
            stamp = row['fetched_at'] or ''
            if len(stamp) < 19 or stamp[17:19] != '00' or not stamp.startswith(minute):
                continue
            if new_day == row['snap_date']:
                conn.execute('UPDATE injury_snapshot SET fetched_at=? WHERE rowid=?',
                             (new_stamp, row['rid']))
                moved += 1
                continue
            exists = conn.execute(
                'SELECT 1 FROM injury_snapshot WHERE snap_date=? AND team=? AND player_en=?',
                (new_day, row['team'], row['player_en'])).fetchone()
            if exists:
                conn.execute('DELETE FROM injury_snapshot WHERE rowid=?', (row['rid'],))
                deleted += 1
            else:
                conn.execute(
                    'UPDATE injury_snapshot SET snap_date=?, fetched_at=? WHERE rowid=?',
                    (new_day, new_stamp, row['rid']))
                moved += 1
    meta_set(conn, 'repair_utc_shift_v1', 'done')
    conn.commit()
    log('  [快照校正] 挪回 %d 条，删除错日副本 %d 条。' % (moved, deleted))
    return moved, deleted


def record_injury_snapshot(conn, blocks, event_id='', fetched_at=None, snap_date=None):
    """把一次抓取到的伤病状态写入 injury_snapshot（按抓取日累积）。

    - snap_date：抓取日（北京时间 YYYY-MM-DD），默认取当前北京时间日期；
    - 唯一键为 (snap_date, team, player_en)：同一抓取日同一球队同一球员只保留一条，
      同日重复运行 / 同日多场 event 命中同一球员时一律覆盖更新，不会产生重复行；
    - fetched_at 记录精确抓取时间（北京时间），用于核对这条状态是哪一次抓取的。

    返回写入（含覆盖更新）的条目数。
    """
    if not blocks:
        return 0
    bj = fetched_at or bj_now()
    day = snap_date or bj.date().isoformat()
    stamp = bj.strftime('%Y-%m-%d %H:%M:%S')
    n = 0
    for blk in blocks:
        if not isinstance(blk, dict):
            continue
        team = (blk.get('team') or '').strip()
        abbr = (blk.get('abbr') or '').strip()
        for it in blk.get('items') or []:
            player = (it.get('player') or '').strip()
            if not player or not team:
                continue
            dt_bj = injury_bj_datetime(it.get('date'))
            conn.execute(
                'INSERT INTO injury_snapshot'
                '(snap_date, event_id, team, team_abbr, player_en, player_cn, status_raw,'
                ' status, body, desc_cn, return_date, injury_date, fetched_at)'
                ' VALUES(?,?,?,?,?,?,?,?,?,?,?,?,?)'
                ' ON CONFLICT(snap_date, team, player_en) DO UPDATE SET'
                '  event_id=excluded.event_id, team_abbr=excluded.team_abbr,'
                '  player_cn=excluded.player_cn, status_raw=excluded.status_raw,'
                '  status=excluded.status, body=excluded.body, desc_cn=excluded.desc_cn,'
                '  return_date=excluded.return_date, injury_date=excluded.injury_date,'
                '  fetched_at=excluded.fetched_at',
                (day, event_id, team, abbr, player, player_cn(player),
                 (it.get('status') or '').strip(), cn_status(it.get('status')),
                 (it.get('body') or '').strip(), cn_desc(it),
                 (it.get('return_date') or '').strip(),
                 dt_bj.strftime('%Y-%m-%d %H:%M') if dt_bj else '', stamp))
            n += 1
    return n


def record_snapshot_from_cache(conn, event_id, payload, fetched_at_raw):
    """缓存命中时，按"当初那次真实抓取"的时间补写快照。

    抓取日取缓存里的 fetched_at（而不是今天），这样重复运行不会把旧数据伪装成今天抓的；
    fetched_at 无法解析时直接跳过，宁可缺档也不写错日期。
    """
    try:
        blocks = json.loads(payload or '')
    except ValueError:
        return 0
    if not isinstance(blocks, list) or not blocks:
        return 0
    raw = (fetched_at_raw or '').strip()
    bj = None
    for fmt, cut in (('%Y-%m-%d %H:%M:%S', 19), ('%Y-%m-%d %H:%M', 16)):
        if len(raw) < cut:
            continue
        try:
            bj = datetime.strptime(raw[:cut], fmt)
            break
        except ValueError:
            continue
    if bj is None:
        return 0
    # 缓存里的 fetched_at 若是改造前写的（本机时间），先换算成北京时间再取"抓取日"；
    # 已做过一次性迁移（meta 标记）则原样使用，不会二次偏移。
    bj = local_to_bj(bj, conn)
    return record_injury_snapshot(conn, blocks, event_id, fetched_at=bj)


def snapshot_teams(conn, match_date, allow_abbr=None):
    """取"截至该场当天（含当天）最近一次抓取"的伤病快照，翻成页面展示结构。

    v3.8 改动（旧版有两处硬伤）：
    1) 旧版要求 snap_date == 比赛日。伤病快照本质是"当时的名单"，越新越接近真实；
       精确匹配等于放弃了 11-24 之后抓到的一切名单——为了让一个球员出现在比赛中段/后面的场次，
       只能退回更早的整体缓存，名单越看越旧（11-26/11-28/11-30 就是这样缺福克斯、文班亚马：
       缓存停在 11-21，而 11-24 18:15、11-25 02:15 的快照里明明已经有他们）。
       现改为取 snap_date <= 比赛日 的最近一份，即"该场之前我们手上最新的一份名单"。
    2) 旧版会在"快照抓取时刻晚于开球"时，剔除 injury_date >= 开球的条目。但 injury_date 只是
       记录更新时间，比赛中受伤、赛后才登记属于这场比赛的既成事实，不该被抹掉。
       现在只按 returnDate 剔除"该场当天已复出"的条目。

    - allow_abbr：本场涉及球队的缩写集合（马刺 + 当日对手）。快照会包含那次抓取命中的所有球队，
      必须按本场两支球队过滤，否则会把别场对手的伤病挂到这场上；
    - 返回 {'snap_date','fetched_at','teams','dropped'}；无可用快照返回 None
      （teams 可能为空列表或只含一队，调用方会用该场缓存补齐缺失球队）。
    """
    if not match_date:
        return None
    head = conn.execute(
        'SELECT snap_date, MAX(fetched_at) AS f FROM injury_snapshot'
        ' WHERE snap_date<=? GROUP BY snap_date ORDER BY snap_date DESC LIMIT 1',
        (match_date,)).fetchone()
    if not head or not head['snap_date']:
        return None
    rows = conn.execute(
        'SELECT team, team_abbr, player_en, player_cn, status, desc_cn, return_date,'
        ' injury_date, fetched_at'
        ' FROM injury_snapshot WHERE snap_date=? ORDER BY team, player_en',
        (head['snap_date'],)).fetchall()
    allow = set((a or '').upper() for a in (allow_abbr or []) if a)
    if allow:
        rows = [r for r in rows if (r['team_abbr'] or '').upper() in allow]
    if not rows:
        return None
    dropped = 0
    order, by_team = [], {}
    for r in rows:
        ret = (r['return_date'] or '').strip()[:10]
        if ret and ret < match_date:
            dropped += 1          # 该场当天已复出，不算这场伤病
            continue
        key = ((r['team'] or '').strip(), (r['team_abbr'] or '').strip())
        if key not in by_team:
            by_team[key] = {'name': TEAM_CN.get(key[0], key[0]), 'abbr': key[1],
                            'spurs': key[1].upper() == 'SA', 'items': []}
            order.append(key)
        by_team[key]['items'].append({
            'player': r['player_cn'] or r['player_en'] or '',
            'player_en': r['player_en'] or '',
            'date_bj': r['injury_date'] or '',
            'status': r['status'] or '',
            'desc': r['desc_cn'] or '',
            'ret': cn_date(r['return_date']),
        })
    out = [by_team[k] for k in order]
    out.sort(key=lambda t: (0 if t['spurs'] else 1, -len(t['items'])))
    return {'snap_date': head['snap_date'], 'fetched_at': head['f'] or '',
            'teams': out, 'dropped': dropped}


def merge_injury_teams(cache_blocks, cache_fetched, snap, match_date):
    """把"该场之前最近一次抓取"的两个来源合并成页面名单（v3.8）。

    来源：
      A 伤病快照（injury_snapshot，snap_date <= 比赛日的最近一份）；
      B 该场 summary 的 injuries 缓存（可能来自更晚或更早的一次整体抓取）。
    规则：
      - 按球队逐个比较抓取时间，谁更新用谁：同一支球队只采用一份名单，不做并集，
        避免把"早就复出、后来又被别的伤情覆盖"的旧条目混进来；
      - 某支球队在一方没有条目时用另一方补齐——快照是从某一场 event 抓的，常常只含那场的对手队，
        例如 11-24 那份快照抓的是马刺 vs 凯尔特人，缺国王队，就必须用该场缓存补上，
        否则会出现"国王 0 人"这种明显不对的展示；
      - 两边都没有的球队保留空块，页面显示"ESPN 未登记该队伤病条目"；
      - estimated=True 表示采用的名单抓取日晚于比赛日（事后回溯），页面会明示可能含赛后新增伤情。
    返回 (teams, {'estimated': bool, 'desc': '来源说明'})。
    """
    cache_teams = localize_teams(cache_blocks)
    snap_teams = (snap or {}).get('teams') or []
    snap_stamp = (snap or {}).get('fetched_at') or ''
    cache_stamp = (cache_fetched or '').strip()
    buckets, order = {}, []
    for src, tlist, stamp in (('缓存', cache_teams, cache_stamp),
                              ('快照', snap_teams, snap_stamp)):
        for t in tlist:
            key = (t.get('abbr') or '').upper() or (t.get('name') or '')
            if key not in buckets:
                buckets[key] = {'name': t.get('name'), 'abbr': t.get('abbr'),
                                'spurs': bool(t.get('spurs')), 'items': [],
                                'stamp': '', 'src': ''}
                order.append(key)
            b = buckets[key]
            items = t.get('items') or []
            if items and stamp >= b['stamp']:
                b['items'] = list(items)
                b['stamp'] = stamp
                b['src'] = src
    teams = [buckets[k] for k in order]
    teams.sort(key=lambda t: (0 if t['spurs'] else 1, -len(t['items'])))
    used, estimated = [], False
    for t in teams:
        if t['stamp']:
            used.append('%s %s' % (t['src'], t['stamp'][:16]))
            if match_date and t['stamp'][:10] > match_date:
                estimated = True
        t.pop('stamp', None)
        t.pop('src', None)
    desc = '、'.join(sorted(set(used))) if used else '无可用名单'
    return teams, {'estimated': estimated, 'desc': desc}


def pick_injury_matches(conn):
    """最近已完赛 N 场 + 最近未开赛 M 场（含最近一场与下一场），合计不超过 12 场。"""
    today = bj_today().isoformat()
    cols = ('mid, season, match_date, opponent, stage, finished')
    finished = conn.execute(
        'SELECT %s FROM matches WHERE season<>"" AND finished=1 '
        'ORDER BY match_date DESC, start_time DESC LIMIT ?' % cols,
        (INJURY_FINISHED_RECENT,)).fetchall()
    upcoming = conn.execute(
        'SELECT %s FROM matches WHERE season<>"" AND (finished=0 OR finished IS NULL) '
        'AND match_date>=? ORDER BY match_date, start_time LIMIT ?' % cols,
        (today, INJURY_UPCOMING_RECENT)).fetchall()
    seen, out = set(), []
    for r in list(finished) + list(upcoming):
        if r['mid'] in seen:
            continue
        seen.add(r['mid'])
        out.append(r)
    return out


def fill_injuries(conn):
    """只抓最近 12 场的双方伤病；命中 injuries 表缓存则不再请求。"""
    rows = pick_injury_matches(conn)
    if not rows:
        log('  [伤病] 库内没有可用于伤病的比赛，跳过。')
        return 0, 0, 0
    cache, fetched, cached, skipped, snap_n = {}, 0, 0, 0, 0
    for m in rows:
        have = conn.execute('SELECT event_id, payload, fetched_at FROM injuries WHERE mid=?',
                            (m['mid'],)).fetchone()
        # 旧版缓存没有 injury.date 字段，无法按场过滤，视为需要重新抓取
        if have and have['payload'] and payload_has_injury_dates(have['payload']):
            cached += 1
            # 命中缓存也要补写快照：抓取日取缓存当初的 fetched_at，重复运行不会写重复行
            snap_n += record_snapshot_from_cache(conn, have['event_id'] or '',
                                                 have['payload'], have['fetched_at'])
            continue
        year = espn_season_year(m['season'])
        ev = None
        if year:
            for stype in stage_seasontypes(m['stage'] or ''):
                ev = find_event(espn_schedule_events(year, stype, cache),
                                m['match_date'], TEAM_EN.get(m['opponent'] or '', ''))
                if ev:
                    break
        if not ev:
            skipped += 1
            log('  [伤病] %s vs %s（%s）未匹配到 ESPN event，页面显示"未收录"'
                % (m['match_date'], m['opponent'], m['stage'] or '?'))
            continue
        try:
            blocks = fetch_espn_injuries(ev['id'])
        except Exception as exc:
            skipped += 1
            conn.execute(
                'INSERT OR REPLACE INTO injuries'
                '(event_id, mid, match_date, opponent, fetched_at, payload, note) '
                'VALUES(?,?,?,?,?,?,?)',
                (ev['id'], m['mid'], m['match_date'], m['opponent'], now_str(), None,
                 'ESPN 请求失败：%s' % exc))
            conn.commit()
            log('  [伤病] %s vs %s 请求失败：%s' % (m['match_date'], m['opponent'], exc))
            continue
        conn.execute(
            'INSERT OR REPLACE INTO injuries'
            '(event_id, mid, match_date, opponent, fetched_at, payload, note) '
            'VALUES(?,?,?,?,?,?,?)',
            (ev['id'], m['mid'], m['match_date'], m['opponent'], now_str(),
             json.dumps(blocks, ensure_ascii=False), ''))
        conn.commit()
        # 抓取成功：按"抓取日（北京时间）"把每条伤病状态落库累积，供以后回溯当日名单
        snap_n += record_injury_snapshot(conn, blocks, ev['id'], snap_date=None)
        conn.commit()
        fetched += 1
        time.sleep(0.2)
    log('  [伤病] 新抓取 %d 场，命中缓存 %d 场，未匹配/失败 %d 场' % (fetched, cached, skipped))
    conn.commit()   # 全部命缓存时循环里不会提交，这里统一落盘，否则快照写入会丢失
    log('  [伤病快照] 本次写入/更新 %d 条，当前抓取日 %s（同抓取日+同球队+同球员覆盖更新）'
        % (snap_n, bj_now().date().isoformat()))
    return fetched, cached, skipped


def build_injuries_payload(conn, today=None):
    """把缓存里的伤病整理成页面载荷：{mid: {event_id, updated, teams: [...], url}}。"""
    today = today or bj_today()
    lo = (today - timedelta(days=INJURY_CACHE_DAYS)).isoformat()
    hi = (today + timedelta(days=INJURY_CACHE_DAYS)).isoformat()
    out = {}
    for r in conn.execute(
            'SELECT * FROM injuries WHERE match_date BETWEEN ? AND ? '
            'ORDER BY match_date DESC', (lo, hi)):
        rec = {
            'event_id': r['event_id'],
            'match_date': r['match_date'] or '',
            'updated': r['fetched_at'] or '',
            'url': 'https://www.espn.com/nba/game/_/gameId/%s' % r['event_id'],
            'ok': False,
            'teams': [],
        }
        if r['payload']:
            try:
                blocks = json.loads(r['payload'])
            except ValueError:
                blocks = []
            start_dt = match_start_datetime(
                conn.execute('SELECT start_time FROM matches WHERE mid=?',
                             (r['mid'],)).fetchone() or {})
            if start_dt is None:
                # 没有开球时间就无法判断"该场之前是否已受伤"，宁可空着也不充数
                rec['ok'] = True
                rec['teams'] = []
                rec['no_start_time'] = True
                out[r['mid']] = rec
                continue
            kept_blocks, kept, dropped, _ = filter_injury_blocks(
                blocks, start_dt, r['match_date'])
            # 只认本场两支球队（马刺 + 当日对手），伤病缓存/快照里其它球队的条目一律不取
            allow = [b.get('abbr') for b in kept_blocks
                     if isinstance(b, dict) and b.get('abbr')]
            rec['kickoff'] = start_dt.strftime('%Y-%m-%d %H:%M')
            # 取"截至该场当天最近一次抓取"的快照，与该场缓存按球队取更新的那份合并；
            # 没有当日快照的早期场次退回缓存名单，并标注为"事后回溯"（页面会提示）
            snap = snapshot_teams(conn, r['match_date'], allow) if allow else None
            teams, meta = merge_injury_teams(kept_blocks, r['fetched_at'] or '',
                                             snap, r['match_date'])
            # Dylan Harper's Spurs injury report first appears on Nov 20 (BJ),
            # after the Nov 18 Pistons game. ESPN's per-event cache is refreshed
            # later and otherwise leaks this entry into older games. Use the
            # report date as the earliest defensible availability boundary.
            for team in teams:
                team['items'] = [it for it in team.get('items', [])
                                 if not (it.get('player_en') == 'Dylan Harper'
                                         and (it.get('date_bj') or '')[:10] > r['match_date'])]
            rec['ok'] = True
            rec['teams'] = teams
            rec['kept'] = sum(len(t['items']) for t in teams)
            rec['dropped'] = dropped + ((snap or {}).get('dropped') or 0)
            rec['no_date'] = 0
            rec['snap_date'] = (snap or {}).get('snap_date') or ''
            rec['estimated'] = meta['estimated']
            log('  [伤病] %s vs %s：开球 %s，展示 %d 条（剔除赛前已复出 %d 条；来源 %s%s）'
                % (r['match_date'], r['opponent'], rec['kickoff'], rec['kept'],
                   rec['dropped'], meta['desc'],
                   '；该场无当日名单，为事后回溯' if rec['estimated'] else ''))
        else:
            rec['note'] = r['note'] or 'ESPN 请求失败'
        out[r['mid']] = rec
    return out


# --------------------------------------------------------------------------
# 渲染
# --------------------------------------------------------------------------
def build_brackets(conn):
    """按赛季构造附加赛/季后赛对阵路线图。

    只使用库内真实场次（stage=playoff/playin）；某赛季若无相关场次，
    返回的赛季键不会出现，由页面显示空态，绝不做任何补造。
    """
    rows = conn.execute("""
        SELECT mid, season, match_date, start_time, opponent, home_away,
               spurs_score, opp_score, spurs_win, finished, round, game_no,
               match_desc, stage
        FROM matches
        WHERE stage IN ('playoff', 'playin') AND season<>''
        ORDER BY match_date, game_no
    """).fetchall()

    by_season = {}
    for r in rows:
        by_season.setdefault(r['season'], []).append(r)

    out = {}
    for season, games in by_season.items():
        series_map = {}
        for g in games:
            rnd = g['round'] or ('附加赛' if g['stage'] == STAGE_PLAYIN else '季后赛')
            key = (rnd, g['opponent'] or '')
            s = series_map.get(key)
            if s is None:
                s = {'round': rnd, 'rank': round_rank(rnd), 'opponent': g['opponent'] or '',
                     'wins': 0, 'losses': 0, 'games': [],
                     'stage': g['stage'], 'last_date': g['match_date']}
                series_map[key] = s
            if g['finished']:
                if g['spurs_win'] == 1:
                    s['wins'] += 1
                else:
                    s['losses'] += 1
            s['last_date'] = max(s['last_date'], g['match_date'])
            s['games'].append([
                g['match_date'], g['home_away'] or '', g['spurs_score'], g['opp_score'],
                0 if g['spurs_win'] is None else int(g['spurs_win']),
                1 if g['finished'] else 0,
                0 if g['game_no'] is None else int(g['game_no']),
                g['match_desc'] or '',
            ])

        series = sorted(series_map.values(), key=lambda x: (x['rank'], x['last_date']))
        for s in series:
            need = 1 if s['stage'] == STAGE_PLAYIN else 4
            if s['wins'] >= need:
                s['status'] = 'win'
                s['result'] = '晋级' if s['stage'] == STAGE_PLAYIN else '晋级下一轮'
                if s['round'] == '总决赛':
                    s['result'] = '夺冠'
            elif s['losses'] >= need:
                s['status'] = 'lose'
                s['result'] = '淘汰' if s['stage'] == STAGE_PLAYIN else '出局'
            else:
                s['status'] = 'pending'
                s['result'] = '进行中' if any(g[5] for g in s['games']) else '未开赛'
            s['score'] = '%d-%d' % (s['wins'], s['losses'])

        last = series[-1]
        if last['status'] == 'win' and last['round'] == '总决赛':
            summary = '总冠军：总决赛 %s 击败%s' % (last['score'], last['opponent'])
        elif last['round'] == '总决赛' and last['status'] == 'lose':
            summary = '总决赛 %s 负于%s，获得亚军' % (last['score'], last['opponent'])
        elif last['status'] == 'lose':
            summary = '止步%s：%s 负于%s' % (last['round'], last['score'], last['opponent'])
        elif last['status'] == 'pending':
            summary = '%s进行中：%s vs %s（%s）' % (last['round'], last['score'],
                                              last['opponent'], last['result'])
        else:
            summary = '%s %s（%s）' % (last['round'], last['result'], last['score'])

        out[season] = {
            'has': True,
            'stage': STAGE_PLAYIN if all(s['stage'] == STAGE_PLAYIN for s in series)
                     else STAGE_PLAYOFF,
            'summary': summary,
            'series': [{
                'round': s['round'], 'rank': s['rank'], 'opponent': s['opponent'],
                'score': s['score'], 'wins': s['wins'], 'losses': s['losses'],
                'status': s['status'], 'result': s['result'], 'games': s['games'],
            } for s in series],
        }
    return out


def build_payload(conn):
    today = bj_today()
    season_now = season_of(today.isoformat())

    seasons = []
    for row in conn.execute("""SELECT season, COUNT(*) games,
                                      MIN(match_date) first, MAX(match_date) last
                               FROM matches WHERE season<>'' GROUP BY season
                               ORDER BY season DESC"""):
        if row['games']:
            seasons.append({'id': row['season'],
                            'label': '%s 赛季' % row['season'],
                            'games': row['games'],
                            'first': row['first'],
                            'last': row['last'],
                            'current': row['season'] == season_now})

    mrows = conn.execute("""SELECT mid, season, match_date, start_time, opponent, home_away,
                                   spurs_score, opp_score, spurs_win, badge, finished,
                                   is_pay, replay_url, replay_title, replay_kind, replay_pay,
                                   highlight_url, highlight_title,
                                   stage, is_nba_cup, round, game_no, match_desc
                            FROM matches WHERE season<>''
                            ORDER BY match_date""").fetchall()
    # 紧凑数组编码（字段顺序见 template.html 的 MATCH_FIELDS），显著压缩页面体积
    matches = [[r['mid'], r['season'], r['match_date'], r['start_time'], r['opponent'],
                r['home_away'], r['spurs_score'], r['opp_score'], r['spurs_win'], r['badge'],
                1 if r['finished'] else 0, 1 if r['is_pay'] else 0,
                r['replay_url'], r['replay_title'], r['replay_kind'],
                1 if r['replay_pay'] else 0, r['highlight_url'], r['highlight_title'],
                r['stage'] or '', 1 if r['is_nba_cup'] else 0, r['round'] or '',
                0 if r['game_no'] is None else int(r['game_no']), r['match_desc'] or '']
               for r in mrows]

    # 首屏只带「当前要打开的那场」附近的新闻，其余放到 archive.js，页面画完再加载。
    # 跨日期搜索仍覆盖全部本地新闻，只是不再挡住第一次渲染。
    nrows = conn.execute("""SELECT url, title, news_date, post_time FROM news
                            ORDER BY news_date DESC, post_time DESC""").fetchall()
    cutoff = featured_news_cutoff(conn, today, season_now)
    news, news_archive = [], []
    for r in nrows:
        item = [r['url'], r['title'], r['news_date'], r['post_time'] or '']
        day = r['news_date'] or ''
        if not day or day >= cutoff:
            news.append(item)
        else:
            news_archive.append(item)

    news_total = conn.execute('SELECT COUNT(*) c FROM news').fetchone()['c']
    news_first = conn.execute('SELECT MIN(news_date) d FROM news').fetchone()['d'] or ''
    news_last = conn.execute('SELECT MAX(news_date) d FROM news').fetchone()['d'] or ''

    # Snapshot evidence timeline: first/last dates a player appeared on ESPN's
    # stored injury report. A reported return date is a forecast, not a confirmed return.
    timeline = {}
    for row in conn.execute("""SELECT player_en, team_abbr, MIN(snap_date) first_seen,
                                  MAX(snap_date) last_seen, MAX(return_date) return_date,
                                  COUNT(DISTINCT snap_date) observations
                           FROM injury_snapshot GROUP BY player_en, team_abbr"""):
        timeline[row['player_en']] = {
            'first_seen': row['first_seen'] or '', 'last_seen': row['last_seen'] or '',
            'return_date': row['return_date'] or '', 'observations': row['observations'] or 0,
        }

    return {
        'generated_at': now_str(),
        'current_season': season_now,
        'seasons': seasons,
        'matches': matches,
        'news': news,
        'news_archive': news_archive,
        'playoffs': build_brackets(conn),
        'stage_labels': STAGE_LABEL,
        'stage_order': STAGE_ORDER,
        # 默认只勾常规赛：季后赛对阵路线图因此默认隐藏，用户主动勾选季后赛才展开
        'default_stages': [STAGE_REGULAR],
        'render_days': RENDER_NEWS_DAYS,
        'match_duration_min': MATCH_DURATION_MIN,
        'injuries': build_injuries_payload(conn, today),
        'injury_timeline': timeline,
        'injury_meta': {
            'source': 'ESPN',
            'team_url': 'https://www.espn.com/nba/team/_/name/sa/san-antonio-spurs',
            'recent_finished': INJURY_FINISHED_RECENT,
            'recent_upcoming': INJURY_UPCOMING_RECENT,
        },
        'db': {
            'path': os.path.relpath(DB_PATH, BASE_DIR).replace('\\', '/'),
            'news_total': news_total,
            'news_first': news_first,
            'news_last': news_last,
            'match_total': len(matches),
            'replay_total': sum(1 for m in matches if m[12]),
            'highlight_total': sum(1 for m in matches if m[16]),
        },
    }


DATA_JS_HEADER = (
    '/* 马刺新闻雷达 · 数据快照（由 build_site.py 自动生成，请勿手工编辑）\n'
    '   生成时间：%s\n'
    '   页面 index.html 通过 <script src="data.js"> 读取本文件，file:// 双击即用。*/\n'
)


def atomic_write(path, content):
    """Write beside the target, then replace it atomically so interruptions keep the last good file."""
    target_dir = os.path.dirname(path) or '.'
    fd, temp_path = tempfile.mkstemp(prefix='.spurs-write-', suffix='.tmp', dir=target_dir)
    try:
        with os.fdopen(fd, 'w', encoding='utf-8', newline='') as f:
            f.write(content)
            f.flush()
            os.fsync(f.fileno())
        os.replace(temp_path, path)
    except Exception:
        try:
            os.unlink(temp_path)
        except OSError:
            pass
        raise


def write_data_js(payload):
    """每次刷新都重写 data.js：数据本身（含快照时间）每次都会变。"""
    body = json.dumps(payload, ensure_ascii=False, separators=(',', ':'))
    content = DATA_JS_HEADER % (payload.get('generated_at') or '') \
        + 'window.' + DATA_JS_GLOBAL + ' = ' + body + ';\n'
    atomic_write(DATA_JS, content)
    return len(content.encode('utf-8'))


def write_archive_js(rows, _generated_at):
    """较早的新闻单独成文件，页面首屏渲染后再加载，避免卡住「正在加载」。

    不把生成时间写进文件：新闻没变时字节保持不变，定时提交就不会反复写入这份大文件。
    """
    body = json.dumps(rows or [], ensure_ascii=False, separators=(',', ':'))
    content = (
        '/* 马刺新闻雷达 · 较早新闻（由 build_site.py 自动生成，请勿手工编辑）\n'
        '   首屏不依赖本文件；data.js 画完页面后再加载，供跨日期搜索。*/\n'
        'window.%s = %s;\n'
    ) % (ARCHIVE_JS_GLOBAL, body)
    atomic_write(ARCHIVE_JS, content)
    return len(content.encode('utf-8'))


def write_html_if_changed():
    """index.html 只在模板变动（或页面缺失）时重写，平时刷新只动 data.js。"""
    with open(TEMPLATE, 'r', encoding='utf-8') as f:
        html = f.read()
    if '/*__DATA__*/' in html:
        raise RuntimeError('template.html 仍含内联数据占位符 /*__DATA__*/，'
                           '请改为引用 <script src="data.js"></script>')
    if 'data.js' not in html:
        raise RuntimeError('template.html 缺少 data.js 引用（<script src="data.js"></script>）')
    if os.path.exists(OUTPUT):
        try:
            with open(OUTPUT, 'r', encoding='utf-8') as f:
                if f.read() == html:
                    return len(html.encode('utf-8')), False
        except (OSError, UnicodeDecodeError):
            pass
    atomic_write(OUTPUT, html)
    return len(html.encode('utf-8')), True


def render(payload):
    """写 data.js（每次）+ archive.js（较早新闻）+ index.html（仅模板变更时）。"""
    archive = payload.pop('news_archive', [])
    js_size = write_data_js(payload)
    archive_size = write_archive_js(archive, payload.get('generated_at'))
    html_size, html_changed = write_html_if_changed()
    return {'js_size': js_size, 'archive_size': archive_size,
            'archive_count': len(archive), 'html_size': html_size,
            'html_changed': html_changed}


# --------------------------------------------------------------------------
def main():
    ap = argparse.ArgumentParser(description='马刺新闻雷达静态站点生成器')
    ap.add_argument('--no-video', action='store_true', help='跳过回放/集锦抓取')
    ap.add_argument('--no-injury', action='store_true', help='跳过 ESPN 伤病抓取（只用缓存）')
    ap.add_argument('--seasons', type=int, default=SEASONS_BACK, help='回溯赛季数')
    ap.add_argument('--insecure', action='store_true',
                    help='跳过 TLS 证书校验（仅在系统根证书异常时临时使用）')
    ap.add_argument('--migrate-bj-timestamps', action='store_true',
                    help='一次性把改造前"按本机时间"写入的历史时间戳换算成北京时间（只做一次，meta 有标记）')
    args = ap.parse_args()
    if args.insecure:
        _SSL_MODE['insecure'] = True
        log('  [警告] 已按 --insecure 跳过 TLS 证书校验。')

    t0 = time.time()
    conn = db_connect()
    try:
        if args.migrate_bj_timestamps:
            log('== 0/5 一次性时区迁移（历史本机时间戳 → 北京时间）==')
            migrate_legacy_timestamps(conn)

        log('== 1/5 回填旧快照到数据库 ==')
        backfill_from_legacy(conn)

        log('== 2/5 抓取赛程（近 %d 个赛季，已结束且已入库的跳过）==' % args.seasons)
        ranges = seasons_to_refresh(conn, season_ranges(max(1, args.seasons)))
        # 抓取失败（断网/赛事源改版）不应阻断分类修正与页面重建：降级为"只用库内数据"
        try:
            records = fetch_schedule(ranges)
            n = save_schedule(conn, records)
            dedupe_legacy_matches(conn)
            log('  赛程入库（upsert）：%d 场' % n)
        except Exception as e:
            log('  [警告] 赛程抓取失败（%s: %s），本次跳过抓取，仅用库内数据重建页面。'
                % (type(e).__name__, e))
        backfill_stages(conn)
        log_stage_summary(conn)

        log('== 3/5 抓取直播吧新闻 ==')
        try:
            items = fetch_news()
            added = save_news(conn, items)
            total_news = conn.execute('SELECT COUNT(*) c FROM news').fetchone()['c']
            log('  本次抓到 %d 条，新增入库 %d 条，库内累计 %d 条' % (len(items), added, total_news))
        except Exception as e:
            log('  [警告] 新闻抓取失败（%s: %s），沿用库内既有新闻。' % (type(e).__name__, e))

        log('== 4/5 补抓回放/集锦链接 ==')
        if args.no_video:
            log('  已按参数跳过。')
        else:
            try:
                ok, fail = fill_videos(conn)
                replay = conn.execute('SELECT COUNT(*) c FROM matches WHERE replay_url IS NOT NULL').fetchone()['c']
                log('  成功 %d 场，失败/无数据 %d 场；库内已有回放链接 %d 场' % (ok, fail, replay))
            except Exception as e:
                log('  [警告] 回放/集锦抓取失败（%s: %s），沿用库内既有链接。'
                    % (type(e).__name__, e))

        log('== 4.5/5 抓取最近 12 场双方伤病（ESPN，按 event 缓存）==')
        if args.no_injury:
            log('  已按参数跳过。')
        else:
            try:
                fill_injuries(conn)
            except Exception as e:
                log('  [警告] 伤病抓取失败（%s: %s），页面显示"未收录"或沿用旧缓存。'
                    % (type(e).__name__, e))

        log('== 5/5 从数据库渲染 data.js / index.html ==')
        payload = build_payload(conn)
        res = render(payload)
        log('  赛季 %d 个 / 比赛 %d 场 / 回放 %d / 集锦 %d / 内联新闻 %d 条' % (
            len(payload['seasons']), payload['db']['match_total'],
            payload['db']['replay_total'], payload['db']['highlight_total'],
            len(payload['news'])))
        log('  已写入 %s（%.1f KB，首屏新闻 %d 条，数据快照 %s）' % (
            DATA_JS, res['js_size'] / 1024.0, len(payload['news']), payload['generated_at']))
        log('  已写入 %s（%.1f KB，较早新闻 %d 条，首屏之后再加载）' % (
            ARCHIVE_JS, res['archive_size'] / 1024.0, res['archive_count']))
        if res['html_changed']:
            log('  模板有变动，已重写 %s（%.1f KB）' % (OUTPUT, res['html_size'] / 1024.0))
        else:
            log('  模板未变动，跳过重写 %s（沿用现有页面，只更新了 data.js）' % OUTPUT)
        log('  数据库 %s（%.1f KB）' % (DB_PATH, os.path.getsize(DB_PATH) / 1024.0))
        log('完成，用时 %.1fs。双击 index.html 查看；下次刷新继续运行本脚本或 start.bat。'
            % (time.time() - t0))
    finally:
        conn.close()


if __name__ == '__main__':
    try:
        sys.stdout.reconfigure(encoding='utf-8', errors='replace')
    except Exception:
        pass
    main()
