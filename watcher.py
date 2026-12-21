# -*- coding: utf-8 -*-
"""
BTC·ETH 15분 감시 프로그램 (알림 전용 — 주문은 절대 넣지 않음)
15분마다:
  1) 캔들(15분·1시간·4시간) + 미결제약정(OI) 받기
  2) RSI 다이버전스(일반·히든, 형성 중 포함), 거래량, 핵심 자리, 4시간봉 큰 꼭짓점 변화 감지
  3) 피보나치 + 청산 몰린 곳 + 파동 끝 자리가 겹치는 "반등/저항 확률 높은 자리"(네모칸) 계산
  4) 감지된 게 있으면 그림 + Claude 판단 → ntfy 폰 알림
"""
import os, re, json, time, base64, shutil, subprocess, datetime as dt, urllib.parse
import requests
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib import font_manager
from matplotlib.patches import Rectangle

COINS = ["BTC", "ETH"]
MIN = {"15m": 15, "1H": 60, "4H": 240, "1D": 1440}
MODEL = os.getenv("CLAUDE_MODEL", "claude-sonnet-5-5")
MAX_AI_PER_DAY = int(os.getenv("MAX_AI_PER_DAY", "16"))   # 하루 Claude 호출 상한 (비용 상한)
DRY = os.getenv("DRY_RUN") == "1"                         # 1이면 알림 안 보내고 화면에만 출력
FORCE = os.getenv("FORCE_ALERT") == "1"                   # 1이면 감지 없어도 한 번 보내기 (시험용)
STATE_F, LEVELS_F = "state.json", "levels.json"
KST = dt.timezone(dt.timedelta(hours=9))
UA = {"User-Agent": "wave-watcher/1.0"}
def get(url, **p): return requests.get(url, params=p, headers=UA, timeout=15).json()

# ============ 데이터 ============
def _bybit(c, tf, n):
    j = get("https://api.bybit.com/v5/market/kline", category="linear", symbol=f"{c}USDT", interval={"15m": "15", "1H": "60", "4H": "240", "1D": "D"}[tf], limit=n)
    return [[int(x[0]), *map(float, x[1:6])] for x in j["result"]["list"][::-1]]
def _okx(c, tf, n):
    j = get("https://www.okx.com/api/v5/market/candles", instId=f"{c}-USDT-SWAP", bar={"1D": "1Dutc"}.get(tf, tf), limit=n)
    return [[int(x[0]), *map(float, x[1:6])] for x in j["data"][::-1]]
def _binance(c, tf, n):
    j = get("https://fapi.binance.com/fapi/v1/klines", symbol=f"{c}USDT", interval={"15m": "15m", "1H": "1h", "4H": "4h", "1D": "1d"}[tf], limit=n)
    return [[int(x[0]), *map(float, x[1:6])] for x in j]
def _coinbase(c, tf, n):
    if tf == "4H":
        h = _coinbase(c, "1H", 300); s = len(h) % 4
        return [[g[0][0], g[0][1], max(x[2] for x in g), min(x[3] for x in g), g[-1][4], sum(x[5] for x in g)]
                for g in (h[i:i + 4] for i in range(s, len(h), 4))]
    j = get(f"https://api.exchange.coinbase.com/products/{c}-USD/candles", granularity={"15m": 900, "1H": 3600}[tf])
    return [[int(x[0]) * 1000, x[3], x[2], x[1], x[4], x[5]] for x in sorted(j, key=lambda x: x[0])[-n:]]
SOURCES = [("Bybit 선물", _bybit), ("OKX 선물", _okx), ("Binance 선물", _binance), ("Coinbase 현물", _coinbase)]

def candles(c, tf, n=300):
    """바이비트 선물 우선, 막히면 다음 거래소. 아직 안 끝난 마지막 봉은 뺌."""
    for name, f in SOURCES:
        try:
            d = f(c, tf, n)
            if len(d) > 60:
                if d[-1][0] + MIN[tf] * 60_000 > time.time() * 1000: d = d[:-1]
                return name, d
        except Exception:
            continue
    raise RuntimeError(f"{c} {tf} 데이터를 못 받음")

def open_interest(c, h1):
    """1시간 미결제약정(USD) {시간ms: 값}. 바이비트 → OKX → 바이낸스 순."""
    px = {x[0]: x[4] for x in h1}
    try:
        j = get("https://api.bybit.com/v5/market/open-interest", category="linear", symbol=f"{c}USDT", intervalTime="1h", limit=200)
        o = {int(x["timestamp"]): float(x["openInterest"]) * px.get(int(x["timestamp"]), h1[-1][4]) for x in j["result"]["list"]}
        if len(o) > 50: return "Bybit", o
    except Exception: pass
    try:
        j = get("https://www.okx.com/api/v5/rubik/stat/contracts/open-interest-volume", ccy=c, period="1H")
        o = {int(x[0]): float(x[1]) for x in j["data"]}
        if len(o) > 50: return "OKX", o
    except Exception: pass
    try:
        j = get("https://fapi.binance.com/futures/data/openInterestHist", symbol=f"{c}USDT", period="1h", limit=500)
        o = {int(x["timestamp"]): float(x["sumOpenInterestValue"]) for x in j}
        if len(o) > 50: return "Binance", o
    except Exception: pass
    return None, {}

# ============ 계산 ============
def rsi(cl, n=14):
    out = [None] * len(cl); g = l = 0.0
    for i in range(1, len(cl)):
        ch = cl[i] - cl[i - 1]; up, dn = max(ch, 0), max(-ch, 0)
        if i <= n: g += up / n; l += dn / n
        else: g = (g * (n - 1) + up) / n; l = (l * (n - 1) + dn) / n
        if i >= n: out[i] = 100 - 100 / (1 + g / l) if l else 100.0
    return out

def pivots(d, k=3):
    H, L = [], []
    for i in range(k, len(d) - k):
        if d[i][2] == max(x[2] for x in d[i - k:i + k + 1]): H.append(i)
        if d[i][3] == min(x[3] for x in d[i - k:i + k + 1]): L.append(i)
    return H, L

def divergences(d, R):
    """확정된 마지막 두 꼭짓점 비교 + 지금 만들어지는 중(형성 중)인지"""
    out = []; H, L = pivots(d); M = 2.0
    def add(kind, a, b, p1, p2, forming=False):
        out.append(dict(kind=kind, t=d[b][0], i1=a, i2=b, p1=p1, p2=p2, r1=round(R[a], 1), r2=round(R[b], 1), forming=forming))
    if len(L) >= 2 and 5 <= L[-1] - L[-2] <= 80:
        a, b = L[-2], L[-1]
        if d[b][3] < d[a][3] and R[b] > R[a] + M: add("일반 상승 다이버전스", a, b, d[a][3], d[b][3])
        if d[b][3] > d[a][3] and R[b] < R[a] - M: add("히든 상승 다이버전스", a, b, d[a][3], d[b][3])
    if len(H) >= 2 and 5 <= H[-1] - H[-2] <= 80:
        a, b = H[-2], H[-1]
        if d[b][2] > d[a][2] and R[b] < R[a] - M: add("일반 하락 다이버전스", a, b, d[a][2], d[b][2])
        if d[b][2] < d[a][2] and R[b] > R[a] + M: add("히든 하락 다이버전스", a, b, d[a][2], d[b][2])
    i = len(d) - 1
    if L and i - L[-1] >= 3:
        a = L[-1]
        if d[i][3] < d[a][3] and R[i] > R[a] + M: add("일반 상승 다이버전스", a, i, d[a][3], d[i][3], True)
    if H and i - H[-1] >= 3:
        a = H[-1]
        if d[i][2] > d[a][2] and R[i] < R[a] - M: add("일반 하락 다이버전스", a, i, d[a][2], d[i][2], True)
    return out

def zigzag(d, th):
    """th(예: 0.04=4%) 이상 반대로 움직인 꼭짓점 [(인덱스, 가격, 'H'/'L')]. 마지막 꼭짓점은 더 가면 따라 옮김(멈춤 버그 수정)"""
    piv = []; mode = None; hi = (0, d[0][2]); lo = (0, d[0][3])
    for i, x in enumerate(d):
        if mode is None:
            if x[2] > hi[1]: hi = (i, x[2])
            if x[3] < lo[1]: lo = (i, x[3])
            if x[3] < hi[1] * (1 - th) and hi[0] < i: piv.append((hi[0], hi[1], "H")); mode = "down"; lo = (i, x[3])
            elif x[2] > lo[1] * (1 + th) and lo[0] < i: piv.append((lo[0], lo[1], "L")); mode = "up"; hi = (i, x[2])
        elif mode == "up":
            if x[3] < piv[-1][1]: piv[-1] = (i, x[3], "L"); hi = (i, x[2]); continue   # 저점이 더 내려감 → 저점 옮김
            if x[2] > hi[1]: hi = (i, x[2])
            if x[3] < hi[1] * (1 - th): piv.append((hi[0], hi[1], "H")); mode = "down"; lo = (i, x[3])
        else:
            if x[2] > piv[-1][1]: piv[-1] = (i, x[2], "H"); lo = (i, x[3]); continue   # 고점이 더 올라감 → 고점 옮김
            if x[3] < lo[1]: lo = (i, x[3])
            if x[2] > lo[1] * (1 + th): piv.append((lo[0], lo[1], "L")); mode = "up"; hi = (i, x[2])
    return piv

def fib_levels(h1):
    """1시간봉 4% 지그재그로 최근 다리를 찾고, 되돌림 + 'C=A' 같은 확장 자리 계산"""
    z = zigzag(h1, 0.04); last = h1[-1][4]; out = []
    if len(z) < 3: return out, z
    p0, p1, p2 = z[-3], z[-2], z[-1]
    if p2[2] == "H":       # 마지막 확정 = 고점 → 지금 내려가는 중: 직전 상승다리(p1→p2) 되돌림 = 지지 후보
        lo, hi = p1[1], p2[1]
        for r in (0.382, 0.5, 0.618, 0.786): out.append((hi - (hi - lo) * r, f"{r}", "support"))
        leg = p0[1] - p1[1]
        for r, nm in ((0.618, "C=0.618A"), (1.0, "C=A"), (1.272, "C=1.272A")): out.append((hi - leg * r, nm, "support"))
    else:                  # 마지막 확정 = 저점 → 지금 올라가는 중: 직전 하락다리(p1→p2) 되돌림 = 저항 후보
        hi, lo = p1[1], p2[1]
        for r in (0.382, 0.5, 0.618, 0.786): out.append((lo + (hi - lo) * r, f"{r}", "resist"))
        leg = p1[1] - p0[1]
        for r, nm in ((0.618, "C=0.618A"), (1.0, "C=A"), (1.272, "C=1.272A")): out.append((lo + leg * r, nm, "resist"))
    return [(p, n, k) for p, n, k in out if 0.75 * last < p < 1.3 * last], z

def liq_map(h1, oi):
    """OI가 늘 때 새로 들어온 포지션의 청산가를 레버리지별로 추정 (닿으면 제거). {가격구간: (롱청산$, 숏청산$)}"""
    tiers = [(5, .15), (10, .30), (25, .30), (50, .15), (100, .10)]
    pos = []; prev = None; last = h1[-1][4]; bw = last * 0.0025
    for x in h1:
        t, o, h, l, cl = x[0], x[1], x[2], x[3], x[4]
        pos = [p for p in pos if not ((p[2] == "L" and l <= p[0]) or (p[2] == "S" and h >= p[0]))]
        v = oi.get(t)
        if v is None: continue
        if prev is not None:
            dlt = v - prev
            if dlt > 0:
                lf = .55 if cl >= o else .45; px = (o + cl) / 2
                for lev, w in tiers:
                    pos.append([px * (1 - .95 / lev), dlt * lf * w, "L"]); pos.append([px * (1 + .95 / lev), dlt * (1 - lf) * w, "S"])
            elif dlt < 0 and prev > 0:
                f = v / prev
                for p in pos: p[1] *= f
        prev = v
    bins = {}
    for p, s, side in pos:
        if not (0.8 * last < p < 1.2 * last): continue
        b = round(p / bw) * bw; L_, S_ = bins.get(b, (0, 0))
        bins[b] = (L_ + s, S_) if side == "L" else (L_, S_ + s)
    return bins, bw

def confluence(last, fibs, bins, bw, levels):
    """피보나치·청산·파동 자리가 가까이 겹치는 곳 = 네모칸 후보"""
    cand = []   # (가격, 이름, 종류, 점수, 방향 +1=반등 -1=저항)
    for p, n, k in fibs: cand.append((p, f"피보 {n}", "fib", 1.0, 1 if k == "support" else -1))
    for lv in levels:
        if lv["kind"] not in ("support", "resist"): continue   # 돌파·이탈 선은 네모칸 재료에서 뺌
        sd = {"support": 1, "resist": -1}.get(lv["kind"])
        for p in sorted({lv["low"], lv["high"]}):
            cand.append((p, re.sub(r"\s*\(.*?\)", "", lv["name"]), "wave", 1.5, sd if sd else (1 if p < last else -1)))
    if bins:
        mx = max(max(a, b) for a, b in bins.values()) or 1
        for b, (Lq, Sq) in bins.items():
            if b < last * 1.003 and Lq > .35 * mx: cand.append((b, "롱 청산 몰림", "liq", 1.0 + Lq / mx, 1, Lq))
            if b > last * .997 and Sq > .35 * mx: cand.append((b, "숏 청산 몰림", "liq", 1.0 + Sq / mx, -1, Sq))
    cand.sort(key=lambda x: x[0]); tol = last * 0.006; groups = []
    for c_ in cand:
        if groups and c_[0] - groups[-1][-1][0] <= tol and c_[0] - groups[-1][0][0] <= 2 * tol: groups[-1].append(c_)
        else: groups.append([c_])
    boxes = []
    for g in groups:
        kinds = {x[2] for x in g}; score = sum(x[3] for x in g)
        if len(kinds) >= 2 and score >= 2.5:
            lo, hi = min(x[0] for x in g), max(x[0] for x in g); pad = last * 0.0015; mid = (lo + hi) / 2
            vote = sum(x[4] * x[3] for x in g)
            side = ("반등" if vote > 0 else "저항") if lo - pad <= last <= hi + pad else ("반등" if mid < last else "저항")
            why = [x[1] for x in sorted(g, key=lambda x: -x[3]) if x[2] == "wave"][:1] + sorted({x[1] for x in g if x[2] == "fib"})[:2]
            why = list(dict.fromkeys(why))
            for nm in ("롱 청산 몰림", "숏 청산 몰림"):
                tot = sum(x[5] for x in g if x[1] == nm)
                if tot: why.append(nm.replace(" 몰림", ""))
            boxes.append(dict(lo=lo - pad, hi=hi + pad, side=side, score=round(score, 1), why=why, dist=round((mid / last - 1) * 100, 2)))
    below = sorted([b for b in boxes if b["side"] == "반등"], key=lambda b: -b["hi"])[:2]
    above = sorted([b for b in boxes if b["side"] == "저항"], key=lambda b: b["lo"])[:2]
    return below + above

def level_events(c, d, levels):
    ev = []; last, prev = d[-1], d[-2]
    for lv in levels:
        lo, hi, k = lv["low"], lv["high"], lv["kind"]
        if k in ("support", "resist"):
            if last[3] <= hi and last[2] >= lo and not (prev[3] <= hi and prev[2] >= lo):
                ev.append(dict(kind=f"핵심 자리 도착: {lv['name']}", key=f"lv-{lv['name']}"))
        elif k == "break_up" and prev[4] <= hi < last[4]:
            ev.append(dict(kind=f"15분 종가 돌파: {lv['name']} ({hi:,.0f}) → 파동 시나리오 바뀔 수 있음", key=f"up-{lv['name']}"))
        elif k == "break_down" and prev[4] >= lo > last[4]:
            ev.append(dict(kind=f"15분 종가 이탈: {lv['name']} ({lo:,.0f}) → 파동 시나리오 바뀔 수 있음", key=f"dn-{lv['name']}"))
    return ev

def volume_read(d):
    """최근 거래량 해석: 반등/하락에 거래량이 붙었는지"""
    v = [x[5] for x in d]; avg = sum(v[-24:-4]) / 20 or 1
    r4 = sum(v[-4:]) / 4 / avg; move = (d[-1][4] / d[-5][4] - 1) * 100
    last = d[-1]; r1 = v[-1] / avg
    tr = sum(x[2] - x[3] for x in d[-15:-1]) / 14
    txt = f"최근 1시간 거래량 평소의 {r4:.1f}배, 가격 {move:+.2f}%"
    if r4 >= 2 and move > 0.4: txt += " → 거래량 실린 상승 (진짜 반등 가능성 ↑)"
    elif r4 >= 2 and move < -0.4: txt += " → 거래량 실린 하락 (투매/청산 가능성)"
    elif r4 < 0.8 and move > 0.4: txt += " → 거래량 없는 상승 (힘 약한 반등일 수 있음)"
    ev = None
    if r1 >= 3 and (last[2] - last[3]) >= 1.5 * tr:
        ev = dict(kind=f"거래량 {r1:.1f}배 + 큰 캔들 ({'급등' if last[4] > last[1] else '급락'})", key=f"vol-{last[0]}")
    return txt, round(r4, 2), ev

# ============ 그림 ============
def setup_font():
    for name in ["Noto Sans CJK KR", "Noto Sans CJK JP", "NanumGothic", "Malgun Gothic"]:
        if any(name in f.name for f in font_manager.fontManager.ttflist):
            plt.rcParams["font.family"] = name; return

def draw(c, src, d, R, divs, levels, fibs, bins, bw, boxes, path):
    """폰에서 보기 좋은 세로 그림: 캔들 + 오른쪽 네모칸(이름·가격·꼬리/종가 규칙) + 점선 + 다이버전스(빨강=하락, 초록=상승) + RSI"""
    setup_font(); N = 72; off = len(d) - N; d = d[-N:]; R = R[-N:]; W = 46; BG = "#131722"
    fig, (ax, ar) = plt.subplots(2, 1, figsize=(10, 12.5), gridspec_kw=dict(height_ratios=[3.3, 1], hspace=.04), sharex=True)
    fig.patch.set_facecolor(BG)
    for a in (ax, ar): a.set_facecolor(BG); a.tick_params(colors="#ccc", labelsize=11); a.grid(color="#222")
    for i, x in enumerate(d):
        col = "#26a69a" if x[4] >= x[1] else "#ef5350"
        ax.plot([i, i], [x[3], x[2]], color=col, lw=1.1)
        ax.bar(i, max(abs(x[4] - x[1]), (x[2] - x[3]) * .02 + 1e-9), bottom=min(x[1], x[4]), color=col, width=.72)
    last = d[-1][4]; lo_p = min(x[3] for x in d); hi_p = max(x[2] for x in d)
    near = lambda lo, hi: hi > last * .90 and lo < last * 1.10
    fmt = (lambda v: f"{v:,.0f}") if last > 5000 else (lambda v: f"{v:,.0f}" if last > 500 else f"{v:,.2f}")
    # 1) 네모칸: 겹침 자리(진하게) + levels.json 지지·저항(연하게)
    rect = []
    for b in boxes:
        if not near(b["lo"], b["hi"]): continue
        tags = [t for t, k in (("피보", "피보"), ("청산", "청산"), ("파동", "파동 자리")) if any(k in w_ for w_ in b["why"])]
        rect.append(dict(lo=b["lo"], hi=b["hi"], up=b["side"] == "반등", strong=True,
                         t1=("반등 자리 " if b["side"] == "반등" else "저항 자리 ") + f"{fmt(b['lo'])}~{fmt(b['hi'])}", t2="+".join(tags) + " 겹침"))
    for lv in levels:
        if lv["low"] == lv["high"] or not near(lv["low"], lv["high"]): continue
        if any(not (lv["high"] < r["lo"] or lv["low"] > r["hi"]) for r in rect): continue
        rect.append(dict(lo=lv["low"], hi=lv["high"], up=lv["kind"] == "support", strong=False,
                         t1=f"{lv['name']}", t2=f"{fmt(lv['low'])}~{fmt(lv['high'])}"))
    # 가까운 것(±4.5%) + 아래·위로 가장 가까운 네모칸 하나씩은 꼭 보여주기
    close = lambda r: r["hi"] > last * .955 and r["lo"] < last * 1.045
    dn = [r for r in rect if r["hi"] < last]; upp = [r for r in rect if r["lo"] > last]
    must = ([max(dn, key=lambda r: r["hi"])] if dn else []) + ([min(upp, key=lambda r: r["lo"])] if upp else [])
    allr = list(rect); rect = [r for r in rect if close(r) or r in must]
    lines = [lv for lv in levels if lv["low"] == lv["high"] and last * .955 < lv["low"] < last * 1.045]
    # 다음 자리 찾기 (규칙 문장용)
    sup_pts = sorted([r["lo"] for r in allr] + [r["hi"] for r in allr] + [lv["low"] for lv in levels if lv["low"] == lv["high"]])
    for r in rect:
        if r["up"]:
            nxt = [p for p in sup_pts if p < r["lo"] * .998]
            r["rule"] = f"꼬리는 OK · 15분 종가 {fmt(r['lo'])} 아래면\n깊은 하락 → 다음 {fmt(max(nxt))}" if nxt else f"꼬리는 OK · 15분 종가 {fmt(r['lo'])} 아래면 깊은 하락"
        else:
            nxt = [p for p in sup_pts if p > r["hi"] * 1.002]
            r["rule"] = f"15분 종가 {fmt(r['hi'])} 위면 돌파\n→ 다음 {fmt(min(nxt))}" if nxt else f"15분 종가 {fmt(r['hi'])} 위면 돌파"
    for r in rect: lo_p = min(lo_p, r["lo"]); hi_p = max(hi_p, r["hi"])
    for lv in lines: lo_p = min(lo_p, lv["low"]); hi_p = max(hi_p, lv["low"])
    pad = (hi_p - lo_p) * .09; y0, y1 = lo_p - pad, hi_p + pad
    below = [r for r in rect if r["up"] and r["hi"] < last * 1.002]; above = [r for r in rect if not r["up"] and r["lo"] > last * .998]
    key_r = ([max(below, key=lambda r: r["hi"])] if below else []) + ([min(above, key=lambda r: r["lo"])] if above else [])
    for r in rect:
        col = ("#00e676" if r["up"] else "#ff5252") if r["strong"] else ("#81c784" if r["up"] else "#ef9a9a")
        ax.add_patch(Rectangle((N + .5, r["lo"]), W, r["hi"] - r["lo"], fc=col, alpha=.25 if r["strong"] else .13, ec=col, lw=2.2))
        ax.text(N + W, (r["lo"] + r["hi"]) / 2, f"{r['t1']}\n{r['t2']}", color=col, fontsize=12, ha="right", va="center", fontweight="bold",
                bbox=dict(facecolor=BG, edgecolor="none", alpha=.7, pad=1))
        if r in key_r:   # 가장 가까운 반등·저항 자리에만 규칙 표시
            off_y = max(0, (y1 - y0) * .05 - (r["hi"] - r["lo"]) / 2)
            ax.text(N + W, (r["lo"] - off_y) if r["up"] else (r["hi"] + off_y), "※ " + r["rule"], color="#ffe082", fontsize=10.5, ha="right",
                    va="top" if r["up"] else "bottom", bbox=dict(facecolor=BG, edgecolor="#ffe082", alpha=.9, pad=2.5, lw=.8))
    # 2) 점선: 확정선(노랑)·무효선(주황) + 뜻
    for lv in lines:
        up = lv["kind"] == "break_up"; col = "#ffd54f" if up else "#ff9800"
        ax.axhline(lv["low"], color=col, ls="--", lw=1.4)
        meaning = "1시간 종가로 넘으면 상승 확정" if up else "1시간 종가로 깨지면 깊은 하락"
        ax.text(1, lv["low"], f" {fmt(lv['low'])} {lv['name']}\n {meaning}", color=col, fontsize=10.5, va="bottom", fontweight="bold",
                bbox=dict(facecolor=BG, edgecolor="none", alpha=.7, pad=1))
    # 3) 다이버전스: 하락=빨강, 상승=초록 (가격·RSI 둘 다 선 + RSI 칸에 이름)
    for dv in divs:
        i1, i2 = dv["i1"] - off, dv["i2"] - off
        if i2 < 0: continue
        i1 = max(i1, 0)
        bear = "하락" in dv["kind"]; col = "#ff1744" if bear else "#00e676"; ls = "--" if dv["forming"] else "-"
        ax.plot([i1, i2], [dv["p1"], dv["p2"]], color=col, lw=3, ls=ls, solid_capstyle="round")
        ar.plot([i1, i2], [dv["r1"], dv["r2"]], color=col, lw=3, ls=ls, solid_capstyle="round")
        name = ("형성 중 " if dv["forming"] else "") + dv["kind"]
        ar.text((i1 + i2) / 2, (max(dv["r1"], dv["r2"]) + 6) if bear else (min(dv["r1"], dv["r2"]) - 6), name, color=col, fontsize=11,
                fontweight="bold", ha="center", va="bottom" if bear else "top", bbox=dict(facecolor=BG, edgecolor="none", alpha=.8, pad=1))
        ax.text(i2, dv["p2"], f" {'↓' if bear else '↑'}", color=col, fontsize=14, fontweight="bold", va="bottom" if bear else "top")
    # 4) 지금 가격
    ax.axhline(last, color="#4fc3f7", ls=":", lw=1)
    ax.text(N + 1, last, f" 지금 {fmt(last)}", color="#4fc3f7", fontsize=12, fontweight="bold", va="center",
            bbox=dict(facecolor=BG, edgecolor="#4fc3f7", pad=2))
    ar.plot(range(N), R, color="#4fc3f7", lw=1.6); ar.axhline(70, color="#ef5350", ls=":"); ar.axhline(30, color="#66bb6a", ls=":")
    ar.text(N + .5, R[-1], f" RSI {R[-1]:.0f}", color="#4fc3f7", fontsize=12, fontweight="bold", va="center")
    ar.set_ylim(5, 95); ar.set_yticks([30, 50, 70])
    ts = [dt.datetime.fromtimestamp(x[0] / 1000, KST) for x in d]; tk = list(range(0, N, 24))
    ar.set_xticks(tk); ar.set_xticklabels([ts[i].strftime("%d일 %H:%M") for i in tk])
    ax.set_ylim(y0, y1); ax.set_xlim(-1, N + W + 1)
    ax.set_title(f"{c} 15분봉 · {ts[-1]:%m/%d %H:%M} · {fmt(last)}", color="#ffd54f", loc="left", fontsize=16, fontweight="bold")
    plt.savefig(path, dpi=100, facecolor=BG, bbox_inches="tight"); plt.close()

# ============ Claude ============
SYSTEM = """너는 BTC·ETH 엘리엇 파동, 피보나치, RSI 다이버전스, 청산 맵을 보는 분석가야. 감시 프로그램이 뭔가를 감지했을 때만 불려.
폰 알림이라 '간단·명료·정확'이 전부야. 설명·이유 문장·비교·시간 이야기(예: '5시 45분 하락 때보다') 쓰지 마. 숫자와 근거 이름만.
형식(이 모양 그대로, 번호·** 꾸밈표 금지, 전체 350자 이내):
★ 감지: 한 줄 (무슨 일이 났는지만)
★ 파동: 한 줄 (예: 1시간 ②의 c 진행 중, 무효 1,413.9)
★ 다이버전스: 한 줄 (예: 1시간 상승 다이버전스 RSI 33→39 / 없음)
★ 자리:
- 가격~가격 지지 = 근거 이름만 (예: 피보 0.618 + 롱 청산)
- 가격~가격 저항 = 근거 이름만 (예: ① 고점 + 숏 청산)
★ 볼 가격:
- 가격 1시간 종가 이탈/돌파 → 다음 가격 (1~2줄, 꼬리/종가·시간봉 표시)
★ 확률:
- 시나리오 짧게 + %  (2~3줄, 합 100%)
마지막 줄: 투자 조언 아님
규칙:
- 거래량은 감지 내용이 거래량일 때만 '★ 감지' 줄에 '거래량 3배 급락'처럼 짧게. 따로 항목 만들지 마.
- 근거 이름은 피보 0.382/0.5/0.618/0.786, 롱 청산, 숏 청산, ①고점·②저점 같은 파동 자리, 전 고점/전 저점 중에서만.
- 그림과 참고 데이터(boxes의 why, fib, pivots)를 근거로. 매수/매도 지시 금지. 기술적 내용만."""

def ask_claude(c, events, ctx, img_path):
    key = os.getenv("ANTHROPIC_API_KEY")
    if not key:
        print("ANTHROPIC_API_KEY 없음", flush=True); return None
    with open(img_path, "rb") as f: b64 = base64.b64encode(f.read()).decode()
    user = f"{c} 감지된 일:\n- " + "\n- ".join(e["kind"] for e in events) + f"\n\n참고 데이터(JSON):\n{json.dumps(ctx, ensure_ascii=False)}"
    body = {"model": MODEL, "max_tokens": 4000, "thinking": {"type": "disabled"}, "system": SYSTEM, "messages": [{"role": "user", "content": [
        {"type": "image", "source": {"type": "base64", "media_type": "image/png", "data": b64}}, {"type": "text", "text": user}]}]}
    hd = {"x-api-key": key, "anthropic-version": "2023-06-01", "content-type": "application/json"}
    r = requests.post("https://api.anthropic.com/v1/messages", json=body, timeout=180, headers=hd)
    if r.status_code == 400 and "thinking" in r.text:   # 생각(thinking) 끄기를 모르는 모델이면 빼고 다시
        body.pop("thinking"); r = requests.post("https://api.anthropic.com/v1/messages", json=body, timeout=180, headers=hd)
    if r.status_code != 200:
        print("Claude 응답 오류", r.status_code, r.text[:300], flush=True); return None
    j = r.json(); txt = "".join(p.get("text", "") for p in j.get("content", []) if p.get("type") == "text").strip()
    txt = clean_msg(txt)
    print(f"Claude OK: {len(txt)}자, stop={j.get('stop_reason')}", flush=True)
    return txt

def clean_msg(t):
    # 폰에서 그대로 보이는 ** 꾸밈표 / 줄 앞 동그라미 번호 없애기
    t = re.sub(r"(?m)^\s*[①②③④⑤⑥⑦⑧⑨⑩]\s*\*\*(.+?)\*\*", r"★ \1", t)
    t = re.sub(r"(?m)^\s*\*\*\s*[①②③④⑤⑥⑦⑧⑨⑩]\s*(.+?)\*\*", r"★ \1", t)
    t = re.sub(r"(?m)^\s*[①②③④⑤⑥⑦⑧⑨⑩]\s+(?=[가-힣])", "★ ", t)
    return t.replace("**", "").replace("__", "")

# ============ 알림 ============
REPO_RAW = "https://raw.githubusercontent.com/" + os.getenv("GITHUB_REPOSITORY", "a01042522417-star/wave-watcher") + "/main/"

def publish_img(img_path):
    # 그림을 저장소 alerts/ 폴더에 올려서 링크로 보냄 → ntfy 첨부처럼 몇 시간 뒤 사라지지 않음
    if not os.getenv("GITHUB_ACTIONS"): return None
    try:
        os.makedirs("alerts", exist_ok=True)
        name = f"alerts/{os.path.basename(img_path)[:-4]}_{dt.datetime.now(KST):%Y%m%d_%H%M}.png"
        shutil.copy(img_path, name)
        g = ["git", "-c", "user.name=wave-watcher", "-c", "user.email=watcher@users.noreply.github.com"]
        old = sorted(f for f in os.listdir("alerts") if f.endswith(".png"))
        cut = (dt.datetime.now(KST) - dt.timedelta(days=5)).strftime("%Y%m%d")
        for f in old:   # 5일 지난 그림은 지워서 저장소 가볍게
            m = re.search(r"_(\d{8})_\d{4}\.png$", f)
            if m and m.group(1) < cut: subprocess.run(g + ["rm", "-q", "--cached", "--ignore-unmatch", "alerts/" + f]); os.remove("alerts/" + f)
        subprocess.run(g + ["add", "-f", name], check=True)
        subprocess.run(g + ["commit", "-q", "-m", "알림 그림 " + name], check=True)
        for _ in range(3):
            if subprocess.run(g + ["push", "-q"]).returncode == 0: return REPO_RAW + name
            subprocess.run(g + ["pull", "-q", "--rebase"])
    except Exception as e: print("그림 올리기 실패:", e, flush=True)
    return None

def notify(title, msg, img_path):
    topic = os.getenv("NTFY_TOPIC")
    if DRY or not topic:
        print("\n=== 알림(미전송) ===\n" + title + "\n" + msg); return
    url = publish_img(img_path)
    if url:   # 링크 첨부 = 만료 없음, 누르면 그림 크게 열림
        time.sleep(3)
        requests.post(f"https://ntfy.sh/{topic}", params={"title": title}, data=msg[:3800].encode(), timeout=30,
                      headers={"Attach": url, "Click": url, "Filename": url.rsplit("/", 1)[-1]})
        print("그림 링크:", url, flush=True); return
    q = urllib.parse.urlencode({"title": title, "message": msg[:3800]})
    with open(img_path, "rb") as f:
        requests.put(f"https://ntfy.sh/{topic}?{q}", data=f, headers={"Filename": os.path.basename(img_path)}, timeout=30)

# ============ 이평선(5·20·60) 매도 신호 — 백테스트에서 효과 있던 것만 ============
# 일봉·4시간 = 1차 신호 / 1시간 = 3차 신호. 정배열(5>20>60) 시작 이후 그 신호가 '처음' 나온 봉에서만 알림.
MA_RULES = [("1D", "일봉", 1), ("4H", "4시간", 1), ("1H", "1시간", 3)]
MA_NOTE = {1: "백테스트: 일봉·4시간에서 1차 신호에 전부 정리한 게 가장 좋았음 (폭락장 피하기 용도)",
           3: "백테스트: 1시간은 3차 신호만 쓸 때 괜찮았음 (1·2차는 가짜 신호 많음)"}
def _sma(x, n): return [None if i < n - 1 else sum(x[i - n + 1:i + 1]) / n for i in range(len(x))]
def ma_signal(d, stage):
    """마지막 '닫힌' 봉에서 신호가 새로 생겼으면 설명 dict, 아니면 None"""
    o = [x[1] for x in d]; c = [x[4] for x in d]
    m5, m20, m60 = _sma(c, 5), _sma(c, 20), _sma(c, 60)
    body = [abs(a - b) for a, b in zip(c, o)]; ab = _sma(body, 20)
    pos = m20[60] > m60[60]; done = False; hit = None   # 창 시작 때 이미 20>60이면 보유 중으로 봄
    for i in range(61, len(c)):
        al = m5[i] > m20[i] > m60[i]; al0 = m5[i - 1] > m20[i - 1] > m60[i - 1]
        if not pos:
            if al and not al0: pos, done = True, False
            continue
        bear = c[i] < o[i]
        e1 = c[i] < m20[i] and bear and (body[i] >= 1.5 * ab[i - 1] or (c[i - 1] < o[i - 1] and c[i - 1] < m20[i - 1]))
        e3 = m20[i] < m60[i]
        if stage == 1 and e1 and not done: done = True; hit = i
        if e3:
            if stage == 3: hit = i
            pos = False
    if hit != len(c) - 1: return None
    i = hit
    why = ("종가가 20선 아래로 " + ("큰 음봉" if body[i] >= 1.5 * ab[i - 1] else "음봉 2개 연속") + "으로 이탈") if stage == 1 else "20선이 60선 아래로 내려감 (역배열 시작)"
    return dict(t=d[i][0], close=c[i], m5=m5[i], m20=m20[i], m60=m60[i], why=why)

def notify_text(title, msg):
    topic = os.getenv("NTFY_TOPIC")
    if DRY or not topic:
        print("\n=== 알림(미전송) ===\n" + title + "\n" + msg); return
    requests.post(f"https://ntfy.sh/{topic}", params={"title": title}, data=msg.encode(), timeout=30,
                  headers={"Priority": "high", "Tags": "warning"})

def check_ma(c, st):
    for tf, nm, stage in MA_RULES:
        try:
            src, d = candles(c, tf, 1000)
            sg = ma_signal(d, stage)
        except Exception as e:
            print(c, tf, "이평선 확인 실패:", e, flush=True); continue
        if FORCE and not sg and tf == "1D":
            sg = dict(t=0, close=d[-1][4], m5=0, m20=0, m60=0, why="시험 알림")
        if not sg: continue
        key = f"{c}-{tf}-{stage}-{sg['t']}"
        if key in st["ma"]: continue
        st["ma"][key] = time.time() * 1000
        when = dt.datetime.fromtimestamp(sg["t"] / 1000, KST).strftime("%m/%d %H시") if sg["t"] else "-"
        title = f"{c} {nm} 이평선 {stage}차 매도 신호"
        msg = (f"★ {nm} {stage}차 매도 신호 ({when} 시작 봉)\n- {sg['why']}\n- 종가 {sg['close']:,.1f} · 20선 {sg['m20']:,.1f} · 60선 {sg['m60']:,.1f}\n투자 조언 아님 · 알림 전용")
        print(c, "이평선 신호 알림:", title, flush=True)
        notify_text(title, msg)

# ============ 메인 ============
def main():
    st = json.load(open(STATE_F)) if os.path.exists(STATE_F) else {}
    for k in ("seen", "ai", "big", "ma"): st.setdefault(k, {})
    cfg = json.load(open(LEVELS_F))
    now_ms = time.time() * 1000; today = dt.datetime.now(KST).strftime("%Y-%m-%d")
    st["seen"] = {k: v for k, v in st["seen"].items() if now_ms - v < 3 * 86400_000}
    st["ma"] = {k: v for k, v in st["ma"].items() if now_ms - v < 30 * 86400_000}
    for c in COINS:
        check_ma(c, st)
        levels = cfg.get(c, []); events = []; ctx = {"coin": c, "wave_context": cfg.get("wave_context", {}).get(c, "")}
        src, d15 = candles(c, "15m"); _, h1 = candles(c, "1H"); _, h4 = candles(c, "4H", 200)
        last = d15[-1][4]
        # 1) 다이버전스 (15분·1시간)
        divs15 = []
        for tf, d in (("15m", d15), ("1H", h1)):
            R = rsi([x[4] for x in d]); dv = divergences(d, R)
            if tf == "15m": divs15, R15 = dv, R
            ctx[f"rsi_{tf}"] = round(R[-1], 1)
            for x in dv:
                key = f"{c}-{tf}-{x['kind']}-{x['t']}-{'f' if x['forming'] else 'c'}"
                if key not in st["seen"]:
                    st["seen"][key] = now_ms
                    events.append(dict(kind=f"{tf} {'형성 중 ' if x['forming'] else ''}{x['kind']} (가격 {x['p1']:,.1f}→{x['p2']:,.1f}, RSI {x['r1']}→{x['r2']})"))
        # 2) 핵심 자리 / 파동 무효·확정선
        for e in level_events(c, d15, levels):
            k = f"{c}-{e['key']}"
            if now_ms - st["seen"].get(k, 0) > 6 * 3600_000: st["seen"][k] = now_ms; events.append(e)
        # 3) 거래량
        vtxt, vr, ve = volume_read(d15); ctx["volume"] = vtxt
        if ve and f"{c}-{ve['key']}" not in st["seen"]: st["seen"][f"{c}-{ve['key']}"] = now_ms; events.append(ve)
        # 4) 4시간봉 큰 꼭짓점 (8% 이상) 새로 확정 = 큰 파동 변화
        z4 = zigzag(h4, 0.08)
        if z4:
            p = z4[-1]; key = f"{p[2]}{h4[p[0]][0]}"
            if st["big"].get(c) and st["big"][c] != key:
                events.append(dict(kind=f"4시간봉 큰 {'고점' if p[2] == 'H' else '저점'} 확정 {p[1]:,.1f} → 큰 파동 카운트 점검 필요"))
            st["big"][c] = key
            ctx["big_pivots_4h"] = [[dt.datetime.fromtimestamp(h4[i][0] / 1000, KST).strftime("%m/%d %H시"), round(v, 1), t] for i, v, t in z4[-6:]]
        # 5) 피보 + 청산 + 파동 자리 겹침 (네모칸)
        fibs, z1 = fib_levels(h1)
        osrc, oi = open_interest(c, h1)
        bins, bw = liq_map(h1, oi) if oi else ({}, last * .0025)
        boxes = confluence(last, fibs, bins, bw, levels)
        ctx["fib"] = [[round(p, 1), n] for p, n, k in fibs]; ctx["boxes"] = boxes; ctx["oi_source"] = osrc or "없음(청산 맵 생략)"
        ctx["pivots_1h"] = [[dt.datetime.fromtimestamp(h1[i][0] / 1000, KST).strftime("%m/%d %H시"), round(v, 1), t] for i, v, t in z1[-6:]]
        ctx["recent_15m"] = [[dt.datetime.fromtimestamp(x[0] / 1000, KST).strftime("%H:%M"), x[2], x[3], x[4], round(x[5])] for x in d15[-16:]]
        for b in boxes:   # 네모칸에 가까이 오면 알림 (0.4% 안)
            if b["lo"] * .996 <= last <= b["hi"] * 1.004:
                k = f"{c}-box-{round(b['lo'], -1)}"
                if now_ms - st["seen"].get(k, 0) > 6 * 3600_000:
                    st["seen"][k] = now_ms; events.append(dict(kind=f"{'지지' if b['side'] == '반등' else '저항'} 자리 도착 {b['lo']:,.0f}~{b['hi']:,.0f}"))
        if FORCE and not events: events.append(dict(kind="시험 알림 (감지 없음)"))
        if not events:
            print(c, "새로 감지된 것 없음", f"{last:,.2f}", flush=True); continue
        img = f"{c}_alert.png"
        draw(c, src, d15, R15, divs15, levels, fibs, bins, bw, boxes, img)
        msg = None
        if st["ai"].get(today, 0) < MAX_AI_PER_DAY:
            try:
                msg = ask_claude(c, events, ctx, img)
                if msg: st["ai"][today] = st["ai"].get(today, 0) + 1
            except Exception as e: print("Claude 오류:", e)
        if not msg:
            msg = ("★ 감지: " + " / ".join(e["kind"] for e in events) + "\n★ 자리:\n" +
                   "\n".join(f"- {b['lo']:,.0f}~{b['hi']:,.0f} {'지지' if b['side'] == '반등' else '저항'} = " + " + ".join(b["why"]) for b in boxes) +
                   f"\n★ RSI: 15분 {ctx['rsi_15m']} · 1시간 {ctx['rsi_1H']}\n(AI 없이 보낸 알림)")
        print(c, "알림 보냄:", " / ".join(e["kind"] for e in events)[:200], "| AI" if st["ai"].get(today) else "| AI 없음", flush=True)
        notify(f"{c} {last:,.2f} | " + events[0]["kind"][:45], msg, img)
    keep = (dt.datetime.now(KST) - dt.timedelta(days=7)).strftime("%Y-%m-%d")
    st["ai"] = {k: v for k, v in st["ai"].items() if k >= keep}
    json.dump(st, open(STATE_F, "w"), ensure_ascii=False, indent=0)

if __name__ == "__main__":
    main()
