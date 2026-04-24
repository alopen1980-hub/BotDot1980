#!/usr/bin/env python3
# -*- coding: utf-8 -*-

import os
import math
import time
import calendar
from dataclasses import dataclass, field
from collections import deque
from typing import Dict, Tuple, Optional, List

import httpx
from telegram import Update, InlineKeyboardButton, InlineKeyboardMarkup
from telegram.constants import ParseMode
from telegram.ext import (
    Application,
    CommandHandler,
    CallbackQueryHandler,
    ContextTypes,
)

# =========================
# CONFIG
# =========================
DEFAULT_SYMBOL = "BTCUSDT"
SPOT_INTERVAL = "15m"
KLINES_LIMIT = 220

EMA_FAST = 50
EMA_SLOW = 100
ATR_LEN = 14
RSI_LEN = 14
BB_LEN = 20
BB_K = 2.0

BOOK_DEPTH_LIMIT = 1000
RANGES = [0.002, 0.01, 0.02]  # ±0.20%, ±1%, ±2%

SAW_FLIP_WINDOW = 10
SAW_ON_FLIPS = 4

BASE_ENTRY_NEED = 70
SAW_ENTRY_ADD = 10
COMPRESSION_ADD = 5
CONFLICT_STRONG_OVERRIDE = 85
PATTERN_STRONG_BONUS = 5

AUTO_INTERVAL_SEC = 40

BASKET_SYMBOLS = ["BTCUSDT", "ETHUSDT", "BNBUSDT", "SOLUSDT", "XRPUSDT"]

THIN_HOURS_UTC = {0, 1, 2, 3, 4, 5}

BINANCE_SPOT = "https://api.binance.com"
BINANCE_FUT = "https://fapi.binance.com"

# === New tuning params ===
PREENTRY_GAP = 8.0
COMPRESSION_THRESHOLD_DROP = 10.0
LOW_ATR_PCT_THRESHOLD = 0.21  # %
LOW_ATR_THRESHOLD_MULT = 0.85

STRONG_MAGNET_USD = 400_000_000
VERY_STRONG_MAGNET_USD = 1_000_000_000
MAGNET_NEAR_PCT = 0.70
MAGNET_VERY_NEAR_PCT = 0.50

MIN_DYNAMIC_NEED = 62.0  # защита от слишком слабых YES

# анти-ложный short фильтр
SHORT_CONFLICT_IMB1 = 0.10
SHORT_CONFLICT_RSI = 52.0
LONG_CONFLICT_IMB1 = -0.10
LONG_CONFLICT_RSI = 48.0


# =========================
# Localized names / explain
# =========================
PATTERN_LABELS_RU = {
    "EXHAUSTION_FADE": "Выдох импульса",
    "LIQUIDITY_GRAB": "Сбор ликвидности",
    "LIQ_CASCADE": "Каскад ликвидаций",
    "MAGNET": "Движение к магниту ликвидности",
}

PATTERN_MEANING_RU = {
    "EXHAUSTION_FADE": "Импульс выдыхается, толпа добирает в конце движения, рынок готов к откату.",
    "LIQUIDITY_GRAB": "Цена вынесла стопы за локальным максимумом/минимумом и вернулась обратно.",
    "LIQ_CASCADE": "Пошла цепочка ликвидаций, и рынок сам ускоряет движение дальше.",
    "MAGNET": "Цена тянется к ближайшей зоне ликвидности, как к магниту.",
}

FACTOR_LABELS_RU = {
    "Trend": "Тренд",
    "Momentum": "Импульс",
    "Flow": "Поток ордеров",
    "IMB": "Дисбаланс стакана",
    "Funding": "Фандинг",
    "OI": "Открытый интерес",
    "Revert": "Возврат к среднему",
    "Liq": "Ликвидность / магнит",
    "VolRisk": "Риск волатильности",
    "Context": "Контекст рынка",
    "MagnetBoost": "Бонус магнита",
    "CVDBoost": "Бонус CVD",
    "RSIMomoBoost": "RSI + импульс",
    "SawPenalty": "Штраф пилы",
}


# =========================
# State
# =========================

@dataclass
class ChatState:
    symbol: str = DEFAULT_SYMBOL
    confirm_on: bool = False
    cooldown: int = 0
    auto_on: bool = False
    key_only: bool = False
    job_name: Optional[str] = None

    total_flow_hist: List[float] = field(default_factory=list)
    score_hist: List[float] = field(default_factory=list)
    oi_hist: List[float] = field(default_factory=list)
    prob_long_hist: List[float] = field(default_factory=list)
    prob_short_hist: List[float] = field(default_factory=list)
    prob_neutral_hist: List[float] = field(default_factory=list)
    prob_conf_hist: List[float] = field(default_factory=list)
    entropy_hist: List[float] = field(default_factory=list)
    velocity_hist: List[float] = field(default_factory=list)

    position_active: bool = False
    position_side: str = "NONE"
    position_entry: float = 0.0
    position_sl: float = 0.0
    position_tp1: float = 0.0
    position_tp2: float = 0.0
    position_tp3: float = 0.0
    position_size_risk_pct: float = 1.0
    position_partial_done: bool = False
    position_trail_anchor: float = 0.0
    position_note: str = ""

    last_msg_ts: Optional[int] = None


CHAT_STATES: Dict[int, ChatState] = {}


def get_state(chat_id: int) -> ChatState:
    if chat_id not in CHAT_STATES:
        CHAT_STATES[chat_id] = ChatState()
    return CHAT_STATES[chat_id]


# =========================
# Helpers
# =========================
def clamp(x: float, lo: float, hi: float) -> float:
    return max(lo, min(hi, x))


def sign(x: float) -> int:
    return 1 if x > 0 else (-1 if x < 0 else 0)


def fmt_money(x: float) -> str:
    ax = abs(x)
    if ax >= 1e9:
        return f"${x/1e9:.2f}B"
    if ax >= 1e6:
        return f"${x/1e6:.2f}M"
    if ax >= 1e3:
        return f"${x/1e3:.2f}K"
    return f"${x:.2f}"


def badge(value: float, strong: float, mid: float) -> str:
    if value >= strong:
        return "🟢"
    if value >= mid:
        return "🟡"
    if value <= -strong:
        return "🔴"
    if value <= -mid:
        return "🟠"
    return "⚪"


def html_escape(s: str) -> str:
    return (str(s).replace("&", "&amp;")
                  .replace("<", "&lt;")
                  .replace(">", "&gt;"))


def ema(series: List[float], length: int) -> float:
    if not series:
        return float("nan")
    if length <= 1:
        return series[-1]
    k = 2.0 / (length + 1.0)
    e = series[0]
    for v in series[1:]:
        e = v * k + e * (1 - k)
    return e


def atr(high: List[float], low: List[float], close: List[float], length: int) -> float:
    if len(close) < length + 1:
        return float("nan")
    trs = []
    for i in range(1, len(close)):
        tr = max(
            high[i] - low[i],
            abs(high[i] - close[i - 1]),
            abs(low[i] - close[i - 1]),
        )
        trs.append(tr)
    w = trs[-length:]
    return sum(w) / len(w) if w else float("nan")


def rsi(close: List[float], length: int) -> float:
    if len(close) < length + 1:
        return float("nan")
    gains = 0.0
    losses = 0.0
    for i in range(-length, 0):
        d = close[i] - close[i - 1]
        if d >= 0:
            gains += d
        else:
            losses += -d
    if losses == 0:
        return 100.0
    rs = gains / losses
    return 100.0 - (100.0 / (1.0 + rs))


def sma(series: List[float], length: int) -> float:
    if len(series) < length:
        return float("nan")
    w = series[-length:]
    return sum(w) / len(w)


def stdev(series: List[float], length: int) -> float:
    if len(series) < length:
        return float("nan")
    w = series[-length:]
    m = sum(w) / len(w)
    var = sum((x - m) ** 2 for x in w) / len(w)
    return math.sqrt(var)


def flips_count(series: List[float]) -> int:
    if len(series) < 2:
        return 0
    flips = 0
    prev = sign(series[0])
    for v in series[1:]:
        s = sign(v)
        if s != 0 and prev != 0 and s != prev:
            flips += 1
        if s != 0:
            prev = s
    return flips


def safe_pct(a: float, b: float) -> float:
    if b == 0:
        return 0.0
    return a / b


def direction_ru(direction: str) -> str:
    return "LONG / ЛОНГ" if direction == "LONG" else "SHORT / ШОРТ"


def score_power_ru(score: float) -> str:
    if score >= 85:
        return "очень сильный"
    if score >= 75:
        return "сильный"
    if score >= 65:
        return "умеренный"
    return "слабый"


def format_pattern_name_ru(pattern_name: Optional[str]) -> str:
    if not pattern_name:
        return "Нет сильного паттерна"
    return PATTERN_LABELS_RU.get(pattern_name, pattern_name)


def format_pattern_meaning_ru(pattern_name: Optional[str]) -> str:
    if not pattern_name:
        return "Явного сценария нет."
    return PATTERN_MEANING_RU.get(pattern_name, "Описание не найдено.")


def pct_distance(a: Optional[float], b: Optional[float]) -> float:
    if a is None or b is None or b == 0:
        return 999.0
    return abs(a - b) / abs(b) * 100.0


def recent_trigger_level(direction: str, high: List[float], low: List[float], bars: int = 3) -> Optional[float]:
    if len(high) < bars or len(low) < bars:
        return None
    if direction == "SHORT":
        return min(low[-bars:])
    return max(high[-bars:])


def entry_state(entry_score: float, threshold: float) -> str:
    if entry_score >= threshold:
        return "ENTRY"
    if entry_score >= threshold - PREENTRY_GAP:
        return "PRE"
    return "NO"


def state_label_ru(state_name: str, direction: str) -> str:
    if state_name == "ENTRY":
        return f"ENTRY {direction}"
    if state_name == "PRE":
        return f"PRE-{direction}"
    return "NO ENTRY"


def action_text_ru(
    entry_state_name: str,
    direction: str,
    pattern_name: Optional[str],
    pattern_strength: float,
    pattern_reason: Optional[str],
    trigger_price: Optional[float],
) -> Tuple[str, str]:
    if entry_state_name == "PRE":
        if direction == "LONG":
            if trigger_price is not None:
                return (
                    f"Pre-Long: жду пробой {trigger_price:.2f}",
                    "Сигнал почти готов, нужен дополнительный триггер для подтверждения входа вверх.",
                )
            return (
                "Pre-Long: почти готов",
                "Сигнал близок к входу, но ещё не хватает финального подтверждения.",
            )
        else:
            if trigger_price is not None:
                return (
                    f"Pre-Short: жду пробой {trigger_price:.2f}",
                    "Сигнал почти готов, нужен дополнительный триггер для подтверждения входа вниз.",
                )
            return (
                "Pre-Short: почти готов",
                "Сигнал близок к входу, но ещё не хватает финального подтверждения.",
            )

    if entry_state_name != "ENTRY":
        if pattern_name:
            return (
                "Наблюдение, без входа",
                f"Сценарий найден ({format_pattern_name_ru(pattern_name)}), но сила сигнала ещё недостаточна для входа.",
            )
        return (
            "Наблюдение, без входа",
            "Нет достаточной силы сигнала для входа прямо сейчас.",
        )

    if pattern_name == "LIQ_CASCADE":
        if direction == "LONG":
            return (
                "Вход в лонг по каскаду ликвидаций",
                "Идёт ускорение вверх на серии ликвидаций шортов, можно подключаться по движению.",
            )
        return (
            "Вход в шорт по каскаду ликвидаций",
            "Идёт ускорение вниз на серии ликвидаций лонгов, можно подключаться по движению.",
        )

    if pattern_name == "MAGNET":
        if direction == "LONG":
            return (
                "Вход в лонг к магниту ликвидности",
                "Цена тянется вверх к ближайшей зоне ликвидности.",
            )
        return (
            "Вход в шорт к магниту ликвидности",
            "Цена тянется вниз к ближайшей зоне ликвидности.",
        )

    if pattern_name == "LIQUIDITY_GRAB":
        if direction == "LONG":
            return (
                "Вход в лонг после сбора ликвидности",
                "Стопы снизу уже собрали, цена вернулась обратно вверх.",
            )
        return (
            "Вход в шорт после сбора ликвидности",
            "Стопы сверху уже собрали, цена вернулась обратно вниз.",
        )

    if pattern_name == "EXHAUSTION_FADE":
        if direction == "LONG":
            return (
                "Вход в лонг на выдохе импульса",
                "Продавцы выдохлись, есть шанс на откат вверх.",
            )
        return (
            "Вход в шорт на выдохе импульса",
            "Покупатели выдохлись, есть шанс на откат вниз.",
        )

    if direction == "LONG":
        return (
            "Вход в лонг по общему сигналу",
            pattern_reason or "Общий набор факторов поддерживает движение вверх.",
        )

    return (
        "Вход в шорт по общему сигналу",
        pattern_reason or "Общий набор факторов поддерживает движение вниз.",
    )


# =========================
# New scoring helpers
# =========================
def regime_multiplier(regime: str, scenario_is_magnet: bool) -> float:
    mult = 1.0
    if regime == "COMPRESSION":
        mult = 1.08
    if regime == "COMPRESSION" and scenario_is_magnet:
        mult = 1.15
    return mult


def magnet_bonus(
    regime: str,
    magnet_strength_usd: Optional[float],
    dist_to_magnet_pct: float,
    scenario_is_magnet: bool,
    direction: str,
    magnet: Optional[float],
    mark: float,
) -> float:
    if magnet is None or magnet_strength_usd is None:
        return 0.0

    side_ok = (direction == "LONG" and magnet > mark) or (direction == "SHORT" and magnet < mark)
    if not side_ok:
        return 0.0

    bonus = 0.0

    if magnet_strength_usd >= STRONG_MAGNET_USD and dist_to_magnet_pct <= MAGNET_NEAR_PCT:
        bonus += 0.25

    if scenario_is_magnet and regime == "COMPRESSION":
        bonus += 0.20

    if magnet_strength_usd >= VERY_STRONG_MAGNET_USD and dist_to_magnet_pct <= MAGNET_VERY_NEAR_PCT:
        bonus += 0.10

    return clamp(bonus, 0.0, 0.45)


def cvd_bonus(cvd_48: float, recent_deltas: List[float], direction: str) -> float:
    bonus = 0.0

    if direction == "SHORT":
        if cvd_48 <= -60_000_000:
            bonus += 0.20
        elif cvd_48 <= -40_000_000:
            bonus += 0.10

        neg_hits = sum(1 for x in recent_deltas[-3:] if x <= -1_000_000)
        if neg_hits >= 2:
            bonus += 0.10
        elif neg_hits == 1:
            bonus += 0.05
    else:
        if cvd_48 >= 60_000_000:
            bonus += 0.20
        elif cvd_48 >= 40_000_000:
            bonus += 0.10

        pos_hits = sum(1 for x in recent_deltas[-3:] if x >= 1_000_000)
        if pos_hits >= 2:
            bonus += 0.10
        elif pos_hits == 1:
            bonus += 0.05

    return clamp(bonus, 0.0, 0.30)


def rsi_momentum_bonus(rsi14: float, momentum_factor: float, direction: str) -> float:
    if math.isnan(rsi14):
        return 0.0

    if direction == "SHORT":
        if rsi14 < 42 and momentum_factor < -0.50:
            return 0.15
        if rsi14 < 45 and momentum_factor < -0.35:
            return 0.08

    if direction == "LONG":
        if rsi14 > 58 and momentum_factor > 0.50:
            return 0.15
        if rsi14 > 55 and momentum_factor > 0.35:
            return 0.08

    return 0.0


def saw_penalty(flips: int, regime: str) -> float:
    if flips <= 2:
        return 0.0
    if regime == "COMPRESSION":
        return min(0.08 * (flips - 2), 0.18)
    return min(0.12 * (flips - 2), 0.30)


def compute_dynamic_threshold(
    base_threshold: float,
    regime: str,
    atr_pct: float,
    saw_on: bool,
    flips: int,
    magnet_strength_usd: Optional[float],
    dist_to_magnet_pct: float,
    scenario_is_magnet: bool,
    conflict: bool,
    pattern_strength: float,
) -> float:
    th = base_threshold

    if saw_on:
        th += SAW_ENTRY_ADD

    if regime == "COMPRESSION":
        th += COMPRESSION_ADD
        th -= COMPRESSION_THRESHOLD_DROP

    if atr_pct < LOW_ATR_PCT_THRESHOLD:
        th *= LOW_ATR_THRESHOLD_MULT

    if (
        scenario_is_magnet
        and magnet_strength_usd is not None
        and magnet_strength_usd >= STRONG_MAGNET_USD
        and dist_to_magnet_pct <= MAGNET_NEAR_PCT
    ):
        th -= 5.0

    if saw_on and regime == "COMPRESSION":
        if flips >= 5:
            th += 2.0

    if conflict:
        th = max(th, float(CONFLICT_STRONG_OVERRIDE))

    if pattern_strength >= 0.85:
        th -= PATTERN_STRONG_BONUS

    # защита от слишком мягкого порога
    th = max(MIN_DYNAMIC_NEED, th)

    return clamp(th, 55.0, 95.0)


def directional_conflict_filter(
    entry_state_name: str,
    direction: str,
    momentum_factor: float,
    imb1: float,
    rsi_val: float,
    magnet: Optional[float],
    mark: float,
) -> str:
    if entry_state_name != "ENTRY":
        return entry_state_name

    conflict_count = 0

    if direction == "SHORT":
        if momentum_factor > 0:
            conflict_count += 1
        if imb1 > SHORT_CONFLICT_IMB1:
            conflict_count += 1
        if not math.isnan(rsi_val) and rsi_val > SHORT_CONFLICT_RSI:
            conflict_count += 1
        if magnet is not None and magnet > mark:
            conflict_count += 1

        if conflict_count >= 2:
            return "PRE"

    if direction == "LONG":
        if momentum_factor < 0:
            conflict_count += 1
        if imb1 < LONG_CONFLICT_IMB1:
            conflict_count += 1
        if not math.isnan(rsi_val) and rsi_val < LONG_CONFLICT_RSI:
            conflict_count += 1
        if magnet is not None and magnet < mark:
            conflict_count += 1

        if conflict_count >= 2:
            return "PRE"

    return entry_state_name


# =========================
# Binance API
# =========================
async def http_get_json(client: httpx.AsyncClient, url: str, params: dict):
    r = await client.get(url, params=params, timeout=12)
    r.raise_for_status()
    return r.json()


async def fetch_spot_klines(client: httpx.AsyncClient, symbol: str, interval: str, limit: int):
    url = f"{BINANCE_SPOT}/api/v3/klines"
    data = await http_get_json(client, url, {"symbol": symbol, "interval": interval, "limit": limit})
    ot = [int(k[0]) for k in data]
    high = [float(k[2]) for k in data]
    low = [float(k[3]) for k in data]
    close = [float(k[4]) for k in data]
    vol = [float(k[5]) for k in data]
    qvol = [float(k[7]) for k in data]
    tbq = [float(k[10]) for k in data]
    return ot, high, low, close, vol, qvol, tbq


async def fetch_spot_depth(client: httpx.AsyncClient, symbol: str, limit: int):
    url = f"{BINANCE_SPOT}/api/v3/depth"
    data = await http_get_json(client, url, {"symbol": symbol, "limit": limit})
    bids = [(float(p), float(q)) for p, q in data.get("bids", [])]
    asks = [(float(p), float(q)) for p, q in data.get("asks", [])]
    return bids, asks


async def fetch_futures_funding_rate(client: httpx.AsyncClient, symbol: str) -> Optional[float]:
    url = f"{BINANCE_FUT}/fapi/v1/fundingRate"
    try:
        data = await http_get_json(client, url, {"symbol": symbol, "limit": 1})
        if isinstance(data, list) and data:
            return float(data[0]["fundingRate"])
    except Exception:
        return None
    return None


async def fetch_futures_open_interest(client: httpx.AsyncClient, symbol: str) -> Optional[float]:
    url = f"{BINANCE_FUT}/fapi/v1/openInterest"
    try:
        data = await http_get_json(client, url, {"symbol": symbol})
        return float(data["openInterest"])
    except Exception:
        return None


async def fetch_futures_mark_price(client: httpx.AsyncClient, symbol: str) -> Optional[float]:
    url = f"{BINANCE_FUT}/fapi/v1/premiumIndex"
    try:
        data = await http_get_json(client, url, {"symbol": symbol})
        return float(data["markPrice"])
    except Exception:
        return None


# =========================
# Orderbook
# =========================
def orderbook_notional_range(
    bids: List[Tuple[float, float]],
    asks: List[Tuple[float, float]],
    range_pct: float
) -> Tuple[float, float, float, float, float]:
    if not bids or not asks:
        return float("nan"), 0.0, 0.0, 0.0, float("nan")

    best_bid = bids[0][0]
    best_ask = asks[0][0]
    mid = (best_bid + best_ask) / 2.0
    spread = best_ask - best_bid

    low = mid * (1.0 - range_pct)
    high = mid * (1.0 + range_pct)

    b_notional = 0.0
    for p, q in bids:
        if p < low:
            break
        b_notional += p * q

    a_notional = 0.0
    for p, q in asks:
        if p > high:
            break
        a_notional += p * q

    denom = b_notional + a_notional
    imb = (b_notional - a_notional) / denom if denom > 0 else 0.0
    return mid, b_notional, a_notional, imb, spread


# =========================
# Metrics
# =========================
def compute_delta_cvd(qvol: List[float], taker_buy_qvol: List[float], window: int = 48):
    if len(qvol) < 2:
        return 0.0, 0.0, 0.0, []

    deltas = []
    for tq, tb in zip(qvol, taker_buy_qvol):
        deltas.append(2.0 * tb - tq)

    w = deltas[-window:] if len(deltas) >= window else deltas
    cvd = 0.0
    cvd_series = []
    for d in w:
        cvd += d
        cvd_series.append(cvd)

    last_delta = deltas[-1]
    if len(cvd_series) >= 10:
        base = abs(cvd_series[0]) + 1e-9
        cvd_slope = (cvd_series[-1] - cvd_series[0]) / base
        cvd_slope = clamp(cvd_slope, -2.0, 2.0)
    else:
        cvd_slope = 0.0

    return last_delta, cvd, cvd_slope, deltas


def compute_vwap_day(open_times_ms: List[int], high: List[float], low: List[float], close: List[float], vol: List[float]):
    if not open_times_ms:
        return float("nan")

    now = int(time.time())
    utc = time.gmtime(now)
    day_start = calendar.timegm((utc.tm_year, utc.tm_mon, utc.tm_mday, 0, 0, 0))
    day_start_ms = day_start * 1000

    num = 0.0
    den = 0.0
    for t, h, l, c, v in zip(open_times_ms, high, low, close, vol):
        if t >= day_start_ms:
            tp = (h + l + c) / 3.0
            num += tp * v
            den += v
    return (num / den) if den > 0 else float("nan")


def volatility_regime(atr_val: float, price: float, bb_width: float) -> str:
    if price <= 0 or math.isnan(atr_val) or math.isnan(bb_width):
        return "NORMAL"
    atr_rel = atr_val / price
    if atr_rel < 0.0025 and bb_width < 0.010:
        return "COMPRESSION"
    if atr_rel > 0.0060 or bb_width > 0.020:
        return "EXPANSION"
    return "NORMAL"


def market_structure(close: List[float], lookback: int = 60, pivot: int = 3) -> str:
    if len(close) < lookback + pivot * 2 + 2:
        return "RANGE"

    c = close[-lookback:]
    piv_hi = []
    piv_lo = []

    for i in range(pivot, len(c) - pivot):
        win = c[i - pivot:i + pivot + 1]
        if c[i] == max(win):
            piv_hi.append((i, c[i]))
        if c[i] == min(win):
            piv_lo.append((i, c[i]))

    if len(piv_hi) < 2 or len(piv_lo) < 2:
        return "RANGE"

    hi1, hi2 = piv_hi[-2][1], piv_hi[-1][1]
    lo1, lo2 = piv_lo[-2][1], piv_lo[-1][1]

    if hi2 > hi1 and lo2 > lo1:
        return "BULL"
    if hi2 < hi1 and lo2 < lo1:
        return "BEAR"
    return "RANGE"


def atr_targets(entry: float, atr_val: float, direction: str):
    if math.isnan(atr_val) or atr_val <= 0:
        return None, None, None, None

    if direction == "LONG":
        sl = entry - 1.5 * atr_val
        tp1 = entry + 1.0 * atr_val
        tp2 = entry + 2.0 * atr_val
        tp3 = entry + 3.0 * atr_val
    else:
        sl = entry + 1.5 * atr_val
        tp1 = entry - 1.0 * atr_val
        tp2 = entry - 2.0 * atr_val
        tp3 = entry - 3.0 * atr_val

    return sl, tp1, tp2, tp3


# =========================
# Pattern detection
# =========================
def detect_exhaustion_fade(
    last_close: float,
    rsi_val: float,
    cvd_slope: float,
    imb02: float,
    imb1: float,
    vwap_dev: float,
    regime: str
):
    if (
        regime == "EXPANSION"
        and not math.isnan(rsi_val)
        and rsi_val >= 72
        and cvd_slope < -0.08
        and imb02 < -0.03
        and imb1 <= 0.02
        and not math.isnan(vwap_dev)
        and vwap_dev > 0.003
    ):
        strength = 0.75 + min(0.20, max(0.0, (rsi_val - 72) / 40))
        return "SHORT", "EXHAUSTION_FADE", clamp(strength, 0.0, 1.0), "перегрев вверх + слабый CVD + перевес asks"

    if (
        regime == "EXPANSION"
        and not math.isnan(rsi_val)
        and rsi_val <= 28
        and cvd_slope > 0.08
        and imb02 > 0.03
        and imb1 >= -0.02
        and not math.isnan(vwap_dev)
        and vwap_dev < -0.003
    ):
        strength = 0.75 + min(0.20, max(0.0, (28 - rsi_val) / 40))
        return "LONG", "EXHAUSTION_FADE", clamp(strength, 0.0, 1.0), "перепроданность + сильный CVD + перевес bids"

    return None


def detect_liquidity_grab(
    high: List[float],
    low: List[float],
    close: List[float],
    rsi_val: float,
    cvd_slope: float,
    imb02: float,
    regime: str
):
    if len(close) < 25:
        return None

    prev_hi = max(high[-21:-1])
    prev_lo = min(low[-21:-1])

    cur_hi = high[-1]
    cur_lo = low[-1]
    cur_close = close[-1]

    broke_up = cur_hi > prev_hi * 1.001
    closed_back_below = cur_close < prev_hi
    if (
        regime in {"NORMAL", "EXPANSION"}
        and broke_up
        and closed_back_below
        and not math.isnan(rsi_val)
        and rsi_val >= 65
        and cvd_slope < 0
        and imb02 < 0
    ):
        wick_pct = safe_pct(cur_hi - prev_hi, prev_hi)
        strength = 0.72 + min(0.18, wick_pct * 40)
        return "SHORT", "LIQUIDITY_GRAB", clamp(strength, 0.0, 1.0), "вынесли стопы сверху и вернулись ниже"

    broke_down = cur_lo < prev_lo * 0.999
    closed_back_above = cur_close > prev_lo
    if (
        regime in {"NORMAL", "EXPANSION"}
        and broke_down
        and closed_back_above
        and not math.isnan(rsi_val)
        and rsi_val <= 35
        and cvd_slope > 0
        and imb02 > 0
    ):
        wick_pct = safe_pct(prev_lo - cur_lo, prev_lo)
        strength = 0.72 + min(0.18, wick_pct * 40)
        return "LONG", "LIQUIDITY_GRAB", clamp(strength, 0.0, 1.0), "вынесли стопы снизу и вернулись выше"

    return None


def detect_liquidation_cascade(
    regime: str,
    last_delta: float,
    cvd_slope: float,
    imb02: float,
    oi_change: float,
    rsi_val: float
):
    if regime != "EXPANSION":
        return None

    if (
        last_delta < -2_000_000
        and cvd_slope < -0.20
        and imb02 < -0.04
        and oi_change < -0.002
        and not math.isnan(rsi_val)
        and rsi_val <= 45
    ):
        strength = 0.78 + min(0.18, abs(last_delta) / 20_000_000)
        return "SHORT", "LIQ_CASCADE", clamp(strength, 0.0, 1.0), "идёт серия market-sell и OI падает"

    if (
        last_delta > 2_000_000
        and cvd_slope > 0.20
        and imb02 > 0.04
        and oi_change < -0.002
        and not math.isnan(rsi_val)
        and rsi_val >= 55
    ):
        strength = 0.78 + min(0.18, abs(last_delta) / 20_000_000)
        return "LONG", "LIQ_CASCADE", clamp(strength, 0.0, 1.0), "идёт серия market-buy и OI падает"

    return None


def detect_magnet_follow(
    mark: float,
    magnet: Optional[float],
    atr_val: float,
    cvd_slope: float,
    imb1: float,
    total_flow: float
):
    if magnet is None or math.isnan(atr_val) or atr_val <= 0:
        return None

    dist_atr = abs(magnet - mark) / atr_val
    if dist_atr > 1.5:
        return None

    magnet_side = sign(magnet - mark)
    if magnet_side == 0:
        return None

    if magnet_side > 0 and cvd_slope > 0 and imb1 > 0 and total_flow > 0:
        strength = 0.65 + max(0.0, 0.15 - dist_atr * 0.08)
        return "LONG", "MAGNET", clamp(strength, 0.0, 1.0), "рынок тянется к верхнему магниту"

    if magnet_side < 0 and cvd_slope < 0 and imb1 < 0 and total_flow < 0:
        strength = 0.65 + max(0.0, 0.15 - dist_atr * 0.08)
        return "SHORT", "MAGNET", clamp(strength, 0.0, 1.0), "рынок тянется к нижнему магниту"

    return None


def choose_best_pattern(patterns: List[Tuple[str, str, float, str]]):
    if not patterns:
        return None
    return sorted(patterns, key=lambda x: x[2], reverse=True)[0]


# =========================
# Multi-TF / MM reversal / Position management
# =========================

def compute_tf_direction(close: List[float], fast_len: int = 20, slow_len: int = 50) -> str:
    if len(close) < max(fast_len, slow_len) + 5:
        return "NEUTRAL"
    fast = ema(close[-(fast_len * 3):], fast_len)
    slow = ema(close[-(slow_len * 3):], slow_len)
    if math.isnan(fast) or math.isnan(slow):
        return "NEUTRAL"
    if fast > slow * 1.001:
        return "LONG"
    if fast < slow * 0.999:
        return "SHORT"
    return "NEUTRAL"


def aggregate_4d_closes(close_1d: List[float]) -> List[float]:
    if not close_1d:
        return []
    out: List[float] = []
    for i in range(0, len(close_1d), 4):
        block = close_1d[i:i+4]
        if len(block) == 4:
            out.append(block[-1])
    return out


def market_maker_reversal_pro(
    *,
    price: float,
    high: List[float],
    low: List[float],
    close: List[float],
    rsi_val: float,
    cvd_slope: float,
    imb02: float,
    imb1: float,
    oi_change: float,
    vwap_dev: float,
    magnet: Optional[float],
    mark: float,
) -> Dict[str, object]:
    long_score = 0.0
    short_score = 0.0
    tags: List[str] = []

    if len(close) >= 25:
        prev_hi = max(high[-21:-1])
        prev_lo = min(low[-21:-1])
        cur_hi = high[-1]
        cur_lo = low[-1]
        cur_close = close[-1]

        if cur_hi > prev_hi * 1.001 and cur_close < prev_hi:
            short_score += 1.8
            tags.append("bull_trap")
        if cur_lo < prev_lo * 0.999 and cur_close > prev_lo:
            long_score += 1.8
            tags.append("bear_trap")

        if price < prev_hi * 0.998:
            short_score += 0.7
            tags.append("grab_high")
        if price > prev_lo * 1.002:
            long_score += 0.7
            tags.append("grab_low")

    if not math.isnan(rsi_val):
        if rsi_val >= 72:
            short_score += 0.9
            tags.append("overbought")
        if rsi_val <= 28:
            long_score += 0.9
            tags.append("oversold")

    if cvd_slope < -0.08 and price > close[-5]:
        short_score += 1.0
        tags.append("cvd_bear_div")
    if cvd_slope > 0.08 and price < close[-5]:
        long_score += 1.0
        tags.append("cvd_bull_div")

    if oi_change < -0.002:
        long_score += 0.45
        short_score += 0.45
        tags.append("oi_unwind")

    if imb02 < -0.03:
        short_score += 0.45
    if imb02 > 0.03:
        long_score += 0.45
    if imb1 < -0.04:
        short_score += 0.30
    if imb1 > 0.04:
        long_score += 0.30

    if not math.isnan(vwap_dev):
        if vwap_dev > 0.004:
            short_score += 0.45
        if vwap_dev < -0.004:
            long_score += 0.45

    if magnet is not None:
        if magnet < mark:
            short_score += 0.20
        elif magnet > mark:
            long_score += 0.20

    p_long = sigmoid(long_score - short_score) * 100.0
    p_short = 100.0 - p_long
    edge = abs(long_score - short_score)
    power = "HIGH" if edge >= 2.7 else ("MID" if edge >= 1.3 else "LOW")
    direction = "LONG" if p_long >= 60 else ("SHORT" if p_short >= 60 else "NONE")
    confirmed = "YES" if (power == "HIGH" and direction != "NONE") else "NO"
    reason = ", ".join(tags[:4]) if tags else "нет явного MM-сценария"

    return {
        "p_long": round(p_long, 1),
        "p_short": round(p_short, 1),
        "direction": direction,
        "power": power,
        "confirmed": confirmed,
        "tags": tags,
        "reason": reason,
        "edge": round(edge, 2),
    }


def apply_position_management(
    state: ChatState,
    *,
    price: float,
    direction: str,
    entry_state_name: str,
    atr_val: float,
    rr1: Optional[float],
) -> List[str]:
    notes: List[str] = []
    if math.isnan(atr_val) or atr_val <= 0:
        return notes

    if (not state.position_active) and entry_state_name == "ENTRY" and direction in {"LONG", "SHORT"}:
        state.position_active = True
        state.position_side = direction
        state.position_entry = price
        state.position_partial_done = False
        state.position_trail_anchor = price
        state.position_note = "opened"
        if direction == "LONG":
            state.position_sl = price - 1.5 * atr_val
            state.position_tp1 = price + 1.0 * atr_val
            state.position_tp2 = price + 2.0 * atr_val
            state.position_tp3 = price + 3.0 * atr_val
        else:
            state.position_sl = price + 1.5 * atr_val
            state.position_tp1 = price - 1.0 * atr_val
            state.position_tp2 = price - 2.0 * atr_val
            state.position_tp3 = price - 3.0 * atr_val
        notes.append(f"Открыта {direction} позиция от {price:.2f}")
        return notes

    if not state.position_active:
        return notes

    if state.position_side == "LONG":
        if price >= state.position_tp1 and not state.position_partial_done:
            state.position_partial_done = True
            state.position_sl = max(state.position_sl, state.position_entry)
            state.position_trail_anchor = price
            notes.append("LONG: TP1 достигнут, SL перенесён в безубыток")
        if state.position_partial_done and price > state.position_trail_anchor:
            state.position_trail_anchor = price
            trail_sl = price - 1.2 * atr_val
            state.position_sl = max(state.position_sl, trail_sl)
        if price <= state.position_sl:
            notes.append(f"LONG: выход по SL {state.position_sl:.2f}")
            state.position_active = False
            state.position_side = "NONE"
        elif price >= state.position_tp3:
            notes.append(f"LONG: финальный выход по TP3 {state.position_tp3:.2f}")
            state.position_active = False
            state.position_side = "NONE"

    elif state.position_side == "SHORT":
        if price <= state.position_tp1 and not state.position_partial_done:
            state.position_partial_done = True
            state.position_sl = min(state.position_sl, state.position_entry)
            state.position_trail_anchor = price
            notes.append("SHORT: TP1 достигнут, SL перенесён в безубыток")
        if state.position_partial_done and price < state.position_trail_anchor:
            state.position_trail_anchor = price
            trail_sl = price + 1.2 * atr_val
            state.position_sl = min(state.position_sl, trail_sl)
        if price >= state.position_sl:
            notes.append(f"SHORT: выход по SL {state.position_sl:.2f}")
            state.position_active = False
            state.position_side = "NONE"
        elif price <= state.position_tp3:
            notes.append(f"SHORT: финальный выход по TP3 {state.position_tp3:.2f}")
            state.position_active = False
            state.position_side = "NONE"

    return notes




def safe_div(a: float, b: float, default: float = 0.0) -> float:
    return a / b if abs(b) > 1e-12 else default


def sigmoid(x: float) -> float:
    return 1.0 / (1.0 + math.exp(-x))


def shannon_entropy_3(p_long: float, p_short: float, p_neutral: float) -> float:
    probs = [max(1e-12, p_long), max(1e-12, p_short), max(1e-12, p_neutral)]
    h = -sum(p * math.log(p) for p in probs)
    hmax = math.log(3.0)
    return h / hmax if hmax > 0 else 1.0


@dataclass
class ProbResult:
    direction: str
    p_long: float
    p_short: float
    p_neutral: float
    confidence: float
    long_edge: float
    short_edge: float
    net_edge: float
    velocity: float
    velocity3: float
    entropy: float
    phase: str
    action: str
    entry_bias: float
    weighted: Dict[str, float] = field(default_factory=dict)


PROB_WEIGHTS = {
    "Trend": 15,
    "Momentum": 15,
    "Flow": 15,
    "IMB": 10,
    "Funding": 5,
    "OI": 10,
    "Revert": 10,
    "Liq": 10,
    "VolRisk": 5,
    "Context": 5,
    "MagnetBoost": 8,
    "CVDBoost": 7,
    "RSIMomoBoost": 5,
    "SawPenalty": 6,
    "PatternBoost": 10,
}


def build_probability_engine(
    factors: Dict[str, float],
    state: ChatState,
    *,
    conflict: bool,
    saw_on: bool,
    flips: int,
    regime: str,
    pattern_dir: Optional[str],
    pattern_strength: float,
) -> ProbResult:
    weighted: Dict[str, float] = {}
    long_edge = 0.0
    short_edge = 0.0

    for k, w in PROB_WEIGHTS.items():
        v = clamp(factors.get(k, 0.0), -1.0, 1.0)
        weighted[k] = v * w
        if v > 0:
            long_edge += v * w
        elif v < 0:
            short_edge += (-v) * w

    if pattern_dir and pattern_strength > 0:
        pat = clamp(0.25 + pattern_strength * 0.55, 0.0, 0.85) * PROB_WEIGHTS["PatternBoost"]
        weighted["PatternBoost"] = pat if pattern_dir == "LONG" else -pat
        if pattern_dir == "LONG":
            long_edge += pat
        else:
            short_edge += pat
    else:
        weighted["PatternBoost"] = 0.0

    if conflict:
        long_edge *= 0.88
        short_edge *= 0.88
    if saw_on:
        cut = 1.0 - min(0.04 * max(0, flips - 1), 0.18)
        long_edge *= cut
        short_edge *= cut
    if regime == "COMPRESSION":
        long_edge *= 0.97
        short_edge *= 0.97
    elif regime == "EXPANSION":
        long_edge *= 1.03
        short_edge *= 1.03

    long_edge = clamp(long_edge, 0.0, 55.0)
    short_edge = clamp(short_edge, 0.0, 55.0)
    net_edge = long_edge - short_edge
    strength = long_edge + short_edge

    p_long_raw = sigmoid(net_edge / 5.4)
    p_short_raw = 1.0 - p_long_raw

    neutrality = 1.0 - clamp(strength / 42.0, 0.0, 1.0)
    neutrality *= (1.0 - clamp(abs(net_edge) / 22.0, 0.0, 1.0))
    if conflict:
        neutrality += 0.08
    if saw_on:
        neutrality += min(0.03 * flips, 0.10)
    if regime == "COMPRESSION":
        neutrality += 0.05
    neutrality = clamp(neutrality, 0.04, 0.58)

    active_mass = 1.0 - neutrality
    p_long = p_long_raw * active_mass
    p_short = p_short_raw * active_mass
    p_neutral = neutrality
    s = p_long + p_short + p_neutral
    p_long, p_short, p_neutral = p_long / s, p_short / s, p_neutral / s

    p_long *= 100.0
    p_short *= 100.0
    p_neutral *= 100.0

    if p_long >= p_short and p_long >= p_neutral:
        direction = "LONG"
        confidence = p_long
    elif p_short >= p_long and p_short >= p_neutral:
        direction = "SHORT"
        confidence = p_short
    else:
        direction = "NEUTRAL"
        confidence = p_neutral

    prev_conf = state.prob_conf_hist[-1] if state.prob_conf_hist else confidence
    velocity = confidence - prev_conf
    if len(state.prob_conf_hist) >= 3:
        velocity3 = confidence - state.prob_conf_hist[-3]
    else:
        velocity3 = velocity

    entropy = shannon_entropy_3(p_long / 100.0, p_short / 100.0, p_neutral / 100.0)

    if entropy >= 0.93:
        phase = "CHAOTIC"
        action = "AVOID"
    elif confidence >= 76.0:
        phase = "LATE"
        action = "WATCH" if velocity <= 0 else "CAREFUL"
    elif confidence >= 63.0:
        phase = "CONFIRMED"
        action = "ENTER"
    elif confidence >= 56.0:
        phase = "EARLY"
        action = "ENTER" if velocity >= 1.8 or velocity3 >= 3.0 else "WATCH"
    else:
        phase = "NEUTRAL"
        action = "WATCH"

    entry_bias = 50.0 + net_edge
    entry_bias = clamp(entry_bias, 0.0, 100.0)

    return ProbResult(
        direction=direction,
        p_long=round(p_long, 1),
        p_short=round(p_short, 1),
        p_neutral=round(p_neutral, 1),
        confidence=round(confidence, 1),
        long_edge=round(long_edge, 2),
        short_edge=round(short_edge, 2),
        net_edge=round(net_edge, 2),
        velocity=round(velocity, 2),
        velocity3=round(velocity3, 2),
        entropy=round(entropy, 3),
        phase=phase,
        action=action,
        entry_bias=round(entry_bias, 1),
        weighted=weighted,
    )


# =========================
# Scoring
# =========================
def score_engine(factors: Dict[str, float]) -> Tuple[float, float, float, Dict[str, float]]:
    weights = {
        "Trend": 15,
        "Momentum": 15,
        "Flow": 15,
        "IMB": 10,
        "Funding": 5,
        "OI": 10,
        "Revert": 10,
        "Liq": 10,
        "VolRisk": 5,
        "Context": 5,
        "MagnetBoost": 8,
        "CVDBoost": 7,
        "RSIMomoBoost": 5,
        "SawPenalty": 6,
    }

    raw = 0.0
    for k, w in weights.items():
        raw += w * factors.get(k, 0.0)

    bias_score = clamp(50 + (raw / 2.0), 0, 100)
    entry_score = clamp(50 + (abs(raw) / 2.0), 0, 100)
    return bias_score, entry_score, raw, factors


# =========================
# Key points
# =========================
def key_points_builder(
    entry_state_name: str,
    entry_score: float,
    need: float,
    direction: str,
    saw_on: bool,
    flips: int,
    conflict: bool,
    rsi_val: float,
    imb02: float,
    imb1: float,
    imb2: float,
    cvd_slope: float,
    last_delta: float,
    magnet: Optional[float],
    magnet_notional: Optional[float],
    pattern_name: Optional[str],
    pattern_reason: Optional[str],
    action_title: str,
    sl: Optional[float],
    tp1: Optional[float],
    tp2: Optional[float],
    tp3: Optional[float],
    rr1: Optional[float],
    trigger_price: Optional[float],
) -> List[str]:
    pts = []

    if entry_state_name == "ENTRY":
        state_head = "✅ ВХОД: YES"
    elif entry_state_name == "PRE":
        state_head = "🟡 PRE-ENTRY"
    else:
        state_head = "⛔ ВХОД: NO"

    pts.append(
        f"<b>{state_head}</b> "
        f"(Сила сигнала <b>{entry_score:.0f}/{need:.0f}</b>, Направление <b>{html_escape(direction_ru(direction))}</b>)"
    )

    pts.append(f"🎯 <b>Что делать:</b> <b>{html_escape(action_title)}</b>")

    if entry_state_name == "PRE" and trigger_price is not None:
        pts.append(f"⚡ <b>Триггер:</b> <b>{trigger_price:.2f}</b>")

    if pattern_name:
        pts.append(f"🧠 <b>Сценарий:</b> <b>{html_escape(format_pattern_name_ru(pattern_name))}</b>")

    if pattern_reason:
        pts.append(f"📌 <b>Почему сигнал:</b> {html_escape(pattern_reason)}")

    pts.append(
        f"📈 <b>CVD:</b> {badge(cvd_slope, 0.25, 0.08)} slope <b>{cvd_slope:+.2f}</b> | "
        f"Δ(last) {html_escape(fmt_money(last_delta))}"
    )

    if sl is not None and tp1 is not None and tp2 is not None and tp3 is not None and rr1 is not None:
        pts.append(
            f"🛡 <b>SL/TP(ATR):</b> SL <b>{sl:.2f}</b> | TP1 <b>{tp1:.2f}</b> "
            f"TP2 <b>{tp2:.2f}</b> TP3 <b>{tp3:.2f}</b> | RR(TP1)=<b>{rr1:.2f}</b>"
        )

    if not math.isnan(rsi_val):
        r_badge = "🟢" if rsi_val > 55 else ("🔴" if rsi_val < 45 else "🟡")
        pts.append(f"📊 <b>RSI({RSI_LEN}):</b> {r_badge} <b>{rsi_val:.1f}</b>")

    pts.append(
        f"📚 <b>IMB:</b> ±0.2% {badge(imb02,0.10,0.03)} <b>{imb02*100:+.2f}%</b> | "
        f"±1% {badge(imb1,0.10,0.03)} {imb1*100:+.2f}% | "
        f"±2% {badge(imb2,0.10,0.03)} {imb2*100:+.2f}%"
    )

    if magnet is not None and magnet_notional is not None:
        pts.append(f"🧲 <b>Магнит:</b> <b>{magnet:.2f}</b> | {html_escape(fmt_money(magnet_notional))}")

    if saw_on:
        pts.append(f"🪚 <b>ПИЛА: ON</b> (flips=<b>{flips}</b>)")

    if conflict:
        pts.append("🧭 <b>ТФ конфликт</b> → вход только при очень сильном сигнале")

    out = []
    for p in pts:
        if len(out) >= 5:
            break
        out.append(p)

    return out[:5]


# =========================
# Report builder
# =========================

async def build_report(symbol: str, state: ChatState) -> Tuple[str, Dict[str, float]]:
    ts_utc = time.strftime("%Y-%m-%d %H:%M:%S UTC", time.gmtime())

    async with httpx.AsyncClient() as client:
        ot, hi, lo, cl, vol, qvol, tbq = await fetch_spot_klines(client, symbol, SPOT_INTERVAL, KLINES_LIMIT)
        ot_1m, hi_1m, lo_1m, cl_1m, vol_1m, qvol_1m, tbq_1m = await fetch_spot_klines(client, symbol, "1m", 180)
        ot_1h, hi_1h, lo_1h, cl_1h, vol_1h, qvol_1h, tbq_1h = await fetch_spot_klines(client, symbol, "1h", 220)
        ot_1d, hi_1d, lo_1d, cl_1d, vol_1d, qvol_1d, tbq_1d = await fetch_spot_klines(client, symbol, "1d", 220)
        last_close = cl[-1]

        ema_fast_v = ema(cl[-(EMA_FAST * 3):], EMA_FAST)
        ema_slow_v = ema(cl[-(EMA_SLOW * 3):], EMA_SLOW)
        atr_val = atr(hi, lo, cl, ATR_LEN)
        rsi_val = rsi(cl, RSI_LEN)

        bb_mid = sma(cl, BB_LEN)
        bb_sd = stdev(cl, BB_LEN)
        bb_up = bb_mid + BB_K * bb_sd if not math.isnan(bb_mid) and not math.isnan(bb_sd) else float("nan")
        bb_dn = bb_mid - BB_K * bb_sd if not math.isnan(bb_mid) and not math.isnan(bb_sd) else float("nan")
        bb_width = ((bb_up - bb_dn) / bb_mid) if (not math.isnan(bb_up) and not math.isnan(bb_dn) and bb_mid != 0) else float("nan")

        vwap = compute_vwap_day(ot, hi, lo, cl, vol)
        vwap_dev = (last_close - vwap) / vwap if (not math.isnan(vwap) and vwap != 0) else float("nan")
        structure = market_structure(cl)

        htf_dir = "NEUTRAL"
        if not math.isnan(ema_fast_v) and not math.isnan(ema_slow_v):
            if ema_fast_v > ema_slow_v * 1.0005 and last_close > ema_fast_v:
                htf_dir = "LONG"
            elif ema_fast_v < ema_slow_v * 0.9995 and last_close < ema_fast_v:
                htf_dir = "SHORT"

        tail = cl[-90:]
        ema_series = []
        e = tail[0]
        k = 2 / (EMA_FAST + 1)
        for v in tail:
            e = v * k + e * (1 - k)
            ema_series.append(e)
        slope = (ema_series[-1] - ema_series[-6]) / ema_series[-6] if len(ema_series) >= 6 else 0.0

        base_dir = "NEUTRAL"
        if slope > 0.0003:
            base_dir = "LONG"
        elif slope < -0.0003:
            base_dir = "SHORT"
        conflict = (htf_dir != "NEUTRAL" and base_dir != "NEUTRAL" and htf_dir != base_dir)

        tf_1m_dir = compute_tf_direction(cl_1m, 12, 26)
        tf_15m_dir = compute_tf_direction(cl, 20, 50)
        tf_1h_dir = compute_tf_direction(cl_1h, 20, 50)
        tf_1d_dir = compute_tf_direction(cl_1d, 20, 50)
        cl_4d = aggregate_4d_closes(cl_1d)
        tf_4d_dir = compute_tf_direction(cl_4d, 10, 20) if len(cl_4d) >= 25 else "NEUTRAL"

        bids, asks = await fetch_spot_depth(client, symbol, BOOK_DEPTH_LIMIT)
        mid, b02, a02, imb02, spread = orderbook_notional_range(bids, asks, RANGES[0])
        _, b1, a1, imb1, _ = orderbook_notional_range(bids, asks, RANGES[1])
        _, b2, a2, imb2, _ = orderbook_notional_range(bids, asks, RANGES[2])

        basket_imbs = []
        for s in BASKET_SYMBOLS:
            try:
                bs, ak = await fetch_spot_depth(client, s, 100)
                _, _, _, im, _ = orderbook_notional_range(bs, ak, RANGES[0])
                basket_imbs.append(im)
            except Exception:
                continue
        total_flow = (sum(basket_imbs) / len(basket_imbs)) if basket_imbs else imb02
        total_flow_pct = total_flow * 100.0
        state.total_flow_hist = (state.total_flow_hist + [total_flow_pct])[-60:]
        flips = flips_count(state.total_flow_hist[-SAW_FLIP_WINDOW:])
        saw_on = flips >= SAW_ON_FLIPS

        last_delta, cvd_sum, cvd_slope, deltas_series = compute_delta_cvd(qvol, tbq, window=48)
        funding = await fetch_futures_funding_rate(client, symbol)
        oi = await fetch_futures_open_interest(client, symbol)
        mark = await fetch_futures_mark_price(client, symbol)
        if mark is None:
            mark = mid if not math.isnan(mid) else last_close

        regime = volatility_regime(atr_val, last_close, bb_width)
        atr_pct = (atr_val / last_close * 100.0) if (not math.isnan(atr_val) and last_close > 0) else 999.0

        if oi is not None:
            state.oi_hist = (state.oi_hist + [oi])[-30:]
        oi_change = 0.0
        if len(state.oi_hist) >= 6:
            prev_oi = state.oi_hist[-6]
            if prev_oi > 0:
                oi_change = (state.oi_hist[-1] - prev_oi) / prev_oi

        magnet = None
        magnet_notional = None
        if not math.isnan(atr_val) and atr_val > 0:
            up_break = mark + atr_val
            dn_break = mark - atr_val
            candidates = []
            if not math.isnan(vwap):
                candidates.append(vwap)
            candidates += [dn_break, up_break]
            if total_flow < 0:
                below = [x for x in candidates if x <= mark]
                cand = min(below, key=lambda x: abs(x - mark)) if below else min(candidates, key=lambda x: abs(x - mark))
            else:
                above = [x for x in candidates if x >= mark]
                cand = min(above, key=lambda x: abs(x - mark)) if above else min(candidates, key=lambda x: abs(x - mark))
            magnet = float(cand)
            base_not = (oi * mark) if (oi is not None and mark is not None) else 0.0
            magnet_notional = abs(total_flow) * (base_not if base_not > 0 else 50_000_000)

        factors: Dict[str, float] = {}
        trend = 0.0
        if htf_dir == "LONG":
            trend += 0.35
        elif htf_dir == "SHORT":
            trend -= 0.35
        if structure == "BULL":
            trend += 0.35
        elif structure == "BEAR":
            trend -= 0.35
        if not math.isnan(ema_fast_v) and last_close > ema_fast_v:
            trend += 0.10
        elif not math.isnan(ema_fast_v) and last_close < ema_fast_v:
            trend -= 0.10
        factors["Trend"] = clamp(trend, -1, 1)

        mom = 0.0
        if not math.isnan(rsi_val):
            mom += clamp((rsi_val - 50.0) / 20.0, -1, 1) * 0.7
        mom += clamp(slope * 300, -1, 1) * 0.3
        factors["Momentum"] = clamp(mom, -1, 1)

        flow = 0.0
        flow += clamp(cvd_slope, -1, 1) * 0.55
        flow += clamp(last_delta / (abs(last_delta) + 1e-9), -1, 1) * 0.10
        flow += clamp(total_flow * 3, -1, 1) * 0.35
        factors["Flow"] = clamp(flow, -1, 1)

        imb = 0.0
        imb += clamp(imb02 * 4, -1, 1) * 0.55
        s0, s1, s2 = sign(imb02), sign(imb1), sign(imb2)
        cons = 0.25 if (s0 != 0 and s0 == s1 == s2) else (0.10 if (s0 != 0 and s0 == s1) else 0.0)
        imb += cons * (1 if s0 >= 0 else -1)
        factors["IMB"] = clamp(imb, -1, 1)

        fnd = 0.0
        if funding is not None:
            fnd = clamp(-funding * 500, -0.6, 0.6)
        factors["Funding"] = clamp(fnd, -1, 1)

        oi_bias = 0.0
        if abs(oi_change) > 0.001:
            px_change = (mark - cl[-6]) / (cl[-6] + 1e-9)
            if px_change >= 0 and oi_change > 0:
                oi_bias = +0.20
            elif px_change < 0 and oi_change > 0:
                oi_bias = -0.20
            elif px_change >= 0 and oi_change < 0:
                oi_bias = +0.10
            elif px_change < 0 and oi_change < 0:
                oi_bias = -0.10
        factors["OI"] = clamp(oi_bias, -1, 1)

        rev = 0.0
        if not math.isnan(vwap_dev):
            rev += clamp(-abs(vwap_dev) * 8, -1, 0) * 0.7
            if abs(vwap_dev) < 0.004:
                rev += 0.15
        if not math.isnan(bb_mid) and bb_mid != 0:
            dev_mid = (last_close - bb_mid) / bb_mid
            rev += clamp(-abs(dev_mid) * 6, -1, 0) * 0.3
        factors["Revert"] = clamp(rev, -1, 1)

        liq = 0.0
        if magnet is not None and not math.isnan(atr_val) and atr_val > 0:
            dist_atr = abs(magnet - mark) / atr_val
            liq_strength = clamp(1.0 - dist_atr, -0.2, 0.6)
            liq = liq_strength * sign(magnet - mark)
        factors["Liq"] = clamp(liq, -1, 1)

        vr = -0.05
        if regime == "COMPRESSION":
            vr = -0.15
        elif regime == "EXPANSION":
            vr = -0.15
        factors["VolRisk"] = clamp(vr, -1, 1)

        ctx = 0.0
        utc_hour = time.gmtime().tm_hour
        if utc_hour in THIN_HOURS_UTC:
            ctx -= 0.15
        if saw_on and regime != "COMPRESSION":
            ctx -= 0.20
        elif saw_on and regime == "COMPRESSION":
            ctx -= 0.05
        factors["Context"] = clamp(ctx, -1, 1)

        bias_score, legacy_entry_score, raw_score, factors = score_engine(factors)
        direction_hint = "LONG" if raw_score >= 0 else "SHORT"

        patterns = []
        p1 = detect_exhaustion_fade(last_close=last_close, rsi_val=rsi_val, cvd_slope=cvd_slope, imb02=imb02, imb1=imb1, vwap_dev=vwap_dev, regime=regime)
        if p1:
            patterns.append(p1)
        p2 = detect_liquidity_grab(high=hi, low=lo, close=cl, rsi_val=rsi_val, cvd_slope=cvd_slope, imb02=imb02, regime=regime)
        if p2:
            patterns.append(p2)
        p3 = detect_liquidation_cascade(regime=regime, last_delta=last_delta, cvd_slope=cvd_slope, imb02=imb02, oi_change=oi_change, rsi_val=rsi_val)
        if p3:
            patterns.append(p3)
        p4 = detect_magnet_follow(mark=mark, magnet=magnet, atr_val=atr_val, cvd_slope=cvd_slope, imb1=imb1, total_flow=total_flow)
        if p4:
            patterns.append(p4)
        best_pattern = choose_best_pattern(patterns)
        pattern_dir = None
        pattern_name = None
        pattern_strength = 0.0
        pattern_reason = None
        if best_pattern:
            pattern_dir, pattern_name, pattern_strength, pattern_reason = best_pattern

        mm_rev = market_maker_reversal_pro(
            price=last_close,
            high=hi,
            low=lo,
            close=cl,
            rsi_val=rsi_val,
            cvd_slope=cvd_slope,
            imb02=imb02,
            imb1=imb1,
            oi_change=oi_change,
            vwap_dev=vwap_dev,
            magnet=magnet,
            mark=mark,
        )

        dist_to_magnet_pct = pct_distance(magnet, mark)
        scenario_is_magnet = pattern_name == "MAGNET"
        magnet_boost = magnet_bonus(regime=regime, magnet_strength_usd=magnet_notional, dist_to_magnet_pct=dist_to_magnet_pct, scenario_is_magnet=scenario_is_magnet, direction=direction_hint, magnet=magnet, mark=mark)
        cvd_boost = cvd_bonus(cvd_48=cvd_sum, recent_deltas=deltas_series, direction=direction_hint)
        rsi_momo_boost = rsi_momentum_bonus(rsi14=rsi_val, momentum_factor=factors["Momentum"], direction=direction_hint)
        saw_pen = saw_penalty(flips=flips, regime=regime)
        factors["MagnetBoost"] = magnet_boost if direction_hint == "LONG" else -magnet_boost
        factors["CVDBoost"] = cvd_boost if direction_hint == "LONG" else -cvd_boost
        factors["RSIMomoBoost"] = rsi_momo_boost if direction_hint == "LONG" else -rsi_momo_boost
        factors["SawPenalty"] = -saw_pen if direction_hint == "LONG" else saw_pen

        prob = build_probability_engine(
            factors=factors,
            state=state,
            conflict=conflict,
            saw_on=saw_on,
            flips=flips,
            regime=regime,
            pattern_dir=pattern_dir,
            pattern_strength=pattern_strength,
        )

        direction = prob.direction if prob.direction in {"LONG", "SHORT"} else direction_hint
        if pattern_dir and pattern_strength >= 0.82:
            direction = pattern_dir
        if prob.direction == "NEUTRAL" and pattern_dir and pattern_strength >= 0.72:
            direction = pattern_dir

        need = compute_dynamic_threshold(
            base_threshold=63.0,
            regime=regime,
            atr_pct=atr_pct,
            saw_on=saw_on,
            flips=flips,
            magnet_strength_usd=magnet_notional,
            dist_to_magnet_pct=dist_to_magnet_pct,
            scenario_is_magnet=scenario_is_magnet,
            conflict=conflict,
            pattern_strength=pattern_strength,
        )

        entry_conf = prob.confidence
        if prob.phase == "CONFIRMED":
            entry_conf += 2.0
        elif prob.phase == "EARLY" and (prob.velocity >= 1.8 or prob.velocity3 >= 3.0):
            entry_conf += 1.0
        if pattern_dir == direction:
            entry_conf += pattern_strength * 5.0
        if prob.phase == "LATE" and prob.velocity <= 0:
            entry_conf -= 4.0
        if prob.entropy >= 0.93:
            entry_conf -= 8.0
        entry_conf = clamp(entry_conf, 0.0, 100.0)

        if mm_rev["direction"] == direction:
            entry_conf = clamp(entry_conf + min(8.0, mm_rev["edge"] * 2.2), 0.0, 100.0)
        elif mm_rev["direction"] != "NONE" and mm_rev["direction"] != direction:
            entry_conf = clamp(entry_conf - min(7.0, mm_rev["edge"] * 2.0), 0.0, 100.0)

        if tf_1d_dir != "NEUTRAL" and direction == tf_1d_dir:
            entry_conf = clamp(entry_conf + 2.0, 0.0, 100.0)
        elif tf_1d_dir != "NEUTRAL" and direction != tf_1d_dir:
            entry_conf = clamp(entry_conf - 4.0, 0.0, 100.0)

        if tf_4d_dir != "NEUTRAL" and direction == tf_4d_dir:
            entry_conf = clamp(entry_conf + 1.5, 0.0, 100.0)
        elif tf_4d_dir != "NEUTRAL" and direction != tf_4d_dir:
            entry_conf = clamp(entry_conf - 3.0, 0.0, 100.0)

        entry_state_name = entry_state(entry_conf, need)
        if prob.phase == "CHAOTIC":
            entry_state_name = "NO"
        elif prob.phase == "LATE" and prob.velocity <= 0 and entry_state_name == "ENTRY":
            entry_state_name = "PRE"

        entry_state_name = directional_conflict_filter(
            entry_state_name=entry_state_name,
            direction=direction,
            momentum_factor=factors["Momentum"],
            imb1=imb1,
            rsi_val=rsi_val,
            magnet=magnet,
            mark=mark,
        )

        if state.confirm_on:
            if direction == "LONG":
                if (imb02 <= 0) or (not math.isnan(rsi_val) and rsi_val < 50) or (cvd_slope < -0.05):
                    if entry_state_name == "ENTRY":
                        entry_state_name = "PRE"
            else:
                if (imb02 >= 0) or (not math.isnan(rsi_val) and rsi_val > 50) or (cvd_slope > 0.05):
                    if entry_state_name == "ENTRY":
                        entry_state_name = "PRE"

        if state.cooldown > 0:
            entry_state_name = "NO"

        trigger_price = recent_trigger_level(direction, hi, lo, bars=3) if entry_state_name == "PRE" else None
        can_enter = entry_state_name == "ENTRY"

        action_title, action_reason = action_text_ru(
            entry_state_name=entry_state_name,
            direction=direction,
            pattern_name=pattern_name,
            pattern_strength=pattern_strength,
            pattern_reason=pattern_reason,
            trigger_price=trigger_price,
        )
        if prob.phase == "CHAOTIC":
            action_title = "Избегать входа"
            action_reason = "Вероятности размазаны, энтропия высокая, рынок шумный."
        elif prob.phase == "LATE" and prob.velocity <= 0 and entry_state_name != "ENTRY":
            action_title = "Осторожно, движение позднее"
            action_reason = "Вероятность уже высокая, но ускорение тухнет — вход запоздалый."

        entry_price = mark
        sl, tp1, tp2, tp3 = atr_targets(entry_price, atr_val, direction)
        rr1 = None
        if sl is not None and tp1 is not None:
            risk = abs(entry_price - sl)
            reward = abs(tp1 - entry_price)
            rr1 = reward / risk if risk > 0 else None

        position_notes = apply_position_management(
            state,
            price=entry_price,
            direction=direction,
            entry_state_name=entry_state_name,
            atr_val=atr_val,
            rr1=rr1,
        )

        state.score_hist = (state.score_hist + [entry_conf])[-50:]
        state.prob_long_hist = (state.prob_long_hist + [prob.p_long])[-30:]
        state.prob_short_hist = (state.prob_short_hist + [prob.p_short])[-30:]
        state.prob_neutral_hist = (state.prob_neutral_hist + [prob.p_neutral])[-30:]
        state.prob_conf_hist = (state.prob_conf_hist + [prob.confidence])[-30:]
        state.entropy_hist = (state.entropy_hist + [prob.entropy])[-30:]
        state.velocity_hist = (state.velocity_hist + [prob.velocity])[-30:]

        kpts = key_points_builder(
            entry_state_name=entry_state_name,
            entry_score=entry_conf,
            need=need,
            direction=direction,
            saw_on=saw_on,
            flips=flips,
            conflict=conflict,
            rsi_val=rsi_val,
            imb02=imb02,
            imb1=imb1,
            imb2=imb2,
            cvd_slope=cvd_slope,
            last_delta=last_delta,
            magnet=magnet,
            magnet_notional=magnet_notional,
            pattern_name=pattern_name,
            pattern_reason=pattern_reason,
            action_title=action_title,
            sl=sl,
            tp1=tp1,
            tp2=tp2,
            tp3=tp3,
            rr1=rr1,
            trigger_price=trigger_price,
        )

        top_weighted = sorted(prob.weighted.items(), key=lambda kv: abs(kv[1]), reverse=True)

        lines = []
        lines.append(f"🧠 <b>{html_escape(symbol)}</b> • {html_escape(ts_utc)}")
        lines.append("🔑 <b>КЛЮЧЕВОЕ:</b>")
        for i, p in enumerate(kpts, 1):
            lines.append(f"{i}) {p}")

        if state.key_only:
            return "\n".join(lines), {
                "entry_score": entry_conf,
                "need": need,
                "can_enter": 1.0 if can_enter else 0.0,
            }

        lines.append("")
        lines.append("🎲 <b>Quantum probability engine</b>")
        lines.append(f"• LONG: <b>{prob.p_long:.1f}%</b> | SHORT: <b>{prob.p_short:.1f}%</b> | NEUTRAL: <b>{prob.p_neutral:.1f}%</b>")
        lines.append(f"• Фаза: <b>{html_escape(prob.phase)}</b> | Confidence: <b>{prob.confidence:.1f}</b> | Need: <b>{need:.1f}</b>")
        lines.append(f"• Velocity: <b>{prob.velocity:+.2f}</b> | Velocity(3): <b>{prob.velocity3:+.2f}</b> | Entropy: <b>{prob.entropy:.3f}</b>")
        lines.append(f"• Quantum dir: <b>{html_escape(prob.direction)}</b> | Final dir: <b>{html_escape(direction)}</b>")

        lines.append("")
        lines.append("🎯 <b>Что делать</b>")
        lines.append(f"• Действие: <b>{html_escape(action_title)}</b>")
        lines.append(f"• Причина: {html_escape(action_reason)}")

        lines.append("")
        lines.append("🧭 <b>Расшифровка сигнала</b>")
        lines.append(f"• Статус: <b>{html_escape(state_label_ru(entry_state_name, direction))}</b>")
        lines.append(f"• Направление: <b>{html_escape(direction_ru(direction))}</b>")
        lines.append(f"• Сила входа сейчас: <b>{entry_conf:.1f}</b>")
        lines.append(f"• Legacy BiasScore: <b>{bias_score:.1f}</b> | Legacy EntryScore: <b>{legacy_entry_score:.1f}</b>")
        if trigger_price is not None:
            lines.append(f"• Trigger level: <b>{trigger_price:.2f}</b>")

        lines.append("")
        lines.append("🧩 <b>Тип сценария</b>")
        lines.append(f"• Сценарий: <b>{html_escape(format_pattern_name_ru(pattern_name))}</b>")
        lines.append(f"• Что это значит: {html_escape(format_pattern_meaning_ru(pattern_name))}")
        if pattern_reason:
            lines.append(f"• Почему найден: {html_escape(pattern_reason)}")
        if pattern_dir:
            lines.append(f"• Направление сценария: <b>{html_escape(direction_ru(pattern_dir))}</b>")
        if pattern_strength > 0:
            lines.append(f"• Сила сценария: <b>{pattern_strength:.2f}</b>")

        lines.append("")
        lines.append(
            f"🧭 <b>HTF({html_escape(SPOT_INTERVAL)}):</b> <b>{html_escape(htf_dir)}</b> | "
            f"Base: <b>{html_escape(base_dir)}</b> | Dir: <b>{html_escape(direction)}</b>"
        )
        lines.append(
            f"🪚 <b>Saw:</b> {'ON' if saw_on else 'off'} (flips=<b>{flips}</b>) | "
            f"⏳ <b>Cooldown:</b> <b>{state.cooldown}</b> | Confirm: <b>{'on' if state.confirm_on else 'off'}</b>"
        )

        lines.append("")
        lines.append("📚 <b>OrderBook (multi-range)</b>")
        lines.append(f"±0.20% {badge(imb02,0.10,0.03)} <b>Imb {imb02*100:+.2f}%</b> | B {html_escape(fmt_money(b02))} / A {html_escape(fmt_money(a02))}")
        lines.append(f"±1%    {badge(imb1,0.10,0.03)} Imb {imb1*100:+.2f}% | B {html_escape(fmt_money(b1))} / A {html_escape(fmt_money(a1))}")
        lines.append(f"±2%    {badge(imb2,0.10,0.03)} Imb {imb2*100:+.2f}% | B {html_escape(fmt_money(b2))} / A {html_escape(fmt_money(a2))}")
        if not math.isnan(mid) and bids and asks:
            lines.append(f"Price: <b>{bids[0][0]:.2f}/{asks[0][0]:.2f}</b> (spr {spread:.2f})")

        lines.append("")
        lines.append("📈 <b>Delta / CVD</b>")
        lines.append(f"Δ(last): {html_escape(fmt_money(last_delta))} | CVD(48): {html_escape(fmt_money(cvd_sum))} | slope: <b>{cvd_slope:+.2f}</b>")

        lines.append("")
        lines.append("📏 <b>Volatility / Levels</b>")
        lines.append(f"ATR({ATR_LEN}): <b>{atr_val:.2f}</b> ({(atr_val / last_close * 100) if last_close else 0:.2f}%) | Regime: <b>{html_escape(regime)}</b>")
        if not math.isnan(vwap):
            lines.append(f"VWAP(day): <b>{vwap:.2f}</b> | Dev: <b>{vwap_dev*100:+.2f}%</b>")
        if not math.isnan(bb_mid):
            lines.append(f"BB mid: <b>{bb_mid:.2f}</b> | width: <b>{(bb_width*100) if not math.isnan(bb_width) else 0:.2f}%</b>")
        if magnet is not None and magnet_notional is not None:
            lines.append(f"Магнит: <b>{magnet:.2f}</b> | Сила магнита: <b>{html_escape(fmt_money(magnet_notional))}</b> | Dist: <b>{dist_to_magnet_pct:.2f}%</b>")

        lines.append("")
        lines.append("🧠 <b>Найденные сценарии</b>")
        if patterns:
            for d, name, strength, reason in sorted(patterns, key=lambda x: x[2], reverse=True):
                lines.append(
                    f"• <b>{html_escape(PATTERN_LABELS_RU.get(name, name))}</b> → "
                    f"<b>{html_escape(direction_ru(d))}</b> | "
                    f"сила <b>{strength:.2f}</b> | "
                    f"{html_escape(reason)}"
                )
        else:
            lines.append("• Нет сильного сценария")

        lines.append("")
        lines.append("🛡 <b>Trade plan</b>")
        lines.append(f"Entry: <b>{entry_price:.2f}</b>")
        if sl is not None and tp1 is not None and tp2 is not None and tp3 is not None:
            lines.append(f"SL: <b>{sl:.2f}</b> | TP1: <b>{tp1:.2f}</b> | TP2: <b>{tp2:.2f}</b> | TP3: <b>{tp3:.2f}</b>")
            if rr1 is not None:
                lines.append(f"RR(TP1): <b>{rr1:.2f}</b>")

        lines.append("")
        lines.append("🧮 <b>Top quantum factors</b>")
        for kf, vf in top_weighted[:8]:
            ru_name = FACTOR_LABELS_RU.get(kf, kf)
            side = "LONG" if vf > 0 else ("SHORT" if vf < 0 else "NEUTRAL")
            lines.append(f"• {html_escape(ru_name)}: <b>{vf:+.2f}</b> → <b>{side}</b>")

        lines.append("")
        lines.append("🎯 <b>MM reversal pro</b>")
        lines.append(f"• LONG: <b>{mm_rev['p_long']:.1f}%</b> | SHORT: <b>{mm_rev['p_short']:.1f}%</b> | Dir: <b>{html_escape(mm_rev['direction'])}</b>")
        lines.append(f"• Power: <b>{html_escape(mm_rev['power'])}</b> | Confirmed: <b>{html_escape(mm_rev['confirmed'])}</b> | Edge: <b>{mm_rev['edge']:.2f}</b>")
        lines.append(f"• Tags: <b>{html_escape(', '.join(mm_rev['tags'][:5]) if mm_rev['tags'] else 'none')}</b>")

        lines.append("")
        lines.append("⏱ <b>TF блок (1m + 15m + 1h)</b>")
        lines.append(f"• 1m: <b>{html_escape(tf_1m_dir)}</b> | 15m: <b>{html_escape(tf_15m_dir)}</b> | 1h: <b>{html_escape(tf_1h_dir)}</b>")
        lines.append("🌍 <b>TF блок (1d + 4d)</b>")
        lines.append(f"• 1d: <b>{html_escape(tf_1d_dir)}</b> | 4d: <b>{html_escape(tf_4d_dir)}</b>")

        lines.append("")
        lines.append("💼 <b>Position management</b>")
        lines.append(f"• Active: <b>{'YES' if state.position_active else 'NO'}</b> | Side: <b>{html_escape(state.position_side)}</b>")
        if state.position_active:
            lines.append(f"• Entry: <b>{state.position_entry:.2f}</b> | SL: <b>{state.position_sl:.2f}</b> | TP1: <b>{state.position_tp1:.2f}</b> | TP2: <b>{state.position_tp2:.2f}</b> | TP3: <b>{state.position_tp3:.2f}</b>")
            lines.append(f"• Partial: <b>{'YES' if state.position_partial_done else 'NO'}</b> | Trail anchor: <b>{state.position_trail_anchor:.2f}</b>")
        if position_notes:
            lines.append(f"• Notes: <b>{html_escape(' | '.join(position_notes[:3]))}</b>")

        lines.append("")
        lines.append("📌 <b>Summary</b>")
        lines.append(
            f"Confidence: <b>{prob.confidence:.1f}</b> | EntryNow: <b>{entry_conf:.1f}</b> | Need: <b>{need:.1f}</b> | "
            f"Entropy: <b>{prob.entropy:.3f}</b> | OIΔ(6): <b>{oi_change*100:+.2f}%</b>"
        )

        return "\n".join(lines), {
            "entry_score": entry_conf,
            "need": need,
            "can_enter": 1.0 if can_enter else 0.0,
        }


# =========================
# Telegram UI
# =========================
def build_keyboard(state: ChatState) -> InlineKeyboardMarkup:
    confirm_label = "🟡 Confirm ON" if not state.confirm_on else "⚪ Confirm OFF"
    auto_label = "▶️ Auto" if not state.auto_on else "⏸ Stop auto"
    key_label = "🔑 Key only: ON" if state.key_only else "🧾 Full: ON"

    kb = [
        [
            InlineKeyboardButton("🔄 Refresh", callback_data="refresh"),
            InlineKeyboardButton(auto_label, callback_data="auto"),
        ],
        [
            InlineKeyboardButton(confirm_label, callback_data="confirm"),
            InlineKeyboardButton("⏳ Cooldown -1", callback_data="cooldown_dec"),
            InlineKeyboardButton(key_label, callback_data="toggle_key"),
        ],
        [
            InlineKeyboardButton("BTC", callback_data="sym_BTCUSDT"),
            InlineKeyboardButton("SOL", callback_data="sym_SOLUSDT"),
            InlineKeyboardButton("ETH", callback_data="sym_ETHUSDT"),
        ],
        [
            InlineKeyboardButton(f"Symbol: {state.symbol}", callback_data="noop"),
        ],
    ]
    return InlineKeyboardMarkup(kb)


async def send_or_edit(update: Update, context: ContextTypes.DEFAULT_TYPE, text: str):
    state = get_state(update.effective_chat.id)
    kb = build_keyboard(state)

    if update.callback_query:
        await update.callback_query.answer()
        try:
            await update.callback_query.edit_message_text(
                text=text,
                reply_markup=kb,
                parse_mode=ParseMode.HTML,
                disable_web_page_preview=True,
            )
        except Exception:
            await context.bot.send_message(
                chat_id=update.effective_chat.id,
                text=text,
                reply_markup=kb,
                parse_mode=ParseMode.HTML,
                disable_web_page_preview=True,
            )
    else:
        await context.bot.send_message(
            chat_id=update.effective_chat.id,
            text=text,
            reply_markup=kb,
            parse_mode=ParseMode.HTML,
            disable_web_page_preview=True,
        )


# =========================
# Handlers
# =========================
async def cmd_start(update: Update, context: ContextTypes.DEFAULT_TYPE):
    txt = (
        "Готово ✅\n\n"
        "Команды:\n"
        "/status — отчёт\n"
        "/run — авто-обновление\n"
        "/stop — остановить авто\n"
        "/symbol BTCUSDT — сменить символ\n\n"
        "Теперь в отчёте есть блок <b>Что делать</b>:\n"
        "• PRE-Long / PRE-Short\n"
        "• Вход в шорт по каскаду ликвидаций\n"
        "• Вход в лонг к магниту ликвидности\n"
        "• Вход после сбора ликвидности\n"
        "• Вход на выдохе импульса\n"
        "• Наблюдение, без входа\n"
    )
    await send_or_edit(update, context, txt)


async def cmd_symbol(update: Update, context: ContextTypes.DEFAULT_TYPE):
    state = get_state(update.effective_chat.id)

    if not context.args:
        await send_or_edit(
            update,
            context,
            f"Текущий символ: <b>{html_escape(state.symbol)}</b>\nПример: <code>/symbol BTCUSDT</code>"
        )
        return

    s = context.args[0].upper().strip()
    if not s.endswith("USDT") or len(s) < 6:
        await send_or_edit(update, context, "Символ выглядит странно. Пример: <code>BTCUSDT</code>")
        return

    state.symbol = s
    await cmd_status(update, context)


async def cmd_status(update: Update, context: ContextTypes.DEFAULT_TYPE):
    state = get_state(update.effective_chat.id)
    try:
        text, _ = await build_report(state.symbol, state)
    except Exception as e:
        text = (
            f"Ошибка при расчёте: <code>{html_escape(str(e))}</code>\n\n"
            f"Если пишет DNS / Connect / Timeout — это интернет или Binance API."
        )
    await send_or_edit(update, context, text)


async def auto_job(context: ContextTypes.DEFAULT_TYPE):
    chat_id = context.job.chat_id
    state = get_state(chat_id)
    if not state.auto_on:
        return

    if state.cooldown > 0:
        state.cooldown -= 1

    try:
        text, _ = await build_report(state.symbol, state)
    except Exception as e:
        text = f"Ошибка при расчёте: <code>{html_escape(str(e))}</code>"

    await context.bot.send_message(
        chat_id=chat_id,
        text=text,
        reply_markup=build_keyboard(state),
        parse_mode=ParseMode.HTML,
        disable_web_page_preview=True,
    )


async def cmd_run(update: Update, context: ContextTypes.DEFAULT_TYPE):
    state = get_state(update.effective_chat.id)
    state.auto_on = True
    job_name = f"auto_{update.effective_chat.id}"
    state.job_name = job_name

    for j in context.job_queue.get_jobs_by_name(job_name):
        j.schedule_removal()

    context.job_queue.run_repeating(
        auto_job,
        interval=AUTO_INTERVAL_SEC,
        first=1,
        name=job_name,
        chat_id=update.effective_chat.id,
    )
    await send_or_edit(update, context, f"Авто-режим включён ✅ (каждые {AUTO_INTERVAL_SEC} сек)")


async def cmd_stop(update: Update, context: ContextTypes.DEFAULT_TYPE):
    state = get_state(update.effective_chat.id)
    state.auto_on = False
    if state.job_name:
        for j in context.job_queue.get_jobs_by_name(state.job_name):
            j.schedule_removal()
    await send_or_edit(update, context, "Авто-режим остановлен ⏸")


async def on_button(update: Update, context: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    if not q:
        return

    chat_id = q.message.chat.id
    state = get_state(chat_id)
    data = q.data or ""

    if data == "refresh":
        await cmd_status(update, context)
        return

    if data == "auto":
        if state.auto_on:
            state.auto_on = False
            if state.job_name:
                for j in context.job_queue.get_jobs_by_name(state.job_name):
                    j.schedule_removal()
            await send_or_edit(update, context, "Авто-режим остановлен ⏸")
        else:
            state.auto_on = True
            job_name = f"auto_{chat_id}"
            state.job_name = job_name
            for j in context.job_queue.get_jobs_by_name(job_name):
                j.schedule_removal()
            context.job_queue.run_repeating(
                auto_job,
                interval=AUTO_INTERVAL_SEC,
                first=1,
                name=job_name,
                chat_id=chat_id,
            )
            await send_or_edit(update, context, f"Авто-режим включён ✅ (каждые {AUTO_INTERVAL_SEC} сек)")
        return

    if data == "confirm":
        state.confirm_on = not state.confirm_on
        await cmd_status(update, context)
        return

    if data == "toggle_key":
        state.key_only = not state.key_only
        await cmd_status(update, context)
        return

    if data == "cooldown_dec":
        state.cooldown = max(0, state.cooldown - 1)
        await cmd_status(update, context)
        return

    if data.startswith("sym_"):
        state.symbol = data.replace("sym_", "")
        await cmd_status(update, context)
        return

    await q.answer()


# =========================
# Main
# =========================
def main():
    token = os.getenv("TELEGRAM_BOT_TOKEN", "").strip()
    if not token:
        raise SystemExit("Нет TELEGRAM_BOT_TOKEN.\nСначала:\nexport TELEGRAM_BOT_TOKEN='...'\n")

    app = Application.builder().token(token).build()

    app.add_handler(CommandHandler("start", cmd_start))
    app.add_handler(CommandHandler("status", cmd_status))
    app.add_handler(CommandHandler("run", cmd_run))
    app.add_handler(CommandHandler("stop", cmd_stop))
    app.add_handler(CommandHandler("symbol", cmd_symbol))
    app.add_handler(CallbackQueryHandler(on_button))

    print("Bot is running...")
    app.run_polling(close_loop=False)


if __name__ == "__main__":
    main()

