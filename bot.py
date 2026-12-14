#!/usr/bin/env python3
"""Horse betting bot - the model picks the horse, the last 10 minutes of the Betfair market decide the bet.

    python3 bot.py          (leave it running; control it from Telegram)

Starts in PAPER mode (logs what it would bet). LIVE is switched on from Telegram (⚙️ Strategy → Switch to live → confirm).
"""
from __future__ import annotations

import csv
import html
import math
import json
import os
import time
import traceback
from datetime import date, datetime, timedelta, timezone

import horses
from racing import betfair, bf_trade, live, pipeline
from racing import top_finish as tfm
from racing.api import ROOT
from racing.display import fmt_time, picks, verdict
from racing.telegram import Telegram, TelegramError

# ─── settings ───────────────────────────────────────────────────────────────
BOT_DIR = ROOT / "data" / "bot"
SETTINGS = BOT_DIR / "settings.json"
DEFAULTS = {"mode": "paper", "running": True}

BANK = BOT_DIR / "bank.json"            # paper balance: starts at £50, topped up by just enough when short
VARIANTS = BOT_DIR / "variants.json"    # paper-only comparison strategies, each with its own £50 bank
START_BANK = 50.0
# stake ladder: (step up at, drop back only below, stake per horse). The gap stops one loss straight after
# a step up knocking the stake back down - one losing race alone doesn't drop a band just reached.
LADDER = [(0, 0, 2), (60, 45, 5), (300, 255, 10), (700, 625, 20), (1200, 1100, 40), (2500, 2300, 80), (5000, 4500, 100)]  # (step up at, drop back below, £/horse)
DAY_STOP = 0.6                            # LIVE only: stop for the day once today's losses reach 60% of today's start balance
MAX_DRIFT = 0.15                          # drop a horse that drifted more than 15% since T-10
MIN_STAKE = 2.0                           # if Betfair can't take £2 a horse at the price, don't bet
REF = 10.0                                # "what £10 would have made" comparisons
COMMISSION = float(os.environ.get("BOT_COMMISSION", 0.05))
MORNING_HOUR = 9

MIN_PRICE, MAX_PRICE = 2.0, 8.0          # must be BIGGER than evens (2.0); nothing over 8.0
MIN_MATCHED, MAX_SPREAD = 5000, 3        # liquidity: £ matched, back/lay gap in ticks
T_CHECK, T_BASE = 15, 10                 # re-pick at T-15, record every runner's price at T-10
T_BET, T_BET_END, T_FINAL = 3.5, 1.5, 1.0  # the bets go on between T-3.5 and T-1.5
HELD = 0.02                               # old single-bet rule ("held" = within 2%), kept as a comparison
LOC_MIN = 2.02                            # SP bets only match at evens or bigger
SP_ALWAYS = True                          # 11 Dec: every bet goes on at Betfair SP (a limit-on-close bet, only matched if
                                          # the SP is LOC_MIN or bigger), not at the T-3 back price. The T-3 prices still
                                          # decide which horses are backed. False = the old way (T-3 price, SP for the rest)
LATE_MAX = 30                             # a race not off 30 min after its time is given up on
PLACE_MIN = 1.2                           # place test: ignore place prices shorter than this
POLL_S = 5

MENU = [["💰 P/L", "🏇 Races"], ["🎯 Stake", "⚙️ Strategy"], ["⏯ Start / pause"]]
# the other views open from buttons inside those messages (v:<name> -> the same text as typing it)
VIEWS = {"summary": "summary", "account": "account", "insights": "insight", "rules": "rules", "stop": "daily stop",
         "mode": "mode", "aw": "weather", "reset": "reset", "today": "today"}
VARIANT_NAMES = {"plan": "Plan: handicaps only, #1 over 3.0",
                 "split": "Split: close call → #1, #1 ahead → #2",
                 "split_soft": "Split, but no #2 on Soft/Heavy going", "top2_bsp": "Old Top-2 rules (before 25 Nov), at Betfair SP", "top3": "#1 + #2 + #3 (same filters)",
                 "top2_skipq": "Top-2, skip first quarter", "first_only": "#1 only (same filters)",
                 "both_all": "#1 + #2 every race, no filters"}
SPLIT_GAP = 0.03                          # split test: #1 under 3 points of win chance ahead of #2 = close call
PLAN_MIN_1 = 3.0                          # plan test: skip the race unless #1 is priced over this
NOT_HCAP = ("novice", "maiden", "beginner")  # plan test: these races don't count as handicaps


NOV_SWAP_MAX = 3.0                        # novice/maiden race with #1 at this or shorter -> back #2 + #3 (25 Nov)


def novice_race(r: dict) -> bool:
    nm = (r.get("name") or "").lower()
    return any(w in nm for w in NOT_HCAP)


def jumps_race(r: dict) -> bool:
    """Hurdle, chase or NH Flat (bumper). v6 (8 Dec) changes the novice/maiden rules for these only - flat races keep v5."""
    t = (r.get("race_type") or "").lower()
    return any(w in t for w in ("hurdle", "chase", "nh flat"))


def all_weather(r: dict) -> bool:
    """v5 (1 Dec): daytime all-weather races are not bet; the evening AW session is only bet if you switch it on for tonight.
    (v4 bet it by default: live 28 Nov +£3.89, 30 Nov -£58.02.)"""
    return "(AW)" in (r.get("course") or "")


AW_EVENING = "99:99"   # v7: all-weather is not bet at all - no meeting ever counts as an evening session
# v7-AW (9 Dec): all-weather is bet on PAPER ONLY (never live, in either mode): the model's #2 priced over 5.0 up to 8.0
# and #3 over 8.0 up to 20.0, at a flat £2 each, with the usual thin-market, drift and back/lay checks.
# (AW May-Dec at Betfair SP: #2 at 5-8 won 18.5% vs 16.6% implied, +8% on 713, up 7 of 8 months;
#  #3 above 8 won 12.2% vs 9.5%, +25% on 539, up 7 of 8 months. Chosen after looking - this is the test.)
AW_PAPER = {2: (5.0, 8.0), 3: (8.0, 20.0)}
AW_STAKE = 2.0
AW_STRATEGY = "v7-AW"
# 14 Dec: live turf bets only on these days; on the others the same picks go to the paper record instead.
# (Winter at Betfair SP, v7 rules: Sun-Thu -4.7% on 2,505 bets, Fri-Sat +6.8% on 1,406 - mostly Saturday, +12.4%.)
# Use ("Sat",) for Saturdays only, or all seven days to switch it off. Paper mode is not affected.
LIVE_DAYS = ("Fri", "Sat")
PAPER_DAY_STRATEGY = "v7-paperday"
AW_NOTE_MINS = 15      # the 🌙 heads-up comes this long before the evening session's first race (time to decide before its T-3.5 bet)
AW_MIN_TODAY = 3       # fewer AW races than this so far today -> the recommendation goes on the last 7 evenings instead


def aw_evening_start(races) -> datetime | None:
    """Start of the evening all-weather session: the first race of the first AW meeting that starts at AW_EVENING or later."""
    first: dict[str, datetime] = {}
    for r in races:
        if all_weather(r):
            t = datetime.fromisoformat(r["off_dt"])
            first[r["course"]] = min(first.get(r["course"], t), t)
    return min((t for t in first.values() if t.astimezone().strftime("%H:%M") >= AW_EVENING), default=None)


def evening_aw(r: dict, start: datetime | None) -> bool:
    """An all-weather race (any meeting) off at or after the evening session's start."""
    return bool(start) and all_weather(r) and datetime.fromisoformat(r["off_dt"]) >= start


def aw_flat_pl(r: dict) -> tuple[int, float, bool] | None:
    """What the v3 rules would have made on an AW race: £5/horse at the T-3 prices, commission on the net win.
    (horses backed, P/L, won). None until Betfair has the result."""
    rows, bf = r.get("top2") or [], r.get("bf_all") or {}
    r1 = next((h for h in rows if h["rank"] == 1), None)
    if not bf or not r1 or not r1.get("price"):
        return None
    ranks, _ = pick_ranks(r, r1["price"])
    rows = [dict(h) for h in rows]
    horse_checks([h for h in rows if h["rank"] in ranks])
    gross = []
    for h in rows:
        if h["rank"] in ranks and h.get("ok"):
            st = (bf.get(str(h["sel"])) or {}).get("status")
            gross.append(5 * (h["price"] - 1) if st == "WINNER" else 0.0 if st == "REMOVED" else -5.0)
    net = sum(gross)
    return len(gross), round(net - COMMISSION * max(net, 0), 2), any(g > 0 for g in gross)


def top_finish(r: dict, top: list[dict]) -> int | None:
    """Info only (never changes a bet): suggest a manual 'both #1 and #2 to finish top N' bet, tightest reliable N first.
    From the bot's races 20-26 Nov (finish positions vs the T-3 prices and model):
      top 4: 6-8 runners, both #1 and #2 priced 4.0 or less, not a chase              7/7
             or 6+ runners, both model top-3 chance 70%+, #3 priced 1.5x #2 or more, not a chase   5/6  -> 12/13 (92%)
      top 6: 6-7 runners, both model top-3 chance 60%+                                  16/19 (84%)
      top 7: 8-10 runners, same                                                         13/14 (93%)
      top 8: 11-13 runners, non-handicap                                                16/18 (89%)"""
    t = {x["rank"]: x for x in top}
    if 1 not in t or 2 not in t:
        return None
    n = r.get("runners") or 0
    m = min(t[1].get("p_top3") or 0, t[2].get("p_top3") or 0)
    p1, p2, p3 = t[1].get("price"), t[2].get("price"), (t.get(3) or {}).get("price")
    chase = "chase" in (r.get("race_type") or "").lower()
    nm = (r.get("name") or "").lower()
    if not chase and p1 and p2:
        if 6 <= n <= 8 and max(p1, p2) <= 4.0:
            return 4
        if n >= 6 and m >= 0.7 and p3 and p3 / p2 >= 1.5:
            return 4
    if 6 <= n <= 7 and m >= 0.6:
        return 6
    if 8 <= n <= 10 and m >= 0.6:
        return 7
    if 11 <= n <= 13 and "handicap" not in nm:
        return 8
    return None


TF_TOKEN_ENV = "TF_TELEGRAM_BOT_TOKEN"   # the 🎯 top-finish bot (send only)
TF_RESULT_GIVE_UP = 180                   # minutes after the off to stop waiting for finishing positions
TF_MENU = [["🎯 Today's picks", "📊 Summary"], ["⏯ On / off"]]


def ordinal(n) -> str:
    n = int(n)
    return f"{n}{'th' if 10 <= n % 100 <= 20 else {1: 'st', 2: 'nd', 3: 'rd'}.get(n % 10, 'th')}"


TOP_FINISH_HIT = {4: "12/13 (92%)", 6: "16/19 (84%)", 7: "13/14 (93%)", 8: "16/18 (89%)"}


def pick_ranks(r: dict, p1: float) -> tuple[tuple[int, ...], str]:
    """Which of the model's top 3 to back, given #1's price now (rules from 20-25 Nov results).
    #1 evens or shorter -> #2 alone. Novice/maiden race with #1 at 3.0 or under -> #2 + #3. Otherwise #1 + #2.
    v7 (8 Dec): novice/maiden race (flat or jumps) with #1 above 3.0 -> #1 alone.
    v7 (9 Dec): ANY race with #1 evens or shorter -> no bet (#2 behind an odds-on fav: -7% on 834 bets, May-Dec at BSP).
    v6 (8 Dec), novice/maiden JUMPS races only: #1 evens or shorter -> no bet; #1 over evens up to 3.0 -> #2 alone.
    (Live 17 Nov-8 Dec: #2 behind an odds-on novice jumps fav 31 bets, -38%; year: -8% on 254. #3 leg in novice jumps:
    year -27% on 240 bets. v6 vs v5: live +14 pts, year +58 pts at £1/horse.)"""
    if novice_race(r) and jumps_race(r):
        if p1 <= MIN_PRICE:
            return (), f"novice/maiden jumps race, #1 evens or shorter ({p1:.2f}) → no bet"
        if p1 <= NOV_SWAP_MAX:
            return (2,), f"novice/maiden jumps race, #1 {p1:.2f} (≤{NOV_SWAP_MAX:.1f}) → #2 alone"
    if novice_race(r) and p1 > NOV_SWAP_MAX:
        return (1,), f"novice/maiden race, #1 {p1:.2f} (above {NOV_SWAP_MAX:.1f}) → #1 alone"
    if p1 <= MIN_PRICE:
        return (), f"#1 evens or shorter ({p1:.2f}) → no bet"
    if novice_race(r) and p1 <= NOV_SWAP_MAX:
        return (2, 3), f"novice/maiden race, #1 {p1:.2f} (≤{NOV_SWAP_MAX:.1f}) → #2 + #3"
    return (1, 2), ""


def plan_race(r: dict) -> bool:
    """Plan test: a proper handicap (not a novice/maiden/beginners' handicap)."""
    nm = (r.get("name") or "").lower()
    return "handicap" in nm and not any(w in nm for w in NOT_HCAP)
RACES_CSV = "races.csv"                   # one row per race, written when its result comes in
STRATEGY_LOG = "strategy_log.csv"         # one row per race: which strategy version decided it, and its P/L
# Strategy version. Bump STRATEGY (and add a CHANGELOG.md entry) whenever the betting rules change.
# P/L always carries on across a change; this tag says which rules each race was decided on.
STRATEGIES = {"v1": "Top-2 (17 Nov): #1 + #2, skip if #1 evens or shorter",
              "v2": "Top-2 (25 Nov): #2 alone if #1 evens or shorter; novice/maiden with #1 ≤3.0 → #2 + #3",
              "v3": "v2 rules, but no bets on all-weather (AW) races (26 Nov)",
              "v3+AW": "v3 rules on an all-weather race, bet because you switched all-weather on (🌙) for the day",
              "v4": "v3 rules, plus the evening all-weather session is bet automatically (daytime AW still not bet) (27 Nov)",
              "v5": "v4 rules, but the evening all-weather session is OFF by default - you switch it on for tonight from the 🌙 heads-up (1 Dec)",
              "v6": "v5 rules, but novice/maiden jumps races: #1 evens or shorter → no bet; #1 up to 3.0 → #2 alone (8 Dec)",
              "v7": "v6 rules, but no all-weather bets; novice/maiden with #1 over 3.0 → #1 alone; #1 evens or shorter → no bet (8-9 Dec)",
              "v7-paperday": "v7 picks on a non-live day (Sun-Thu): paper record only, no live bet (14 Dec)",
              "v7-AW": "all-weather, PAPER ONLY: #2 priced over 5.0 up to 8.0, #3 over 8.0 up to 20.0, flat £2 each (9 Dec)"}
STRATEGY = "v7"
V2_FROM = "2026-11-25T14:45"               # v2 went live mid-afternoon; races decided before that were v1


def strategy_of(r: dict) -> str:
    """Strategy version a race was decided on (races from before the tag existed are dated by decision time)."""
    return r.get("strategy") or ("v2" if (r.get("decision_at") or "") >= V2_FROM else "v1")
RESULT_WAIT = 25                          # send the result message without positions if none 25 min after the off


def load_settings() -> dict:
    try:
        return {**DEFAULTS, **json.loads(SETTINGS.read_text())}
    except (OSError, ValueError):
        return dict(DEFAULTS)


def save_settings(s: dict) -> None:
    BOT_DIR.mkdir(parents=True, exist_ok=True)
    SETTINGS.write_text(json.dumps(s, indent=1))


def log(msg: str) -> None:
    BOT_DIR.mkdir(parents=True, exist_ok=True)
    line = f"{datetime.now():%Y-%m-%d %H:%M:%S}  {msg}"
    print(line, flush=True)
    with open(BOT_DIR / "bot.log", "a") as f:
        f.write(line + "\n")


def gbp(x: float, sign: bool = True) -> str:
    if not sign:
        return f"£{x:,.2f}"
    return f"{'+' if x >= 0 else '−'}£{abs(x):,.2f}"


def esc(s) -> str:
    return html.escape(str(s or ""))


def ladder_level(balance: float, level: int = 0) -> int:
    """Band index for this balance, starting from the current band: up when the next step-up is reached,
    down only once the balance falls below the current band's drop-back level."""
    lvl = max(0, min(int(level or 0), len(LADDER) - 1))
    while lvl + 1 < len(LADDER) and balance >= LADDER[lvl + 1][0]:
        lvl += 1
    while lvl > 0 and balance < LADDER[lvl][1]:
        lvl -= 1
    return lvl


def ladder_stake(balance: float, level: int = 0) -> float:
    return float(LADDER[ladder_level(balance, level)][2])


def top2_filter(rows: list[dict], matched: float | None = None) -> tuple[str | None, list[dict]]:
    """Top-2 rules. rows = model #1 and #2 with price (now), base (T-10), lay (optional).
    -> (reason the whole race is skipped or None, rows each with ok/why)."""
    if not rows or not rows[0].get("price"):
        return "no Betfair price for #1", rows
    if rows[0]["price"] <= MIN_PRICE:
        return f"#1 {rows[0]['horse']} is evens or shorter ({rows[0]['price']:.2f})", rows
    if matched is not None and matched < MIN_MATCHED:
        return f"thin market (£{matched:,.0f} matched)", rows
    return None, horse_checks(rows)


def horse_checks(rows: list[dict]) -> list[dict]:
    """Per-horse filters (sets ok/why on each row): evens or shorter, over 8, drifted, back/lay gap."""
    for h in rows:
        p, base = h.get("price"), h.get("base")
        why = ""
        if not p:
            why = "no price"
        elif p <= MIN_PRICE:
            why = f"evens or shorter ({p:.2f})"
        elif p > MAX_PRICE:
            why = f"over {MAX_PRICE:.0f} ({p:.2f})"
        elif base and p / base - 1 > MAX_DRIFT:
            why = f"drifted {p / base - 1:+.0%} since T-10 ({base:.2f} → {p:.2f})"
        elif h.get("lay") and bf_trade.ticks_between(p, h["lay"]) > MAX_SPREAD:
            why = f"back/lay gap {bf_trade.ticks_between(p, h['lay'])} ticks"
        h["ok"], h["why"] = not why, why
    return rows


def split_call(rows: list[dict]) -> dict | None:
    """Split test. Model #1 within SPLIT_GAP of #2 on win chance = close call -> back #1.
    #1 clearly ahead -> the market usually agrees and prices it short, so back #2 instead."""
    r1 = next((x for x in rows if x.get("rank") == 1), None)
    r2 = next((x for x in rows if x.get("rank") == 2), None)
    if not r1 or not r2 or r1.get("p_win") is None or r2.get("p_win") is None:
        return None
    close = r1["p_win"] - r2["p_win"] < SPLIT_GAP
    return dict(close=close, rank=1 if close else 2, p1=r1["p_win"], p2=r2["p_win"])


def soft_going(g) -> bool:
    """Soft or Heavy (as in the history analysis: Good to Soft / Yielding / AW Standard don't count)."""
    g = (g or "").lower()
    if "standard" in g:
        return False
    if "heavy" in g:
        return True
    if "good to soft" in g or "yielding" in g:
        return False
    return "soft" in g


def pos_txt(p) -> str:
    p = str(p or "").strip()
    if not p:
        return "?"
    if p.isdigit():
        n = int(p)
        suf = "th" if 10 <= n % 100 <= 20 else {1: "st", 2: "nd", 3: "rd"}.get(n % 10, "th")
        return {1: "🥇 1st", 2: "🥈 2nd", 3: "🥉 3rd"}.get(n, f"{n}{suf}")
    return {"PU": "pulled up", "F": "fell", "UR": "unseated", "BD": "brought down", "RO": "ran out",
            "RR": "refused", "SU": "slipped up", "DSQ": "disqualified"}.get(p.upper(), p)


def move_txt(base, now) -> str:
    """T-10 → now with an arrow: ↓ shortened (money coming), ↑ drifted (money leaving)."""
    if not base or not now:
        return f"now {now:.2f}" if now else "no price"
    m = now / base - 1
    arrow = "↓" if m < -0.005 else ("↑" if m > 0.005 else "→")
    return f"{base:.2f} → {now:.2f} {arrow}{abs(m):.0%}"


# ─── the bot ────────────────────────────────────────────────────────────────

class Bot:
    def __init__(self):
        self.tg = Telegram()
        # 🎯 separate send-only bot for the top-finish selections (never reads messages, never affects betting)
        self.tf_tg = Telegram(token_env=TF_TOKEN_ENV) if os.environ.get(TF_TOKEN_ENV) else None
        self.settings = load_settings()
        self.day: dict = {}
        self.markets: list[dict] = []
        self.last_poll = self.last_settle = self.last_keepalive = 0.0
        self.pick_cache: tuple[float, dict] = (0.0, {})
        self.warned: set[str] = set()
        self.prepared: str | None = None

    # ── persistence ──
    @property
    def day_file(self):
        return BOT_DIR / "days" / f"{self.day['date']}.json"

    def save(self) -> None:
        self.day_file.parent.mkdir(parents=True, exist_ok=True)
        self.day_file.write_text(json.dumps(self.day, indent=1, default=str))

    def load_day(self, d: str) -> dict:
        f = BOT_DIR / "days" / f"{d}.json"
        try:
            return json.loads(f.read_text())
        except (OSError, ValueError):
            return {"date": d, "morning_sent": False, "summary_sent": False, "races": {}}

    def all_days(self, n: int | None = None) -> list[dict]:
        files = sorted((BOT_DIR / "days").glob("*.json"))
        return [json.loads(f.read_text()) for f in (files[-n:] if n else files)]

    # ── money ──
    @property
    def mode(self) -> str:
        return self.settings["mode"]

    @property
    def stake(self) -> float:
        """Current stake per horse: the ladder, or your lower cap for this session."""
        st, cap = self.normal_stake(), self.stake_cap()
        return min(st, cap) if cap else st

    # Paper and live are kept completely apart: live = bets placed on Betfair (r["bets"] in live mode, sized from the
    # real Betfair wallet, band in settings "live_tier"); paper = its own £50-a-day bank (bank.json), bets every race
    # in both modes - in r["bets"] while in paper mode, in r["paper"] while live - and is never shown or used in live.
    # v7-AW (9 Dec): turf races no longer get a paper record while live; all-weather races are paper only in both
    # modes (always in r["paper"]), so while live the paper balance holds only the all-weather test.
    def equity(self, mode: str | None = None) -> float:
        """Money the ladder is sized from. Live: Betfair available + Betfair's own exposure (stakes on open bets) -
        straight from Betfair, so a race Betfair has paid out but the bot hasn't settled yet can't be counted twice.
        Paper: bank balance + paper stakes on races not settled yet."""
        if (mode or self.mode) == "live":
            a = bf_trade.account()
            return a["available"] + a["exposure"]
        return self.paper_balance() + self.at_risk("paper")

    def tier_level(self, mode: str | None = None) -> int:
        """Current stake band - remembered so the step-up / drop-back gap works (paper: bank.json, live: settings)."""
        return int((self.bank().get("tier") if (mode or self.mode) == "paper" else self.settings.get("live_tier")) or 0)

    def save_tier(self, lvl: int, mode: str | None = None) -> None:
        mode = mode or self.mode
        if lvl == self.tier_level(mode):
            return
        log(f"{mode} stake band now £{LADDER[lvl][2]}/horse")
        if mode == "paper":
            bk = self.bank()
            bk["tier"] = lvl
            self.save_bank(bk)
        else:
            self.settings["live_tier"] = lvl
            save_settings(self.settings)

    def ledger(self, r: dict, mode: str | None = None) -> tuple[list[dict], dict | None]:
        """(bets, result) of one race for one mode - live and paper never share."""
        mode = mode or self.mode
        bets = [b for b in r.get("bets") or [] if b.get("mode") == mode]
        res = r.get("result") if (r.get("result") or {}).get("mode") == mode else None
        if mode == "paper" and not bets:
            p = r.get("paper") or {}
            return list(p.get("bets") or []), p.get("result")
        return bets, res

    def start_of(self, mode: str | None = None) -> float | None:
        """Today's starting balance for one mode (each mode keeps its own - switching never moves the other)."""
        return (self.day.get("start") or {}).get(mode or self.mode)

    def set_start(self, mode: str, value: float, force: bool = False) -> None:
        st = self.day.setdefault("start", {})
        if force or st.get(mode) is None:
            st[mode] = round(value, 2)

    # ── your manual overrides: only for the session they're set in. Back to normal every morning and on every
    #    switch between paper and live. The stake can only be capped lower than the ladder, never raised.
    def overrides(self) -> dict:
        ov = self.settings.get("override") or {}
        if ov.get("mode") != self.mode or ov.get("day") != date.today().isoformat():
            return {}
        return ov

    def set_override(self, **kw) -> None:
        ov = dict(self.overrides(), mode=self.mode, day=date.today().isoformat(), **kw)
        self.settings["override"] = ov
        save_settings(self.settings)

    def clear_overrides(self, why: str) -> None:
        if self.settings.pop("override", None):
            log(f"overrides back to normal ({why})")
        save_settings(self.settings)

    def stake_cap(self) -> float | None:
        return self.overrides().get("cap")

    def stop_on(self) -> bool:
        return not self.overrides().get("stop_off")

    def normal_stake(self) -> float:
        """The ladder stake for the mode in use, before your cap."""
        try:
            return ladder_stake(self.equity(), self.tier_level())
        except Exception:
            return float(LADDER[self.tier_level()][2])

    def bets_today(self, mode: str | None = None) -> list[dict]:
        mode = mode or self.mode
        return [b for r in self.day.get("races", {}).values() for b in self.ledger(r, mode)[0] if b.get("matched", 0) > 0]

    def realised_today(self, mode: str | None = None) -> float:
        return sum(res["pl"] for r in self.day.get("races", {}).values() if (res := self.ledger(r, mode)[1]))

    def at_risk(self, mode: str | None = None) -> float:
        """Stakes on races not settled yet (for this mode only)."""
        total = 0.0
        for r in self.day.get("races", {}).values():
            bets, res = self.ledger(r, mode)
            if res is None:
                total += sum(b.get("matched", 0) + b.get("unmatched", 0) for b in bets)
        return total

    def bank(self) -> dict:
        """Paper bank: balance (cash not on a bet) and deposited (everything ever put in, incl. top-ups)."""
        try:
            return json.loads(BANK.read_text())
        except (OSError, ValueError):
            b = {"balance": START_BANK, "deposited": START_BANK, "created": datetime.now().isoformat(timespec="seconds")}
            self.save_bank(b)
            return b

    def save_bank(self, b: dict) -> None:
        BOT_DIR.mkdir(parents=True, exist_ok=True)
        BANK.write_text(json.dumps(b, indent=1))

    def paper_balance(self) -> float:
        return float(self.bank()["balance"])

    def balance(self) -> float:
        return bf_trade.funds() if self.mode == "live" else self.paper_balance()

    def real_account(self) -> dict | None:
        """The real Betfair wallet (shown in every mode). None if Betfair can't be reached."""
        try:
            return bf_trade.account()
        except Exception as e:
            log(f"betfair balance unavailable: {e}")
            return None

    def day_stop_level(self) -> float | None:
        start = self.start_of("live")
        return round(start * DAY_STOP, 2) if start else None

    def can_bet(self) -> tuple[bool, str, float | None]:
        """Checked before every race's bets: running, balance readable, daily stop. -> (ok, why, balance)."""
        if not self.settings["running"]:
            return False, "bot paused", None
        try:
            bal = self.balance()
        except Exception as e:
            return False, f"couldn't read balance ({type(e).__name__})", None
        stop = self.day_stop_level() if self.mode == "live" and self.stop_on() else None  # live only, unless you turned it off
        if stop and self.realised_today("live") - self.at_risk("live") <= -stop:
            return False, f"daily stop - down {gbp(stop, False)} today ({DAY_STOP:.0%} of today's start)", bal
        return True, "", bal

    def tier_text(self, bal: float) -> str:
        lvl = ladder_level(bal, self.tier_level())
        st = LADDER[lvl][2]
        up = (f" · £{LADDER[lvl + 1][2]} at £{LADDER[lvl + 1][0]:,} ({gbp(LADDER[lvl + 1][0] - bal, False)} to go)"
              if lvl + 1 < len(LADDER) else " · top band")
        down = f" · back to £{LADDER[lvl - 1][2]} below £{LADDER[lvl][1]:,}" if lvl else ""
        return f"Stake £{st}/horse{up}{down}"

    def ladder_text(self) -> str:
        return "\n".join(f"£{s}/horse: " + ("to start" if not up else f"from £{up:,} · back down below £{dn:,}")
                         for up, dn, s in LADDER)

    # ── day setup ──
    def prepare_day(self) -> None:
        today = date.today().isoformat()
        self.day = self.load_day(today)
        log(f"preparing {today}")
        bk = self.bank()
        if bk.get("day") != today:  # paper starts every day on £50, stake band back to the bottom
            log(f"paper balance reset to {START_BANK} for {today} (was {bk.get('balance')}, put in {bk.get('deposited')})")
            self.save_bank({"balance": START_BANK, "deposited": START_BANK, "tier": 0, "day": today,
                            "created": datetime.now().isoformat(timespec="seconds")})
        self.set_start("paper", START_BANK)
        self.mirror_plan(today)
        if (self.settings.get("override") or {}).get("day") != today:  # a restart mid-day keeps today's overrides
            self.clear_overrides("new day")
        if self.mode == "live" and self.start_of("live") is None:
            try:
                self.set_start("live", self.equity("live"))
            except Exception as e:
                log(f"couldn't read the start balance: {e}")
        pipeline.update_results(log=lambda m: None)
        if pipeline.predictions_stale():
            log("rebuilding predictions")
            pipeline.rebuild(log=lambda m: None)
        cards = live.fetch_cards("today", archive=True)
        betfair.attach(cards, betfair.fetch_prices())
        try:
            self.markets = bf_trade.day_markets()
        except Exception as e:
            self.markets = []
            log(f"betfair markets failed: {e}")
        state = pipeline.load_live_state()
        for card in cards:
            rid = card["race_id"]
            if rid in self.day["races"]:  # races made before a restart: fill in race details added later
                old = self.day["races"][rid]
                for k, ck in (("going", "going"), ("race_type", "type"), ("race_class", "race_class")):
                    if not old.get(k):
                        old[k] = card.get(ck) or ""
                continue
            if card.get("is_abandoned"):
                continue
            mins = live.minutes_to_off(card)
            if mins is None or mins <= 0:
                continue
            self.day["races"][rid] = self.new_race(card, horses.build_entry(card, None, state))
        self.save()
        if not self.day["morning_sent"]:
            self.send(self.morning_text(), keyboard=MENU)
            self.day["morning_sent"] = True
            self.save()

    def new_race(self, card: dict, entry: dict) -> dict:
        r = dict(race_id=card["race_id"], off_dt=card["off_dt"], time=fmt_time(entry["meta"]),
                 course=card.get("course", ""), name=card.get("race_name", ""), state="pending", reason="",
                 going=card.get("going") or "", race_type=card.get("type") or "", race_class=card.get("race_class") or "",
                 bets=[], result=None, baseline=None, price=None, removed=None, decision=None, final=False)
        self.set_pick(r, entry)
        m = bf_trade.match_market(card, self.markets)
        r["market_id"] = m["market_id"] if m else None
        r["sel"] = m["runners"].get(betfair.norm(r["pick"])) if m and r["pick"] else None
        pm = bf_trade.match_market(card, self.markets, "PLACE")
        r["place_market_id"] = pm["market_id"] if pm else None
        r["first_pick"] = r["pick"]
        self.snap(r, entry, "morning")
        return r

    def snap(self, r: dict, entry: dict, stage: str, b: dict | None = None) -> None:
        """Record the model's top 3 at this moment, with Betfair prices (T-10 and now) when we have them."""
        try:
            pred = entry["pred"].dropna(subset=["p_top3"]).sort_values("rank").head(3)
        except Exception:
            return
        m = next((m for m in self.markets if m["market_id"] == r.get("market_id")), None)
        guide = {x.get("horse_id"): (x.get("bfx") or {}).get("win") or (x.get("b365") or {}).get("win")
                 for x in entry["meta"].get("runners") or []}
        rows = []
        for _, x in pred.iterrows():
            sel = m["runners"].get(betfair.norm(x.horse)) if m else None
            run = ((b or {}).get("runners") or {}).get(sel) or {}
            rows.append(dict(rank=int(x["rank"]), horse=str(x.horse), horse_id=x.horse_id, sel=sel,
                             p_top3=round(float(x.p_top3), 3), p_win=round(float(x.p_win), 3),
                             base=(r.get("base_all") or {}).get(str(sel)), price=run.get("back") or None,
                             guide=guide.get(x.horse_id)))
        r.setdefault("snaps", {})[stage] = dict(at=datetime.now().isoformat(timespec="seconds"), top=rows)

    def set_pick(self, r: dict, entry: dict) -> None:
        pred = entry["pred"]
        s1 = picks(pred)[0]
        v = verdict(pred)
        raw = next((x for x in entry["meta"].get("runners") or [] if s1 is not None and x.get("horse_id") == s1.horse_id), {})
        r.update(pick=str(s1.horse) if s1 is not None else None, horse_id=s1.horse_id if s1 is not None else None,
                 p_top3=float(s1.p_top3) if s1 is not None else None, rating=" ".join(f"{v.stars} {v.label}".split()),
                 playable=bool(v.playable), runners=len(pred),
                 guide=(raw.get("bfx") or {}).get("win") or (raw.get("b365") or {}).get("win"))

    def fresh_entries(self) -> dict:
        """Re-predict every race on current cards + Betfair non-runners (cached for a minute)."""
        if time.time() - self.pick_cache[0] < 60:
            return self.pick_cache[1]
        cards = live.fetch_cards("today", archive=False)
        betfair.attach(cards, betfair.fetch_prices())
        state = pipeline.load_live_state()
        out = {c["race_id"]: (c, horses.build_entry(c, None, state)) for c in cards}
        self.pick_cache = (time.time(), out)
        return out

    # ── race lifecycle ──
    def tick(self) -> None:
        races = self.day.get("races", {})
        for r in races.values():
            if r["state"] == "pending" and (live.minutes_to_off(r) or 0) <= T_CHECK:
                self.pre_check(r)
        watching = [r for r in races.values() if r["state"] == "watching"]
        if watching:
            bk = bf_trade.books([r["market_id"] for r in watching])
            for r in watching:
                self.watch(r, bk.get(r["market_id"]))
        if time.time() - self.last_settle > 60:
            self.last_settle = time.time()
            self.settle_all(races.values())
            self.results_step(races.values())
        try:
            self.aw_check()
        except Exception as e:
            log(f"all-weather recommendation failed: {type(e).__name__}: {e}")
        try:
            self.tf_results()
        except Exception as e:
            log(f"top-finish results failed: {type(e).__name__}: {e}")
        last_off = max((datetime.fromisoformat(r["off_dt"]) for r in races.values()), default=None)
        all_in = races and all(r["state"] in ("skipped", "settled") for r in races.values())
        overdue = last_off is not None and (datetime.now(last_off.tzinfo) - last_off) > timedelta(hours=2)
        if races and (all_in or overdue) and not self.day["summary_sent"]:  # all results in (or 2h after the last race)
            self.send(self.summary_text(final=True))
            try:
                self.send(self.plan_day_text())
            except Exception as e:
                log(f"plan test message failed: {e}")
            self.day["summary_sent"] = True
        self.save()

    def skip(self, r: dict, reason: str) -> None:
        r["state"], r["reason"] = ("off" if r["bets"] else "skipped"), reason
        log(f"{r['time']} {r['course']}: {reason}")
        if (live.minutes_to_off(r) or 0) > 0:  # skipped before the decision: the 🎯 bot still gets its "skip"
            self.tf_decision(r, None)

    # ── 🎯 top-finish bot: one message per race (selections or "skip"), then a result for each selection ──
    def tf_send(self, text: str) -> bool:
        if not self.tf_tg:
            return False
        try:
            self.tf_tg.send(text)
            return True
        except Exception as e:
            log(f"top-finish bot send failed: {type(e).__name__}: {e}")
            return False

    def tf_on(self) -> bool:
        return self.settings.get("tf_on", True)

    def tf_decision(self, r: dict, pk: dict | None, top: list[dict] | None = None) -> None:
        """One message per race: the two horses with their Top-N position, or "skip"."""
        if r.get("tf_sent") or not self.tf_tg or not self.tf_on():
            return
        head = f"{r['time']} {esc(r['course'])}"
        if not pk:
            text = f"{head} · skip"
        else:
            t = {x["rank"]: x for x in top or []}
            r["tf_pick"] = pk
            r["tf_pair"] = [dict(horse=t[i]["horse"], horse_id=t[i].get("horse_id"), n=n, odds=o)
                            for i, n, o in ((1, pk["a"], pk["odds1"]), (2, pk["b"], pk["odds2"]))]
            text = "\n".join([f"🎯 <b>{head}</b>", ""]
                             + [f"<b>{esc(h['horse'])}</b>\nno higher than 1st · no lower than {ordinal(h['n'])} · bet365 ~{h['odds']:.2f}"
                                for h in r["tf_pair"]]
                             + ["", f"Both land: {pk['chance']:.0%} · double ~{pk['double']:.2f}"])
        r["tf_sent"] = self.tf_send(text)

    def tf_record(self) -> tuple[int, int]:
        won = lost = 0
        days = [d for d in self.all_days(30) if d.get("date") != self.day.get("date")] + [self.day]
        for d in days:
            for x in d.get("races", {}).values():
                if x.get("tf_result_sent") and x.get("tf_hit") is not None:
                    won += bool(x["tf_hit"]); lost += not x["tf_hit"]
        return won, won + lost

    @staticmethod
    def tf_latest_top(r: dict) -> list[dict]:
        """The freshest top 3 we have (T-3, else T-15, else the morning), with a guide price where Betfair's isn't in yet."""
        for stage in ("t3", "t15", "morning"):
            top = ((r.get("snaps") or {}).get(stage) or {}).get("top")
            if top:
                return [dict(x, price=x.get("price") or x.get("guide")) for x in top]
        return []

    def tf_pair_txt(self, r: dict) -> str:
        return " + ".join(f"{esc(h['horse'])} (top {h['n']})" for h in r.get("tf_pair") or [])

    def tf_preview(self) -> list[str]:
        """Races still to come that look like picks on Betfair's prices right now (re-checked at T-3)."""
        races = [r for r in sorted(self.day.get("races", {}).values(), key=lambda r: r["off_dt"])
                 if r["state"] in ("pending", "watching") and not r.get("bet_done") and not r.get("tf_sent")]
        try:
            self.markets = self.markets or bf_trade.day_markets()
        except Exception as e:
            log(f"top-finish preview: markets failed: {e}")
            return ["(Betfair prices unavailable right now)"]
        mk = {}
        for r in races:
            m = next((m for m in self.markets if m["market_id"] == r.get("market_id")), None)
            if not m:
                off = datetime.fromisoformat(r["off_dt"]).astimezone(timezone.utc).strftime("%Y-%m-%dT%H:%M")
                course = (r.get("course") or "").split(" (")[0].lower()
                m = next((m for m in self.markets if m.get("type", "WIN") == "WIN" and m["off"] == off
                          and course and course in (m.get("venue") or "").lower()), None)
            if m:
                mk[r["race_id"]] = m
        try:
            books = bf_trade.books(list({m["market_id"] for m in mk.values()}))
        except Exception as e:
            log(f"top-finish preview: prices failed: {e}")
            return ["(Betfair prices unavailable right now)"]
        out = []
        for r in races:
            m = mk.get(r["race_id"])
            b = books.get(m["market_id"]) if m else None
            top = self.tf_latest_top(r)
            t = {x["rank"]: x for x in top}
            if not b or 1 not in t or 2 not in t:
                continue
            sel = lambda x: x.get("sel") or m["runners"].get(betfair.norm(x["horse"]))
            px = {str(s_): v["back"] for s_, v in b["runners"].items() if v.get("status") == "ACTIVE" and v.get("back")}
            pk = tfm.pick(px, sel(t[1]), sel(t[2]), r.get("race_type") or "", tuple(sel(x) for x in top))
            if pk:
                out.append(f"{r['time']} {esc(r['course'])} · {esc(t[1]['horse'])} (top {pk['a']}) + {esc(t[2]['horse'])} "
                           f"(top {pk['b']}) · {pk['chance']:.0%}")
        return out

    def tf_today_text(self) -> str:
        races = sorted(self.day.get("races", {}).values(), key=lambda r: r["off_dt"])
        lines = [f"🎯 <b>Today's picks · {datetime.now():%a %d %b}</b>" + ("" if self.tf_on() else " · ⏸ OFF")]
        sent = [r for r in races if r.get("tf_pair")]
        if sent:
            lines += ["", "<b>Sent</b>"]
            for r in sent:
                st = {True: "✅", False: "❌"}.get(r.get("tf_hit"), "➖" if r.get("tf_result_sent") else "⏱")
                lines.append(f"{st} {r['time']} {esc(r['course'])} · {self.tf_pair_txt(r)}")
        to_come = self.tf_preview()
        lines += ["", "<b>Likely still to come</b> (on Betfair's prices now)"] + (to_come or ["none"])
        lines += ["", "Each race is confirmed or skipped about 3 minutes before the off - horses and positions can change."]
        return "\n".join(lines)

    def tf_summary_text(self) -> str:
        races = sorted(self.day.get("races", {}).values(), key=lambda r: r["off_dt"])
        done = [r for r in races if r.get("tf_pair") and r.get("tf_result_sent")]
        w = sum(r.get("tf_hit") is True for r in done); l = sum(r.get("tf_hit") is False for r in done)
        lines = [f"📊 <b>Top-finish summary · {datetime.now():%a %d %b}</b>", "",
                 f"Today: <b>{w}/{w + l}</b> landed" + (f" · {len(done) - w - l} void" if len(done) - w - l else "")]
        for r in done:
            st = {True: "✅", False: "❌"}.get(r.get("tf_hit"), "➖")
            lines.append(f"{st} {r['time']} {esc(r['course'])} · {self.tf_pair_txt(r)}")
        running = [r for r in races if r.get("tf_pair") and not r.get("tf_result_sent")]
        if running:
            lines.append(f"⏱ {len(running)} waiting for a result")
        won, n = self.tf_record()
        lines += ["", f"All time: <b>{won}/{n}</b>"]
        return "\n".join(lines)

    def tf_handle(self, u: dict) -> None:
        if "data" in u:
            self.tf_tg.answer(u["callback_id"])
            if u["data"] in ("tf:on", "tf:off"):
                self.settings["tf_on"] = u["data"] == "tf:on"
                save_settings(self.settings)
                log(f"top-finish notifications turned {'ON' if self.tf_on() else 'OFF'} by you")
                return self.tf_tg.send(f"🎯 Top-finish notifications <b>{'ON' if self.tf_on() else 'OFF'}</b>", keyboard=TF_MENU)
            return
        t = (u.get("text") or "").lower()
        if "pick" in t:
            self.tf_tg.send(self.tf_today_text(), keyboard=TF_MENU)
        elif "summary" in t:
            self.tf_tg.send(self.tf_summary_text(), keyboard=TF_MENU)
        elif "on / off" in t or "⏯" in t:
            on = self.tf_on()
            self.tf_tg.send(f"⏯ Top-finish notifications are <b>{'ON' if on else 'OFF'}</b>",
                            inline=[[("⏸ Turn off", "tf:off")] if on else [("▶️ Turn on", "tf:on")]])
        else:
            self.tf_tg.send("🎯 Top-finish picks. Use the buttons below.", keyboard=TF_MENU)

    def tf_results(self) -> None:
        for r in sorted(self.day.get("races", {}).values(), key=lambda r: r["off_dt"]):
            if not (r.get("tf_sent") and r.get("tf_pair")) or r.get("tf_result_sent") or not self.tf_on():
                continue
            fin = r.get("finish") or []
            if not fin:
                if -(live.minutes_to_off(r) or 0) > TF_RESULT_GIVE_UP:
                    r["tf_result_sent"] = True
                    self.tf_send(f"{r['time']} {esc(r['course'])} · no result available")
                continue
            lines, ok, void = [], True, False
            for h in r["tf_pair"]:
                k = h.get("n") or r.get("top_finish") or 0
                f = next((x for x in fin if h.get("horse_id") and x.get("horse_id") == h["horse_id"]), None) or \
                    next((x for x in fin if (x.get("horse") or "").split(" (")[0] == h["horse"].split(" (")[0]), None)
                pos = (f or {}).get("pos") or ""
                if f is None:
                    void = True
                    lines.append(f"➖ {esc(h['horse'])} · non-runner")
                elif pos.isdigit():
                    hit = int(pos) <= k
                    ok &= hit
                    lines.append(f"{'✓' if hit else '✗'} {esc(h['horse'])} · {ordinal(pos)} (needed top {k})")
                else:
                    ok = False
                    lines.append(f"✗ {esc(h['horse'])} · didn't finish (needed top {k})")
            r["tf_hit"] = None if void else ok
            r["tf_result_sent"] = True
            won, n = self.tf_record()
            icon, word = ("➖", "void") if void else ("✅", "WON") if ok else ("❌", "LOST")
            self.tf_send("\n".join([f"{icon} <b>{r['time']} {esc(r['course'])} · {word}</b>", *lines, "",
                                     f"Record: {won}/{n}"]))

    def pre_check(self, r: dict) -> None:
        if (live.minutes_to_off(r) or 0) <= T_FINAL:
            return self.skip(r, "bot wasn't running in time")
        try:
            card, entry = self.fresh_entries().get(r["race_id"], (None, None))
        except Exception as e:
            log(f"refresh failed: {e}")
            return
        if card is None:
            return self.skip(r, "race no longer on the cards")
        old, old_sel = r["pick"], r.get("sel")
        self.set_pick(r, entry)
        if not self.markets or not r.get("market_id"):
            self.markets = self.markets or bf_trade.day_markets()
            m = bf_trade.match_market(card, self.markets)
            r["market_id"] = m["market_id"] if m else None
        if not r.get("place_market_id"):
            pm = bf_trade.match_market(card, self.markets, "PLACE")
            r["place_market_id"] = pm["market_id"] if pm else None
        m = next((m for m in self.markets if m["market_id"] == r["market_id"]), None)
        r["sel"] = m["runners"].get(betfair.norm(r["pick"])) if m and r["pick"] else None
        if old and r["pick"] != old:
            self.pick_changed(r, old, old_sel or (m["runners"].get(betfair.norm(old)) if m else None), "T-15")
        self.snap(r, entry, "t15")
        if not r["pick"]:
            return self.skip(r, "no pick")
        if not r["market_id"] or not r["sel"]:
            return self.skip(r, "couldn't find it on Betfair")
        r["state"] = "watching"
        log(f"{r['time']} {r['course']}: watching {r['pick']}")

    def watch(self, r: dict, b: dict | None) -> None:
        mins = live.minutes_to_off(r) or 0
        if b is None:
            return
        if b["inplay"] or b["status"] == "CLOSED" or mins < -LATE_MAX:
            return self.go_off(r)
        if b["status"] != "OPEN":  # SUSPENDED before the off (non-runner, reduction...) - wait, don't give up
            if not r.get("suspended"):
                r["suspended"] = True
                log(f"{r['time']} {r['course']}: market suspended {mins:.1f} min before the off - waiting")
            return
        for x in r["bets"]:  # a backed horse withdrawn -> that bet is void
            if (b["runners"].get(x.get("sel")) or {}).get("status") == "REMOVED" and not x.get("void"):
                x["void"] = True
                self.note(r, f"{x.get('horse')} withdrawn - that bet is void")
        if r["removed"] is not None and b["removed"] > r["removed"] and r.get("base_all"):
            r["base_all"] = {str(k): v["back"] for k, v in b["runners"].items() if v.get("back")}
            self.note(r, "non-runner withdrawn - T-10 prices re-taken")
        r["removed"] = b["removed"]
        run = b["runners"].get(r["sel"]) or {}
        r["price"] = run.get("back")
        # T-10: record every runner's price
        if not r.get("base_all") and mins <= T_BASE:
            r["base_all"] = {str(k): v["back"] for k, v in b["runners"].items() if v.get("back")}
            r["t10_at"] = datetime.now().isoformat(timespec="seconds")
            r["baseline"] = r["price"]
            log(f"{r['time']} {r['course']}: T-10 prices taken")
        # the bets: T-3.5 to T-1.5 (later if the market was suspended) on the model's #1 and #2 right now
        if not r.get("bet_done") and mins <= T_BET:
            r["bet_done"] = True
            if mins < T_BET_END and not r.get("suspended"):
                r["decision"] = r.get("decision") or "missed the betting window"
                self.decision_msg(r, mins)
            else:
                r["px_t3"] = {str(s_): v["back"] for s_, v in b["runners"].items() if v.get("status") == "ACTIVE" and v.get("back")}
                self.recheck_pick(r, b)
                self.decide_top2(r, b, mins)
                self.place_test(r)
                r["decision_at"] = datetime.now().isoformat(timespec="seconds")
                r["decision_mins"] = round(mins, 1)
                self.decision_msg(r, mins)
        # final minute: unmatched -> Betfair SP with a 2.02 minimum (live only)
        if mins <= T_FINAL and not r["final"]:
            r["final"] = True
            if self.mode == "live":
                self.final_minute(r)

    def decide_top2(self, r: dict, b: dict, mins: float) -> None:
        """Top-2: back two of the model's top 3 with equal stakes (#1 + #2 normally; see pick_ranks), after the filters."""
        top = sorted((x for x in self.top_rows(r) if x["rank"] in (1, 2, 3)), key=lambda x: x["rank"])[:3]
        rows = []
        for x in top:
            run = b["runners"].get(x.get("sel")) or {}
            rows.append(dict(rank=x["rank"], horse=x["horse"], sel=x.get("sel"), price=run.get("back"),
                             size=run.get("back_size"), lay=run.get("lay"),
                             base=(r.get("base_all") or {}).get(str(x.get("sel")))))
        r["top2"] = rows
        r["strategy"] = STRATEGY
        r1 = next((h for h in rows if h["rank"] == 1), None)
        if not r1 or not r1.get("price"):
            r["decision"] = "no bet - no Betfair price for #1"
            return
        if all_weather(r):
            self.decide_aw(r, rows, b, mins)  # v7-AW: paper only, never live
            return
        if b["matched"] is not None and b["matched"] < MIN_MATCHED:
            r["decision"] = f"no bet - thin market (£{b['matched']:,.0f} matched)"
            return
        ranks, rule = pick_ranks(r, r1["price"])
        r["rule"] = rule
        horse_checks([h for h in rows if h["rank"] in ranks])
        for h in rows:
            if h["rank"] not in ranks:
                h["ok"], h["why"] = False, (f"not used - {rule}" if rule else "not used (#3 is info only)")
        backs = [h for h in rows if h.get("ok")]
        if not ranks:
            r["decision"] = f"no bet - {rule}"
            return
        if not backs:
            r["decision"] = "no bet - " + (f"{rule}: " if rule else "") + "; ".join(
                f"#{h['rank']} {h['why']}" for h in rows if h["rank"] in ranks)
            return
        # 💧 what Betfair had available at the best back price on each horse to be bet, at the moment of betting
        r["liq"] = [dict(rank=h["rank"], horse=h["horse"], size=round(float(h.get("size") or 0), 2)) for h in backs]
        if self.mode == "live" and not self.live_day(r):
            r["strategy"] = PAPER_DAY_STRATEGY
            if self.settings["running"]:
                self.paper_shadow(r, backs, mins)
            p = (r.get("paper") or {}).get("bets") or []
            r["decision"] = (f"no bet - live bets only on {'/'.join(LIVE_DAYS)}. 📝 Paper: "
                             + (" + ".join(f"£{x['stake']:.0f} on #{x['rank']} {x['horse']}" for x in p) or "none"))
            return
        ok, why, bal = self.can_bet()
        if not ok:
            r["decision"] = f"refused - {why}"
            if why not in self.warned:
                self.warned.add(why)
                self.send(f"⛔ <b>No bets</b> · {r['time']} {esc(r['course'])}\n{esc(why)}")
            return
        if self.mode == "live":
            try:
                equity = self.equity("live")  # straight from Betfair: available + stakes on open bets
            except Exception as e:
                r["decision"] = f"refused - couldn't read the Betfair balance ({type(e).__name__})"
                return
        else:
            equity = bal + self.at_risk("paper")
        lvl = ladder_level(equity, self.tier_level())
        self.save_tier(lvl)
        tier = float(LADDER[lvl][2])
        cap = self.stake_cap()
        user_cap = cap if cap and cap < tier else None  # your cap can only lower the stake, never raise it
        if user_cap:
            tier = user_cap
        avail = min((h["size"] for h in backs if h.get("size")), default=0.0)
        stake = float(min(tier, int(avail))) if avail else 0.0  # both horses get the smaller of the two
        if SP_ALWAYS:  # SP bets are matched at the off, so the money at the T-3 price doesn't limit them
            stake = tier
        if stake < MIN_STAKE:
            r["decision"] = f"no bet - Betfair only has £{avail:.2f} available at the price"
            return
        need = stake * len(backs)
        topup = 0.0
        if bal < need:
            if self.mode == "live":  # can't top itself up - ask you to, every time it has to skip
                r["decision"] = f"no bet - Betfair balance {gbp(bal, False)} can't cover {gbp(need, False)}"
                self.send(f"💷 <b>Top up needed</b> · {r['time']} {esc(r['course'])}\n"
                          f"Betfair balance {gbp(bal, False)} can't cover this race's {gbp(need, False)} "
                          f"({len(backs)} × £{stake:.0f}). Deposit at least {gbp(need - bal, False)} to keep betting.")
                return
            bk = self.bank()  # paper: top up by just enough, counted as money put in
            topup = round(need - bal, 2)
            bk["balance"] = round(bk["balance"] + topup, 2)
            bk["deposited"] = round(bk.get("deposited", START_BANK) + topup, 2)
            self.save_bank(bk)
            bal = bk["balance"]
            log(f"{r['time']} {r['course']}: paper top-up {topup}")
        r["stake_info"] = dict(tier=tier, avail=round(avail, 2), stake=stake, capped=stake < tier, balance=bal, topup=topup,
                               user_cap=user_cap, normal=float(LADDER[lvl][2]), stop_off=not self.stop_on())
        for h in backs:
            self.place_one(r, h, stake, mins, bal)
        if r["bets"]:
            r["decision"] = f"£{stake:.0f} each on " + " + ".join(f"#{x['rank']} {x['horse']}" for x in r["bets"])
            log(f"{r['time']} {r['course']}: {self.mode} {r['decision']}")

    def decide_aw(self, r: dict, rows: list[dict], b: dict, mins: float) -> None:
        """v7-AW: all-weather races, PAPER ONLY in both modes (kept in r["paper"], paper bank, never Betfair):
        #2 priced over 5.0 up to 8.0, #3 over 8.0 up to 20.0, flat £AW_STAKE each, after the usual checks."""
        r["strategy"] = AW_STRATEGY
        r["rule"] = "all-weather, paper only: #2 over 5.0 up to 8.0 · #3 over 8.0 up to 20.0 · £2 each"
        if not self.settings["running"]:
            r["decision"] = "no bet - bot paused"
            return
        if b["matched"] is not None and b["matched"] < MIN_MATCHED:
            r["decision"] = f"no bet - all-weather (paper only): thin market (£{b['matched']:,.0f} matched)"
            return
        for h in rows:
            band, p, base = AW_PAPER.get(h["rank"]), h.get("price"), h.get("base")
            why = ""
            if not band:
                why = "not used (all-weather: #2 and #3 only)"
            elif not p:
                why = "no price"
            elif not band[0] < p <= band[1]:
                why = f"outside {band[0]:.0f}-{band[1]:.0f} ({p:.2f})"
            elif base and p / base - 1 > MAX_DRIFT:
                why = f"drifted {p / base - 1:+.0%} since T-10 ({base:.2f} → {p:.2f})"
            elif h.get("lay") and bf_trade.ticks_between(p, h["lay"]) > MAX_SPREAD:
                why = f"back/lay gap {bf_trade.ticks_between(p, h['lay'])} ticks"
            elif not SP_ALWAYS and float(h.get("size") or 0) < AW_STAKE:
                why = f"Betfair only has £{float(h.get('size') or 0):.2f} at the price"
            h["ok"], h["why"] = not why, why
        backs = [h for h in rows if h.get("ok")]
        if not backs:
            r["decision"] = "no bet - all-weather (paper only): " + "; ".join(
                f"#{h['rank']} {h['why']}" for h in rows if h["rank"] in AW_PAPER)
            return
        p = r.setdefault("paper", dict(bets=[], result=None))
        if not p["bets"]:
            bk = self.bank()
            need, topup = AW_STAKE * len(backs), 0.0
            if bk["balance"] < need:
                topup = round(need - bk["balance"], 2)
                bk["balance"] = round(bk["balance"] + topup, 2)
                bk["deposited"] = round(bk.get("deposited", START_BANK) + topup, 2)
            p["stake_info"] = dict(tier=AW_STAKE, avail=None, stake=AW_STAKE, capped=False, balance=bk["balance"], topup=topup)
            now = datetime.now().isoformat(timespec="seconds")
            for h in backs:
                bk["balance"] = round(bk["balance"] - AW_STAKE, 2)
                p["bets"].append(dict(horse=h["horse"], sel=h["sel"], rank=h["rank"], mode="paper", stake=AW_STAKE,
                                      price=h["price"], base=h.get("base"), at=now, mins=round(mins, 1), matched=AW_STAKE,
                                      unmatched=0.0, avg_price=None if SP_ALWAYS else h["price"], sp_bet=SP_ALWAYS, bank=True))
            p["decision"] = f"£{AW_STAKE:.0f} each on " + " + ".join(f"#{x['rank']} {x['horse']}" for x in p["bets"])
            self.save_bank(bk)
            log(f"{r['time']} {r['course']}: AW paper {p['decision']}")
        r["decision"] = ("no bet - all-weather is paper only. 📝 Paper: " + " + ".join(
            f"£{x['stake']:.0f} on #{x['rank']} {x['horse']} @ {x['price']:.2f}" for x in p["bets"]))

    @staticmethod
    def live_day(r: dict) -> bool:
        return datetime.fromisoformat(r["off_dt"]).astimezone().strftime("%a") in LIVE_DAYS

    def paper_shadow(self, r: dict, backs: list[dict], mins: float) -> None:
        """While live: the same Top-2 decision on the paper bank (its own ladder and top-ups), kept in r["paper"].
        No Betfair calls, nothing shown, never read by anything live."""
        p = r.setdefault("paper", dict(bets=[], result=None))
        if p["bets"]:
            return
        bk = self.bank()
        lvl = ladder_level(bk["balance"] + self.at_risk("paper"), int(bk.get("tier") or 0))
        if lvl != int(bk.get("tier") or 0):
            log(f"paper stake band now £{LADDER[lvl][2]}/horse")
            bk["tier"] = lvl
        tier = float(LADDER[lvl][2])
        avail = min((h["size"] for h in backs if h.get("size")), default=0.0)
        stake = float(min(tier, int(avail))) if avail else 0.0
        if SP_ALWAYS:
            stake = tier
        if stake < MIN_STAKE:
            p["decision"] = f"no bet - Betfair only has £{avail:.2f} available at the price"
            self.save_bank(bk)
            return
        need, topup = stake * len(backs), 0.0
        if bk["balance"] < need:
            topup = round(need - bk["balance"], 2)
            bk["balance"] = round(bk["balance"] + topup, 2)
            bk["deposited"] = round(bk.get("deposited", START_BANK) + topup, 2)
        p["stake_info"] = dict(tier=tier, avail=round(avail, 2), stake=stake, capped=stake < tier, balance=bk["balance"], topup=topup)
        now = datetime.now().isoformat(timespec="seconds")
        for h in backs:
            bk["balance"] = round(bk["balance"] - stake, 2)
            p["bets"].append(dict(horse=h["horse"], sel=h["sel"], rank=h["rank"], mode="paper", stake=stake, price=h["price"],
                                  base=h.get("base"), at=now, mins=round(mins, 1), matched=stake, unmatched=0.0,
                                  avg_price=None if SP_ALWAYS else h["price"], sp_bet=SP_ALWAYS, bank=True))
        p["decision"] = f"£{stake:.0f} each on " + " + ".join(f"#{x['rank']} {x['horse']}" for x in p["bets"])
        self.save_bank(bk)

    def place_one(self, r: dict, h: dict, stake: float, mins: float, bal: float) -> None:
        rec = dict(horse=h["horse"], sel=h["sel"], rank=h["rank"], mode=self.mode, stake=stake, price=h["price"],
                   base=h.get("base"), at=datetime.now().isoformat(timespec="seconds"), mins=round(mins, 1),
                   balance=bal, matched=0.0, unmatched=0.0, bank=self.mode == "paper")
        if self.mode == "paper":
            bk = self.bank()
            bk["balance"] = round(bk["balance"] - stake, 2)
            self.save_bank(bk)
            rec.update(matched=stake, avg_price=None if SP_ALWAYS else h["price"], sp_bet=SP_ALWAYS)
        elif SP_ALWAYS:  # Betfair SP, only matched if the SP is LOC_MIN or bigger; the price is known at the off
            res = bf_trade.place_sp_limit(r["market_id"], h["sel"], stake, LOC_MIN, f"{r['race_id']}-sp{h['rank']}")
            if not res["ok"]:
                self.send(f"⚠️ Betfair rejected the SP bet on {esc(h['horse'])} · {r['time']} {esc(r['course'])}: {esc(res['error'])}")
                return
            rec.update(bet_id=res["bet_id"], matched=stake, unmatched=0.0, avg_price=None, sp_bet=True)
        else:
            res = bf_trade.place_back(r["market_id"], h["sel"], stake, h["price"], f"{r['race_id']}-{h['rank']}")
            if not res["ok"]:
                self.send(f"⚠️ Betfair rejected the bet on {esc(h['horse'])} · {r['time']} {esc(r['course'])}: {esc(res['error'])}")
                return
            rec.update(bet_id=res["bet_id"], matched=res["matched"], unmatched=round(stake - res["matched"], 2),
                       avg_price=res["avg_price"] or h["price"])
        r["bets"].append(rec)

    def pick_changed(self, r: dict, old: str, old_sel, stage: str) -> None:
        """Remember the first pick and every change so the summary can show whether re-picking helped."""
        if "orig_pick" not in r:
            r["orig_pick"], r["orig_sel"] = old, old_sel
        r.setdefault("changes", []).append(dict(at=stage, frm=old, to=r["pick"]))
        log(f"{r['time']} {r['course']}: pick changed at {stage} {old} → {r['pick']}")

    def place_test(self, r: dict) -> None:
        """Paper-only experiment: £stake on the pick in Betfair's PLACE market at the same moment as the win bet.
        Never real money, never touches the balance."""
        pm = r.get("place_market_id")
        if not pm or not r.get("pick") or r.get("place"):
            return
        try:
            m = next((m for m in self.markets if m["market_id"] == pm), None)
            sel = m["runners"].get(betfair.norm(r["pick"])) if m else None
            bk = bf_trade.books([pm]).get(pm) if sel else None
        except Exception as e:
            log(f"place test failed: {e}")
            return
        run = (bk or {}).get("runners", {}).get(sel) or {}
        price = run.get("back")
        if not price or price < PLACE_MIN or (bk or {}).get("status") != "OPEN":
            r["place"] = dict(skip=f"place price {price or 'none'}")
            return
        r["place"] = dict(market_id=pm, sel=sel, pick=r["pick"], price=price, places=bk.get("winners"),
                          stake=REF, at=datetime.now().isoformat(timespec="seconds"))

    def recheck_pick(self, r: dict, b: dict | None = None) -> None:
        """Use the horse the app would pick right now (latest prices + non-runners)."""
        try:
            card, entry = self.fresh_entries().get(r["race_id"], (None, None))
        except Exception as e:
            log(f"re-pick failed: {e}")
            return
        if entry is None:
            return
        old, old_sel = r["pick"], r.get("sel")
        self.set_pick(r, entry)
        if r["pick"] != old:
            m = next((m for m in self.markets if m["market_id"] == r["market_id"]), None)
            r["sel"] = m["runners"].get(betfair.norm(r["pick"])) if m and r["pick"] else None
            self.pick_changed(r, old, old_sel, "T-3")
        self.snap(r, entry, "t3", b)

    def final_minute(self, r: dict) -> None:
        """Live: anything unmatched is cancelled and re-placed at Betfair SP (only matches at 2.02+)."""
        if SP_ALWAYS or all(b.get("sp_bet") for b in r["bets"]):
            return  # already at SP - cancelling here would remove the SP bets
        try:
            orders = bf_trade.unmatched(r["market_id"])
            left = {}
            for b in r["bets"]:
                o = orders.get(b.get("bet_id"))
                if o:
                    b["matched"], b["avg_price"] = o["matched"], o["avg_price"] or b.get("avg_price")
                    b["unmatched"] = 0.0
                    if o["remaining"] >= 0.01:
                        left[b["sel"]] = (b, o["remaining"])
            if left:
                bf_trade.cancel_all(r["market_id"])
                for sel, (b, amt) in left.items():
                    res = bf_trade.place_sp_limit(r["market_id"], sel, amt, LOC_MIN, f"{r['race_id']}-sp{b['rank']}")
                    if res["ok"]:
                        r["bets"].append(dict(horse=b["horse"], sel=sel, rank=b["rank"], mode="live", stake=amt, price=None,
                                              sp_bet=True, bet_id=res["bet_id"], matched=amt,
                                              at=datetime.now().isoformat(timespec="seconds")))
                        self.note(r, f"{b['horse']}: {gbp(amt, False)} unmatched moved to Betfair SP (only if SP ≥ {LOC_MIN})")
        except Exception as e:
            log(f"final minute failed: {e}")

    def note(self, r: dict, text: str) -> None:
        self.send(f"ℹ️ {r['time']} {esc(r['course'])} · {esc(r['pick'])}\n{esc(text)}")

    def go_off(self, r: dict) -> None:
        r["state"] = "off"
        if not r["bets"]:
            r["state"] = "skipped"
            r["reason"] = r.get("decision") or r["reason"] or (
                "market suspended until the off" if r.get("suspended") else "no bet placed")

    def settle_all(self, races) -> None:
        """Once a minute: settle bets, fill in late BSPs, and record what skipped picks / the place test did."""
        races = list(races)
        for r in races:  # live races settled before Betfair listed its own figure: try again
            if r["state"] == "settled" and (r.get("result") or {}).get("mode") == "live" and not r["result"].get("bf"):
                self.confirm_live(r)
        gone = [r for r in races if (live.minutes_to_off(r) or 0) < 0]
        need = set()
        for r in gone:
            if r.get("market_id") and (r["state"] == "off" or self.paper_pending(r)
                                       or (r["state"] == "settled" and self.needs_bsp(r))
                                       or (r["state"] in ("skipped", "settled") and self.wants_shadow(r))):
                need.add(r["market_id"])
            pl = r.get("place") or {}
            if pl.get("price") and "status" not in pl:
                need.add(pl["market_id"])
        if not need:
            return
        try:
            closed = bf_trade.settlements(sorted(need))
        except Exception as e:
            log(f"settle failed: {e}")
            return
        for r in gone:
            mk = closed.get(r.get("market_id"))
            if mk is not None:
                if r["state"] == "off" and all(b.get("sel") in mk for b in r["bets"]) and self.sp_ready(r, r["bets"], mk):
                    self.settle(r, mk)
                elif r["state"] == "settled" and self.needs_bsp(r):
                    self.backfill_bsp(r, mk)
                if r["state"] in ("skipped", "settled") and self.wants_shadow(r):
                    self.shadow(r, mk)
                if self.paper_pending(r) and all(b.get("sel") in mk for b in r["paper"]["bets"]) and self.sp_ready(r, r["paper"]["bets"], mk):
                    self.settle_paper(r, mk)
            pl = r.get("place") or {}
            pm = closed.get(pl.get("market_id"))
            if pl.get("price") and "status" not in pl and pm is not None and pm.get(pl["sel"]):
                st = pm[pl["sel"]]["status"]
                placed = st in ("WINNER", "PLACED")
                pl.update(status=st, placed=placed, bsp=pm[pl["sel"]].get("bsp"),
                          pl=0.0 if st == "REMOVED" else round(pl["stake"] * (pl["price"] - 1) * (1 - COMMISSION)
                                                               if placed else -pl["stake"], 2))

    @staticmethod
    def sp_ready(r: dict, bets: list[dict], mk: dict) -> bool:
        """SP bets settle once Betfair has published the SP of every horse backed (or after 30 min, whatever there is)."""
        if (live.minutes_to_off(r) or 0) < -30:
            return True
        return all(not b.get("sp_bet") or (mk.get(b.get("sel")) or {}).get("bsp")
                   or (mk.get(b.get("sel")) or {}).get("status") == "REMOVED" for b in bets)

    def wants_shadow(self, r: dict) -> bool:
        if r.get("market_id") and "bf_all" not in r:
            return True
        sh = r.get("shadow")
        return bool(r.get("sel") or r.get("orig_sel")) and (sh is None or (sh.get("bsp") is None and sh.get("tries", 0) < 15))

    def shadow(self, r: dict, mk: dict) -> None:
        """What £stake at Betfair SP would have done on the pick (and on the original pick, if it changed)."""
        def at_bsp(sel, fallback=None):
            s = mk.get(sel)
            if not s:
                return None
            price = s["bsp"] or fallback
            won = s["status"] == "WINNER"
            pl = 0.0 if s["status"] == "REMOVED" or not price else (
                REF * (price - 1) * (1 - COMMISSION) if won else -REF)
            return dict(status=s["status"], bsp=s["bsp"], pl=round(pl, 2))
        r["bf_all"] = {str(k): v for k, v in mk.items()}
        tries = (r.get("shadow") or {}).get("tries", 0) + 1
        sh = at_bsp(r.get("sel"), r.get("price")) or {}
        sh["tries"] = tries
        if r.get("orig_sel"):
            sh["orig"] = at_bsp(r["orig_sel"])
        r["shadow"] = sh

    def paper_pending(self, r: dict) -> bool:
        p = r.get("paper") or {}
        return bool(p.get("bets")) and p.get("result") is None

    def confirm_live(self, r: dict) -> None:
        """Live: replace the bot's own sum with Betfair's settled figure for the market (its real commission).
        Retried on later passes until Betfair lists it (normally within a minute or two)."""
        res = r.get("result") or {}
        if res.get("mode") != "live" or res.get("bf") or r.get("bf_tries", 0) >= 40 or not r.get("market_id"):
            return
        r["bf_tries"] = r.get("bf_tries", 0) + 1
        try:
            m = bf_trade.market_pl(r["market_id"])
        except Exception as e:
            log(f"{r['time']} {r['course']}: Betfair settled figure not available ({e})")
            return
        if not m:
            return
        own = res["pl"]
        res.update(pl=m["pl"], commission=m["commission"], bf=True)
        wins = [x for x in res.get("legs") or [] if x["status"] == "WINNER"]
        if wins:  # winning leg carries the difference so the legs add up to Betfair's figure
            wins[0]["pl"] = round(m["pl"] - sum(x["pl"] for x in res["legs"] if x is not wins[0]), 2)
        if abs(own - m["pl"]) >= 0.01:
            log(f"{r['time']} {r['course']}: Betfair settled {m['pl']:+.2f} (commission {m['commission']:.2f}) - bot had {own:+.2f}")

    def settle_paper(self, r: dict, mk: dict) -> None:
        """The paper record kept while live: settle it and pay the paper bank. Silent."""
        p = r["paper"]
        res, credit = self.settle_legs(p["bets"], mk, r)
        res["mode"] = "paper"
        p["result"] = res
        if credit:
            bk = self.bank()
            bk["balance"] = round(bk["balance"] + credit, 2)
            self.save_bank(bk)
        self.day.setdefault("end_balance", {})["paper"] = round(self.paper_balance() + self.at_risk("paper"), 2)
        log(f"{r['time']} {r['course']}: paper record settled {res['status']} {res['pl']:+.2f}")
        if r.get("result_sent") and not p.get("shown"):  # result message already went without it
            line = self.aw_paper_line(r)
            if line:
                p["shown"] = True
                self.send(f"{r['time']} {esc(r['course'])}\n{line}")

    def aw_paper_line(self, r: dict) -> str | None:
        """📝 v7-AW paper result for an all-weather race, once settled."""
        p = r.get("paper") or {}
        res = p.get("result")
        if r.get("strategy") not in (AW_STRATEGY, PAPER_DAY_STRATEGY) or not res:
            return None
        legs = " · ".join(f"#{x.get('rank')} {'✅' if x['status'] == 'WINNER' else '➖' if x['status'] == 'REMOVED' else '❌'} "
                          f"{gbp(x['pl'])}" for x in res.get("legs") or [])
        what = "All-weather paper" if r.get("strategy") == AW_STRATEGY else "Paper (non-live day)"
        return f"📝 <b>{what} {gbp(res['pl'])}</b> on {gbp(res['staked'], False)} · {legs}"

    def settle(self, r: dict, mk: dict) -> None:
        """Settle every bet in the race (one per horse, plus any SP top-ups) and credit the paper bank."""
        res, credit = self.settle_legs(r["bets"], mk, r)
        res["mode"] = r["bets"][0]["mode"]
        r["result"] = res
        r["state"] = "settled"
        if res["mode"] == "live":
            self.confirm_live(r)
        if credit:
            bk = self.bank()
            bk["balance"] = round(bk["balance"] + credit, 2)
            self.save_bank(bk)
        try:  # balance after each settled race, for the day-by-day view in Account (each mode its own)
            m = res["mode"]
            self.day.setdefault("end_balance", {})[m] = round(
                self.equity("live") if m == "live" else self.paper_balance() + self.at_risk("paper"), 2)
        except Exception:
            pass
        log(f"{r['time']} {r['course']}: settled {res['status']} {res['pl']:+.2f}")

    def settle_legs(self, bets: list[dict], mk: dict, r: dict) -> tuple[dict, float]:
        """-> (result without mode, money to credit to the paper bank)."""
        legs, credit = [], 0.0
        for b in bets:
            st = mk.get(b.get("sel")) or {}
            status, bsp = st.get("status"), st.get("bsp")
            void = b.get("void") or status == "REMOVED"
            if b.get("sp_bet") and (not bsp or bsp < LOC_MIN):  # SP limit bet only matched if the SP was 2.02+
                if b.get("bank") and b.get("matched") and status != "REMOVED":
                    credit += b["matched"]  # paper: the stake was taken when the bet went on - hand it back
                b["matched"] = 0.0
            if b.get("sp_bet") and b["matched"]:
                b["avg_price"] = bsp
            stake, price = b["matched"], b.get("avg_price") or b.get("price")
            won = status == "WINNER"
            gross = 0.0 if void or not stake else (stake * (price - 1) if won else -stake)
            legs.append(dict(horse=b.get("horse") or r.get("pick"), sel=b.get("sel"), rank=b.get("rank"), stake=stake,
                             price=price, status="REMOVED" if void else status, bsp=bsp, pl=gross,
                             sp_bet=bool(b.get("sp_bet")), bank=bool(b.get("bank"))))
        # Betfair charges commission on the NET win in the market (winner's profit minus the other horses' stakes),
        # not on the winning bet alone. Taken off the winning leg(s) so the legs still add up to the race.
        comm = COMMISSION * max(sum(x["pl"] for x in legs), 0.0)
        wins = [x for x in legs if x["pl"] > 0]
        for x in wins:
            x["pl"] -= comm * x["pl"] / sum(w["pl"] for w in wins)
        for x in legs:
            if x.pop("bank") and x["stake"] > 0:
                credit += x["stake"] if x["status"] == "REMOVED" else (x["stake"] + x["pl"] if x["pl"] > 0 else 0.0)
            x["pl"] = round(x["pl"], 2)
        live_legs = [x for x in legs if x["stake"] > 0 and x["status"] != "REMOVED"]
        staked = sum(x["stake"] for x in live_legs)
        pl = sum(x["pl"] for x in legs)
        priced = [x for x in live_legs if x["price"] and x["bsp"] and not x["sp_bet"]]
        status = ("WINNER" if any(x["status"] == "WINNER" for x in live_legs)
                  else "REMOVED" if not live_legs else "LOSER")
        return dict(status=status, pl=round(pl, 2), staked=round(staked, 2), legs=legs, commission=round(comm, 2),
                    bsp=legs[0]["bsp"] if legs else None,
                    avg_price=(sum(x["stake"] * x["price"] for x in priced) / sum(x["stake"] for x in priced)) if priced else None,
                    vs_bsp=(sum(x["price"] / x["bsp"] - 1 for x in priced) / len(priced)) if priced else None), credit

    def needs_bsp(self, r: dict) -> bool:
        res = r.get("result") or {}
        if "legs" in res:
            return any(x["bsp"] is None and x["stake"] > 0 for x in res["legs"]) and res.get("bsp_tries", 0) < 15
        return res.get("bsp") is None and res.get("bsp_tries", 0) < 15

    def backfill_bsp(self, r: dict, mk: dict) -> None:
        """Betfair SP is sometimes published after the market closes - fill it in and recompare."""
        res = r["result"]
        res["bsp_tries"] = res.get("bsp_tries", 0) + 1
        legs = res.get("legs") or [dict(sel=r.get("sel"), price=res.get("avg_price"), stake=res.get("staked"), bsp=None, sp_bet=False)]
        for x in legs:
            if x["bsp"] is None:
                x["bsp"] = (mk.get(x["sel"]) or {}).get("bsp")
        priced = [x for x in legs if x.get("price") and x.get("bsp") and not x.get("sp_bet")]
        if priced:
            res["vs_bsp"] = sum(x["price"] / x["bsp"] - 1 for x in priced) / len(priced)
        res["bsp"] = legs[0]["bsp"]

    # ── per-race reports: decision (bet or not) and result ──
    def top_rows(self, r: dict) -> list[dict]:
        snaps = r.get("snaps") or {}
        return (snaps.get("t3") or snaps.get("t15") or snaps.get("morning") or {}).get("top") or []

    def change_txt(self, r: dict) -> str:
        ch = r.get("changes") or []
        if not ch:
            return ""
        return "Changed: " + " · ".join(f"{c['at']} {esc(c['frm'])} → {esc(c['to'])}" for c in ch)

    @staticmethod
    def why(r: dict) -> str:
        t = r.get("decision") or r.get("reason") or "no bet"
        return t[len("no bet - "):] if t.startswith("no bet - ") else t

    def bet_by_rank(self, r: dict) -> dict:
        """rank -> {stake, price} of the money actually on that horse (SP top-ups folded in)."""
        out: dict = {}
        for b in r.get("bets") or []:
            if b.get("matched", 0) > 0 or b.get("bet_id"):
                o = out.setdefault(b.get("rank"), dict(stake=0.0, price=b.get("avg_price") or b.get("price")))
                o["stake"] += b.get("stake") or 0.0
        return out

    def top3_rows(self, r: dict) -> list[dict]:
        """Model top 3 at the decision, with the Betfair price the bot saw for #1 and #2."""
        live2 = {h["rank"]: h for h in r.get("top2") or []}
        rows = []
        for x in self.top_rows(r)[:3]:
            h = live2.get(x["rank"]) or {}
            rows.append(dict(x, price=h.get("price") or x.get("price"), base=h.get("base") or x.get("base"),
                             why=h.get("why")))
        return rows

    def price_txt(self, x: dict) -> str:
        p, base = x.get("price"), x.get("base")
        if not p:
            return "no price"
        if not base or abs(p / base - 1) < 0.005:
            return f"{p:.2f}"
        return f"{p:.2f} (T-10 {base:.2f} {'↓' if p < base else '↑'}{abs(p / base - 1):.0%})"

    def decision_msg(self, r: dict, mins: float) -> None:
        bets = self.bet_by_rank(r)
        mode = "📝 PAPER" if self.mode == "paper" else "💷 LIVE"
        lines = [f"{mode} · <b>{r['time']} {esc(r['course'])}</b> · {r.get('runners') or '?'} runners · off in {max(mins, 0):.0f} min"]
        if bets:
            stake = next(iter(bets.values()))["stake"]
            who = " and ".join(f"#{k}" for k in sorted(bets))
            lines.append(f"✅ <b>Bet placed on {who}</b> · " + (f"£{stake:.0f} each · {gbp(sum(v['stake'] for v in bets.values()), False)} total"
                                                               if len(bets) > 1 else f"£{stake:.0f}")
                         + (f" · at Betfair SP (only if SP ≥ {LOC_MIN})" if SP_ALWAYS else ""))
        else:
            lines.append(f"⏭ <b>No bet</b> - {esc(self.why(r))}")
        lines += ["", "<b>Model top 3</b>"]
        paper_aw = {b["rank"]: b for b in (r.get("paper") or {}).get("bets") or []} if r.get("strategy") in (AW_STRATEGY, PAPER_DAY_STRATEGY) else {}
        for x in self.top3_rows(r):
            if x["rank"] in bets:
                tail = f"✅ £{bets[x['rank']]['stake']:.0f} bet"
            elif x["rank"] in paper_aw:
                tail = f"📝 £{paper_aw[x['rank']]['stake']:.0f} paper bet"
            elif x.get("why"):
                tail = f"✗ not bet - {esc(x['why'])}"
            else:
                tail = "✗ not bet"
            lines.append(f"{x['rank']}. {esc(x['horse'])} · {self.price_txt(x)} · {tail}")
        if r.get("rule"):
            lines.append(f"📐 Rule: {esc(r['rule'])}")
        top = self.top_rows(r)
        k = top_finish(r, top)
        r["top_finish"] = k
        try:
            t_ = {x["rank"]: x for x in top}
            pk = tfm.pick(r["px_t3"], t_[1].get("sel"), t_[2].get("sel"), r.get("race_type") or "",
                          tuple(x.get("sel") for x in top)) if r.get("px_t3") and 1 in t_ and 2 in t_ else None
            self.tf_decision(r, pk, top)
        except Exception as e:
            log(f"top-finish bot failed: {type(e).__name__}: {e}")
        if k:
            t = {x["rank"]: x for x in top}
            lines.append(f"🎯 <b>Top-finish candidate</b> (manual, not bet by the bot): {esc(t[1]['horse'])} + {esc(t[2]['horse'])} "
                         f"both top {k} · model {t[1].get('p_top3') or 0:.0%}/{t[2].get('p_top3') or 0:.0%} · hit {TOP_FINISH_HIT[k]} since 20 Nov")
        sp = self.split_txt(r)
        if sp:
            lines.append(sp)
        si = r.get("stake_info") or {}
        if bets and si.get("user_cap"):
            lines.append(f"Stake lowered to £{si['user_cap']:.0f} by you (normal £{si['normal']:.0f}) - back to normal tomorrow or when you switch mode")
        if bets and si.get("stop_off") and self.mode == "live":
            lines.append("🛑 Daily stop is OFF (you turned it off) - back on tomorrow or when you switch mode")
        if bets and si.get("capped"):
            lines.append(f"Stake capped at £{si['stake']:.0f} - Betfair only had £{si['avail']:.2f} at the price")
        if bets and si.get("topup"):
            lines.append(f"Paper topped up {gbp(si['topup'], False)} to cover this race")
        first = r.get("first_pick") or r.get("orig_pick")
        if first and first != r.get("pick"):
            lines.append(f"(Morning #1 was {esc(first)})")
        lq = self.liq_txt(r)
        if lq:
            lines.append(lq)
        self.send("\n".join(lines))

    def liq_txt(self, r: dict) -> str | None:
        """💧 Max stake the market could take at the point of betting: £ available on each horse to be bet, and the most
        that could have gone on every one of them at the top ladder tier (equal stakes -> the lowest of them)."""
        liq = r.get("liq")
        if not liq:
            return None
        top = float(LADDER[-1][2])
        low = min(x["size"] for x in liq)
        mx = min(top, float(int(low)))
        each = " each" if len(liq) > 1 else ""
        return ("💧 Max at bet time: " + " · ".join(f"#{x['rank']} {esc(x['horse'])} £{x['size']:,.2f}" for x in liq)
                + f" → at the top tier (£{top:.0f}/horse) max <b>£{mx:.0f}{each}</b>"
                + ("" if mx >= top else f" (limited by the lowest, £{low:,.2f})"))

    def max_tier_pl(self, races: list[dict], led: dict) -> tuple[float, float, int, int] | None:
        """💧 Today's P/L if every bet race had been staked at the most the market could take at the top tier:
        each settled race's P/L scaled from its actual stake per horse to min(top tier, lowest £ available).
        (P/L incl. commission scales the same way.) Returns (pl, staked, races counted, races without liquidity data)."""
        top = float(LADDER[-1][2])
        pl = staked = 0.0
        n = miss = 0
        for r in races:
            res = led[r["race_id"]][1]
            if not res or not res.get("staked"):
                continue
            liq = r.get("liq") or [dict(size=float(h["size"])) for h in r.get("top2") or [] if h.get("ok") and h.get("size")]
            if not liq:
                miss += 1
                continue
            mx = min(top, float(int(min(x["size"] for x in liq))))
            per = res["staked"] / len(liq)
            if per <= 0:
                continue
            pl += res["pl"] * mx / per
            staked += mx * len(liq)
            n += 1
        return (round(pl, 2), round(staked, 2), n, miss) if n else None


    def results_step(self, races) -> None:
        """Racing API finishing positions for every race (bet or not), then one result message per race."""
        now = time.time()
        todo = sorted((r for r in races if not r.get("result_sent") and r["state"] in ("skipped", "settled", "off")
                       and (live.minutes_to_off(r) or 0) < -1), key=lambda r: r["off_dt"])
        if not todo or now - getattr(self, "last_results", 0) < 90:
            return
        self.last_results = now
        try:
            results = live.fetch_results_today()
        except Exception as e:
            log(f"results fetch failed: {e}")
            results = {}
        for r in todo:
            res = results.get(r["race_id"])
            if res and any(str(x.get("position")) == "1" for x in res.get("runners") or []):
                r["finish"] = [dict(horse=x.get("horse"), horse_id=x.get("horse_id"), pos=str(x.get("position") or ""),
                                    sp=live._f(x.get("sp_dec"))) for x in res.get("runners") or []]
            late = -(live.minutes_to_off(r) or 0) > RESULT_WAIT
            bf_ready = r.get("bf_all") or not r.get("market_id") or late
            if (r.get("finish") and r["state"] != "off" and bf_ready) or late:
                r["result_sent"] = True
                self.run_variants(r)
                self.result_msg(r)
                self.csv_row(r)

    # ── paper comparison strategies (each its own £50 bank, ladder stakes, settled at Betfair SP) ──
    def variants_state(self) -> dict:
        try:
            return json.loads(VARIANTS.read_text())
        except (OSError, ValueError):
            return {}

    def variant_horses(self, name: str, r: dict, settled: bool = True) -> list[dict]:
        t3 = ((r.get("snaps") or {}).get("t3") or {}).get("top") or []
        n = 3 if name == "top3" else 2
        rows = sorted((dict(x) for x in t3 if x["rank"] in range(1, n + 1)), key=lambda x: x["rank"])[:n]
        if not rows or (settled and not r.get("bf_all")):
            return []
        if name == "both_all":
            return [x for x in rows if x.get("sel")]
        if name == "top2_skipq":
            order = sorted(self.day.get("races", {}).values(), key=lambda q: q["off_dt"])
            idx = next((i for i, q in enumerate(order) if q["race_id"] == r["race_id"]), 0)
            if idx < math.ceil(len(order) / 4):
                return []
        if name == "plan":
            p1 = next((x.get("price") for x in rows if x["rank"] == 1), None)
            if not plan_race(r) or not p1 or p1 <= PLAN_MIN_1:
                return []
        why, rows = top2_filter(rows)
        if why:
            return []
        oks = [x for x in rows if x.get("ok")]
        if name in ("split", "split_soft"):
            c = split_call(rows)
            if not c or (name == "split_soft" and c["rank"] == 2 and soft_going(r.get("going"))):
                return []
            return [x for x in oks if x["rank"] == c["rank"]]
        return [x for x in oks if x["rank"] == 1] if name == "first_only" else oks

    def split_txt(self, r: dict) -> str:
        """One line for the race messages: how sure the model is about #1, and what the split test backs."""
        t3 = ((r.get("snaps") or {}).get("t3") or {}).get("top") or []
        c = split_call(t3)
        if not c:
            return ""
        head = (f"🧪 Model: <b>{'close call' if c['close'] else '#1 ahead'}</b> "
                f"(#1 {c['p1']:.0%} vs #2 {c['p2']:.0%} to win)")
        picked = self.variant_horses("split", r, settled=False)
        if picked:
            soft = " (Soft/Heavy version skips #2 here)" if c["rank"] == 2 and soft_going(r.get("going")) else ""
            return f"{head} · Split test backs #{c['rank']} {esc(picked[0]['horse'])}{soft}"
        rows = sorted((dict(x) for x in t3 if x["rank"] in (1, 2)), key=lambda x: x["rank"])
        why, rows = top2_filter(rows)
        if not why:
            x = next((x for x in rows if x["rank"] == c["rank"]), {})
            why = f"#{c['rank']} {x.get('horse', '')} {x.get('why') or 'not available'}"
        return f"{head} · Split test: no bet ({esc(why)})"

    def run_variants(self, r: dict) -> None:
        st = self.variants_state()
        today = self.day.get("date")
        r["variants"] = {}
        for name in VARIANT_NAMES:
            v = st.setdefault(name, dict(balance=START_BANK, deposited=START_BANK, bets=0, wins=0, staked=0.0, pl=0.0, races=0))
            if v.get("day") != today:
                v["day"], v["day_start"], v["day_pl"] = today, v["balance"], 0.0
            horses_ = self.variant_horses(name, r)
            if not horses_:  # paper comparisons have no daily stop, like the paper bank
                continue
            v["tier"] = ladder_level(v["balance"], v.get("tier", 0))
            stake = float(LADDER[v["tier"]][2])
            if v["balance"] < stake * len(horses_):  # same top-up rule as the bot
                top = round(stake * len(horses_) - v["balance"], 2)
                v["balance"] = round(v["balance"] + top, 2)
                v["deposited"] = round(v.get("deposited", START_BANK) + top, 2)
            pl = 0.0
            for x in horses_:
                b = self.at_bsp(r, x.get("sel"))
                pl += (b.get("pl") or 0.0) * stake / REF
                v["wins"] += b.get("status") == "WINNER"
            pl = round(pl, 2)
            v["balance"] = round(v["balance"] + pl, 2)
            v["bets"] += len(horses_)
            v["staked"] = round(v["staked"] + stake * len(horses_), 2)
            v["pl"] = round(v["pl"] + pl, 2)
            v["day_pl"] = round(v["day_pl"] + pl, 2)
            v["races"] += 1
            r["variants"][name] = dict(stake=stake, horses=[x["horse"] for x in horses_], pl=pl)
        VARIANTS.write_text(json.dumps(st, indent=1))

    def variants_lines(self, today_only: bool = False) -> list[str]:
        st = self.variants_state()
        if not st:
            return []
        out = ["", "<b>🧪 Paper comparisons</b> (each started on £50, same ladder, at Betfair SP)"]
        for k, label in VARIANT_NAMES.items():
            v = st.get(k)
            if not v or k == "plan":  # the plan test only appears in its own end-of-day message
                continue
            day = f"today {gbp(v.get('day_pl', 0))} · " if v.get("day") == self.day.get("date") else ""
            dep = v.get("deposited", START_BANK)
            out.append(f"{label}: <b>{gbp(v['balance'], False)}</b> (put in {gbp(dep, False)}, net {gbp(v['balance'] - dep)}) · "
                       f"{day}{v['bets']} bets, {v['wins']} won")
        return out

    def mirror_plan(self, today: str) -> None:
        """Plan test: once a day, before racing, its paper bank becomes a copy of the real Betfair balance
        (same stake band as live), so each day compares like for like with your account. Paper only, read-only call."""
        st = self.variants_state()
        v = st.get("plan") or dict(bets=0, wins=0, staked=0.0, pl=0.0, races=0)
        if v.get("mirror_day") == today:  # a restart later in the day keeps today's copy
            return
        try:
            bal = round(self.equity("live"), 2)
        except Exception as e:
            log(f"plan test: couldn't read the Betfair balance to copy ({e}) - keeping its own bank today")
            return
        v.setdefault("since", today)
        v.update(balance=bal, deposited=bal, seed=bal, seed_day=f"{date.fromisoformat(today):%-d %b}", mirror_day=today,
                 day=today, day_start=bal, day_pl=0.0, tier=ladder_level(bal, self.settings.get("live_tier") or 0))
        st["plan"] = v
        VARIANTS.write_text(json.dumps(st, indent=1))
        log(f"plan test: bank copied from Betfair for {today}")

    def plan_day_text(self) -> str:
        """The one end-of-day message for the plan test: how it did today at a flat £5/horse vs the current rules."""
        def flat(name):  # (races, horses, winners, P/L at £5/horse at Betfair SP)
            n = h = w = 0
            pl = 0.0
            for r in self.day.get("races", {}).values():
                v = (r.get("variants") or {}).get(name)
                if not v or not v.get("stake"):
                    continue
                n += 1
                h += len(v["horses"])
                pl += v["pl"] * 5 / v["stake"]
                w += sum(self.at_bsp(r, x.get("sel")).get("status") == "WINNER"
                         for x in ((r.get("snaps") or {}).get("t3") or {}).get("top") or [] if x["horse"] in v["horses"])
            return n, h, w, pl
        n, h, w, pl = flat("plan")
        if not n:
            return "🧪 <b>Plan test today</b> (paper only): no races qualified (handicaps with #1 over 3.0)."
        n0, h0, _, pl0 = flat("top2_bsp")
        v = self.variants_state().get("plan") or {}
        dep = v.get("deposited", START_BANK)
        bal = v.get("balance", START_BANK)
        seed = v.get("seed", dep)
        today_pl = v.get("day_pl", 0) if v.get("day") == self.day.get("date") else 0
        out = ["🧪 <b>Plan test today</b> (paper only: handicaps, #1 over 3.0)",
               f"{n} races · {h} horses · {w} won · today <b>{gbp(today_pl)}</b> at its stake (£5/horse: {gbp(pl)})",
               f"Current rules, same basis (£5/horse): {n0} races · {h0} horses · {gbp(pl0)}",
               f"Plan: started today on {gbp(seed, False)} (copy of your Betfair balance) → <b>{gbp(bal, False)}</b>"
               + (f" (topped up {gbp(dep - seed, False)})" if dep > seed + 0.005 else "")]
        try:
            now = self.equity("live")
            out.append(f"Your Betfair: {gbp(seed, False)} this morning → <b>{gbp(now, False)}</b> ({gbp(now - seed)})")
        except Exception:
            pass
        if v.get("since"):
            out.append(f"Plan total since {date.fromisoformat(v['since']):%-d %b}: {gbp(v.get('pl', 0))}")
        return "\n".join(out)

    def finish_of(self, r: dict, horse_id=None, horse=None) -> dict:
        for x in r.get("finish") or []:
            if (horse_id and x["horse_id"] == horse_id) or (horse and betfair.norm(x["horse"]) == betfair.norm(horse)):
                return x
        return {}

    def at_bsp(self, r: dict, sel) -> dict:
        s = (r.get("bf_all") or {}).get(str(sel)) if sel else None
        if not s:
            return {}
        won, bsp = s["status"] == "WINNER", s.get("bsp")
        pl = 0.0 if s["status"] == "REMOVED" or not bsp else (REF * (bsp - 1) * (1 - COMMISSION) if won else -REF)
        return dict(status=s["status"], bsp=bsp, pl=round(pl, 2))

    def horse_line(self, r: dict, x: dict) -> str:
        f = self.finish_of(r, x.get("horse_id"), x.get("horse"))
        b = self.at_bsp(r, x.get("sel"))
        bits = [pos_txt(f.get("pos")) if f else "?"]
        if b.get("bsp"):
            bits.append(f"BSP {b['bsp']:.2f} · £{REF:.0f} win {gbp(b['pl'])}")
        elif f.get("sp"):
            bits.append(f"SP {f['sp']:.2f}")
        return " · ".join(bits)

    def result_msg(self, r: dict) -> None:
        fin = sorted(r.get("finish") or [], key=lambda x: int(x["pos"]) if x["pos"].isdigit() else 99)
        res = r.get("result")
        legs: dict = {}
        for x in (res or {}).get("legs") or []:
            o = legs.setdefault(x.get("rank"), dict(stake=0.0, pl=0.0, price=x.get("price"), status=x["status"]))
            o["stake"] += x["stake"]
            o["pl"] += x["pl"]
            o["status"] = "WINNER" if x["status"] == "WINNER" else o["status"]
        lines = [f"🏁 <b>{r['time']} {esc(r['course'])}</b> · result"]
        if res:
            icon = {"WINNER": "🏆", "LOSER": "❌", "REMOVED": "➖"}.get(res["status"], "")
            lines.append(f"{icon} <b>Race {gbp(res['pl'])}</b> on {gbp(res['staked'], False)} staked")
            comm = res.get("commission") or 0
            if res["status"] == "WINNER" and comm > 0:
                src = "Betfair's figure" if res.get("bf") else f"estimate at {COMMISSION:.0%}, Betfair's figure not in yet"
                lines.append(f"💸 Betfair commission −£{comm:.2f} ({src}) · before commission {gbp(res['pl'] + comm)}")
        else:
            lines.append(f"⏭ No bet on this race - {esc(self.why(r))}")
        aw = self.aw_paper_line(r)
        if aw:
            lines.append(aw)
            r["paper"]["shown"] = True
        lines += ["", "<b>Model top 3</b>"]
        rows = self.top3_rows(r)
        for x in rows:
            f = self.finish_of(r, x.get("horse_id"), x.get("horse"))
            pos = pos_txt(f.get("pos")) if f else "?"
            lg = legs.get(x["rank"])
            if lg and lg["status"] == "REMOVED":
                tail = "➖ withdrawn - bet void"
            elif lg and lg["stake"]:
                tail = f"{'✅' if lg['status'] == 'WINNER' else '❌'} £{lg['stake']:.0f} @ {(lg['price'] or 0):.2f} → <b>{gbp(lg['pl'])}</b>"
            elif x["rank"] < 3 and x.get("why"):
                tail = f"✗ not bet - {esc(x['why'])}"
            else:
                tail = "not bet"
            lines.append(f"{x['rank']}. {esc(x['horse'])} · {pos} · {tail}")
        if fin:
            w = fin[0]
            if betfair.norm(w["horse"]) not in [betfair.norm(x["horse"]) for x in rows]:
                lines.append(f"Winner: {esc(w['horse'])}" + (f" (SP {w['sp']:.2f})" if w.get("sp") else "") + " - not in the top 3")
        else:
            lines.append("Finishing positions not in yet")
        first = r.get("first_pick") or r.get("orig_pick")
        if first and first not in [x["horse"] for x in rows]:
            m0 = next((x for x in ((r.get("snaps") or {}).get("morning") or {}).get("top") or [] if x["horse"] == first), {})
            f = self.finish_of(r, m0.get("horse_id"), first)
            lines.append(f"(Morning #1 {esc(first)} finished {pos_txt(f.get('pos')) if f else '?'})")
        lq = self.liq_txt(r)
        if lq:
            lines.append(lq)
        sv = (r.get("variants") or {}).get("split")
        sp = self.split_txt(r)
        if sp:
            head, _, rest = sp.partition(" · Split test")
            if sv:
                lines.append(f"{head} · Split test backed {esc(', '.join(sv['horses']))} → <b>{gbp(sv['pl'])}</b> at BSP")
            else:
                lines.append(sp if rest.startswith(": no bet") else f"{head} · Split test: no bet (no Betfair SP result)")
        lines += ["", *self.today_lines(current=r)]
        self.send("\n".join(lines))

    def today_lines(self, current: dict | None = None) -> list[str]:
        """The day's P/L, said exactly: every race in the total (one whose result message hasn't gone out yet is
        named), money still running, and - live - a check against Betfair itself: balance + open stakes now minus the
        same at the start of the day. That figure doesn't move when a bet is placed, only when a race is paid out."""
        mode = self.mode
        races = sorted(self.day.get("races", {}).values(), key=lambda x: x["off_dt"])
        done = [(x, res) for x in races if (res := self.ledger(x, mode)[1])]
        pl = sum(res["pl"] for _, res in done)
        won = sum(res["status"] == "WINNER" for _, res in done)
        lost = sum(res["status"] == "LOSER" for _, res in done)
        lines = [f"📊 Today: <b>{gbp(pl)}</b> from {len(done)} settled race{'' if len(done) == 1 else 's'} ({won} won, {lost} lost)"]
        for x, res in done:
            if x is not current and not x.get("result_sent"):
                lines.append(f"   incl. {x['time']} {esc(x['course'])} {gbp(res['pl'])} - paid out, result message still to come")
        open_ = self.at_risk()
        if open_:
            lines.append(f"   {gbp(open_, False)} on races still running - not counted yet")
        if mode == "live":
            start, acct = self.start_of("live"), self.real_account()
            if start and acct:
                now = acct["available"] + acct["exposure"]
                diff = (now - start) - pl
                lines.append(f"💷 Betfair check: {gbp(now - start)} since the start of the day "
                             + ("✓ matches" if abs(diff) < 0.05 else
                                f"⚠ {gbp(abs(diff), False)} {'more' if diff > 0 else 'less'} than the bot's figure "
                                "(a race Betfair has paid but the bot hasn't settled yet, or money paid in/out)"))
        return lines

    def csv_row(self, r: dict) -> None:
        """Flat log for analysis: data/bot/races.csv, one row per race."""
        rows = self.top_rows(r)
        first = r.get("first_pick") or r.get("orig_pick") or r.get("pick")
        m0 = next((x for x in ((r.get("snaps") or {}).get("morning") or {}).get("top") or [] if x["horse"] == first), {})
        row = dict(date=self.day.get("date"), time=r["time"], course=r["course"], runners=r.get("runners"),
                   going=r.get("going"), race_type=r.get("race_type"), race_class=r.get("race_class"),
                   rating=r.get("rating"), state=r["state"], rule=self.rule_of(r.get("reason") or "") if r["state"] == "skipped" else "bet",
                   reason=r.get("reason") or r.get("decision"), decision_mins=r.get("decision_mins"),
                   first_pick=first, first_pos=(self.finish_of(r, m0.get("horse_id"), first) or {}).get("pos"),
                   first_bsp_pl=self.at_bsp(r, r.get("orig_sel") or m0.get("sel")).get("pl"),
                   final_pick=r.get("pick"), changes="; ".join(f"{c['at']} {c['frm']}>{c['to']}" for c in r.get("changes") or []),
                   bet_pl=(r.get("result") or {}).get("pl"), bet_mode=(r.get("result") or {}).get("mode"),
                   paper_pl=(self.ledger(r, "paper")[1] or {}).get("pl"), bet_price=(r.get("result") or {}).get("avg_price"),
                   place_price=(r.get("place") or {}).get("price"), place_pl=(r.get("place") or {}).get("pl"),
                   winner=next((x["horse"] for x in r.get("finish") or [] if x["pos"] == "1"), None),
                   backed=" + ".join(f"#{b['rank']} {b['horse']}" for b in r["bets"] if b.get("rank")),
                   stake=(r.get("stake_info") or {}).get("stake"), tier=(r.get("stake_info") or {}).get("tier"),
                   avail=(r.get("stake_info") or {}).get("avail"),
                   **{f"v_{k}": (r.get("variants") or {}).get(k, {}).get("pl") for k in VARIANT_NAMES})
        for i in range(3):
            x = rows[i] if i < len(rows) else {}
            f = self.finish_of(r, x.get("horse_id"), x.get("horse")) if x else {}
            b = self.at_bsp(r, x.get("sel")) if x else {}
            row.update({f"r{i+1}_horse": x.get("horse"), f"r{i+1}_p_top3": x.get("p_top3"), f"r{i+1}_p_win": x.get("p_win"),
                        f"r{i+1}_t10": x.get("base"), f"r{i+1}_t3": x.get("price"), f"r{i+1}_pos": f.get("pos"),
                        f"r{i+1}_bsp": b.get("bsp"), f"r{i+1}_bsp_pl": b.get("pl")})
        path = BOT_DIR / RACES_CSV
        if path.exists():  # columns changed -> start a new file, keep the old one
            with open(path) as fh:
                head = fh.readline().strip().split(",")
            if head != list(row):
                path.rename(path.with_name(f"races_until_{self.day.get('date')}_{datetime.now():%H%M}.csv"))
        new = not path.exists()
        try:
            with open(path, "a", newline="") as fh:
                w = csv.DictWriter(fh, fieldnames=list(row))
                if new:
                    w.writeheader()
                w.writerow(row)
        except OSError as e:
            log(f"csv write failed: {e}")
        self.strategy_row(r)

    def strategy_row(self, r: dict) -> None:
        """data/bot/strategy_log.csv: which strategy version decided each race, what it backed and the P/L."""
        aw = r.get("strategy") in (AW_STRATEGY, PAPER_DAY_STRATEGY)
        res = self.ledger(r, "paper" if aw else None)[1] or {}
        sv = strategy_of(r)
        row = dict(date=self.day.get("date"), time=r["time"], course=r["course"], strategy=sv,
                   strategy_desc=STRATEGIES.get(sv, ""), rule=r.get("rule") or "",
                   decision=r.get("decision") or "", backed=" + ".join(f"#{b['rank']} {b['horse']}" for b in ((r.get("paper") or {}).get("bets") if aw else r.get("bets")) or [] if b.get("rank")),
                   mode=res.get("mode") or self.mode, staked=res.get("staked"), pl=res.get("pl"))
        path = BOT_DIR / STRATEGY_LOG
        new = not path.exists()
        try:
            with open(path, "a", newline="") as fh:
                w = csv.DictWriter(fh, fieldnames=list(row))
                if new:
                    w.writeheader()
                w.writerow(row)
        except OSError as e:
            log(f"strategy log write failed: {e}")

    def insights_text(self) -> str:
        """Everything recorded so far, added up: which choice wins, whether changes and price moves matter."""
        days = [d if d["date"] != self.day.get("date") else self.day for d in self.all_days()]
        races = [r for d in days for r in d.get("races", {}).values() if r.get("finish") or r.get("bf_all")]
        def pos_n(r, x):
            p = (self.finish_of(r, x.get("horse_id"), x.get("horse")) or {}).get("pos", "")
            return int(p) if p.isdigit() else None
        def stat(items):  # items: (race, row) pairs
            n = len(items)
            if not n:
                return "none yet"
            ps = [pos_n(r, x) for r, x in items]
            won = sum(p == 1 for p in ps)
            top3 = sum(p is not None and p <= 3 for p in ps)
            pls = [self.at_bsp(r, x.get("sel")).get("pl") for r, x in items]
            pls = [p for p in pls if p is not None]
            return (f"{n} · won {won} ({won / n:.0%}) · top-3 {top3} ({top3 / n:.0%})"
                    + (f" · £{REF:.0f} win at BSP {gbp(sum(pls))}" if pls else ""))
        out = [f"<b>📈 Insights</b> · {len(races)} races with results"
               + (f" since {datetime.fromisoformat(days[0]['date']):%d %b}" if days else ""), ""]
        with_t3 = [r for r in races if (r.get("snaps") or {}).get("t3")]
        out.append("<b>Model choice at the decision</b> (T-3)")
        for k in (1, 2, 3):
            items = [(r, x) for r in with_t3 for x in r["snaps"]["t3"]["top"] if x["rank"] == k]
            out.append(f"#{k}: {stat(items)}")
        changed = [r for r in races if r.get("changes")]
        out += ["", f"<b>Pick changes</b> ({len(changed)} races)"]
        if changed:
            firsts, finals = [], []
            for r in changed:
                m0 = next((x for x in ((r.get("snaps") or {}).get("morning") or {}).get("top") or []
                           if x["horse"] == (r.get("first_pick") or r.get("orig_pick"))), None)
                if m0:
                    firsts.append((r, {**m0, "sel": r.get("orig_sel") or m0.get("sel")}))
                fin = next((x for x in self.top_rows(r) if x["horse"] == r.get("pick")), None)
                if fin:
                    finals.append((r, fin))
            out += [f"Morning pick: {stat(firsts)}", f"Final pick: {stat(finals)}"]
            for stage in ("T-15", "T-3"):
                n = sum(any(c["at"] == stage for c in r["changes"]) for r in changed)
                if n:
                    out.append(f"   changed at {stage}: {n}")
        buckets = {"shortened 2%+": [], "held (±2%)": [], "drifted 2%+": []}
        for r in with_t3:
            x = next((x for x in r["snaps"]["t3"]["top"] if x["horse"] == r.get("pick")), None)
            if x and x.get("base") and x.get("price"):
                m = x["price"] / x["base"] - 1
                buckets["shortened 2%+" if m < -HELD else ("drifted 2%+" if m > HELD else "held (±2%)")].append((r, x))
        out += ["", "<b>Pick's price T-10 → T-3</b> (any price)"] + [f"{k}: {stat(v)}" for k, v in buckets.items()]
        alt = []
        for r in with_t3:
            top = r["snaps"]["t3"]["top"]
            p1 = next((x for x in top if x["rank"] == 1), None)
            p2 = next((x for x in top if x["rank"] == 2), None)
            if p1 and p2 and p1.get("base") and p1.get("price") and p2.get("base") and p2.get("price"):
                if p1["price"] / p1["base"] - 1 > HELD and p2["price"] / p2["base"] - 1 <= HELD:
                    alt.append((r, p2))
        out += ["", "<b>Second choice idea</b> - #1 drifted but #2 held/shortened, back #2:", stat(alt)]
        bets = [res for r in races if (res := self.ledger(r)[1])]
        if bets:
            out += ["", f"<b>Actual bets ({self.mode})</b>: {len(bets)} · won {sum(x['status'] == 'WINNER' for x in bets)} · "
                        f"{gbp(sum(x['pl'] for x in bets))}"]
        out += self.variants_lines()
        out += self.review_lines(days, "all days", short=True)
        out += ["", "Full detail per race is saved in data/bot/races.csv"]
        return "\n".join(out)

    def send(self, text: str, **kw) -> None:
        """Telegram send that never breaks the betting loop: one retry, then just log it."""
        for attempt in (1, 2):
            try:
                return self.tg.send(text, **kw)
            except TelegramError as e:
                if attempt == 2:
                    log(f"telegram send failed ({e}): {text[:80]!r}")
                else:
                    time.sleep(2)

    def pl_text(self) -> str:
        """Today's profit/loss: only settled races count. Money on races still running is shown apart -
        it has left the balance but isn't a loss until the race settles."""
        races = sorted(self.day.get("races", {}).values(), key=lambda r: r["off_dt"])
        mine = lambda b: b.get("matched", 0) > 0 or b.get("unmatched", 0) > 0
        led = {r["race_id"]: self.ledger(r) for r in races}
        settled = [r for r in races if led[r["race_id"]][1]]
        running = [r for r in races if not led[r["race_id"]][1] and any(mine(b) for b in led[r["race_id"]][0])]
        pl = self.realised_today()
        staked = sum(led[r["race_id"]][1]["staked"] for r in settled)
        won = sum(led[r["race_id"]][1]["status"] == "WINNER" for r in settled)
        out = [f"<b>💰 Today's P/L · {datetime.now():%a %d %b}</b> · {'📝 PAPER' if self.mode == 'paper' else '💷 LIVE'}", "",
               f"Settled: <b>{gbp(pl)}</b>" + (f" ({pl / staked:+.1%} on {gbp(staked, False)} staked)" if staked else ""),
               f"{len(settled)} races bet · {won} won · {len(settled) - won} lost"]
        if settled:
            out.append("")
            for r in settled:
                res = led[r["race_id"]][1]
                icon = {"WINNER": "🏆", "LOSER": "❌", "REMOVED": "➖"}.get(res["status"], "")
                out.append(f"{icon} {r['time']} {esc(r['course'])} {gbp(res['pl'])}")
        on = self.at_risk()
        out += ["", f"⏱ <b>Still running: {gbp(on, False)}</b> on {len(running)} race{'s' if len(running) > 1 else ''} - not counted as a loss yet"
                if running else "⏱ Nothing running right now"]
        for r in running:
            bets = [b for b in led[r["race_id"]][0] if mine(b)]
            legs = " + ".join(f"#{b.get('rank')} {esc(b.get('horse'))} £{b['matched'] + b.get('unmatched', 0):.0f}"
                              + (f" @ {(b.get('avg_price') or b.get('price')):.2f}" if (b.get('avg_price') or b.get('price')) else " @ SP")
                              for b in bets)
            out.append(f"   {r['time']} {esc(r['course'])}: {legs}")
            for b in bets:
                pr = b.get("avg_price") or b.get("price")
                if pr:
                    stk = b["matched"] + b.get("unmatched", 0)
                    others = sum(x["matched"] + x.get("unmatched", 0) for x in bets if x is not b)
                    out.append(f"      if {esc(b.get('horse'))} wins: {gbp(stk * (pr - 1) * (1 - COMMISSION) - others)}")
        out.append("")
        try:
            if self.mode == "paper":
                bk = self.bank()
                cash = bk["balance"]
                out.append(f"Paper balance {gbp(cash, False)} + {gbp(on, False)} on running bets = <b>{gbp(cash + on, False)}</b>"
                           if on else f"Paper balance <b>{gbp(cash, False)}</b>")
            else:
                acct = bf_trade.account()
                out.append(f"Betfair {gbp(acct['available'], False)} available + {gbp(acct['exposure'], False)} on bets"
                           f" = <b>{gbp(acct['available'] + acct['exposure'], False)}</b>")
        except Exception:
            out.append("Balance unavailable right now")
        tops = sum((((r.get("paper") or {}).get("stake_info") if not any(b.get("mode") == "paper" for b in r["bets"])
                     else r.get("stake_info")) or {}).get("topup", 0) for r in races) if self.mode == "paper" else 0
        if self.start_of() is not None:
            out.append(f"Started today on {gbp(self.start_of(), False)}"
                       + (f" · topped up {gbp(tops, False)} today" if tops else ""))
        return "\n".join(out)

    # ── telegram views ──
    def status_line(self) -> str:
        mode = "📝 PAPER" if self.mode == "paper" else "💷 LIVE"
        run = "▶️ running" if self.settings["running"] else "⏸ paused"
        cap = " (lowered by you)" if self.stake_cap() and self.stake_cap() < self.normal_stake() else ""
        stop = " · 🛑 daily stop OFF" if self.mode == "live" and not self.stop_on() else ""
        aw = " · 🌙 evening AW on (you)" if self.aw_on() else ""
        days = f" · live {'/'.join(LIVE_DAYS)} only" if self.mode == "live" and len(LIVE_DAYS) < 7 else ""
        return f"{mode} · {run} · Top-2 · £{self.stake:.0f}/horse{cap}{stop}{aw}{days}"

    # ── 🌙 evening all-weather (v5): off by default every day; you can switch it on for tonight only ──
    def aw_on(self) -> bool:
        return bool((self.day or {}).get("aw_on"))

    def aw_evening(self, r: dict) -> bool:
        return evening_aw(r, aw_evening_start(self.day.get("races", {}).values()))

    def set_aw(self, on: bool) -> None:
        self.day["aw_on"] = on
        self.save()
        log(f"evening all-weather turned {'ON' if on else 'OFF'} by you for {self.day.get('date')}")

    def aw_view(self) -> tuple[str, list]:
        """🌙 evening all-weather: what's coming, how today's daytime AW and recent evenings went, and the on/off button."""
        today = self.day.get("date") or date.today().isoformat()
        races = sorted(self.day.get("races", {}).values(), key=lambda r: r["off_dt"])
        start = aw_evening_start(races)
        eve = [r for r in races if evening_aw(r, start) and not r.get("decision") and r["state"] in ("pending", "watching")]
        day_aw = [(r, aw_flat_pl(r)) for r in races if all_weather(r) and not evening_aw(r, start)]
        got = [(r, x) for r, x in day_aw if x and x[0]]
        n, pl, won = len(got), round(sum(x[1] for _, x in got), 2), sum(x[2] for _, x in got)
        hist = []
        for d in self.all_days(9):
            if not ("2026-11-20" <= (d.get("date") or "") < today):
                continue
            dr = list(d.get("races", {}).values())
            st = aw_evening_start(dr)
            ev = [x for x in (aw_flat_pl(r) for r in dr if evening_aw(r, st)) if x and x[0]]
            if ev:
                hist.append((d["date"], len(ev), round(sum(x[1] for x in ev), 2)))
        hist = hist[-7:]
        hpl = round(sum(h[2] for h in hist), 2)
        on = self.aw_on()
        lines = [f"🌙 <b>Evening all-weather</b> · <b>{'ON tonight (you)' if on else 'OFF'}</b>"]
        if eve:
            lines.append(f"{len(eve)} race{'s' if len(eve) != 1 else ''} to come · first {eve[0]['time']} {esc(eve[0]['course'])}, "
                         f"last {eve[-1]['time']} {esc(eve[-1]['course'])}")
        else:
            lines.append("No evening all-weather races left today.")
        if day_aw:
            lines.append(f"Today's daytime AW (not bet, £5/horse): {gbp(pl)} on {n} race{'s' if n != 1 else ''}, {won} won")
        if hist:
            lines.append(f"Last {len(hist)} evenings (£5/horse): <b>{gbp(hpl)}</b>, up on {sum(h[2] > 0 for h in hist)} · "
                         + " · ".join(f"{datetime.fromisoformat(dt):%a} {gbp(p)}" for dt, _, p in hist))
        lines.append("Off unless you switch it on. If on: normal rules and stake, tonight only (off again tomorrow).")
        btns = [[("🌙 Turn on for tonight", f"aw:on:{today}"), ("Leave off", "aw:keep")]] if not on else \
               [[("Turn back off", f"aw:off:{today}"), ("Keep on", "aw:keep")]]
        return "\n".join(lines), btns

    def aw_check(self) -> None:
        """Send the 🌙 heads-up once, AW_NOTE_MINS before the evening all-weather session starts."""
        if self.day.get("aw_note_sent"):
            return
        races = list(self.day.get("races", {}).values())
        start = aw_evening_start(races)
        eve = sorted((r for r in races if evening_aw(r, start) and not r.get("decision") and r["state"] in ("pending", "watching")),
                     key=lambda r: r["off_dt"])
        if not eve or (live.minutes_to_off(eve[0]) or 0) > AW_NOTE_MINS:
            return
        self.day["aw_note_sent"] = True
        text, btns = self.aw_view()
        self.send(text, inline=btns)

    def stake_view(self) -> None:
        normal = self.normal_stake()
        cap = self.stake_cap()
        lines = [f"<b>🎯 Stake</b> · {'📝 PAPER' if self.mode == 'paper' else '💷 LIVE'}",
                 f"Normal (ladder): <b>£{normal:.0f}/horse</b> · " + self.balance_lines()[-1].replace("🪜 ", "")]
        if cap and cap < normal:
            lines.append(f"Now: <b>£{cap:.0f}/horse - lowered by you</b> for this session")
        lines += ["", "You can lower it for this session (back to normal tomorrow morning or when you switch mode). "
                      "It can never go above the ladder.", "", self.ladder_text()]
        lower = [s for _, _, s in LADDER if s < normal]
        btns = [(f"£{s}", f"cap:{self.mode}:{s}") for s in lower]
        if cap and cap < normal:
            btns.append((f"Back to normal (£{normal:.0f})", f"cap:{self.mode}:normal"))
        stop = [[("🛑 Daily stop", "v:stop")]] if self.mode == "live" else []
        if not btns:
            lines.append("\nAlready at the lowest stake - nothing to lower.")
            return self.send("\n".join(lines), inline=stop) if stop else self.send("\n".join(lines), keyboard=MENU)
        self.send("\n".join(lines), inline=[btns[i:i + 3] for i in range(0, len(btns), 3)] + stop)

    def stop_view(self) -> None:
        if self.mode != "live":
            return self.send("<b>🛑 Daily stop</b>\nPaper has no daily stop - it bets every race. "
                             "The daily stop is only used in live mode.", keyboard=MENU)
        lvl = self.day_stop_level()
        what = f"stops live betting for today if you're down {gbp(lvl, False)} ({DAY_STOP:.0%} of today's start)" if lvl else f"stops at {DAY_STOP:.0%} of today's start"
        if self.stop_on():
            self.send(f"<b>🛑 Daily stop: ON</b>\nIt {what}.\n\nTurn it off for this session? It comes back on tomorrow "
                      "morning or when you switch mode.", inline=[[("Turn it off", "stop:off"), ("Leave it on", "stop:keep")]])
        else:
            self.send(f"<b>🛑 Daily stop: OFF</b> (you turned it off)\nWhen on, it {what}.",
                      inline=[[("Turn it back on", "stop:on"), ("Leave it off", "stop:keep")]])

    def balance_lines(self) -> list[str]:
        """The balance in use and its stake band. Live shows only Betfair; paper shows its own bank (plus the real wallet)."""
        acct = self.real_account()
        real = (gbp(acct["available"], False) + (f" (+{gbp(acct['exposure'], False)} on bets)" if acct["exposure"] else "")
                if acct else "unavailable right now")
        if self.mode == "live":
            active = (acct["available"] + acct["exposure"]) if acct else 0.0
            return [f"💷 Betfair (real): <b>{real}</b>", f"🪜 {self.tier_text(active)}"]
        bk = self.bank()
        on = self.at_risk("paper")
        dep = bk.get("deposited", START_BANK)
        return [f"📝 Paper: <b>{gbp(bk['balance'], False)}</b>" + (f" (+{gbp(on, False)} on bets)" if on else "")
                + f" · started today on {gbp(START_BANK, False)}" + (f", topped up {gbp(dep - START_BANK, False)}" if dep > START_BANK else "")
                + f" · net {gbp(bk['balance'] + on - dep)}",
                f"· 💷 Betfair (real): {real}",
                f"🪜 {self.tier_text(bk['balance'] + on)}"]

    def race_status(self, r: dict) -> str:
        st = r["state"]
        if st == "settled" or (st == "skipped" and self.ledger(r)[1]):
            res = self.ledger(r)[1]
            if not res:
                return f"✗ no {self.mode} bet"
            return {"WINNER": "🏆", "LOSER": "❌", "REMOVED": "➖"}.get(res["status"], "") + f" {gbp(res['pl'])}"
        if st == "skipped":
            return f"✗ {r['reason']}"
        if st == "off":
            return f"⏱ off · {gbp(sum(b['matched'] for b in r['bets']), False)} on"
        if st == "watching":
            base = r["baseline"]
            bits = ["👀 watching" + (f" · T-10 {base:.2f}" if base else "")]
            bits += [x for x in (r.get("decision"),) if x]
            return " · ".join(bits)
        if not r["pick"]:
            return "✗ no pick"
        if all_weather(r) and not self.aw_evening(r):
            return "📝 all-weather - paper only (#2 at 5-8, #3 at 8-20)"
        if all_weather(r) and not self.aw_on():
            return "✗ evening all-weather - off (not switched on)"
        g = r.get("guide")
        if g and novice_race(r) and jumps_race(r):
            if g <= MIN_PRICE:
                return f"✗ likely no bet (novice/maiden jumps, #1 evens or shorter now, {g:.2f})"
            if g <= NOV_SWAP_MAX:
                return f"✓ likely #2 only (novice/maiden jumps, #1 ~{g:.2f})"
        if g and g <= MIN_PRICE:
            return f"✗ likely no bet (#1 evens or shorter now, {g:.2f})"
        if g and novice_race(r) and g <= NOV_SWAP_MAX:
            return f"✓ likely #2 + #3 (novice/maiden, #1 ~{g:.2f})"
        if g and novice_race(r) and g > NOV_SWAP_MAX:
            return f"✓ likely #1 only (novice/maiden, #1 ~{g:.2f})"
        top = ((r.get("snaps") or {}).get("morning") or {}).get("top") or []
        two = next((x for x in top if x["rank"] == 2), None)
        return "✓ likely #1 + #2" + (f" · ~{g:.2f}" if g else "") + (f" & {esc(two['horse'])}" if two else "")

    def today_text(self, title: str = "🏇 Today's racing", upcoming: bool = False) -> str:
        races = sorted(self.day.get("races", {}).values(), key=lambda r: r["off_dt"])
        if upcoming:  # only races not yet decided / off
            races = [r for r in races if r["state"] in ("pending", "watching") and not r.get("bet_done")]
        lines = [f"<b>{title} · {datetime.now():%a %d %b}</b>", self.status_line(), ""]
        n_likely = 0
        for r in races:
            stt = self.race_status(r)
            n_likely += stt.startswith("✓")
            lines.append(f"<b>{r['time']} {esc(r['course'])}</b> · {esc(r['pick'] or '–')}")
            lines.append(f"   {esc(stt)}")
        if not races:
            lines.append("No races left today.")
        lines += ["", f"{n_likely} likely races · #1 and #2 are re-checked at T-15, T-10 and T-3"]
        return "\n".join(lines)

    def morning_text(self) -> str:
        return "Good morning 🐎\n" + "\n".join(self.balance_lines()) + "\n\n" + self.today_text("Today's likely bets")

    def day_pl(self, d: dict) -> tuple[int, int, float]:
        rs = [res for r in d.get("races", {}).values() if (res := self.ledger(r)[1])]
        return len(rs), sum(x["status"] == "WINNER" for x in rs), round(sum(x["pl"] for x in rs), 2)

    def account_text(self) -> str:
        out = ["<b>💷 Account</b> · " + ("📝 PAPER" if self.mode == "paper" else "💷 LIVE"), "", *self.balance_lines(),
               "", f"<b>Day by day</b> ({self.mode})"]
        days = [self.day if d["date"] == self.day.get("date") else d for d in self.all_days(10)]
        if self.day.get("date") not in [d["date"] for d in days]:
            days.append(self.day)
        total = 0.0
        for d in sorted(days, key=lambda d: d["date"], reverse=True):
            n, won, pl = self.day_pl(d)
            total += pl
            end = (d.get("end_balance") or {}).get(self.mode)
            when = f"{datetime.fromisoformat(d['date']):%a %d %b}"
            out.append(f"{when}: <b>{gbp(pl)}</b> · {n} races, {won} won" + (f" · ended {gbp(end, False)}" if end is not None else "")
                       if n else f"{when}: no bets")
        out += ["", f"Last {len(days)} days: <b>{gbp(total)}</b>"]
        return "\n".join(out)

    def summary_text(self, final: bool = False) -> str:
        races = sorted(self.day.get("races", {}).values(), key=lambda r: r["off_dt"])
        led = {r["race_id"]: self.ledger(r) for r in races}
        bet_races = [r for r in races if any(b["matched"] > 0 for b in led[r["race_id"]][0])]
        settled = [r for r in bet_races if led[r["race_id"]][1]]
        pl = sum(led[r["race_id"]][1]["pl"] for r in settled)
        staked = sum(led[r["race_id"]][1]["staked"] for r in settled)
        lines = [f"<b>📊 {'End of day' if final else 'Summary so far'} · {datetime.now():%a %d %b}</b>", self.status_line(), "",
                 f"P/L <b>{gbp(pl)}</b>" + (f" ({pl / staked:+.1%} on {gbp(staked, False)})" if staked else "")
                 + f" · {len(settled)} settled, {sum(led[r['race_id']][1]['status'] == 'WINNER' for r in settled)} won",
                 f"{len(races)} races · bet on {len(bet_races)} · skipped {sum(r['state'] == 'skipped' for r in races)}",
                 *self.balance_lines()]
        mt = self.max_tier_pl(settled, led)
        if mt:
            lines.append(f"💧 At max stake every race (top tier £{LADDER[-1][2]}/horse, or less where Betfair had less): "
                         f"<b>{gbp(mt[0])}</b> on {gbp(mt[1], False)} staked · {mt[2]} races"
                         + (f" ({mt[3]} without liquidity data left out)" if mt[3] else ""))
        by_sv: dict[str, list] = {}
        for r in settled:
            by_sv.setdefault(strategy_of(r), []).append(led[r["race_id"]][1]["pl"])
        if len(by_sv) > 1:  # rules changed during the day: P/L carries on, split shown by strategy
            lines += ["", "<b>By strategy</b> (rules changed today)"]
            lines += [f"{sv}: {gbp(sum(v))} on {len(v)} races · {esc(STRATEGIES.get(sv, ''))}" for sv, v in sorted(by_sv.items())]
        if bet_races:
            lines += ["", "<b>Bets</b>"]
            for r in bet_races:
                bets_, res = led[r["race_id"]]
                st = (({"WINNER": "🏆", "LOSER": "❌", "REMOVED": "➖"}.get(res["status"], "") + f" {gbp(res['pl'])}")
                      if res else "⏱ running")
                names = " + ".join(esc(b.get("horse") or r["pick"]) for b in bets_ if b["matched"] > 0 and not b.get("sp_bet"))
                lines.append(f"{st} · {r['time']} {esc(r['course'])} · {names}")
        lines += ["", "More detail: 📈 Insights"]
        return "\n".join(lines)

    @staticmethod
    def rule_of(reason: str) -> str:
        t = (reason or "").lower()
        for key, label in (("all-weather", "all-weather"),
                           ("jumps race, #1 evens", "novice/maiden jumps, #1 evens or shorter (v6)"), ("#1 evens or shorter (", "#1 evens or shorter (v7)"), ("drifted", "drifted since T-10"), ("evens", "evens or shorter"), ("over ", "over 8.0"),
                           ("thin", "thin market"), ("gap", "back/lay gap"), ("withdrawn", "pick withdrawn"),
                           ("refused", "refused (limits/balance)"), ("missed", "missed the window"),
                           ("suspended", "market suspended"), ("betfair", "not found on Betfair")):
            if key in t:
                return label
        return "other"

    def review_lines(self, days: list[dict], label: str, short: bool = False) -> list[str]:
        """Skipped picks and the original picks at Betfair SP, plus the paper place test."""
        rules: dict[str, list] = {}
        rep_new = rep_old = 0.0
        rep_n = rep_new_w = rep_old_w = 0
        place = []
        for d in days:
            for r in d.get("races", {}).values():
                sh = r.get("shadow") or {}
                if r["state"] == "skipped" and sh.get("status"):
                    rules.setdefault(self.rule_of(r["reason"]), []).append(sh)
                if sh.get("orig") and sh.get("status"):
                    rep_n += 1
                    rep_new += sh["pl"]
                    rep_old += sh["orig"]["pl"]
                    rep_new_w += sh["status"] == "WINNER"
                    rep_old_w += sh["orig"]["status"] == "WINNER"
                if (r.get("place") or {}).get("status"):
                    place.append(r["place"])
        out = []
        if rules:
            out += ["", f"<b>Skipped picks, if backed at BSP ({label})</b>"]
            for k, xs in sorted(rules.items(), key=lambda x: -len(x[1])):
                pl = sum(x["pl"] for x in xs)
                verdict_ = f"rule saved {gbp(-pl, False)}" if pl < 0 else f"rule cost {gbp(pl, False)}"
                out.append(f"{k}: {len(xs)} · won {sum(x['status'] == 'WINNER' for x in xs)} · "
                           f"would have made {gbp(pl)} → {verdict_}")
        if rep_n:
            out += ["", f"<b>Re-picks ({label}, at BSP)</b>",
                    f"{rep_n} changed · new pick won {rep_new_w} ({gbp(rep_new)}) · first pick won {rep_old_w} ({gbp(rep_old)})"]
        if place:
            pl = sum(x["pl"] for x in place)
            stk = sum(x["stake"] for x in place if x["status"] != "REMOVED")
            out += ["", f"<b>🧪 Place test ({label}, paper only)</b>",
                    f"{len(place)} bets · placed {sum(x['placed'] for x in place)} · P/L <b>{gbp(pl)}</b>"
                    + (f" ({pl / stk:+.1%})" if stk else "")]
        if not short:
            skipped = [r for d in days for r in d.get("races", {}).values() if r["state"] == "skipped"]
            reasons: dict[str, int] = {}
            for r in skipped:
                reasons[self.rule_of(r["reason"])] = reasons.get(self.rule_of(r["reason"]), 0) + 1
            if reasons and not rules:
                out += ["", "<b>Why races were skipped</b>"] + [f"{n} × {esc(k)}" for k, n in
                                                              sorted(reasons.items(), key=lambda x: -x[1])]
        return out

    def strategy_text(self) -> str:
        return f"""<b>📖 The strategy: Top-2</b>

<b>Back the model's #1 and #2 in every race</b>, equal stakes, about 3 minutes before the off.
• <b>T-15</b> - re-predicts with the latest prices and non-runners and finds the Betfair market.
• <b>T-10</b> - records every runner's Betfair price.
• <b>T-3.5 to T-1.5</b> - takes the model's #1 and #2 right now and applies the rules:
   - #1 evens or shorter ({MIN_PRICE:.1f} or less) → <b>no bet</b> (v7, 9 Dec; was: back #2 alone)
   - novice/maiden race with #1 at {NOV_SWAP_MAX:.1f} or under → back #2 + #3 instead of #1 + #2
   - (both added 25 Nov from the 20-25 Nov results: +£543 vs +£274 at £5/horse)
   - <b>v6 (8 Dec)</b> novice/maiden <b>jumps</b> races (hurdle, chase, bumper): #1 evens or shorter → no bet; #1 up to {NOV_SWAP_MAX:.1f} → back #2 alone (no #3). Flat races unchanged
   - <b>v7 (8 Dec)</b> novice/maiden race (flat or jumps) with #1 above {NOV_SWAP_MAX:.1f} → back #1 alone
   - <b>v7-AW (9 Dec)</b> all-weather races are bet on <b>paper only</b>, never live: the model's #2 if priced over 5.0 up to 8.0, #3 if over 8.0 up to 20.0, flat £{AW_STAKE:.0f} each, with the thin-market, drift and back/lay checks. While live, the paper balance holds only these bets
   - <b>Live days (14 Dec)</b>: live turf bets only on {'/'.join(LIVE_DAYS)}. On other days the same picks go to the paper record (paper bank, Betfair SP), so they're still tracked
   - race skipped if under £{MIN_MATCHED:,} has been matched
   - a horse is left out if it's evens or shorter, over {MAX_PRICE:.0f}, has drifted more than {MAX_DRIFT:.0%} since T-10, or the back/lay gap is over {MAX_SPREAD} ticks
• <b>Betfair SP</b> (11 Dec) - {'every bet goes on at Betfair SP, matched only if the SP is ' + str(LOC_MIN) + ' or bigger (otherwise it lapses and nothing is staked). The T-3 prices still decide which horses are backed; the price you get is the SP at the off. No liquidity cap applies to SP bets.' if SP_ALWAYS else 'off - bets go on at the T-3 back price.'}
• <b>Liquidity cap</b> {'(only when SP betting is off)' if SP_ALWAYS else ''} - it reads how much Betfair has available at the best price on each horse. Both horses get the same stake: the ladder stake, or the smaller of the two amounts available, whichever is lower. Never more than the market can take. Under £{MIN_STAKE:.0f} available → no bet.
• If Betfair suspends the market (e.g. a non-runner) it waits and decides when it reopens.
• <b>Final minute</b> (live, only when SP betting is off) - anything unmatched moves to Betfair SP, only matched at {LOC_MIN}+. Never bets in running.

<b>🪜 Stake ladder</b> (per horse, checked before every race. Each band has a gap below it, so one losing race alone doesn't drop a band you've just reached)
{self.ladder_text()}

<b>Safety</b>
• Starts on {gbp(START_BANK, False)}. Paper: when the balance can't cover a race's bets it's topped up by just enough (shown as "put in"). Live: it can't top itself up, so it skips the race and messages you to deposit.
• Daily stop (live only): stops live betting for the day once today's losses reach {DAY_STOP:.0%} of the day's starting balance (still reports every race). Paper never stops.
• Your overrides (🎯 Stake, 🛑 Daily stop): lower the stake below the ladder, or turn the daily stop off. They only last for the session you set them in - everything is back to normal every morning and whenever you switch between paper and live. The stake can never be set above the ladder.
• Balance checked before every race. A withdrawn horse voids its bet.
• Paper by default. Live is switched on in ⚙️ Strategy with a confirm; it then uses your real Betfair balance. Both balances are shown in Account and Summary in every mode.

<b>🧪 Paper comparisons</b> (each its own £50 bank, same ladder, at Betfair SP, no daily stop):
• <b>Plan test</b> - Top-2 with the same filters, but only in handicaps (not novice/maiden handicaps) and only when #1 is priced over {PLAN_MIN_1:.1f}. Every morning its paper bank is reset to a copy of your Betfair balance (same ladder and stake band), so each day compares like for like with your real account. Shown once a day only, as its own message after the evening summary.
• <b>Split test</b> - one horse per race. If the model rates #1 and #2 within {SPLIT_GAP * 100:.0f} points of each other to win (a close call), back #1. If #1 is further ahead, back #2 - the market usually agrees about a strong #1 and prices it short. Same filters. On 8,759 past races it made +9.6% at SP and was up in all 8 months (Top-2 +0.4%). Every race message shows which way it went. Review after about 2 weeks.
• <b>Split, but no #2 on Soft/Heavy</b> - the same, except it doesn't back #2 on Soft or Heavy going. In the history #2 lost money on that ground in every month (+10.7% overall vs +9.6%).
• Also: the old Top-2 rules (before 25 Nov) settled at SP, #1 + #2 + #3, Top-2 skipping the first quarter of races, #1 only, and #1 + #2 with no filters. See 📈 Insights.

Built from two days of results (17-18 Nov) - treat it as a test, not a proven edge."""

    # ── commands ──
    def handle(self, u: dict) -> None:
        if "data" in u:
            return self.handle_button(u)
        t = (u.get("text") or "").strip().lower()
        if "⏯" in t or t == "bot":
            return self.bot_view()
        if "reset" in t:
            return self.ask_reset()
        if "weather" in t:
            return self.send("All-weather betting is switched off in this version.", keyboard=MENU)
        if "p/l" in t or "profit" in t:
            self.send(self.pl_text(), inline=[[("📊 Summary", "v:summary"), ("💷 Account", "v:account"), ("📈 Insights", "v:insights")]])
        elif "races" in t:
            self.send(self.today_text("🏇 Races to come", upcoming=True), inline=[[("All of today's races", "v:today")]])
        elif any(k in t for k in ("account", "balance")):
            self.send(self.account_text(), keyboard=MENU)
        elif any(k in t for k in ("today", "racing")):
            self.send(self.today_text(), keyboard=MENU)
        elif "insight" in t:
            self.send(self.insights_text(), keyboard=MENU)
        elif "summary" in t:
            self.send(self.summary_text(), keyboard=MENU)
        elif "strategy" in t:
            self.strategy_view()
        elif "rules" in t or "help" in t:
            self.send(self.strategy_text(), keyboard=MENU)
        elif "mode" in t:
            self.send(f"<b>⚙️ Mode</b>\nNow: {self.status_line()}\n\n📝 Paper = real prices and decisions, no money.\n"
                         "💷 Live = real bets on Betfair, using your real Betfair balance.",
                         inline=[[("📝 Paper", "mode:paper"), ("💷 Live", "mode:live")]])
        elif "daily stop" in t or t in ("stop", "/stop"):
            self.stop_view()
        elif "stake" in t:
            self.stake_view()
        elif "pause" in t:
            self.pause()
        elif t in ("/start",):
            self.send(f"🐎 Horse bot\n{self.status_line()}\nUse the buttons below.", keyboard=MENU)
        elif "start" in t or "resume" in t:
            self.settings["running"] = True
            save_settings(self.settings)
            self.send(f"▶️ <b>Bot started</b>\n{self.status_line()}", keyboard=MENU)
        else:
            self.send("Use the buttons below.", keyboard=MENU)

    def strategy_view(self) -> None:
        """⚙️ Strategy: what's running, with the controls (mode, full rules, paper reset)."""
        lines = ["<b>⚙️ Strategy</b>", self.status_line(), "",
                 f"<b>{STRATEGY}</b>: {esc(STRATEGIES[STRATEGY])}",
                 "All-weather: <b>not bet</b>",
                 f"Mode: <b>{'📝 PAPER' if self.mode == 'paper' else '💷 LIVE'}</b>"]
        row = [("💷 Switch to live", "mode:live") if self.mode == "paper" else ("📝 Switch to paper", "mode:paper")]
        row2 = [("📖 Full rules", "v:rules")] + ([("🔄 Reset paper", "v:reset")] if self.mode == "paper" else [])
        self.send("\n".join(lines), inline=[row, row2])

    def bot_view(self) -> None:
        on = self.settings["running"]
        self.send(f"<b>⏯ Bot</b> · {'▶️ running' if on else '⏸ paused'}\n{self.status_line()}",
                  inline=[[("⏸ Pause", "bot:pause")] if on else [("▶️ Start", "bot:start")]])

    def ask_reset(self) -> None:
        if self.mode != "paper":
            self.send("The live balance is your Betfair account - only the paper balance can be reset.", keyboard=MENU)
        else:
            bk = self.bank()
            self.send(f"<b>🔄 Reset paper balance?</b>\nNow {gbp(bk['balance'], False)} · started {gbp(bk['deposited'], False)} · "
                      f"net {gbp(bk['balance'] + self.at_risk('paper') - bk['deposited'])}\n\nThis starts again at "
                      f"<b>{gbp(START_BANK, False)}</b> now. Bets still running won't pay into the new balance.",
                      inline=[[(f"Yes, reset to {gbp(START_BANK, False)}", "reset:yes"), ("Cancel", "reset:no")]])

    def handle_button(self, u: dict) -> None:
        data = u["data"]
        self.tg.answer(u["callback_id"])
        if data.startswith("v:") and data[2:] in VIEWS:
            return self.handle({"text": VIEWS[data[2:]]})
        if data == "bot:pause":
            return self.pause()
        if data == "bot:start":
            self.settings["running"] = True
            save_settings(self.settings)
            return self.send(f"▶️ <b>Bot started</b>\n{self.status_line()}", keyboard=MENU)
        if data == "reset:yes":
            old = self.bank()
            for r in self.day.get("races", {}).values():  # open paper bets belong to the old balance
                bets, res = self.ledger(r, "paper")
                if res is None:
                    for b in bets:
                        b["bank"] = False
            self.save_bank({"balance": START_BANK, "deposited": START_BANK, "tier": 0, "day": self.day.get("date"),
                            "created": datetime.now().isoformat(timespec="seconds")})
            self.set_start("paper", START_BANK, force=True)
            self.save()
            log(f"paper balance reset (was {old['balance']}, put in {old['deposited']})")
            self.send(f"🔄 Paper balance reset to <b>{gbp(START_BANK, False)}</b>\n"
                         f"(was {gbp(old['balance'], False)} with {gbp(old['deposited'], False)} put in)", keyboard=MENU)
        elif data == "reset:no":
            self.send("Balance left as it is.", keyboard=MENU)
        elif data == "mode:paper":
            self.settings["mode"] = "paper"
            self.clear_overrides("switched to paper")
            self.send(f"📝 Switched to <b>PAPER</b>\n{self.status_line()}", keyboard=MENU)
        elif data == "mode:live":
            self.send("⚠️ <b>Real money.</b> Switch to LIVE betting?\nFrom the next race the bot places real bets on Betfair "
                      "and sizes stakes from your real Betfair balance. Switch back any time in ⚙️ Strategy.",
                      inline=[[("Yes, go live", "mode:live!"), ("Cancel", "mode:cancel")]])
        elif data == "mode:live!":
            try:
                bal = gbp(bf_trade.funds(), False)
            except Exception as e:
                self.send(f"Couldn't read the Betfair balance ({esc(e)}) - staying in paper.", keyboard=MENU)
                return
            self.settings["mode"] = "live"
            self.clear_overrides("switched to live")
            try:  # live's own start for today (kept if you switch back and forth - the daily stop can't be reset by it)
                self.set_start("live", self.equity("live"))
            except Exception as e:
                log(f"couldn't read the live start balance: {e}")
            self.send(f"💷 <b>LIVE</b> · Betfair balance {bal}\n{self.status_line()}", keyboard=MENU)
        elif data.startswith("cap:"):
            _, m, v = data.split(":")
            if m != self.mode:
                return self.send(f"That button was for {m} mode - you're in {self.mode} now. Open 🎯 Stake again.", keyboard=MENU)
            normal = self.normal_stake()
            if v == "normal":
                self.set_override(cap=None)
                log(f"{self.mode} stake back to normal (£{normal:.0f})")
                return self.send(f"🎯 Stake back to normal: <b>£{normal:.0f}/horse</b>\n{self.status_line()}", keyboard=MENU)
            v = float(v)
            if v >= normal:  # never above (or equal to) the ladder - nothing to lower
                return self.send(f"Can't set £{v:.0f} - the normal stake is £{normal:.0f} and you can only go lower.", keyboard=MENU)
            self.set_override(cap=v)
            log(f"{self.mode} stake lowered by you to £{v:.0f} (normal £{normal:.0f})")
            self.send(f"🎯 Stake lowered to <b>£{v:.0f}/horse</b> for this session (normal £{normal:.0f}).\n"
                      f"Back to normal tomorrow morning or when you switch mode.\n{self.status_line()}", keyboard=MENU)
        elif data == "stop:off":
            if self.mode != "live":
                return self.send("Paper has no daily stop.", keyboard=MENU)
            self.send("⚠️ <b>Turn the daily stop off?</b>\nLive betting will carry on however much is lost today, "
                      "until you turn it back on, switch mode, or tomorrow morning.",
                      inline=[[("Yes, turn it off", "stop:off!"), ("Cancel", "stop:keep")]])
        elif data == "stop:off!":
            if self.mode != "live":
                return self.send("Paper has no daily stop.", keyboard=MENU)
            self.set_override(stop_off=True)
            self.warned = {w for w in self.warned if not w.startswith("daily stop")}
            log("live daily stop turned OFF by you")
            self.send(f"🛑 Daily stop <b>OFF</b> for this session.\n{self.status_line()}", keyboard=MENU)
        elif data == "stop:on":
            self.set_override(stop_off=False)
            self.warned = {w for w in self.warned if not w.startswith("daily stop")}
            log("live daily stop turned back ON by you")
            self.send(f"🛑 Daily stop <b>ON</b>.\n{self.status_line()}", keyboard=MENU)
        elif data == "stop:keep":
            self.send(f"Left as it is.\n{self.status_line()}", keyboard=MENU)
        elif data.startswith("aw:"):
            self.send(f"All-weather betting is switched off in this version.\n{self.status_line()}", keyboard=MENU)
        elif data == "mode:cancel":
            self.send(f"Staying in {self.mode.upper()}.", keyboard=MENU)

    def pause(self) -> None:
        self.settings["running"] = False
        save_settings(self.settings)
        cancelled = 0
        if self.mode == "live":
            for r in self.day.get("races", {}).values():
                if r["state"] == "watching" and any(b.get("unmatched") for b in r["bets"]):
                    try:
                        bf_trade.cancel_all(r["market_id"])
                        cancelled += 1
                    except Exception as e:
                        log(f"cancel failed: {e}")
        self.send(f"⏸ <b>Bot paused</b> - no new bets. Still watching and reporting."
                     + (f"\nCancelled unmatched orders in {cancelled} market(s)." if cancelled else "")
                     + "\nBets already matched stand.", keyboard=MENU)

    # ── main loop ──
    def run(self) -> None:
        log(f"bot starting · {self.status_line()}")
        self.send(f"🐎 <b>Bot online</b>\n{self.status_line()}", keyboard=MENU)
        if self.tf_tg:
            try:
                self.tf_tg.send(f"🎯 <b>Top-finish picks online</b> · {'ON' if self.tf_on() else 'OFF'}", keyboard=TF_MENU)
            except Exception as e:
                log(f"top-finish bot: {type(e).__name__}: {e}")
        errors = 0
        while True:
            try:
                today = date.today().isoformat()
                if self.prepared != today:
                    if self.day.get("date") != today:
                        self.day = self.load_day(today)
                        self.warned.clear()
                    if datetime.now().hour >= MORNING_HOUR:
                        self.prepare_day()
                        self.prepared = today
                for u in self.tg.updates(timeout=1):
                    self.handle(u)
                if self.tf_tg and time.time() - getattr(self, "last_tf_poll", 0) >= 3:
                    self.last_tf_poll = time.time()
                    try:
                        for u in self.tf_tg.updates(timeout=0):
                            self.tf_handle(u)
                    except Exception as e:  # the 🎯 bot must never stop the main one
                        log(f"top-finish bot: {type(e).__name__}: {e}")
                if self.day.get("races") is not None and time.time() - self.last_poll >= POLL_S:
                    self.last_poll = time.time()
                    self.tick()
                if time.time() - self.last_keepalive > 600:
                    self.last_keepalive = time.time()
                    try:
                        bf_trade.client().keep_alive()
                    except Exception:
                        betfair._client, betfair._login_failed = None, False  # log in again next call
                errors = 0
            except TelegramError as e:  # Telegram outage / network blip - harmless, keep going quietly
                log(f"telegram unavailable: {e}")
                time.sleep(10)
            except Exception as e:
                errors += 1
                log(f"error: {type(e).__name__}: {e}\n{traceback.format_exc()}")
                if errors == 3:
                    try:
                        self.send(f"⚠️ Bot hitting errors: {esc(type(e).__name__)}: {esc(str(e)[:200])}")
                    except Exception:
                        pass
                betfair._client, betfair._login_failed = None, False
                time.sleep(min(60, 5 * errors))


if __name__ == "__main__":
    try:
        Bot().run()
    except KeyboardInterrupt:
        log("stopped")
