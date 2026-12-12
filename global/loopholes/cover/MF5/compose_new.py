#!/usr/bin/env python3
"""cover composer: scenarios of several entities, countries and years (format cover/2) -> tax totals.

    python3 cover/bin/compose.py [--year 2026] [--jobs 4] [--lines] [--explain] < scenarios.jsonl > totals.jsonl

Each entity becomes one kernel `--global` line on its country's exe (the line's "year" picks the 2025 model or the
2026 key). Entity treatment comes from data/entity_treatment.json, overridden by data/requests.jsonl; flows between
entities follow data/flow_rules.json; cross-border flows take withholding from the source model, else data/wht.json,
capped by treaties, and relief from data/relief.json. Residence of companies and individuals: data/residence.json.
Usage and examples: cover/bin/README.md. Library use:

    sys.path.insert(0, "<cover>/bin"); import compose
    outs = compose.compose_all([scenario, ...], year=2026)
"""
import os, sys, json, subprocess, copy, argparse, re, fcntl
import concurrent.futures as cf

VERSION = "cover-compose 2.2"
H = os.path.expanduser("~/cmp20")
G = f"{H}/global"
COVER = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
DATA = f"{COVER}/data"
REGIONS = ["europe", "americas", "R4", "R5", "asiapac"]
FXFILE = os.path.join(os.path.dirname(COVER), "arbitrage", "loopB", "fx.json")
ALIAS = {"GB": "UK", "HK": "CN-HK", "MO": "CN-MO", "EL": "GR"}
ISO = {"UK": "GB", "CN-HK": "HK", "CN-MO": "MO"}
EU = {"AT", "BE", "BG", "HR", "CY", "CZ", "DK", "EE", "FI", "FR", "DE", "GR", "HU", "IE", "IT", "LV", "LT", "LU",
      "MT", "NL", "PL", "PT", "RO", "SK", "SI", "ES", "SE"}
EEA = EU | {"IS", "LI", "NO"}
CANON_KEYS = {"id", "year", "adults", "married", "children", "interest", "dividends", "capitalGains", "rentalIncome",
              "charitable", "pensionContributions", "cohabiting"}
TOP_LISTS = {"incomes", "assets", "disposals", "transfers", "purchases", "consumption", "property", "flows",
             "incomePayers", "importedGoods", "localGoods", "fxRates", "localRates", "date", "documents",
             "securitiesTrades", "gambling", "netWealth", "company"}
ENTITY_SKIP = {"id", "kind", "owners", "company", "incomes", "country", "treatment", "incorporatedIn", "managedIn",
               "incorporated", "principalPurpose", "beneficialOwner", "substance", "viewedAs", "peProfit"}
SCEN_STRUCT = {"id", "country", "year", "years", "household", "entities", "flows", "schema"}
FLOW_STRUCT = {"id", "from", "to", "kind", "amount", "asset", "person", "recipient"}
REC_LISTS = ("incomes", "disposals", "transfers", "purchases", "assets", "consumption")
# keys set on a source-country line by the composer itself (translation of the adult's residence)
SOURCE_SET = {"wages", "selfEmployment", "pension", "resident", "taxResident", "residenceCountry"}


# ---------------------------------------------------------------------------------------------- input registry
class Reg:
    """the input registry (registry/inputs.jsonl), read fresh on every compose_all call: which keys each record has,
    their type, who reads them and the older keys a concept key replaces. Pass-through of scenario values to the
    kernel lines is driven by it: a key registered for a record reaches the record of the line built from it."""

    def __init__(self, path):
        self.rec = {}            # record -> {top-level key: {"types", "read_by", "by", "subsumes"}}
        self.flow_asset = set()  # keys of a flow's `asset` read by the composer
        for r in _jsonl(path):
            rec, key = r.get("record"), str(r.get("key") or "")
            if not rec or not key:
                continue
            top = key.split(".")[0].split("<")[0]
            if rec == "flow" and key.startswith("asset."):
                self.flow_asset.add(key.split(".")[1])
            e = self.rec.setdefault(rec, {}).setdefault(top, {"types": set(), "read_by": set(), "by": set(),
                                                              "subsumes": {}, "concept": False})
            if r.get("type"):
                e["types"].add(r["type"])
            e["read_by"] |= set(r.get("read_by") or [])
            if r.get("by"):
                e["by"].add(r["by"])
            if isinstance(r.get("subsumes"), dict):
                e["subsumes"].update(r["subsumes"])
            e["concept"] = e["concept"] or bool(r.get("concept"))
        fl = set(self.rec.get("flow", {}))
        self.flow_skip = FLOW_STRUCT | fl
        sc = self.rec.get("scenario", {})
        # scenario keys a model or the kernel reads (not those only the composer reads)
        self.scen_pass = {k for k, e in sc.items() if e["read_by"] - {"composer"}} - SCEN_STRUCT
        # an adult's residence: the composer's residence inputs, the cross-border and time concepts read on the
        # adult (all relative to the country of residence) and the keys they replace
        ad = self.rec.get("adult", {})
        res = {k for k, e in ad.items() if e["read_by"] == {"composer"}} | SOURCE_SET
        for k, e in ad.items():
            if e["concept"] and "CXX" in e["by"]:
                res.add(k)
                res |= set(e["subsumes"])
        self.residence_keys = res

    def has(self, rec, k):
        return k in self.rec.get(rec, {})

    def amount(self, rec, k):
        return "amount" in self.rec.get(rec, {}).get(k, {}).get("types", ())

    def attrs(self, rec, srcs):
        """the values of `srcs` (pairs (dict, is_flow)) registered for record `rec`, for a record the composer builds
        from a flow; a composer key of the flow (or of its asset) that a concept key of `rec` replaces is translated
        into the concept key (asset `acquired` -> disposals `acquisitionDate`)"""
        keys = self.rec.get(rec, {})
        out = {}
        for s, is_flow in srcs:
            if not isinstance(s, dict):
                continue
            for k, v in s.items():
                if (is_flow and k in self.flow_skip) or k not in keys or k.startswith("_"):
                    continue
                out.setdefault(k, copy.deepcopy(v))
        for c, e in keys.items():
            for old, val in e["subsumes"].items():
                for s, is_flow in srcs:
                    if not isinstance(s, dict) or old not in s or c in out:
                        continue
                    if old not in (self.rec.get("flow", {}) if is_flow else self.flow_asset):
                        continue
                    out[c] = copy.deepcopy(s[old]) if val is True else val
        return out


REG = None          # the registry of the current compose_all call
PASS_OFF = set()    # COVER_PASS_OFF: pass-through groups switched off (compat checks only; "all" = composer 2.1)


def off(group):
    return "all" in PASS_OFF or group in PASS_OFF


def law_as_of(sc):
    """the date the composer's dated rules are read on: `lawAsOf` (which also goes to every line); else the day
    before `lawBefore`; else 31 December before the year of `law: "pre-<year>"` (these two date the composer's
    rules only); None when the scenario gives none"""
    if sc.get("lawAsOf"):
        return str(sc["lawAsOf"])[:10]
    lb = sc.get("lawBefore")
    law = str(sc.get("law") or "")
    if not lb and law.startswith("pre-") and law[4:8].isdigit():
        lb = f"{law[4:8]}-01-01"
    if lb:
        import datetime
        return (datetime.date.fromisoformat(str(lb)[:10]) - datetime.timedelta(days=1)).isoformat()
    return None


def cc_norm(cc):
    cc = str(cc or "").upper()
    return ALIAS.get(cc, cc)


def iso(cc):
    return ISO.get(cc, cc)


def _load(p, d):
    try:
        with open(p) as f:
            return json.load(f)
    except Exception:
        return d


def _jsonl(p):
    out = []
    try:
        with open(p) as f:
            for l in f:
                l = l.strip()
                if l:
                    try:
                        out.append(json.loads(l))
                    except Exception:
                        pass
    except Exception:
        pass
    return out


FX = _load(FXFILE, {})


def data():
    """the data files, read fresh on every compose_all call (requests apply as soon as they are appended)"""
    d = {k: _load(f"{DATA}/{f}.json", {}) for k, f in
         [("treat", "entity_treatment"), ("rules", "flow_rules"), ("wht", "wht"), ("relief", "relief"),
          ("res", "residence"), ("nocit", "no_cit"), ("vatp", "vat_place"), ("x", "xrules")]}
    for r in _jsonl(f"{DATA}/requests.jsonl"):
        cc, kind, t = cc_norm(r.get("cc") or r.get("country")), r.get("kind"), r.get("treatment")
        if cc and kind and t in ("opaque", "transparent", "exempt", "model", "pe"):
            d["treat"].setdefault(cc, {})[kind] = t
        if cc and kind and r.get("entityKind"):
            d["treat"].setdefault("entityKindAs", {}).setdefault(cc, {})[kind] = r["entityKind"]
    return d


# ---------------------------------------------------------------------------------------------- exes and meta
def exes():
    out = {}
    for r in REGIONS:
        d = f"{G}/{r}"
        if not os.path.isdir(d):
            continue
        for sub in sorted(os.listdir(d)):
            if not re.fullmatch(r"[a-z]{2}(-[a-z]{2})?", sub):
                continue
            b = f"{d}/{sub}/lean/.lake/build/bin/{sub.replace('-', '')}global"
            if os.path.isfile(b) and os.access(b, os.X_OK):
                out[sub.upper()] = b
    return out


_EXES = None
_META = None
META_FILE = f"{DATA}/meta.json"
PROBE_FILE = f"{DATA}/probes.json"
LOCK = f"{DATA}/.cache.lock"


def _save_merge(path, upd):
    """merge `upd` into a shared JSON cache under a lock (several reviewers run the composer at once)"""
    try:
        with open(LOCK, "a") as lk:
            fcntl.flock(lk, fcntl.LOCK_EX)
            cur = _load(path, {})
            cur.update(upd)
            tmp = f"{path}.{os.getpid()}.tmp"
            with open(tmp, "w") as f:
                json.dump(cur, f, indent=0, sort_keys=True)
            os.replace(tmp, path)
    except Exception:
        pass


def exe_of(cc):
    global _EXES
    if _EXES is None:
        _EXES = exes()
    return _EXES.get(cc_norm(cc))


def _hh(Y, W, **kw):
    h = {"year": Y, "adults": [{"age": 45, "wages": W, "selfEmployment": 0, "pension": 0}], "married": False,
         "children": [], "interest": 0, "dividends": 0, "capitalGains": 0, "rentalIncome": 0, "charitable": 0,
         "pensionContributions": 0}
    h.update(kw)
    return h


def meta(cc):
    """{exe, mtime, years, currency, fx} for a country (cached in data/meta.json, refreshed when the exe changes)"""
    global _META
    cc = cc_norm(cc)
    if _META is None:
        _META = _load(META_FILE, {})
    exe = exe_of(cc)
    if not exe:
        return None
    mt = int(os.path.getmtime(exe))
    m = _META.get(cc)
    if m and m.get("exe") == exe and m.get("mtime") == mt and m.get("currency"):
        return m
    m = {"exe": exe, "mtime": mt, "years": [2025], "currency": None}
    try:
        r = subprocess.run([exe, "--global", "--years"], stdin=subprocess.DEVNULL, capture_output=True, text=True,
                           timeout=120)
        y = json.loads(r.stdout.splitlines()[0])
        m["years"] = sorted(int(v) for v in y.get("years", [2025]))
    except Exception as ex:
        m["yearsError"] = str(ex)[:120]
    for args in (["--global", "--version"], ["--version"]):
        try:
            r = subprocess.run([exe, *args], stdin=subprocess.DEVNULL, capture_output=True, text=True, timeout=60)
            m["currency"] = json.loads(r.stdout.splitlines()[0]).get("currency")
            if m["currency"]:
                break
        except Exception:
            pass
    if not m.get("currency"):
        o = run_exe(exe, [{"id": "v", "schema": "global/2.0", "entity": "household", "year": m["years"][-1],
                           "household": _hh(m["years"][-1], 1000)}])[0]
        m["currency"] = o.get("currency")
    m["fx"] = FX.get(m.get("currency") or "")
    _META[cc] = m
    _save_merge(META_FILE, {cc: m})
    return m


def year_key(cc, Y):
    m = meta(cc)
    ys = (m or {}).get("years") or [2025]
    if Y in ys:
        return Y, None
    lower = [y for y in ys if y <= Y]
    k = max(lower) if lower else min(ys)
    return k, f"{cc}: no {Y} key; the {k} key was used"


_NOCIT = None


def cur_of(cc):
    """the currency of a country's lines (its model's; data/no_cit.json's for a jurisdiction without a model)"""
    global _NOCIT
    m = meta(cc) if cc else None
    if m and m.get("currency"):
        return m["currency"]
    if _NOCIT is None:
        _NOCIT = _load(f"{DATA}/no_cit.json", {})
    e = _NOCIT.get(cc_norm(cc or ""))
    if isinstance(e, list):
        e = e[0] if e else None
    return (e or {}).get("currency") if isinstance(e, dict) else None


def cv(x, from_cc, to_cc):
    """convert an amount between two countries' currencies at the 2025 average rates (fx.json, units per USD)"""
    a, b = cur_of(from_cc), cur_of(to_cc)
    if not a or not b or a == b or not FX.get(a) or not FX.get(b):
        return int(x)
    return int(round(x / FX[a] * FX[b]))


def to_usd(cc, x, cur=None):
    fx = FX.get(cur) if cur else (meta(cc) or {}).get("fx")
    return round(x / fx, 2) if fx else None


def ref_wage(cc):
    try:
        sys.path.insert(0, f"{H}/tests/tools")
        import ft_common as F
        return int(float(F.scale_of(cc_norm(cc))))
    except Exception:
        fx = (meta(cc) or {}).get("fx") or 1.0
        return int(50000 * fx)


# ---------------------------------------------------------------------------------------------- running exes

# MF (2026-11-25): a year key that computes in another currency than the country's lines. Bulgaria adopted the euro
# on 1. 1. 2026 (ЗВЕРБ чл. 12-13: 1 EUR = 1,95583 BGN), so the BG 2026 key computes in EUR while every BG amount of a
# scenario (and data/meta.json) is in BGN. At the exe boundary each 2026 BG line's amounts (registry type "amount",
# plus the kernel's money fields) are converted to EUR at the fixed rate and the output's amounts back to BGN.
KEY_CURRENCY = {("/europe/bg/lean/", 2026): (1.95583, "BGN")}
_AMT_KEYS = None


def _amount_keys():
    global _AMT_KEYS
    if _AMT_KEYS is None:
        ks = set()
        try:
            for l in open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "registry", "inputs.jsonl")):
                j = json.loads(l)
                if j.get("type") == "amount":
                    ks.add(str(j.get("key", "")).split(".")[-1])
        except Exception:
            pass
        ks |= {"wages", "selfEmployment", "pension", "interest", "dividends", "capitalGains", "rentalIncome",
               "charitable", "pensionContributions", "amount", "value", "assessed", "proceeds", "cost", "costs",
               "price", "turnover", "profit", "payroll", "annualValue", "debt", "homeValue", "businessValue"}
        _AMT_KEYS = ks
    return _AMT_KEYS


def _scale_in(o, f):
    if isinstance(o, dict):
        r = {}
        for k, v in o.items():
            if k == "prior" and isinstance(v, list):
                r[k] = [[int(round(p[0] / f))] + list(p[1:]) if isinstance(p, list) and p else p for p in v]
            elif k in _amount_keys() and isinstance(v, (int, float)) and not isinstance(v, bool):
                r[k] = int(round(v / f))
            else:
                r[k] = _scale_in(v, f)
        return r
    if isinstance(o, list):
        return [_scale_in(x, f) for x in o]
    return o


_OUT_MONEY = ("base", "relieved", "gross", "credit", "due", "total", "net", "benefits", "tax")


def _scale_out(o, f):
    if not isinstance(o, dict):
        return o
    r = dict(o)
    for k in ("total", "net", "gross", "benefits"):
        if isinstance(r.get(k), (int, float)) and not isinstance(r.get(k), bool):
            r[k] = int(round(r[k] * f))
    for k in ("byOecd", "borne"):
        if isinstance(r.get(k), dict):
            r[k] = {a: (int(round(b * f)) if isinstance(b, (int, float)) and not isinstance(b, bool) else b) for a, b in r[k].items()}
    if isinstance(r.get("taxes"), list):
        r["taxes"] = [{a: (int(round(b * f)) if a in _OUT_MONEY and isinstance(b, (int, float)) and not isinstance(b, bool) else b)
                       for a, b in t.items()} if isinstance(t, dict) else t for t in r["taxes"]]
    r["keyCurrencyFactor"] = f
    r["keyCurrency"] = r.get("currency")
    return r


def _key_factor(exe, line):
    y = line.get("year") or (line.get("household") or {}).get("year") if isinstance(line, dict) else None
    for (frag, yy), f in KEY_CURRENCY.items():
        if frag in exe and y == yy:
            return f
    return None


def _scale_out_cur(o, fc):
    r = _scale_out(o, fc[0])
    r["currency"] = fc[1]
    return r


def run_exe(exe, lines, timeout=1800):
    """run kernel lines through one exe; one output per line (a line the exe rejects gets {"error"})"""
    if not lines:
        return []
    facs = [_key_factor(exe, l) for l in lines]
    if any(facs):
        outs = run_exe_plain(exe, [_scale_in(l, f[0]) if f else l for l, f in zip(lines, facs)], timeout)
        return [_scale_out_cur(o, f) if f and "error" not in o else o for o, f in zip(outs, facs)]
    return run_exe_plain(exe, lines, timeout)


def run_exe_plain(exe, lines, timeout=1800):
    if not lines:
        return []
    inp = "".join(json.dumps(l) + "\n" for l in lines)
    err = ""
    outs = []
    try:
        r = subprocess.run([exe, "--global"], input=inp, capture_output=True, text=True, timeout=timeout)
        for l in r.stdout.splitlines():
            if l.strip():
                try:
                    outs.append(json.loads(l))
                except Exception:
                    outs.append({"error": "unparseable output"})
        err = r.stderr[-200:]
    except Exception as ex:
        err = str(ex)[:200]
    if len(outs) == len(lines):
        return outs
    if len(lines) == 1:
        return [{"error": f"exe gave {len(outs)} outputs: {err}"}]
    return [o for l in lines for o in run_exe_plain(exe, [l], timeout)]


def run_batches(batches, jobs=4):
    """batches: {exe: [line]} -> {line id: output}; at most `jobs` exes at once (the build server is shared)"""
    res = {}

    def one(item):
        exe, ls = item
        return ls, run_exe(exe, ls)
    with cf.ThreadPoolExecutor(max(1, jobs)) as ex:
        for ls, outs in ex.map(one, list(batches.items())):
            for l, o in zip(ls, outs):
                res[l["id"]] = o
    return res


# ---------------------------------------------------------------------------------------------- probes
_PROBES = None


def _sig(o):
    return (o.get("total"), json.dumps(o.get("byOecd"), sort_keys=True),
            sorted((t.get("oecd"), t.get("tax"), t.get("due")) for t in o.get("taxes", []) or []))


def _itax(o, names=None):
    """income tax on the entity itself (1100/1200, bearer entity): what a foreign tax credit is set against;
    `names`: only the charges whose tax name starts with one of them (relief.json creditAgainst)"""
    return sum(int(t.get("due", 0)) for t in o.get("taxes", []) or []
               if t.get("oecd") in ("1100", "1200") and t.get("bearer", "entity") == "entity" and
               (not names or any(str(t.get("tax", "")).startswith(x) for x in names)))


def probe(cc, Y, what):
    """does the model read an input? 'inc:<kind>' (incomes record), 'incf:<kind>' (foreign incomes record),
    'credit:<kind>' (foreign record's withheld reduces the tax), 'disp' (a disposals record). Cached per exe build."""
    global _PROBES
    cc = cc_norm(cc)
    m = meta(cc)
    if not m:
        return False
    if _PROBES is None:
        _PROBES = _load(PROBE_FILE, {})
    key = f"{cc}|{Y}|{what}|{m['mtime']}"
    if key in _PROBES:
        return _PROBES[key]
    W = ref_wage(cc)
    base = {"id": "p0", "schema": "global/2.0", "entity": "household", "year": Y, "household": _hh(Y, W)}
    lines = [base]
    if what.startswith(("inc:", "incf:", "credit:")):
        kind = what.split(":", 1)[1]
        f = not what.startswith("inc:")
        lines.append(dict(base, id="p1", incomes=[{"kind": kind, "amount": W, "person": 0, "foreign": f,
                                                   "withheld": 0}]))
        if what.startswith("credit:"):
            lines.append(dict(base, id="p2", incomes=[{"kind": kind, "amount": W, "person": 0, "foreign": True,
                                                       "withheld": W // 10}]))
    elif what == "disp":
        lines.append(dict(base, id="p1", disposals=[{"kind": "other", "proceeds": 2 * W, "cost": W,
                                                     "heldMonths": 30, "person": 0}]))
    outs = run_exe(m["exe"], lines)
    if any("error" in o for o in outs):
        v = False
    elif what.startswith("credit:"):
        v = _sig(outs[0]) != _sig(outs[1]) and _itax(outs[2]) < _itax(outs[1])
    else:
        v = _sig(outs[0]) != _sig(outs[1])
    _PROBES[key] = v
    _save_merge(PROBE_FILE, {key: v})
    return v


# ---------------------------------------------------------------------------------------------- rules and data
def law_date(sc, Y, default):
    """the date the composer's dated rules are read on: 'lawAsOf'; else the day before 'lawBefore' (or 'law':
    'pre-<year>', meaning before 1 January of that year) when the scenario gives one; else `default`"""
    if off("scenario"):
        return law_as_of({k: sc.get(k) for k in ("lawBefore", "law")}) or default
    return law_as_of(sc) or default


def in_window(e, date):
    return (not e.get("from") or e["from"] <= date) and (not e.get("until") or date <= e["until"])


def treatment(D, cc, kind):
    if kind == "household":
        return "household"
    t = (D["treat"].get(cc) or {}).get(kind) or (D["treat"].get("*") or {}).get(kind)
    if t in ("opaque", "transparent", "exempt", "model", "pe"):
        return t
    return {"company": "opaque", "captive": "opaque", "branch": "pe", "partnership": "transparent",
            "llp": "transparent"}.get(kind, "model")


def rule(D, cc, kind, side):
    """flow rule: the country override, else the default (data/flow_rules.json)"""
    R = D["rules"]
    o = ((R.get("countries") or {}).get(cc) or {}).get(kind, {})
    d = (R.get("kinds") or {}).get(kind, {})
    return o.get(side, d.get(side))


PAYKIND = {"dividend": "dividend", "distribution": "dividend", "interest": "interest", "royalty": "royalty",
           "rent": "rent", "managementFee": "services", "commission": "services", "services": "services",
           "premium": "other", "buyback": "dividend", "liquidation": "dividend", "pensionContribution": "pension",
           "other": "other", "profitShare": "other"}
SOURCE_RUN_KINDS = {"salary", "bonus"}        # taxed by the source country on a non-resident's return
# A transparent entity's payment to one of its own partners for work (and, where the statute says so, for a loan or
# for letting an asset) is that partner's share of the profit, allocated to the partner ahead of the others: not a
# salary, fee or rent of the partner (a partner is not an employee of the firm). Default: kinds for work. DE: EStG
# s. 15 (1) sentence 1 no. 2 (payments for services, loans and letting of assets); AT: EStG 1988 s. 23 no. 2 (same).
# UK: ITTOIA 2005 s. 850 (the firm's profit shared among the partners); US: IRC s. 707 (c) (guaranteed payments,
# income from the partnership's business; payments under s. 707 (a), such as rent, keep their character).
PARTNER_WORK = {"salary", "bonus", "commission", "managementFee", "services", "premium", "profitShare"}
PARTNER_ALL = {"DE": PARTNER_WORK | {"interest", "rent", "royalty"}, "AT": PARTNER_WORK | {"interest", "rent", "royalty"}}


def treaty(D, src, res, date):
    """the treaty entry between src (source) and res (residence) in force on `date`, or None"""
    W = D["wht"]
    for a, b in ((src, res), (res, src)):
        t = (((W.get(a) or {}).get("treaties") or {}).get(b))
        if t is None:
            continue
        ts = t if isinstance(t, list) else [t]
        for e in ts:
            if in_window(e, date) and (a == src or not e.get("asymmetric")):
                return e
    return None


def treaty_benefit_ok(t, recip):
    """treaty entitlement tests on the recipient entity: principal purpose test, limitation on benefits, beneficial
    ownership (inputs on the entity: principalPurpose, substance {expenditure, employees}, beneficialOwner)"""
    if not t:
        return False, None
    r = recip or {}
    if r.get("beneficialOwner") is False:
        return False, "recipient is not the beneficial owner"
    if t.get("ppt") and r.get("principalPurpose"):
        return False, f"principal purpose test ({t.get('ppt') if isinstance(t.get('ppt'), str) else 'treaty'})"
    lob = t.get("lob")
    if lob:
        sub = r.get("substance") or {}
        if "expenditureMin" in lob and int(sub.get("expenditure", 0)) < int(lob["expenditureMin"]) and \
                not sub.get("listed"):
            return False, f"limitation on benefits: expenditure below {lob['expenditureMin']} ({lob.get('statute', '')})"
        if "employeesMin" in lob and int(sub.get("employees", 0)) < int(lob["employeesMin"]):
            return False, f"limitation on benefits: employees below {lob['employeesMin']}"
    return True, None


def directive_cap(src, res, kind, to_company, stake_bp, date):
    if to_company and src in EU and res in EU and src != res:
        if kind == "dividend" and stake_bp >= 1000:
            return 0, "Directive 2011/96/EU art. 5 (parent holding >= 10 %)"
        if kind in ("interest", "royalty") and stake_bp >= 2500:
            return 0, "Directive 2003/49/EC art. 1 (associated companies, >= 25 %)"
    if to_company and {src, res} <= ({"CH"} | EU) and "CH" in (src, res) and src != res:
        if kind == "dividend" and stake_bp >= 2500:
            return 0, "EU-CH Agreement (2015) art. 9 (1) (parent holding >= 25 %, two years)"
        if kind in ("interest", "royalty") and stake_bp >= 2500:
            return 0, "EU-CH Agreement (2015) art. 9 (2) (associated companies >= 25 %)"
    return None, None


def treaty_cap(D, src, res, kind, to_company, stake_bp, date, recip=None):
    """the treaty (or EU directive) cap in bp on source tax, None when none applies"""
    c, why = directive_cap(src, res, kind, to_company, stake_bp, date)
    if c is not None:
        return c, why
    t = treaty(D, src, res, date)
    if t is None:
        return None, None
    ok, why = treaty_benefit_ok(t, recip)
    if not ok:
        return None, f"treaty {src}-{res} not available: {why}"
    cap = t.get(kind)
    if cap is None and kind in ("services", "other"):
        cap = t.get("other")
    if isinstance(cap, dict):
        q = cap.get("qualifying")
        if cap.get("exemptStakeBp") is not None and to_company and stake_bp >= int(cap["exemptStakeBp"]):
            cap = cap.get("exempt", 0)
        elif q is not None and to_company and stake_bp >= int(cap.get("minStakeBp", 1000)):
            cap = q
        else:
            cap = cap.get("portfolio", cap.get("rate"))
    if cap is None:
        return None, None
    return int(cap), f"treaty {src}-{res} ({t.get('source', 'wht.json')})"


def domestic_wht(D, src, kind, to_company):
    s = D["wht"].get(src) or {}
    dom = (s.get("domestic") or {}).get(kind)
    if isinstance(dom, dict):
        dom = dom.get("company" if to_company else "individual", dom.get("rate"))
    if dom is None:
        return None, None
    return int(dom), f"{src} domestic withholding on {kind} {int(dom) / 100:g} % ({s.get('source', 'wht.json')})"


def relief_method(D, res, who, kind, fr, date):
    """credit | exemption | none | remittance, from data/relief.json (conditions: minStakeBp, sources, notSources,
    lowTaxBelowBp, from/until; 'else' when not met)"""
    R = D["relief"]
    cands = [((R.get(res) or {}).get(who) or {}).get(kind), ((R.get(res) or {}).get(who) or {}).get("*"),
             ((R.get("*") or {}).get(who) or {}).get(kind), ((R.get("*") or {}).get(who) or {}).get("*")]
    for c in cands:
        if c is None:
            continue
        while isinstance(c, list):
            c = next((e for e in c if in_window(e, date)), None)
            if c is None:
                break
        if c is None:
            continue
        if isinstance(c, str):
            return c, None
        if c.get("method") == "remittance":
            fr["_remitRule"] = c.get("rule", "anyYear")
        ok = True
        if "minStakeBp" in c and int(fr.get("stakeBp", 0)) < int(c["minStakeBp"]):
            ok = False
        if "sources" in c and iso(fr.get("src")) not in c["sources"] and fr.get("src") not in c["sources"]:
            ok = False
        if "notSources" in c and (iso(fr.get("src")) in c["notSources"] or fr.get("src") in c["notSources"]):
            ok = False
        if c.get("treatyOnly") and not fr.get("treaty"):
            ok = False
        if not in_window(c, date):
            ok = False
        m = c.get("method", "credit") if ok else c.get("else", "credit")
        return m, c.get("statute")
    return "credit", None


# ---------------------------------------------------------------------------------------------- residence
def company_rule(D, c, date, inc_date=None):
    rules = ((D["res"].get(c) or {}).get("company")) or [{"test": ["incorporation", "management"]}]
    for e in rules:
        if not in_window(e, date):
            continue
        if e.get("incorporatedBefore") and not (inc_date and inc_date < e["incorporatedBefore"]):
            continue
        return e
    return {"test": ["incorporation", "management"]}


def company_residence(D, inc, man, date, inc_date=None):
    """countries whose company-residence test the entity meets: incorporation and/or place of management
    (data/residence.json[cc].company: list of {from, until, incorporatedBefore, test: [incorporation, management]})"""
    out = []
    for c in dict.fromkeys([inc, man]):
        r = company_rule(D, c, date, inc_date)
        t = r.get("test", [])
        if ("incorporation" in t and inc == c) or ("management" in t and man == c):
            out.append((c, r.get("statute")))
    return out


def tie_breaker(D, a, b, date):
    t = treaty(D, a, b, date)
    if not t:
        return None
    return t.get("tieBreaker", "management")


def individual_residence(D, adult, Y):
    """an adult's residence: 'residence' if given, else the countries whose test the adult meets from 'days'
    ({cc: days present}), 'home' (permanent home) and 'nationality' (citizenship-based countries)"""
    if adult.get("residence"):
        return [cc_norm(adult["residence"])]
    days = {cc_norm(k): int(v) for k, v in (adult.get("days") or {}).items()}
    if not days and not adult.get("home"):
        return None
    out = []
    for c in set(days) | ({cc_norm(adult["home"])} if adult.get("home") else set()) | (
            {cc_norm(adult["nationality"])} if adult.get("nationality") else set()):
        rules = (D["res"].get(c) or {}).get("individual") or {"days": 183}
        if isinstance(rules, list):
            rules = next((e for e in rules if in_window(e, f"{Y}-12-31")), {"days": 183})
        if days.get(c, 0) >= int(rules.get("days", 183)):
            out.append(c)
        elif rules.get("home") and cc_norm(adult.get("home") or "") == c:
            out.append(c)
        elif rules.get("citizens") and cc_norm(adult.get("nationality") or "") == c:
            out.append(c)
    return sorted(set(out))


# ---------------------------------------------------------------------------------------------- cross-border rules
def xrule(D, section, cc, date):
    """the rule of data/xrules.json[section][cc] in force on date (EU members fall back to 'EU')"""
    s = (D["x"].get(section) or {})
    for key in ([cc] + (["EU"] if cc in EU else [])):
        rs = s.get(key)
        if rs is None:
            continue
        for r in (rs if isinstance(rs, list) else [rs]):
            if isinstance(r, dict) and in_window(r, date):
                return r
    return None


def listed(D, payer_cc, res_cc, what, date):
    for key in [payer_cc] + (["EU"] if payer_cc in EU else []):
        for r in (((D["x"].get("lists") or {}).get(key) or {}).get(what) or []):
            if in_window(r, date) and iso(res_cc) in r.get("states", []):
                return True
    return False


def extra_entry(sc, eid, cc, cur, charge):
    """a charge of a country that no entity line books (sales tax, digital tax, estate tax, minimum tax...)"""
    sc.setdefault("_extra", []).append({"id": eid, "country": cc, "currency": cur, "charge": charge})


def pe_test(D, home, host, pres, date):
    """(is a PE, why): fixed place, dependent agent (MLI art. 12 between two adopters), construction (art. 14)"""
    P = D["x"].get("pe") or {}
    def both(art):
        a = P.get(art) or {}
        return all(c in a and a[c] <= date for c in (home, host))
    if pres.get("fixedPlace") and not pres.get("auxiliaryOnly"):
        return True, "fixed place of business (art. 5 (1))"
    if pres.get("concludesContractsInName"):
        return True, "dependent agent concluding contracts in the enterprise's name (art. 5 (5))"
    if pres.get("agent") in ("dependent", "commissionaire") and pres.get("principalRole"):
        if both("art12"):
            return True, "dependent agent playing the principal role (MLI art. 12)"
        return False, "agent contracting in its own name: no PE (art. 5 (5) unmodified between these states)"
    months = [int(x) for x in (pres.get("siteMonths") or [])]
    lim = int(P.get("constructionMonths", 12))
    if months:
        if max(months) >= lim:
            return True, f"construction site over {lim} months (art. 5 (3))"
        if both("art14") and sum(months) >= lim:
            return True, f"split contracts aggregated (MLI art. 14): {sum(months)} months"
        return False, f"each site under {lim} months"
    return False, "no fixed place and no dependent agent"


def estate_tax(D, cc, value, date):
    r = (((D["x"].get("situs") or {}).get(cc) or {}).get("estate") or {})
    if not r.get("rates"):
        return 0, r.get("statute")
    bands = r["rates"]
    t = 0
    for k, (lo, bp) in enumerate(bands):
        hi = bands[k + 1][0] if k + 1 < len(bands) else None
        if value > lo:
            t += ((min(value, hi) if hi is not None else value) - lo) * bp // 10000
    return max(0, t - int(r.get("creditAmount", 0))), r.get("statute")


# ---------------------------------------------------------------------------------------------- the graph
class Node:
    def __init__(self, nid, kind, cc, treat, spec):
        self.id, self.kind, self.cc, self.treat, self.spec = nid, kind, cc, treat, spec
        self.owners = []          # [(owner id, shareBp)]
        self.add = {}             # amounts added to fields (company: profit, turnover, ...; household aggregates)
        self.wages, self.se, self.pension = {}, {}, {}
        self.lists = {"incomes": [], "disposals": [], "transfers": [], "purchases": []}
        self.sales, self.inputs = [], []
        self.pay = []             # payments abroad
        self.foreign = []         # foreign inflows (residence side)
        self.src = []             # source runs (non-resident income taxed in its source country)
        self.ledger = []          # transparent entities: (char, amount, meta)
        self.notes = []
        self.zero = None          # a country without a model and without a corporate income tax: statute
        self.afields = {}         # person -> {adult field: amount} (owner landings such as partnershipShare)
        self.aflags = {}          # person -> {adult flag: value}
        self.ekind = kind         # the entityKind value a model reads
        self.owner_recs = {}
        self.cattrs = {}          # company keys given on flows this entity realises (amounts summed)
        self.fattrs = {}          # person -> adult keys given on flows to that adult (amounts summed)
        self.payers = []          # (aggregate, payer, payerResident) of each amount landed on interest/dividends

    def addv(self, k, v):
        self.add[k] = self.add.get(k, 0) + v

    def flow_attrs(self, rec, p, f):
        """keys of record `rec` ('company' or 'adult') given on flow `f` land on this entity (or its adult p):
        the entity's own value wins; amounts of several flows are summed"""
        if REG is None or off("flows") or not f:
            return
        a = REG.attrs(rec, [(f, True)])
        if not a:
            return
        tgt = self.cattrs if rec == "company" else self.fattrs.setdefault(p, {})
        for k, v in a.items():
            if REG.amount(rec, k) and isinstance(v, (int, float)) and not isinstance(v, bool):
                tgt[k] = tgt.get(k, 0) + int(v)
            else:
                tgt.setdefault(k, v)


def person_of(ref):
    m = re.fullmatch(r"adult(\d+)", str(ref))
    return int(m.group(1)) - 1 if m else 0


def nocit(D, cc, date, ent=None):
    """a jurisdiction without a model whose corporate income tax is nil (data/no_cit.json): (rate bp, statute)"""
    e = D["nocit"].get(cc)
    if not e:
        return None
    for r in (e if isinstance(e, list) else [e]):
        if not in_window(r, date):
            continue
        if r.get("groupRevenueEurMin") and int((ent or {}).get("groupRevenueEur", 0)) < int(r["groupRevenueEurMin"]):
            continue
        return int(r.get("rateBp", 0)), r.get("statute"), r.get("currency", "USD")
    return None


def build_nodes(D, sc, Y, notes):
    nodes, alias = {}, {}
    date = sc.get("residenceDate") or law_date(sc, Y, f"{Y}-12-31")
    hh = sc.get("household")
    if hh:
        inner = hh.get("household") if isinstance(hh.get("household"), dict) else hh
        ads = inner.get("adults") or [{}]
        res = []
        for p, a in enumerate(ads):
            r = individual_residence(D, a, Y)
            if r is None:
                r = [cc_norm(sc.get("country"))]
            if not r and a.get("nationality"):      # resident nowhere: a citizenship-based deeming rule?
                c = cc_norm(a["nationality"])
                ru = (D["res"].get(c) or {}).get("individual") or {}
                dn = ru.get("deemedIfNowhere") if isinstance(ru, dict) else None
                inc = sum(int(a.get(k, 0)) for k in ("wages", "selfEmployment", "pension", "otherIncome"))
                if dn and inc > int(dn.get("incomeMin", 0)):
                    r = [c]
                    notes.append(f"adult{p + 1}: resident nowhere else; deemed resident in {c} ({ru.get('statute')})")
            res.append(r)
        if all(r == res[0] for r in res) and len(res[0]) == 1:
            n = Node("household", "household", res[0][0], "household", hh)
            nodes["household"] = n
            for p in range(len(ads)):
                alias[f"adult{p + 1}"] = ("household", p)
        else:   # adults resident in different countries (or in none, or in two): one line per adult and country
            for p, a in enumerate(ads):
                one = copy.deepcopy(hh)
                tgt = one.get("household") if isinstance(one.get("household"), dict) else one
                tgt["adults"] = [a]
                tgt["married"] = False
                if p > 0:
                    for k in ("children", "interest", "dividends", "capitalGains", "rentalIncome", "charitable",
                              "pensionContributions"):
                        if k in tgt:
                            tgt[k] = [] if k == "children" else 0
                    for k in ("incomes", "disposals", "transfers", "purchases", "assets", "consumption", "property"):
                        one.pop(k, None)
                    if not off("split"):    # household amounts stay with the first adult, as the aggregates do
                        for k in [k for k in tgt if k not in CANON_KEYS and k not in TOP_LISTS and
                                  REG.amount("household", k) and not REG.has("adult", k)]:
                            tgt.pop(k, None)
                if not off("split"):        # records of an adult (their "person") go to that adult's line
                    for k in REC_LISTS:
                        if not isinstance(hh.get(k), list):
                            continue
                        recs = []
                        for r in hh[k]:
                            q = r.get("person") if isinstance(r, dict) else None
                            q = q if isinstance(q, int) and not isinstance(q, bool) and 0 < q < len(ads) else 0
                            if q == p:
                                r = copy.deepcopy(r)
                                if p > 0:
                                    r["person"] = 0
                                recs.append(r)
                        if recs:
                            one[k] = recs
                        else:
                            one.pop(k, None)
                nid = f"adult{p + 1}"
                if not res[p]:
                    n = Node(nid, "household", cc_norm(sc.get("country")), "nowhere", one)
                    n.notes.append("resident nowhere under the residence tests given: only source taxation applies")
                    nodes[nid] = n
                    alias[nid] = (nid, 0)
                    continue
                n = Node(nid, "household", res[p][0], "household", one)
                nodes[nid] = n
                alias[nid] = (nid, 0)
                for extra in res[p][1:]:   # dual residence: also taxed there on worldwide income (no tie-breaker)
                    nid2 = f"{nid}@{extra}"
                    n2 = Node(nid2, "household", extra, "household", copy.deepcopy(one))
                    n2.notes.append(f"also resident in {extra} under its residence test (dual residence)")
                    n2.twin = nid
                    nodes[nid2] = n2
        alias["household"] = alias.get("adult1", ("household", 0))
    for e in sc.get("entities") or []:
        kind = e.get("kind", "company")
        inc = cc_norm(e.get("continuedTo") or e.get("incorporatedIn") or e.get("country") or sc.get("country"))
        man = cc_norm(e.get("managedIn") or inc)
        cc = cc_norm(e.get("country") or inc)
        t = e.get("treatment") or treatment(D, cc, kind)
        n = Node(e["id"], kind, cc, t, e)
        if t in ("opaque", "model") and (e.get("managedIn") or e.get("incorporatedIn") or e.get("continuedTo")):
            rs = company_residence(D, inc, man, date, e.get("incorporated"))
            if not rs:
                n.treat = "nowhere"
                n.notes.append(f"incorporated in {inc}, managed in {man}: resident in neither under their "
                               f"company-residence tests on {date}")
            elif len(rs) == 1:
                n.cc = rs[0][0]
                n.notes.append(f"resident in {n.cc} ({rs[0][1] or 'residence.json'})")
            else:
                tb = tie_breaker(D, rs[0][0], rs[1][0], date)
                if tb == "management":
                    n.cc = man
                    n.notes.append(f"resident in {inc} and {man}; treaty tie-breaker: place of effective "
                                   f"management ({man})")
                else:
                    n.cc = rs[0][0]
                    n.twin_cc = rs[1][0]
                    n.notes.append(f"resident in {inc} and {man}; no tie-breaker ({tb or 'no treaty'}): taxed in both")
            if n.treat in ("opaque", "model") and company_rule(D, n.cc, date, e.get("incorporated")).get(
                    "remittanceBasis") == "notIncorporated" and inc != n.cc:
                n.remittance = True
                n.notes.append(f"resident in {n.cc} but not incorporated there: foreign profit taxed as remitted "
                               f"({company_rule(D, n.cc, date).get('statute', '')[:80]})")
        inv = e.get("inversion")
        if inv and n.treat in ("opaque", "model"):
            r = xrule(D, "inversion", "US", date)
            if r and int(inv.get("formerOwnersBp", 0)) >= int(r["thresholdBp"]) and not inv.get(
                    "substantialBusiness"):
                a, b = cur_of(n.cc), cur_of("US")
                n.amt_cc = n.cc
                n.spec_home = n.spec
                if n.cc != "US" and not getattr(n, "twin_cc", None):
                    # still resident where it is (its own company-residence rule): a second residence line there; the
                    # US credits that country's income tax (IRC s. 901 (b) (1), s. 904), booked in result()
                    n.twin_cc = n.cc
                    n.inv_home = n.cc
                n.cc = "US"
                n.notes.append(f"treated as a domestic corporation of US ({r['statute'][:90]})")
                if a and b and a != b and FX.get(a) and FX.get(b):
                    # the scenario gives the entity's amounts (and the flows it pays) in its own country's currency
                    n.spec = _scale_in(n.spec, FX[a] / FX[b])
                    n.notes.append(f"amounts converted {a} -> {b} at the 2025 average rates")
        if n.treat in ("opaque", "model", "pe") and not exe_of(n.cc):
            z = nocit(D, n.cc, date, e)
            if z is not None:
                n.zero = z
            else:
                notes.append(f"{n.id}: no model for {n.cc} and no entry in data/no_cit.json: not taxed")
        for o in e.get("owners") or []:
            n.owners.append((o.get("of"), int(o.get("shareBp", 10000))))
            n.owner_recs[o.get("of")] = o
        n.ekind = ((D["treat"].get("entityKindAs") or {}).get(n.cc) or {}).get(kind, kind)
        nodes[e["id"]] = n
        alias[e["id"]] = (e["id"], 0)
    for n in list(nodes.values()):     # presence in other countries: a permanent establishment or not
        for host, pres in ((n.spec.get("presence") or {}) if n.kind != "household" else {}).items():
            host = cc_norm(host)
            if host == n.cc or n.treat not in ("opaque", "model"):
                continue
            is_pe, why = pe_test(D, n.cc, host, pres, date)
            prof = int(pres.get("profit", 0))
            if is_pe:
                pid = f"{n.id}#pe{host}"
                pn = Node(pid, "branch", host, "pe", {"id": pid, "company": {"profit": prof, "turnover": max(0, prof)},
                                                      "peProfit": prof})
                pn.owners = [(n.id, 10000)]
                pn.notes.append(f"permanent establishment of {n.id}: {why}")
                nodes[pid] = pn
                alias[pid] = (pid, 0)
                n.addv("profit", -prof)
                n.addv("turnover", -max(0, prof))
                if not exe_of(host):
                    pn.zero = nocit(D, host, date, n.spec)
            else:
                n.notes.append(f"no permanent establishment in {host}: {why}")
                dv =((D["x"].get("pe") or {}).get("diverted") or {}).get(host) or []
                r = next((x for x in dv if in_window(x, date)), None)
                if r and pres.get("arrangedWithoutPE") and prof > 0:
                    extra_entry(sc, f"divertedProfits@{host}", host, (meta(host) or {}).get("currency"),
                                {"oecd": "1200", "tax": "diverted profits tax", "event": n.id, "bearer": "entity",
                                 "due": prof * int(r["rateBp"]) // 10000,
                                 "statute": (D["x"]["pe"].get("diverted") or {}).get("statute"), "by": "composer"})
    for n in list(nodes.values()):     # a dual-resident company without tie-breaker: a second line
        if getattr(n, "twin_cc", None):
            n2 = Node(f"{n.id}@{n.twin_cc}", n.kind, n.twin_cc, n.treat, n.spec)
            n2.twin = n.id
            n2.notes.append("dual resident: second residence line")
            if not exe_of(n2.cc):
                n2.zero = nocit(D, n2.cc, date, n.spec)
            if not exe_of(n.cc) and n.zero is None:
                n.zero = nocit(D, n.cc, date, n.spec)
            nodes[n2.id] = n2
    for n in list(nodes.values()):     # CCPC status (CA): incorporation in Canada and control, before 7 April 2022
        e = n.spec
        if n.cc == "CA" and n.treat in ("opaque", "model") and isinstance(e, dict):
            fl = list((e.get("company") or {}).get("flags") or [])
            rr = next((x for x in ((D["res"].get("CA") or {}).get("ccpc") or []) if in_window(x, date)), None)
            if "ccpc" in fl and rr and not rr.get("substantive") and (
                    e.get("continuedTo") and cc_norm(e["continuedTo"]) != "CA" or e.get("controlledByNonResidents")):
                n.spec = dict(e, company=dict(e.get("company") or {}, flags=[x for x in fl if x != "ccpc"]))
                n.notes.append(f"not a Canadian-controlled private corporation ({rr.get('statute', '')[:90]})")
    return nodes, alias


def mirror_twins(nodes):
    """A company resident in two countries with no tie-breaker is taxed by both on the same profit: its second
    residence line (`<id>@<cc>`) gets the company's amounts and what the flows added to it (profit, income records,
    company keys), converted from the first country's currency into the second's at the 2025 average rates (the
    amounts were read in the second country's currency before)."""
    for n2 in list(nodes.values()):
        src = nodes.get(getattr(n2, "twin", None) or "")
        if src is None:
            continue
        a, b = cur_of(src.cc), cur_of(n2.cc)
        f = (FX[a] / FX[b]) if (a and b and a != b and FX.get(a) and FX.get(b)) else 1.0
        if n2.kind == "household" or src.kind == "household":
            if n2.kind != "household" or src.kind != "household":
                continue
            # an individual resident in two countries with no tie-breaker: the second residence line taxes the same
            # person's worldwide income: the amounts in the second country's currency, plus what the flows landed
            if f != 1.0:
                n2.spec = _scale_in(src.spec, f)
                n2.notes.append(f"amounts converted {a} -> {b} at the 2025 average rates")
            for d2, d1 in ((n2.wages, src.wages), (n2.se, src.se), (n2.pension, src.pension)):
                for q, v in d1.items():
                    d2[q] = d2.get(q, 0) + cv(v, src.cc, n2.cc)
            for k, v in src.add.items():
                n2.add[k] = n2.add.get(k, 0) + cv(v, src.cc, n2.cc)
            for k, lst in src.lists.items():
                n2.lists[k] = n2.lists.get(k, []) + [_scale_in(x, f) for x in lst]
            for q, d in src.fattrs.items():
                t = n2.fattrs.setdefault(q, {})
                for k, v in d.items():
                    t.setdefault(k, cv(v, src.cc, n2.cc) if REG is not None and REG.amount("adult", k)
                                 and isinstance(v, (int, float)) and not isinstance(v, bool) else v)
            n2.payers += list(src.payers)
            continue
        if getattr(src, "inv_home", None) == n2.cc:
            n2.spec = src.spec_home     # the scenario's own amounts, in this country's currency
        elif f != 1.0:
            n2.spec = _scale_in(src.spec, f)
            n2.notes.append(f"amounts converted {a} -> {b} at the 2025 average rates")
        for k, v in src.add.items():
            n2.add[k] = n2.add.get(k, 0) + (v if k == "participationBp" else cv(v, src.cc, n2.cc))
        for k, lst in src.lists.items():
            n2.lists[k] = n2.lists.get(k, []) + [_scale_in(x, f) for x in lst]
        for k, v in src.cattrs.items():
            n2.cattrs.setdefault(k, cv(v, src.cc, n2.cc) if REG is not None and REG.amount("company", k)
                                 and isinstance(v, (int, float)) and not isinstance(v, bool) else v)


def stake_of(nodes, alias, holder, held):
    n = nodes.get(alias.get(held, (held,))[0])
    if not n:
        return 0
    h = alias.get(holder, (holder,))[0]
    return sum(s for o, s in n.owners if alias.get(o, (o,))[0] == h)


def payer_kind(P, f):
    """who pays a flow, as the kernel's `payer` (incomes records, incomePayers) reads it: the flow's own `payer`; else
    from the paying node: an adult -> individual; a fund or REIT -> fund; a trust, foundation or HUF -> other; a
    company with the flag "bank" -> bank; another transparent entity -> other; any other entity -> company. A payer
    outside the scenario gives none (the line then says nothing about the payer, as before)."""
    if f.get("payer"):
        return f["payer"]
    if P is None:
        return None
    if P.treat == "household":
        return "individual"
    if P.kind in ("fund", "reit"):
        return "fund"
    if P.kind in ("trust", "foundation", "huf"):
        return "other"
    co = P.spec.get("company") if isinstance(P.spec, dict) else None
    if P.kind == "bank" or "bank" in ((co or {}).get("flags") or []):
        return "bank"
    if P.treat == "transparent":
        return "other"
    return "company"


def land_household(D, n, p, char, amount, f, Y, notes):
    """an inflow of character `char` lands on household node n, person p"""
    cc = n.cc
    # keys of an incomes record given on the flow (e.g. a holding period): the income lands as a record that keeps them
    ia = REG.attrs("incomes[]", [(f, True)]) if (REG is not None and not off("flows") and f) else {}
    ra = dict(ia)        # a record built here also says who pays it (incomes `payer`, `payerResident`)
    if f and f.get("_payer") and not off("payer"):
        ra.setdefault("payer", f["_payer"])
        ra.setdefault("payerResident", bool(f.get("_payerResident", True)))
    if char == "wages":
        n.wages[p] = n.wages.get(p, 0) + amount
    elif char in ("selfEmployment", "business"):
        n.se[p] = n.se.get(p, 0) + amount
    elif char == "pension":
        n.pension[p] = n.pension.get(p, 0) + amount
    elif char in ("dividend", "interest", "rent") and ia and exe_of(cc) and probe(cc, Y, f"inc:{char}"):
        n.lists["incomes"].append(dict(ra, kind=char, amount=amount, person=p))
    elif char in ("dividend", "interest", "rent", "gain"):
        n.addv({"dividend": "dividends", "interest": "interest", "rent": "rentalIncome", "gain": "capitalGains"}[char],
               amount)
        if char in ("dividend", "interest") and not off("payer"):     # the aggregate's payer (household_line)
            n.payers.append(({"dividend": "dividends", "interest": "interest"}[char], (f or {}).get("_payer"),
                             (f or {}).get("_payerResident")))
        if ia and char != "gain":
            notes.append(f"{n.id}: {char} {amount} taken in the aggregate ({cc} model reads no '{char}' incomes "
                         f"record): {', '.join(sorted(ia))} not passed")
    elif char in ("royalty", "services", "other"):
        if exe_of(cc) and probe(cc, Y, f"inc:{char}"):
            n.lists["incomes"].append(dict(ra, kind=char, amount=amount, person=p))
        else:
            n.se[p] = n.se.get(p, 0) + amount
            notes.append(f"{n.id}: {char} {amount} taken as self-employment income ({cc} model reads no "
                         f"'{char}' incomes record)")
    elif char in ("gift", "inheritance"):
        rec = {"kind": char, "value": amount, "relation": f.get("relation", "unrelated"),
               "person": p, **{k: f[k] for k in ("prior", "assessed", "homeValue", "businessValue", "assetKind",
                                                 "realPropertyValue") if k in f}}
        if REG is not None and not off("flows") and f:
            for k, v in REG.attrs("transfers[]", [(f, True), (f.get("asset") or {}, False)]).items():
                rec.setdefault(k, v)
        n.lists["transfers"].append(rec)
    elif char in ("none", None):
        pass
    elif REG is not None and not off("flows") and f and f.get("character") == char and \
            char not in ("branch", "business", "foreign", "cfc") and exe_of(cc) and probe(cc, Y, f"inc:{char}"):
        # a character given on the flow that the model reads as a kind of incomes record (e.g. a dividend kind)
        n.lists["incomes"].append(dict(ra, kind=char, amount=amount, person=p))
    else:
        n.se[p] = n.se.get(p, 0) + amount
        notes.append(f"{n.id}: character '{char}' taken as self-employment income")


def disposal_rec(a, f, amt, basis, person, main_home):
    """a disposals record for an asset sold or contributed in a flow: the composer's fields, then every key of the
    asset (and of the flow) registered for disposals, with `acquired` also as `acquisitionDate`; when the asset gives
    an acquisition date and no heldMonths, the model counts the holding period from the date"""
    rec = {"kind": a.get("kind", "other"), "proceeds": amt, "cost": basis, "heldMonths": int(a.get("heldMonths", 0)),
           "person": person, "stakeBp": int(a.get("stakeBp", 0)), "listed": bool(a.get("listed"))}
    if main_home:
        rec["mainHome"] = bool(a.get("mainHome"))
    if REG is not None and not off("flows"):
        for k, v in REG.attrs("disposals[]", [(a, False), (f, True)]).items():
            rec.setdefault(k, v)
        if "heldMonths" not in a and (rec.get("acquisitionDate") or rec.get("acquired")):
            rec.pop("heldMonths")
    return rec


def land_company(n, char, amount, stake):
    if char in ("dividend", "interest", "royalty", "rent"):
        n.passive_in = getattr(n, "passive_in", 0) + amount
    if char == "dividend":
        n.addv("profit", amount)
        n.addv("dividendsReceived", amount)
        n.add["participationBp"] = max(n.add.get("participationBp", 0), stake)
    elif char in ("none", None):
        pass
    elif char == "gain":
        n.addv("profit", amount)
    else:
        n.addv("profit", amount)
        n.addv("turnover", max(0, amount))


def char_of(D, cc, kind, payer_treat):
    if kind in ("distribution", "dividend") and payer_treat == "transparent":
        # the owners are taxed on the entity's profit as it arises (their shares); what it pays out to them is not
        # income again (a "dividend" from a partnership is a withdrawal of that profit)
        return "none"
    return rule(D, cc, kind, "recipient") or "other"


def _state_of(n, f, side):
    if f.get(side + "State"):
        return f[side + "State"]
    if n is None:
        return None
    s = n.spec or {}
    return s.get("state") or (s.get("household") or {}).get("state") if isinstance(s, dict) else None


def us_state_tax(D, sc, i, f, P, R, date, notes):
    """US state sales and use tax on a supply between US parties with states given (data/xrules.json usStates):
    the seller collects where it has nexus (physical presence, or economic nexus after 2018); otherwise the buyer
    owes use tax (booked when 'useTaxSelfAssessed' is true); a vehicle is taxed by its registration state, and the
    buyer's home state's presumption applies when it is brought there within the period"""
    U = D["x"].get("usStates") or {}
    seller, buyer = _state_of(R, f, "seller"), _state_of(P, f, "buyer")
    reg = f.get("registeredIn")
    if not (seller or buyer or reg) or not U:
        return False
    rates = U.get("salesTax") or {}

    def charge(state, who, why):
        rt, st = rates.get(state, [None, None])
        if rt is None:
            notes.append(f"flow {i}: no sales tax rate for {state} in xrules.json")
            return
        extra_entry(sc, f"salesTax@{state}", "US", "USD",
                    {"oecd": "5112", "tax": f"sales and use tax {state} ({who})", "event": f"flow {i}",
                     "bearer": "consumer", "due": int(f.get("amount", 0)) * rt // 10000, "statute": f"{st}; {why}",
                     "by": "composer"})
    if reg:
        charge(reg, "at registration", (U.get("vehicleRegistration") or {}).get(reg, {}).get("statute", ""))
        home = f.get("garagedIn") or buyer
        vr = (U.get("vehicleRegistration") or {}).get(home) or {}
        if home and home != reg:
            if int(f.get("monthsBeforeEntry", 0)) < int(vr.get("presumptionMonths", 0)) or f.get("useTaxSelfAssessed"):
                charge(home, "use tax", vr.get("statute", "home-state use tax"))
            else:
                notes.append(f"flow {i}: vehicle registered in {reg}, kept in {home}: no use tax presumed "
                             f"({vr.get('statute', '')[:80]})")
        return True
    if seller and buyer and seller == buyer:
        charge(seller, "seller collects", "in-state sale")
        return True
    rule_ = next((r for r in U.get("nexus") or [] if in_window(r, date)), None)
    pres = ((R.spec or {}).get("presence") or {}).get(buyer, {}) if R is not None else {}
    into = ((R.spec or {}).get("salesInto") or {}).get(buyer, {}) if R is not None else {}
    nexus = bool(pres.get("physical"))
    if rule_ and rule_.get("rule") == "economic" and not nexus:
        nexus = int(into.get("amount", 0)) >= int(rule_.get("salesMin", 0)) or \
            int(into.get("transactions", 0)) >= int(rule_.get("transactionsMin", 10 ** 9))
    if nexus:
        charge(buyer, "remote seller collects", rule_["statute"] if rule_ else "")
    else:
        who = (P.spec if P is not None else {}) or {}
        if f.get("useTaxSelfAssessed", who.get("useTaxSelfAssessed", True)):
            charge(buyer, "use tax self-assessed by the buyer", rule_["statute"] if rule_ else "")
        else:
            notes.append(f"flow {i}: seller without nexus in {buyer} collects nothing; the buyer's use tax is not "
                         f"reported ({rule_['statute'][:80] if rule_ else ''})")
    return True


def supply_flow(D, sc, i, f, P, R, Y, date, notes, fcc=None):
    """kind 'supply': the payer buys goods or services (net of VAT) from the recipient. Supplier: a sale (export
    when the customer is abroad); business customer at home: an input; consumer abroad: place of supply from
    data/vat_place.json (the supplier then registers in the customer's country). Amounts in fcc's currency."""
    amt0 = int(f.get("amount", 0))
    ar = cv(amt0, fcc, R.cc) if R is not None and fcc else amt0      # the supplier's currency
    ap = cv(amt0, fcc, P.cc) if P is not None and fcc else amt0      # the customer's currency
    good = f.get("good", "other")
    if us_state_tax(D, sc, i, f, P, R, date, notes):
        if R is not None and R.treat in ("opaque", "model", "pe"):
            R.addv("profit", ar)
            R.addv("turnover", ar)
        if P is not None and P.treat in ("opaque", "model", "pe"):
            P.addv("profit", -ap)
        return
    cross = P is not None and R is not None and P.cc != R.cc
    b2c = P is None or P.treat == "household"
    dest = False
    place = None
    if cross and b2c:
        for r in (D["vatp"].get(f.get("supplyKind", "services")) or []):
            if in_window(r, date) and (P.cc in r.get("countries", []) or iso(P.cc) in r.get("countries", []) or
                                       "*" in r.get("countries", [])):
                place = r.get("place")
                f["_place"] = r.get("statute")
                break
        if f.get("placeOfSupply"):
            place = f["placeOfSupply"]
        dest = place == "customer"
        if place == "supplier":
            cross = False      # taxed where the supplier is: a domestic sale of the supplier
            notes.append(f"flow {i}: supply to a consumer abroad taxed where the supplier is ({f.get('_place')})")
    if R is not None and R.treat in ("opaque", "model", "pe", "nowhere"):
        R.addv("profit", ar)
        R.addv("turnover", ar)
        if dest:
            R.src.append({"kind": "vatRegistration", "cc": P.cc, "sales": [{"good": good, "net": ap}], "flow": i,
                          "statute": f.get("_place")})
        else:
            R.sales.append({"good": good, "net": ar, **({"export": True} if cross else {})})
    elif R is not None and R.treat == "transparent":
        R.ledger.append(("business", ar, {"flow": i}))
        notes.append(f"flow {i}: supply by a transparent entity: no VAT line of its own")
    elif R is not None and R.treat == "household":
        land_household(D, R, 0, "selfEmployment", ar, f, Y, notes)
    if P is not None and P.treat in ("opaque", "model", "pe", "nowhere"):
        P.addv("profit", -ap)
        if not cross:
            P.inputs.append({"good": good, "net": ap})
        else:
            notes.append(f"flow {i}: import by a business: reverse charge (output and input) nets to nil")
    elif P is not None and P.treat == "transparent":
        P.ledger.append(("business", -ap, {"flow": i}))


def apply_flows(D, sc, nodes, alias, notes, Y, treaties=True):
    date = law_date(sc, Y, sc.get("date") or f"{Y}-07-01")
    for i, f in enumerate(sc.get("flows") or []):
        kind, amt = f.get("kind"), int(f.get("amount", 0))
        src = alias.get(f.get("from"))
        dst = alias.get(f.get("to"))
        P = nodes.get(src[0]) if src else None
        R = nodes.get(dst[0]) if dst else None
        if src is None and f.get("from") not in (None, "outside", "third"):
            notes.append(f"flow {i}: unknown payer {f.get('from')}")
        if dst is None and f.get("to") not in (None, "outside", "third"):
            notes.append(f"flow {i}: unknown recipient {f.get('to')}")
        # amounts are in the currency of the payer's country (else fromCountry, else the recipient's)
        fcc = cc_norm(f.get("currencyOf") or (getattr(P, "amt_cc", P.cc) if P is not None else None) or
                      f.get("fromCountry") or (getattr(R, "amt_cc", R.cc) if R is not None else sc.get("country")))
        if kind == "supply":
            supply_flow(D, sc, i, f, P, R, Y, date, notes, fcc)
            continue
        if kind == "gift" and P is not None and P.treat in ("opaque", "model") and R is not None and \
                stake_of(nodes, alias, f.get("to"), f.get("from")) > 0:
            # a company's transfer to its own shareholder for nothing is a distribution of its profit (UK CTA 2010
            # s. 1000 (1) B and s. 1064; DE KStG s. 8 (3) and EStG s. 20 (1) no. 1; US IRC ss. 301, 316; FR CGI
            # art. 109): booked as a distribution, not a gift
            kind = "distribution"
            notes.append(f"flow {i}: a company's gift to its own shareholder is booked as a distribution")
        if kind in ("salary", "bonus") and R is not None and R.kind != "household":
            # an entity is not an employee: what it receives for work is a fee for services
            kind = "services"
            notes.append(f"flow {i}: {f.get('kind')} paid to an entity is booked as a fee for services")
        to_partner = None
        if P is not None and P.treat == "transparent" and R is not None and not f.get("character") and \
                kind in PARTNER_ALL.get(P.cc, PARTNER_WORK):
            to_partner = next((o for o, _ in P.owners if alias.get(o) == dst), None)
        basis = int(f.get("basis", 0))
        amt_r = cv(amt, fcc, R.cc) if R is not None else amt
        basis_r = cv(basis, fcc, R.cc) if R is not None else basis
        pay_cc = P.cc if P is not None else cc_norm(f.get("sourceCountry") or f.get("fromCountry") or fcc)
        amt_p = cv(amt, fcc, pay_cc)
        basis_p = cv(basis, fcc, pay_cc)
        char = (f.get("character") or char_of(D, R.cc, kind, P.treat if P else None)) if R is not None else None
        asset = f.get("asset") or {}
        # ---- estate tax of the state where an inherited asset is situated (decedent resident elsewhere)
        if kind == "inheritance" and asset.get("situs"):
            sc_ = cc_norm(asset["situs"])
            dec = cc_norm(f.get("fromCountry") or (P.cc if P else ""))
            r = (((D["x"].get("situs") or {}).get(sc_) or {}).get("estate") or {})
            if dec != sc_ and asset.get("kind") in (r.get("situs") or []):
                due, st = estate_tax(D, sc_, cv(amt, fcc, sc_), date)
                extra_entry(sc, f"estate@{sc_}", sc_, (meta(sc_) or {}).get("currency"),
                            {"oecd": "4300", "tax": "estate tax on a non-resident's local assets", "event": f"flow {i}",
                             "bearer": "estate", "due": due, "statute": st, "by": "composer"})
        # ---- payer side
        if P is not None:
            pc = P.cc
            amt, basis = amt_p, basis_p          # payer side: the payer's currency
            if rule(D, pc, kind, "payerGain") == "gain":
                g = amt - basis
                if P.treat == "household":
                    a = f.get("asset") or {}
                    if a and exe_of(pc) and probe(pc, Y, "disp"):
                        P.lists["disposals"].append(disposal_rec(a, f, amt, basis, src[1], False))
                    else:
                        land_household(D, P, src[1], "gain", g, f, Y, notes)
                    P.flow_attrs("adult", src[1], f)
                elif P.treat == "transparent":
                    P.ledger.append(("gain", g, {"flow": i}))
                elif P.treat in ("opaque", "model", "pe"):
                    P.addv("profit", g)
                    P.flow_attrs("company", 0, f)
            if rule(D, pc, kind, "payerPurchase") and f.get("asset"):
                a = f["asset"]
                rec = {"kind": a.get("kind", "other"), "price": amt,
                       **{k: a[k] for k in ("assessed", "firstHome", "additionalHome", "nonResident", "region",
                                            "used") if k in a}}
                if REG is not None and not off("flows"):
                    for k, v in REG.attrs("purchases[]", [(a, False), (f, True)]).items():
                        rec.setdefault(k, v)
                P.lists["purchases"].append(rec)
            if P.treat == "household":
                ded = rule(D, pc, kind, "householdPayer")
                if ded in ("pensionContributions", "charitable"):
                    P.addv(ded, amt)
            else:
                ded = rule(D, pc, kind, "payer")
                if f.get("deductible") is not None:
                    ded = "deductible" if f["deductible"] else "nondeductible"
                # a payment deducted here and not taxed as ordinary income at the recipient abroad
                if ded == "deductible" and R is not None and R.cc != pc and char in ("dividend", "none", "branch"):
                    ah = xrule(D, "antihybrid", pc, date)
                    if ah and ah.get("deny"):
                        ded = "nondeductible"
                        P.notes.append(f"flow {i}: deduction denied: mismatch ({ah['statute'][:100]})")
                    else:
                        ar = xrule(D, "antihybrid", R.cc, date)
                        psd = xrule(D, "antihybrid", "EU-PSD" if R.cc in EU else R.cc, date)
                        if ar and ar.get("include") or (char == "dividend" and (
                                psd and psd.get("dividendDeductedTaxed") or ar and ar.get("dividendDeductedTaxed"))):
                            st = (ar or psd)["statute"] if (ar and ar.get("include")) else psd["statute"]
                            char = "other"
                            R.notes.append(f"flow {i}: included as ordinary income: deducted by the payer ({st[:100]})")
                # an entity without control functions earns no more than a risk-free return on its capital
                if ded == "deductible" and R is not None and R.kind != "household" and \
                        R.spec.get("controlFunctions") is False and R.spec.get("capital") and \
                        kind in ("interest", "managementFee", "premium", "services", "royalty"):
                    tp = xrule(D, "transferPricing", pc, date) or xrule(D, "transferPricing", "*", date)
                    if tp:
                        cap = cv(int(R.spec["capital"]) * int(R.spec.get("riskFreeBp", tp.get("riskFreeBp", 300)))
                                 // 10000, R.cc, pc)
                        if amt > cap:
                            P.addv("addBacks", amt - cap)
                            P.notes.append(f"flow {i}: {amt - cap} above a risk-free return on the recipient's "
                                           f"capital not deductible ({tp['statute'][:90]})")
                if P.treat == "transparent" and to_partner is not None:
                    # the partner's share of the profit allocated ahead of the others (PARTNER_WORK, PARTNER_ALL)
                    P.ledger.append(("business", -amt, {"flow": i}))
                    if not hasattr(P, "pref"):
                        P.pref = []
                    P.pref.append((to_partner, amt, i))
                    P.notes.append(f"flow {i}: {kind} to partner {to_partner} is that partner's share of the profit")
                elif P.treat == "transparent":
                    if ded in ("deductible", "nondeductible"):
                        P.ledger.append(("business", -amt if ded == "deductible" else 0, {"flow": i}))
                elif ded == "deductible":
                    P.addv("profit", -amt)
                    if kind == "interest":
                        P.addv("interestExpense", amt)
                elif ded == "nondeductible":
                    P.addv("profit", -amt)
                    P.addv("addBacks", amt)
                if kind in ("dividend", "distribution") and P.treat in ("opaque", "model"):
                    P.addv("dividendsPaid", amt)
                if kind in ("salary", "bonus") and P.treat in ("opaque", "model"):
                    P.notes.append(f"flow {i}: employer contributions on {kind} are booked on the employee's "
                                   f"household line, not on company payroll")
        # ---- cross-border?
        rc = R.cc if R is not None else cc_norm(f.get("toCountry") or (P.cc if P else sc.get("country")))
        pcc = P.cc if P is not None else cc_norm(f.get("fromCountry") or (R.cc if R else sc.get("country")))
        if f.get("sourceCountry"):
            pcc = cc_norm(f["sourceCountry"])
        gsrc = None
        if kind == "sale" and R is not None and (asset.get("issuerCountry") or asset.get("localValueBp")):
            gsrc = cc_norm(asset.get("issuerCountry") or "")
            loc = {cc_norm(k): int(v) for k, v in (asset.get("localValueBp") or {}).items()}
            for c, v in loc.items():     # an indirect transfer: the country whose assets give the value
                if c != gsrc and c != R.cc:
                    gsrc = c if not gsrc or gsrc == R.cc else gsrc
            if gsrc and gsrc != R.cc:
                pcc = gsrc
        cross = rc != pcc and (P is not None or f.get("fromCountry") or f.get("sourceCountry") or gsrc)
        to_company = R is not None and R.treat not in ("household", "nowhere") or (
            R is not None and R.treat == "nowhere" and R.kind != "household")
        stake = int(f.get("stakeBp", stake_of(nodes, alias, f.get("to"), f.get("from")) if P else 0))
        if to_partner is not None:
            continue
        pk = PAYKIND.get(kind)
        recip = R.spec if R is not None and R.kind != "household" else (f.get("recipient") or {})
        amt = amt_p
        fr0 = {"i": i, "kind": kind, "amount": amt, "src": pcc, "res": rc, "pk": pk, "toCompany": to_company,
               "stakeBp": stake, "from": f.get("from"), "to": f.get("to"), "recip": recip,
               **({"payerKind": payer_kind(P, f)} if not off("payer") and payer_kind(P, f) else {}),
               "treaty": bool(treaty(D, pcc, rc, date)),
               "lowTax": listed(D, pcc, rc, "lowTax", date), "nonCooperative": listed(D, pcc, rc, "nonCooperative", date),
               **{k: f[k] for k in ("remitted", "earnedYear", "remittedYear", "relief", "structuredArrangement",
                                    "whtExempt") if k in f}}
        src_ix = None
        # a person resident nowhere is taxed on pay only where the work is done, as a non-resident (e.g. FR CGI art. 4 A,
        # 164 B I c; DE EStG § 1 (4), § 49 (1) Nr. 4; UK ITEPA 2003 s. 27; US IRC s. 861 (a) (3), s. 871 (b)): a source
        # return in the payer's country, also when the payer is in the scenario's own country
        nowhere_pay = R is not None and R.treat == "nowhere" and R.kind == "household"
        if kind in SOURCE_RUN_KINDS and (cross and R is not None and R.treat == "household" or nowhere_pay):
            sr = {"kind": "wages", "cc": pcc, "amount": amt, "person": dst[1], "flow": i,
                  **({"attrs": REG.attrs("adult", [(f, True)])} if REG is not None and not off("flows") else {})}
            # one non-resident return per person and source country: wages of several flows are added up
            src_ix = next((j for j, x in enumerate(R.src) if x["kind"] == "wages" and x["cc"] == pcc and
                           x["person"] == dst[1] and x.get("attrs") == sr.get("attrs")), None)
            if src_ix is None:
                R.src.append(sr)
                src_ix = len(R.src) - 1
            else:
                R.src[src_ix]["amount"] += amt
                R.notes.append(f"flow {i}: wages from {pcc} added to flow {R.src[src_ix]['flow']}'s source return")
        elif cross and kind == "rent" and R is not None and R.treat in ("household", "opaque", "model"):
            # rent from immovable property: taxed in the state where the property is (OECD MTC art. 6; each
            # state's non-resident rules), on the non-resident's return there; the residence state relieves it
            R.src.append({"kind": "share", "cc": pcc, "char": "rent", "amount": amt, "person": dst[1], "flow": i,
                          "company": R.treat != "household"})
            src_ix = len(R.src) - 1
        elif cross and pk and kind not in ("loan", "loanRepayment", "capitalReturn", "gift", "inheritance", "sale",
                                           "contributionInKind"):
            if P is not None and P.treat in ("opaque", "model", "pe") and exe_of(P.cc):
                P.pay.append(dict(fr0, payIndex=0))
            else:
                (P.pay if P is not None else sc.setdefault("_outside_pay", [])).append(dict(fr0, payIndex=None))
        # ---- recipient side: the recipient's currency
        if R is None:
            continue
        amt, basis = amt_r, basis_r
        g_amt = amt - basis if char == "gain" else amt
        if gsrc and gsrc != R.cc:
            fr0["gainSource"] = {"cc": gsrc, "asset": asset, "gain": g_amt}
        if kind == "pensionContribution" and R.treat == "household" and P is not None and not cross and                 P.treat in ("opaque", "model", "pe", "transparent") and REG is not None and not off("flows"):
            # an employer's contribution to its employee's pension scheme reaches the employee's line as
            # adult.employerPensionContribution: the employee's model applies its statute (exempt up to a cap, the
            # excess as earnings or an allowance charge, e.g. UK FA 2004 s. 227, IN s. 17 (2) (vii), DE EStG s. 3 Nr. 63)
            t = R.fattrs.setdefault(dst[1], {})
            t["employerPensionContribution"] = int(t.get("employerPensionContribution", 0)) + amt
            R.notes.append(f"flow {i}: employer pension contribution {amt} passed to the employee's line")
        if kind in ("loan", "loanRepayment", "capitalReturn") or char == "none":
            if kind == "capitalReturn":
                R.notes.append(f"flow {i}: capital returned ({amt}) is not income; it reduces the basis")
            continue
        if cross:
            fr = dict(fr0, char=char, amount=g_amt, person=dst[1], withheld=0)
            if REG is not None and not off("flows"):
                ia = REG.attrs("incomes[]", [(f, True)])
                if ia:
                    fr["recAttrs"] = ia
                if R.treat == "household":
                    R.flow_attrs("adult", dst[1], f)
                elif R.treat in ("opaque", "model", "pe"):
                    R.flow_attrs("company", 0, f)
            if src_ix is not None:
                fr["srcRun"] = src_ix
            if R.treat == "transparent":
                R.ledger.append(("foreign", g_amt, fr))
            elif R.treat != "nowhere":
                R.foreign.append(fr)
            continue
        if R.treat == "household":
            if kind in ("sale", "contributionInKind") and f.get("asset") and exe_of(R.cc) and probe(R.cc, Y, "disp"):
                R.lists["disposals"].append(disposal_rec(f["asset"], f, amt, basis, dst[1], True))
            else:
                pk_ = payer_kind(P, f) if not off("payer") else None
                land_household(D, R, dst[1], char, g_amt, dict(f, _payer=pk_, _payerResident=True) if pk_ else f, Y,
                               notes)
            R.flow_attrs("adult", dst[1], f)
        elif R.treat == "transparent":
            R.ledger.append((char, g_amt, {"flow": i}))
        elif R.treat in ("opaque", "model", "pe"):
            land_company(R, char, g_amt, stake)
            R.flow_attrs("company", 0, f)
        elif R.treat == "exempt":
            R.notes.append(f"flow {i}: {kind} {amt} received by an exempt entity")


def topo(nodes):
    """transparent and pe entities, those owned by another such entity first"""
    order, seen = [], set()

    def visit(n, stack):
        if n.id in seen:
            return
        if n.id in stack:
            raise ValueError(f"ownership cycle through {n.id}")
        stack.add(n.id)
        for m in nodes.values():
            if m.treat in ("transparent", "pe") and any(o == n.id for o, _ in m.owners):
                visit(m, stack)
        stack.discard(n.id)
        seen.add(n.id)
        if n.treat in ("transparent", "pe"):
            order.append(n)
    for n in list(nodes.values()):
        visit(n, set())
    return order


def land_owner(O, p, field, amount, n, owner):
    """an owner landing a model asked for (data/entity_treatment.json ownerLanding / passToOwners)"""
    O.afields.setdefault(p, {})
    O.afields[p][field] = O.afields[p].get(field, 0) + amount
    if field == "partnershipShare":
        rec = n.owner_recs.get(owner) or {}
        lim = bool(rec["limited"]) if "limited" in rec else n.kind == "limitedPartnership"
        cur = O.aflags.setdefault(p, {})
        cur["limitedPartner"] = bool(cur.get("limitedPartner")) or lim


def pass_through(D, sc, nodes, alias, notes, Y):
    for n in list(nodes.values()):     # entities a model taxes whose profit also passes to individual owners
        lk = ((D["treat"].get("passToOwners") or {}).get(n.cc) or {}).get(n.kind)
        if not lk or n.treat != "model":
            continue
        prof = int((n.spec.get("company") or {}).get("profit", 0)) + n.add.get("profit", 0) + sum(
            int(x.get("amount", 0)) for x in n.spec.get("incomes") or [])
        for owner, share in n.owners:
            a = alias.get(owner)
            O = nodes.get(a[0]) if a else None
            if O is not None and O.treat == "household":
                land_owner(O, a[1], lk, prof * share // 10000, n, owner)
        n.notes.append(f"profit also passed to individual owners as {lk}")
    for n in topo(nodes):
        if n.treat == "pe":     # a branch or permanent establishment: taxed where it is; head office gets the profit
            co = n.spec.get("company") or {}
            prof = int(n.spec.get("peProfit", co.get("profit", 0))) + n.add.get("profit", 0)
            for owner, share in n.owners[:1]:
                a = alias.get(owner)
                O = nodes.get(a[0]) if a else None
                if O is None:
                    continue
                fr = {"i": None, "kind": "branch", "char": "branch", "amount": cv(prof, n.cc, O.cc), "src": n.cc,
                      "res": O.cc, "levy": cv(int(n.spec.get("levy", 0)), n.cc, O.cc),
                      "structuredArrangement": bool(n.spec.get("structuredArrangement")),
                      "pk": None, "pe": n.id, "person": a[1], "withheld": 0, "toCompany": O.treat != "household",
                      "stakeBp": 10000, "treaty": bool(treaty(D, n.cc, O.cc, law_date(sc, Y, sc.get("date") or f"{Y}-07-01")))}
                if int(n.spec.get("levy", 0)) and O.cc != n.cc:
                    extra_entry(sc, f"levy@{n.cc}", n.cc, (meta(n.cc) or {}).get("currency"),
                                {"oecd": "1200", "tax": "levy paid by the branch", "event": n.id, "bearer": "entity",
                                 "due": int(n.spec.get("levy", 0)), "statute": "branch `levy` as given (tax of the branch's state)",
                                 "by": "composer"})
                if O.cc == n.cc:
                    n.notes.append("branch in its head office's country: no separate line")
                    land_company(O, "business", prof, 10000) if O.treat != "household" else \
                        land_household(D, O, a[1], "selfEmployment", prof, {}, Y, notes)
                    n.treat = "merged"
                else:
                    O.foreign.append(fr) if O.treat not in ("transparent",) else O.ledger.append(("foreign", fr["amount"], fr))
            continue
        e = n.spec
        co = e.get("company") or {}
        items = [("business", int(co.get("profit", 0)), {})]
        for inc in e.get("incomes") or []:
            items.append(({"dividend": "dividend", "dividends": "dividend", "interest": "interest",
                           "rent": "rent", "royalty": "royalty"}.get(inc.get("kind"), "business"),
                          int(inc.get("amount", 0)), {}))
        for d in e.get("disposals") or []:
            items.append(("gain", int(d.get("proceeds", 0)) - int(d.get("cost", 0)) - int(d.get("costs", 0)), {}))
        items += n.ledger
        date_ = law_date(sc, Y, sc.get("date") or f"{Y}-07-01")
        pres = {cc_norm(k): v for k, v in (e.get("presence") or {}).items()}.get(n.cc)
        # business profit of a transparent entity is taxed in its country only through a permanent establishment
        # there (OECD MTC arts. 5 and 7): `presence.<its country>` as for companies; without it the owners'
        # shares of the business profit are taxed where the owners are
        n_pe = pe_test(D, n.cc, n.cc, pres, date_) if pres else (False, "no presence given in its country")
        tot = sum(s for _, s in n.owners)
        if tot != 10000:
            n.notes.append(f"owners hold {tot} bp: {10000 - tot} bp of the profit is not allocated")
        for owner, share in n.owners:
            a = alias.get(owner)
            O = nodes.get(a[0]) if a else None
            if O is None:
                n.notes.append(f"owner {owner} is outside the scenario: its share is not taxed here")
                continue
            own = [(char, amt * share // 10000, m) for char, amt, m in items] + \
                [("business", a2, {"flow": fi}) for o2, a2, fi in getattr(n, "pref", []) if alias.get(o2) == a]
            for char, part, m in own:
                if part == 0:
                    continue
                if char == "foreign":
                    fr = dict(m, amount=part, withheld=0, person=a[1], via=n.id, shareBp=share)
                    O.ledger.append(("foreign", part, fr)) if O.treat == "transparent" else O.foreign.append(fr)
                    continue
                if O.cc != n.cc and char == "business" and not n_pe[0]:
                    if not getattr(n, "_nope", False):
                        n.notes.append(f"no permanent establishment in {n.cc} ({n_pe[1]}): the owners' shares of "
                                       f"the business profit are taxed where the owners are")
                        n._nope = True
                    part = cv(part, n.cc, O.cc)
                    if O.treat == "household":
                        land_household(D, O, a[1], "selfEmployment", part, {}, Y, notes)
                    elif O.treat == "transparent":
                        O.ledger.append(("business", part, {"via": n.id}))
                    elif O.treat in ("opaque", "model", "pe"):
                        land_company(O, "business", part, share)
                    continue
                if O.cc != n.cc:   # a transparent entity abroad: its country taxes the owner's share as source
                    fr = {"i": None, "kind": char, "char": char, "amount": cv(part, n.cc, O.cc), "src": n.cc,
                          "res": O.cc, "pk": None,
                          "via": n.id, "person": a[1], "withheld": 0, "toCompany": O.treat != "household",
                          "stakeBp": share, "srcRun": len(O.src)}
                    O.src.append({"kind": "share", "cc": n.cc, "char": char, "amount": part, "person": a[1],
                                  "company": O.treat != "household"})
                    O.ledger.append(("foreign", part, fr)) if O.treat == "transparent" else O.foreign.append(fr)
                    continue
                if O.treat == "household":
                    lk = ((D["treat"].get("ownerLanding") or {}).get(n.cc) or {}).get(n.kind)
                    if lk and char == "business":
                        land_owner(O, a[1], lk, part, n, owner)
                    else:
                        land_household(D, O, a[1], "selfEmployment" if char == "business" else char, part, {}, Y,
                                       notes)
                elif O.treat == "transparent":
                    O.ledger.append((char, part, {"via": n.id}))
                elif O.treat in ("opaque", "model", "pe"):
                    land_company(O, char, part, share)
        n.notes.append(f"transparent: profit and items passed to {len(n.owners)} owner(s) by share")


# ---------------------------------------------------------------------------------------------- kernel lines
def _add_char_to_inner(inner, line, p, char, amount, cc, Y, f=None):
    tmp = Node("t", "household", cc, "household", {})
    land_household({}, tmp, p, "selfEmployment" if char in ("business", "branch") else char, amount, f or {}, Y, [])
    for q, v in tmp.wages.items():
        inner["adults"][min(q, len(inner["adults"]) - 1)]["wages"] += v
    for q, v in tmp.se.items():
        inner["adults"][min(q, len(inner["adults"]) - 1)]["selfEmployment"] += v
    for q, v in tmp.pension.items():
        inner["adults"][min(q, len(inner["adults"]) - 1)]["pension"] += v
    for k, v in tmp.add.items():
        inner[k] = int(inner.get(k, 0)) + v
    for k, v in tmp.lists.items():
        if v:
            line.setdefault(k, []).extend(v)


def household_line(sc, n, Y, lid, foreign_mode=None, drop_foreign=()):
    hh = copy.deepcopy(n.spec)
    if isinstance(hh.get("household"), dict):
        line = {k: v for k, v in hh.items() if k != "household"}
        inner = hh["household"]
    else:
        line, inner = {}, {}
        for k, v in hh.items():
            if k in CANON_KEYS:
                inner[k] = v
            elif k in TOP_LISTS:
                line[k] = v
            else:
                inner[k] = v
                line[k] = v
    inner.setdefault("adults", [{"age": 45}])
    inner.setdefault("married", False)
    inner.setdefault("children", [])
    for k in ("interest", "dividends", "capitalGains", "rentalIncome", "charitable", "pensionContributions"):
        inner.setdefault(k, 0)
    for a in inner["adults"]:
        a.setdefault("age", 45)
        for k in ("wages", "selfEmployment", "pension"):
            a.setdefault(k, 0)
        for k in ("residence", "days", "home"):
            a.pop(k, None)
    inner["year"] = Y
    inner["id"] = lid
    for d, k in ((n.wages, "wages"), (n.se, "selfEmployment"), (n.pension, "pension")):
        for p, v in d.items():
            inner["adults"][min(p, len(inner["adults"]) - 1)][k] += v
    for p, d in n.afields.items():
        a = inner["adults"][min(p, len(inner["adults"]) - 1)]
        for k, v in d.items():
            a[k] = int(a.get(k, 0)) + v
    for p, d in n.aflags.items():
        inner["adults"][min(p, len(inner["adults"]) - 1)].update(d)
    for p, d in n.fattrs.items():       # adult keys given on flows: the adult's own value wins, amounts add up
        a = inner["adults"][min(p, len(inner["adults"]) - 1)]
        for k, v in d.items():
            if REG is not None and REG.amount("adult", k) and isinstance(v, int) and k in a:
                a[k] = int(a.get(k, 0)) + v
            else:
                a.setdefault(k, copy.deepcopy(v))
    own = {k: inner.get(k, 0) for k in ("interest", "dividends")}
    for k, v in n.add.items():
        inner[k] = int(inner.get(k, 0)) + v
    line.update({"id": lid, "schema": "global/2.0", "entity": "household", "year": Y, "household": inner})
    for k, v in n.lists.items():
        if v:
            line[k] = list(line.get(k) or []) + copy.deepcopy(v)
    # payers of the aggregates: the same decision for every line of the household (a foreign item left out of one
    # line, e.g. to limit a credit, still counts), so the lines differ only by the items they hold
    pays = list(n.payers) + [({"dividend": "dividends", "interest": "interest"}[fr["char"]], fr.get("payerKind"), False)
                             for j, fr in enumerate(n.foreign) if fr["char"] in ("dividend", "interest") and
                             (foreign_mode or {}).get(j) != "incomes"]
    for j, fr in enumerate(n.foreign):
        if j in drop_foreign:
            continue
        p = fr.get("person", 0)
        pf = {"_payer": fr["payerKind"], "_payerResident": False} if fr.get("payerKind") and not off("payer") else {}
        if (foreign_mode or {}).get(j) == "incomes":
            rec = dict(copy.deepcopy(fr.get("recAttrs") or {}), kind=fr["pk"] or fr["char"], amount=fr["amount"],
                       person=p, foreign=True, withheld=fr.get("withheld", 0))
            if pf:
                rec.setdefault("payer", pf["_payer"])
                rec.setdefault("payerResident", False)
            line.setdefault("incomes", []).append(rec)
        else:
            _add_char_to_inner(inner, line, p, fr["char"], fr["amount"], n.cc, Y, pf)
    if not off("payer"):
        # who pays the interest and dividends aggregates (kernel `incomePayers`), when every amount the composer
        # landed there has one payer kind and the household gave no amount of its own (nor its own incomePayers)
        ip = line.get("incomePayers") if isinstance(line.get("incomePayers"), dict) else {}
        new = {}
        for agg in ("interest", "dividends"):
            es = {(e[1], e[2]) for e in pays if e[0] == agg}
            if agg in ip or own[agg] or len(es) != 1:
                continue
            payer, res = es.pop()
            if payer:
                new[agg] = {"payer": payer, "payerResident": bool(res)}
        if new:
            line["incomePayers"] = dict(ip, **new)
    return line


def company_line(sc, n, Y, lid, drop_foreign=()):
    e = copy.deepcopy(n.spec)
    co = dict(e.get("company") or {})
    co.setdefault("profit", 0)
    co.setdefault("turnover", max(0, int(co.get("profit", 0))))
    for k, v in n.add.items():
        if k == "participationBp":
            co[k] = max(int(co.get(k, 0)), v)
        else:
            co[k] = int(co.get(k, 0)) + v
    fdiv = 0      # dividends from companies resident elsewhere (company.foreignDividendsReceived)
    for inc in e.get("incomes") or []:
        k, a = inc.get("kind"), int(inc.get("amount", 0))
        if k in ("dividend", "dividends"):
            co["dividendsReceived"] = int(co.get("dividendsReceived", 0)) + a
            if inc.get("foreign") is True or inc.get("payerResident") is False:
                fdiv += a
        co["profit"] = int(co.get("profit", 0)) + a
    if getattr(n, "remittance", False):     # foreign profit taxed only as remitted
        fp = int(e.get("foreignProfit", 0)) + sum(fr["amount"] for fr in n.foreign)
        rem = min(fp, int(e.get("remitted", 0)))
        co["profit"] = int(co.get("profit", 0)) - int(e.get("foreignProfit", 0)) + rem
        co["turnover"] = max(0, int(co.get("turnover", 0)) - int(e.get("foreignProfit", 0)) + rem)
        drop_foreign = range(len(n.foreign))
    for j, fr in enumerate(n.foreign):
        if j in drop_foreign:
            continue
        if fr["char"] == "dividend":
            co["dividendsReceived"] = int(co.get("dividendsReceived", 0)) + fr["amount"]
            co["participationBp"] = max(int(co.get("participationBp", 0)), int(fr.get("stakeBp", 0)))
            co["profit"] = int(co.get("profit", 0)) + fr["amount"]
            fdiv += fr["amount"]
        elif fr["char"] != "none":
            co["profit"] = int(co.get("profit", 0)) + fr["amount"]
            co["turnover"] = int(co.get("turnover", 0)) + max(0, fr["amount"])
    if fdiv and not off("payer"):
        co["foreignDividendsReceived"] = int(co.get("foreignDividendsReceived", 0)) + fdiv
    if n.sales:
        co["sales"] = list(co.get("sales") or []) + n.sales
    if n.inputs:
        co["inputs"] = list(co.get("inputs") or []) + n.inputs
    pays = list(co.get("paymentsAbroad") or [])
    for p in n.pay:
        if p.get("payIndex") is not None:
            p["payIndex"] = len(pays) + 1
            rec = {"kind": p["pk"], "amount": p["amount"], "toCompany": p["toCompany"], "stakeBp": p["stakeBp"],
                   "recipientState": iso(p["res"]), "euEea": iso(p["res"]) in EEA}
            if p.get("treaty"):
                rec["treaty"] = True
            if p.get("lowTax"):
                rec["lowTax"] = True
            if p.get("nonCooperative"):
                rec["nonCooperative"] = True
            pays.append(rec)
    if pays:
        co["paymentsAbroad"] = pays
    for k, v in n.cattrs.items():       # company keys given on flows: the entity's own value wins, amounts add up
        if REG is not None and REG.amount("company", k) and isinstance(v, int) and k in co:
            co[k] = int(co.get(k, 0)) + v
        else:
            co.setdefault(k, copy.deepcopy(v))
    line = {k: v for k, v in e.items() if k not in ENTITY_SKIP}
    line.update({"id": lid, "schema": "global/2.0", "entity": "company", "year": Y, "company": co})
    for k in ("disposals", "purchases"):
        if n.lists.get(k):
            line[k] = list(line.get(k) or []) + copy.deepcopy(n.lists[k])
    if n.treat == "model":
        line["entityKind"] = n.ekind
    if n.treat == "pe":
        line["resident"] = False
        line["entityKind"] = n.kind
    return line


# ---------------------------------------------------------------------------------------------- one scenario-year
def heads(ts):
    d = {}
    for t in ts:
        d[t["oecd"]] = d.get(t["oecd"], 0) + int(t.get("due", 0))
    return d


GRADEC = re.compile(r"^(\d{4})\b.*grade C")


def gradec(o):
    return sorted({m.group(1) for u in o.get("unsupported", []) or [] for m in [GRADEC.match(str(u))] if m})


class Plan:
    """one scenario-year: nodes, the lines to run, then the totals"""

    def __init__(self, D, sc, Y, sid, treaties=True):
        self.D, self.sc, self.Y, self.sid = D, sc, Y, sid
        self.date = law_date(sc, Y, sc.get("date") or f"{Y}-07-01")
        self.notes, self.err = [], None
        self.treaties = treaties if sc.get("treaties") is None else bool(sc.get("treaties"))
        self.wcharges, self.relief, self.src_lines = {}, {}, []
        try:
            self.nodes, self.alias = build_nodes(D, sc, Y, self.notes)
            apply_flows(D, sc, self.nodes, self.alias, self.notes, Y, self.treaties)
            pass_through(D, sc, self.nodes, self.alias, self.notes, Y)
            mirror_twins(self.nodes)
        except Exception as ex:
            import traceback
            self.err = f"{type(ex).__name__}: {ex} @ {traceback.format_exc()[-300:]}"
            self.nodes = {}
        self.keys = {}
        for n in self.nodes.values():
            if n.treat in ("household", "opaque", "model", "pe") and n.zero is None:
                if not meta(n.cc):
                    self.notes.append(f"{n.id}: no exe for {n.cc}; not taxed")
                    n.treat = "noexe"
                    continue
                k, why = year_key(n.cc, Y)
                self.keys[n.id] = k
                if why and why not in self.notes:
                    self.notes.append(why)

    def lid(self, n, tag="main"):
        return f"{self.sid}|{self.Y}|{n.id}|{tag}"

    def line(self, n, tag="main", foreign_mode=None, drop=()):
        Y = self.keys[n.id]
        if n.treat == "household":
            return self.stamp(household_line(self.sc, n, Y, self.lid(n, tag), foreign_mode, drop))
        return self.stamp(company_line(self.sc, n, Y, self.lid(n, tag), drop))

    def stamp(self, ln, extra=None):
        """the scenario's keys a model or the kernel reads (registry record 'scenario': lawAsOf, law, lawDate, date,
        trips, ...) go to the top of every line of the run; a value the line already has (from the household or the
        entity) wins. `date` is the date of the line's events within its tax year: a scenario date in another year
        dates only the composer's rules (as 'lawBefore' does; `lawAsOf` dates both)."""
        if REG is None or off("scenario"):
            return ln
        for src in ([extra] if extra else []) + [self.sc]:
            for k in sorted(REG.scen_pass):
                if k in src and k not in ln:
                    if k == "date" and str(src[k])[:4] != str(self.Y):
                        continue
                    ln[k] = copy.deepcopy(src[k])
        return ln

    def source_adult(self, n, p, ad, s):
        """a source-country line's adult: non-resident (`resident`, `taxResident` false; `residenceCountry` the
        country of residence), with the adult's other attributes the source model reads (registry: read by that
        country or the kernel), except income amounts (those stay on the residence line) and the adult's residence
        history (CXX concepts and the keys they replace, the composer's residence inputs)"""
        ad["resident"] = False
        if REG is None or off("source"):
            return
        spec = n.spec if isinstance(n.spec, dict) else {}
        inner = spec.get("household") if isinstance(spec.get("household"), dict) else spec
        ads = inner.get("adults") or []
        a = ads[min(p, len(ads) - 1)] if ads else {}
        cc = s["cc"]
        for k, v in a.items():
            e = REG.rec.get("adult", {}).get(k)
            if not e or k in REG.residence_keys or "amount" in e["types"]:
                continue
            if e["read_by"] & {cc, iso(cc), "kernel"}:
                ad[k] = copy.deepcopy(v)
        for k, v in (s.get("attrs") or {}).items():     # keys given on the salary flow
            ad.setdefault(k, copy.deepcopy(v))
        ad["taxResident"] = False
        if n.treat == "household":
            ad["residenceCountry"] = iso(n.cc)

    def phase1(self):
        out = []
        for n in self.nodes.values():
            if n.id in self.keys:
                out.append((meta(n.cc)["exe"], self.line(n, "p1", drop=range(len(n.foreign)))))
            for j, s in enumerate(n.src):          # source runs: non-resident income in its source country
                m = meta(s["cc"])
                lid = f"{self.sid}|{self.Y}|{n.id}|src{j}"
                if not m:
                    self.notes.append(f"{n.id}: no model for source country {s['cc']}; its tax is not computed")
                    continue
                k, _ = year_key(s["cc"], self.Y)
                if s["kind"] == "vatRegistration":
                    ln = {"id": lid, "schema": "global/2.0", "entity": "company", "year": k, "resident": False,
                          "company": {"turnover": sum(x["net"] for x in s["sales"]), "profit": 0,
                                      "sales": s["sales"]}}
                elif s["kind"] == "wages" or not s.get("company"):
                    hh = _hh(k, 0)
                    self.source_adult(n, s.get("person", 0), hh["adults"][0], s)
                    ln = {"id": lid, "schema": "global/2.0", "entity": "household", "year": k, "household": hh,
                          "resident": False}
                    _add_char_to_inner(hh, ln, 0, "wages" if s["kind"] == "wages" else s["char"], s["amount"],
                                       s["cc"], k)
                else:
                    ln = {"id": lid, "schema": "global/2.0", "entity": "company", "year": k, "resident": False,
                          "company": {"turnover": max(0, s["amount"]), "profit": s["amount"]}}
                hk = {}      # scenario keys given on the household (e.g. its date) also apply to its source lines
                sp = n.spec if n.kind == "household" and isinstance(n.spec, dict) and REG is not None else {}
                for d in (sp, sp.get("household") if isinstance(sp.get("household"), dict) else {}):
                    hk.update({k2: v for k2, v in d.items() if k2 in REG.scen_pass and k2 not in hk})
                out.append((m["exe"], self.stamp(ln, hk)))
                self.src_lines.append((n.id, j, lid, s))
        return out

    def withholding(self, res):
        """after phase 1: withholding on each cross-border flow (the source model's, capped by treaty or
        directive; else wht.json domestic capped), the tax of branches and source runs as credits"""
        D = self.D
        bypair = {}
        for n in self.nodes.values():
            for p in n.pay:
                w, why, oe = None, None, "1100" if not p["toCompany"] else "1200"
                if p.get("payIndex") and n.id in self.keys:
                    o = res.get(self.lid(n, "p1"), {})
                    ev = f"payment {p['payIndex']} ("
                    evs = [t for t in o.get("taxes", []) or [] if str(t.get("event", "")).startswith(ev)
                           and t.get("bearer") == "withheld"]
                    unread = any(re.match(rf"^\d{{4}} withholding on payment {p['payIndex']} \(", str(u))
                                 for u in o.get("unsupported", []) or [])
                    if evs and not unread:
                        w = sum(int(t.get("due", 0)) for t in evs)
                        oe = evs[0].get("oecd", oe)
                        why = "source model"
                if p.get("whtExempt"):
                    if w:
                        self.wcharges.setdefault(n.id, []).append(
                            {"oecd": oe, "tax": "exemption from withholding", "event": f"flow {p['i']} ({p['kind']})",
                             "bearer": "withheld", "due": -w, "statute": p["whtExempt"], "by": "composer"})
                    w, why = 0, f"exempt: {p['whtExempt'][:80]}"
                if w is None:
                    rate, why = domestic_wht(D, p["src"], p["pk"], p["toCompany"])
                    if rate is None:
                        w, why = 0, f"no withholding known for {p['src']} {p['pk']} (wht.json)"
                        self.notes.append(f"flow {p['i']}: {why}")
                    else:
                        w = p["amount"] * rate // 10000
                        self.wcharges.setdefault(n.id, []).append(
                            {"oecd": oe, "tax": "withholding at source", "event": f"flow {p['i']} ({p['kind']})",
                             "bearer": "withheld", "due": w, "statute": why, "by": "composer"})
                sr = xrule(D, "sourceRules", p["src"], self.date)
                if w and sr and p["pk"] in sr.get("kinds", []) and int(n.spec.get("activeForeignIncomeBp", 0)) >= \
                        int(sr.get("payerActiveForeignBp", 10001)):
                    self.wcharges.setdefault(n.id, []).append(
                        {"oecd": oe, "tax": "payment treated as foreign-source", "event": f"flow {p['i']} ({p['kind']})",
                         "bearer": "withheld", "due": -w, "statute": sr["statute"], "by": "composer"})
                    w, why = 0, f"foreign-source payment ({sr['statute'][:80]})"
                if self.treaties and w:
                    cap, cw = treaty_cap(D, p["src"], p["res"], p["pk"], p["toCompany"], p["stakeBp"], self.date,
                                         p.get("recip"))
                    if cap is not None and w > p["amount"] * cap // 10000:
                        adj = p["amount"] * cap // 10000 - w
                        self.wcharges.setdefault(n.id, []).append(
                            {"oecd": oe, "tax": "treaty relief at source", "event": f"flow {p['i']} ({p['kind']})",
                             "bearer": "withheld", "due": adj, "statute": cw, "by": "composer"})
                        w += adj
                        why += f"; capped at {cap / 100:g} % by {cw}"
                    elif cap is None and cw:
                        why += f"; {cw}"
                bypair[p["i"]] = (w, why)
        for fr in self.sc.get("_outside_pay", []):
            rate, why = domestic_wht(D, fr["src"], fr["pk"], fr["toCompany"])
            w = fr["amount"] * rate // 10000 if rate is not None else 0
            if self.treaties and w:
                cap, cw = treaty_cap(D, fr["src"], fr["res"], fr["pk"], fr["toCompany"], fr["stakeBp"], self.date,
                                     fr.get("recip"))
                if cap is not None and w > fr["amount"] * cap // 10000:
                    w, why = fr["amount"] * cap // 10000, f"{why}; capped by {cw}"
            bypair[fr["i"]] = (w, why)
            if w:
                self.wcharges.setdefault("outside:" + fr["src"], []).append(
                    {"oecd": "1100" if not fr["toCompany"] else "1200", "tax": "withholding at source",
                     "event": f"flow {fr['i']} ({fr['kind']})", "bearer": "withheld", "due": w, "statute": why,
                     "by": "composer"})
        srcw = {}
        for nid, j, lid, s in self.src_lines:
            o = res.get(lid, {})
            srcw[(nid, j)] = _itax(o) if "error" not in o else 0
        for n in self.nodes.values():
            for fr in n.foreign:
                if fr.get("pe"):
                    pn = self.nodes[fr["pe"]]
                    if pn.zero is not None:
                        fr["withheld"] = max(0, fr["amount"]) * pn.zero[0] // 10000
                    else:
                        o = res.get(self.lid(pn, "p1"), {})
                        fr["withheld"] = cv(_itax(o), pn.cc, n.cc) if "error" not in o else 0
                    fr["whtWhy"] = f"tax of the branch in {fr['src']}"
                elif fr.get("srcRun") is not None:
                    w = srcw.get((n.id, fr["srcRun"]), 0)
                    sh = [x for x in n.foreign if x.get("srcRun") == fr["srcRun"] and not x.get("pe")]
                    if len(sh) > 1:      # several flows in one source return: its tax shared by amount
                        tot = sum(x["amount"] for x in sh)
                        w = w * fr["amount"] // tot if tot else w // len(sh)
                    fr["withheld"] = cv(w, fr["src"], n.cc)
                    fr["whtWhy"] = f"tax of {fr['src']} on the non-resident's income"
                elif fr.get("i") is not None and fr["i"] in bypair:
                    w, why = bypair[fr["i"]]
                    w = cv(w, fr["src"], n.cc)
                    fr["withheld"] = w * fr.get("shareBp", 10000) // 10000 if "via" in fr else w
                    fr["whtWhy"] = why
        self.source_gains()
        self.cfc(res)
        self.digital()
        self.credits()

    # -------------------------------------------------------------------- rules between lines (data/xrules.json)
    def source_gains(self):
        """non-residents' gains on shares taxed where the company (direct) or its assets (indirect) are, unless the
        treaty with the seller's state gives the gain to that state (grandfathering by acquisition date, LOB/PPT)"""
        D, X = self.D, self.D["x"].get("sourceGains") or {}
        for n in self.nodes.values():
            for fr in n.foreign:
                g = fr.get("gainSource")
                if not g:
                    continue
                asset, gain = g["asset"], max(0, g["gain"])
                issuer = cc_norm(asset.get("issuerCountry") or "")
                tax_total = 0
                cases = []
                if issuer and issuer != n.cc:
                    key = "partnershipInterest" if asset.get("kind") == "partnershipInterest" else "shares"
                    cases.append((issuer, key, 10000))
                for c, v in (asset.get("localValueBp") or {}).items():
                    c = cc_norm(c)
                    if c not in (issuer, n.cc):
                        cases.append((c, "indirect", int(v)))
                for c, key, share in cases:
                    r = next((x for x in (X.get(c) or {}).get(key) or [] if in_window(x, self.date)), None)
                    if not r:
                        continue
                    if key == "indirect" and share < int(r.get("minLocalValueBp", 0)):
                        continue
                    t = treaty(D, c, n.cc, self.date)
                    ok, why = treaty_benefit_ok(t, n.spec if n.kind != "household" else {})
                    tg = (t or {}).get("gains") or {}
                    if t and ok and self.treaties:
                        if key == "indirect" and tg.get("indirect", "residence") == "residence":
                            self.notes.append(f"{n.id}: indirect gain in {c} left to {n.cc} by treaty "
                                              f"({t.get('source', '')[:80]})")
                            continue
                        if key != "indirect" and (tg.get("shares") == "residence" or (
                                tg.get("grandfatheredBefore") and asset.get("acquired") and
                                str(asset["acquired"]) < tg["grandfatheredBefore"])):
                            self.notes.append(f"{n.id}: gain on {c} shares left to {n.cc} by treaty "
                                              f"({t.get('source', '')[:80]})")
                            continue
                    elif t and not ok:
                        self.notes.append(f"{n.id}: treaty {c}-{n.cc} not available for the gain: {why}")
                    base = cv(gain, n.cc, c) * share // 10000
                    due = base * int(r["rateBp"]) // 10000
                    tax_total += cv(due, c, n.cc)
                    extra_entry(self.sc, f"gains@{c}", c, cur_of(c),
                                {"oecd": "1100" if n.treat == "household" else "1200", "event": f"flow {fr.get('i')}",
                                 "tax": "tax on a non-resident's gain" + (" (indirect transfer)" if key == "indirect"
                                                                          else ""),
                                 "bearer": "entity", "base": base, "due": due, "statute": r["statute"],
                                 "by": "composer"})
                fr["withheld"] = tax_total
                fr["whtWhy"] = "source tax on the gain" if tax_total else "no source tax on the gain"

    def cfc(self, res):
        """controlled foreign company: the controlling owner's country includes the entity's (passive) income when
        it is taxed below the rule's threshold, with credit for the entity's tax (data/xrules.json cfc)"""
        D, X = self.D, self.D["x"].get("cfc") or {}
        for s in list(self.nodes.values()):
            if s.treat not in ("opaque", "model") or s.kind == "household":
                continue
            line = self.line(s, "p1", drop=range(len(s.foreign))) if s.id in self.keys else None
            co = (line or {}).get("company") or dict(s.spec.get("company") or {})
            prof = int(co.get("profit", 0))
            if s.zero is not None:
                prof = int((s.spec.get("company") or {}).get("profit", 0)) + s.add.get("profit", 0) + \
                    sum(int(fr.get("amount", 0)) for fr in s.foreign if not fr.get("pe"))
            if prof <= 0:
                continue
            if s.zero is not None:
                tax = prof * s.zero[0] // 10000
            else:
                o = res.get(self.lid(s, "p1"), {})
                tax = _itax(o) if "error" not in o else 0
            etr = tax * 10000 // prof
            passive = int(s.spec.get("passiveIncome", -1))
            if passive < 0:
                passive = sum(int(x.get("amount", 0)) for x in s.spec.get("incomes") or []
                              if x.get("kind") in ("interest", "royalty", "dividend", "dividends", "rent")) + \
                    int(getattr(s, "passive_in", 0)) + \
                    sum(int(fr.get("amount", 0)) for fr in s.foreign
                        if fr.get("char") in ("interest", "royalty", "dividend", "rent") and not fr.get("pe"))
            owners = list(s.owners)
            direct = {self.alias.get(o, (o,))[0] for o, _ in s.owners}
            # owners up a chain of companies with a model: the product of the stakes (indirect holdings count)
            frontier, seen, ind = list(s.owners), {s.id}, {}
            for _ in range(6):
                nxt = []
                for o, sh in frontier:
                    a = self.alias.get(o)
                    M = self.nodes.get(a[0]) if a else None
                    if M is None or M.id in seen or M.kind == "household" or M.treat not in ("opaque", "model") \
                            or M.zero is not None:
                        continue
                    seen.add(M.id)
                    for o2, sh2 in M.owners:
                        eff = sh * sh2 // 10000
                        nxt.append((o2, eff))
                        k2 = self.alias.get(o2, (o2,))[0]
                        if k2 not in direct and k2 != s.id:
                            ind[o2] = ind.get(o2, 0) + eff
                frontier = nxt
                if not frontier:
                    break
            owners += sorted(ind.items())
            for owner, share in owners:
                a = self.alias.get(owner)
                O = self.nodes.get(a[0]) if a else None
                if O is None or O.cc == s.cc or O.treat in ("nowhere", "transparent", "exempt"):
                    continue
                key = O.cc if O.kind != "household" else f"{O.cc}-IIT"
                r = next((x for x in (X.get(key) or []) if in_window(x, self.date)), None)
                if not r or share < int(r.get("controlBp", 5001)):
                    continue
                low = True
                if "lowTaxBelowBp" in r:
                    low = etr < int(r["lowTaxBelowBp"])
                if "lowTaxBelowRatioBp" in r:
                    low = etr < int(r["domesticRateBp"]) * int(r["lowTaxBelowRatioBp"]) // 10000
                if r.get("listed") and listed(D, r["listed"], s.cc, "lowTax", self.date):
                    low = True
                if not low:
                    continue
                sub = (s.spec.get("substance") or {}).get("economicActivity")
                if sub and (r.get("substanceExempt") or (r.get("substanceExemptEU") and s.cc in EU) or
                            (r.get("substanceExemptEEA") and s.cc in EEA)):
                    s.notes.append(f"CFC rule of {O.cc} not applied: substantive economic activity")
                    continue
                ok = r.get("ownerKeys")
                if ok and O.kind != "household" and O.treat in ("opaque", "model"):
                    # the owner's model computes the inclusion, deduction and credit from these keys
                    pas = max(0, min(passive, prof)) * share // 10000
                    oth = max(0, prof - passive) * share // 10000
                    tp, tt = tax * pas // prof, tax * oth // prof
                    got = []
                    for k, v in ((ok.get("income"), pas - tp), (ok.get("taxes"), tp), (ok.get("testedIncome"), oth - tt),
                                 (ok.get("testedTaxes"), tt)):
                        if k and v > 0:
                            O.cattrs[k] = O.cattrs.get(k, 0) + cv(v, s.cc, O.cc)
                            got.append(k)
                    s.notes.append(f"controlled foreign company of {O.id}: income and taxes passed to its line "
                                   f"({', '.join(got) or 'nothing'}; ETR {etr / 100:.1f} %)")
                    if got:     # the owner's line is re-run with the keys (phase 2 runs lines with foreign items)
                        O.foreign.append({"i": None, "kind": "cfc", "char": "business", "amount": 0, "src": s.cc,
                                          "res": O.cc, "pk": None, "person": a[1], "stakeBp": share, "withheld": 0,
                                          "relief": "credit", "cfc": s.id, "whtWhy": "CFC income passed as keys"})
                    continue
                inc = (passive if r.get("income") == "passive" else prof) * share // 10000
                wtax = tax * inc // prof
                ts = r.get("tested")
                if ts and r.get("income") == "passive":
                    # the other income is included in part (a deduction on it at the owner), with a partial credit
                    oth = max(0, prof - passive) * share // 10000
                    inc_t = oth * int(ts.get("inclusionBp", 10000)) // 10000
                    wtax += tax * inc_t // prof * int(ts.get("creditBp", 10000)) // 10000
                    inc += inc_t
                if inc <= 0:
                    continue
                O.foreign.append({"i": None, "kind": "cfc",
                                  "char": r.get("char") or ("dividend" if O.kind == "household" else "business"),
                                  "amount": cv(inc, s.cc, O.cc),
                                  "src": s.cc, "res": O.cc, "pk": None, "person": a[1], "stakeBp": share,
                                  "withheld": cv(wtax, s.cc, O.cc), "relief": "credit", "cfc": s.id,
                                  "whtWhy": f"tax of {s.id} on the income attributed ({r['statute'][:90]})"})
                s.notes.append(f"controlled foreign company of {O.id}: {inc} attributed (ETR {etr / 100:.1f} %)")

    def digital(self):
        """taxes on digital revenue earned in a country without a permanent establishment there"""
        X = self.D["x"].get("digital") or {}
        for n in self.nodes.values():
            mr = n.spec.get("marketRevenue") if n.kind != "household" else None
            if not mr:
                continue
            world = int(n.spec.get("groupRevenueEur", 0))
            for c, rev in mr.items():
                c = cc_norm(c)
                if c == n.cc:
                    continue
                r = next((x for x in X.get(c) or [] if in_window(x, self.date)), None)
                if not r or (r.get("noPEOnly") and f"{n.id}#pe{c}" in self.nodes):
                    continue
                rev = int(rev)
                rev_eur = rev / (FX.get(cur_of(c)) or 1) * FX.get("EUR", 0.885)
                if world < int(r.get("worldRevenueEur", 0)) or rev_eur < int(r.get("localRevenueEur", 0)):
                    continue
                base = max(0, rev - int(r.get("allowanceLocal", 0)))
                extra_entry(self.sc, f"digital@{c}", c, cur_of(c),
                            {"oecd": "5120" if c != "KE" else "1200", "tax": "tax on digital revenue",
                             "event": n.id, "bearer": "entity", "base": base,
                             "due": base * int(r["rateBp"]) // 10000, "statute": r["statute"], "by": "composer"})

    def credits(self):
        """entity inputs: research credits (data/xrules.json rd) and other income-tax credits ('taxCredits')"""
        X = self.D["x"].get("rd") or {}
        for n in self.nodes.values():
            if n.kind == "household" or n.id not in self.keys:
                continue
            rd = int(n.spec.get("rdCosts", 0))
            if rd:
                r = next((x for x in X.get(n.cc) or [] if in_window(x, self.date)), None)
                if r:
                    base = rd - (0 if r.get("reimbursedQualify") else int(n.spec.get("rdReimbursed", 0)))
                    cr = max(0, base) * int(r["rateBp"]) // 10000
                    if cr:
                        self.wcharges.setdefault(n.id, []).append(
                            {"oecd": "1200", "tax": "research credit", "event": "year", "bearer": "entity", "due": -cr,
                             "statute": r["statute"], "by": "composer", "refundable": True})
            for c in n.spec.get("taxCredits") or []:
                self.wcharges.setdefault(n.id, []).append(
                    {"oecd": "1200", "tax": "income-tax credit (input)", "event": "year", "bearer": "entity",
                     "due": -int(c.get("amount", 0)), "statute": c.get("statute", "entity input taxCredits"),
                     "by": "composer", "refundable": bool(c.get("refundable"))})

    def phase2(self, res):
        """recipients of foreign income: the residence line with each item as the model reads it, plus the line
        without the credited items (the limitation of a credit the model does not give itself)"""
        out = []
        for n in self.nodes.values():
            if not n.foreign or n.id not in self.keys:
                continue
            who = "individual" if n.treat == "household" else "company"
            mode, credit, exempt = {}, [], []
            for j, fr in enumerate(n.foreign):
                dated = self.sc.get("lawBefore") or self.sc.get("law") or (self.sc.get("lawAsOf") and not off("scenario"))
                rdate = f"{fr['earnedYear']}-12-31" if fr.get("earnedYear") and not dated else self.date
                meth, st = relief_method(self.D, n.cc, who, fr["char"], fr, rdate)
                if fr.get("relief"):
                    meth = fr["relief"]
                if fr.get("levy") and not fr.get("_levyDone"):
                    lr = xrule(self.D, "levy", n.cc, self.date)
                    fr["_levyDone"] = True
                    if lr and lr.get("method") == "credit":
                        fr["withheld"] = int(fr.get("withheld", 0)) + fr["levy"]
                        fr["levyTreatment"] = f"credited ({lr['statute'][:80]})"
                    else:
                        fr["amount"] -= fr["levy"]
                        fr["levyTreatment"] = f"deducted ({(lr or {}).get('statute', 'no rule: deducted')[:80]})"
                if fr.get("structuredArrangement"):
                    sr = xrule(self.D, "structured", n.cc, self.date)
                    if sr and sr.get("denied"):
                        meth, st = "none", sr["statute"]
                fr["reliefMethod"] = meth
                if st:
                    fr["reliefStatute"] = st
                if meth == "remittance":
                    taxed = fr.get("remitted", True) is not False
                    if taxed and fr.get("_remitRule") == "sameYear":
                        taxed = int(fr.get("remittedYear") or self.Y) == int(fr.get("earnedYear") or self.Y)
                    fr["remittedTaxed"] = taxed
                    if not taxed:
                        exempt.append(j)
                        continue
                if meth == "exemption":
                    exempt.append(j)
                    continue
                if who == "individual" and fr["char"] in ("dividend", "interest", "royalty", "rent") and \
                        probe(n.cc, self.Y, f"incf:{fr['pk'] or fr['char']}"):
                    mode[j] = "incomes"
                    if meth == "credit" and probe(n.cc, self.Y, f"credit:{fr['pk'] or fr['char']}"):
                        fr["creditBy"] = "model"
                        continue
                if meth in ("credit", "remittance"):
                    credit.append(j)
            self.relief[n.id] = {"mode": mode, "credit": credit, "exempt": exempt}
            out.append((meta(n.cc)["exe"], self.line(n, "full", mode, drop=exempt)))
            if credit:
                out.append((meta(n.cc)["exe"], self.line(n, "nocredit", mode, drop=set(exempt) | set(credit))))
        return out

    def globe(self, res, notes):
        """minimum tax of a large group (scenario 'group': {revenueEur, upe}): per jurisdiction, top-up =
        (15 % - effective rate) x (GloBE income - substance-based income exclusion), collected by the jurisdiction's
        domestic minimum tax, else the parent's income inclusion rule, else an undertaxed profits rule
        (data/xrules.json globe). Covered taxes: the entities' income-tax charges; refundable credits count as income."""
        G = self.D["x"].get("globe") or {}
        grp = self.sc.get("group") or {}
        if not G or int(grp.get("revenueEur", 0)) < int(G.get("revenueEurMin", 750000000)):
            return []
        J = {}
        for n in self.nodes.values():
            if n.kind == "household" or n.treat not in ("opaque", "model", "pe"):
                continue
            if n.zero is not None:
                co = n.spec.get("company") or {}
                inc = int(n.spec.get("peProfit", co.get("profit", 0))) + n.add.get("profit", 0)
                tax = max(0, inc) * n.zero[0] // 10000
                rev = int(co.get("turnover", max(0, inc)))
            elif n.id in self.keys:
                rl = self.relief.get(n.id)
                tag = "full" if rl else "p1"
                o = res.get(self.lid(n, tag), {})
                if "error" in o:
                    continue
                ln = self.line(n, tag, rl["mode"] if rl else None, rl["exempt"] if rl else range(len(n.foreign)))
                co = ln.get("company") or {}
                inc = int(co.get("profit", 0)) - int(co.get("dividendsReceived", 0)) - sum(
                    fr["amount"] for j, fr in enumerate(n.foreign) if fr.get("pe") and not (rl and j in rl["exempt"]))
                tax = sum(int(t.get("due", 0)) for t in o.get("taxes", []) or []
                          if t.get("oecd") == "1200" and t.get("bearer", "entity") == "entity")
                rev = int(co.get("turnover", 0))
            else:
                continue
            for c in self.wcharges.get(n.id, []):
                if c.get("oecd") == "1200" and c.get("bearer") == "entity":
                    if c.get("refundable"):
                        inc += -int(c["due"])
                    else:
                        tax += int(c["due"])
            gi = n.spec.get("globe") or {}
            pay = int(gi.get("payroll", (n.spec.get("company") or {}).get("payroll", 0)))
            tang = int(gi.get("tangibleAssets", n.spec.get("tangibleAssets", 0)))
            j = J.setdefault(n.cc, {"inc": 0, "tax": 0, "pay": 0, "tang": 0, "rev": 0})
            for k, v in (("inc", inc), ("tax", tax), ("pay", pay), ("tang", tang), ("rev", rev)):
                j[k] += v
        yr = str(min(max(int(self.date[:4]), 2024), 2033))
        pr, tr = (G.get("sbie") or {}).get(yr, [500, 500])
        upe = self.nodes.get(self.alias.get(grp.get("upe"), (grp.get("upe"),))[0])
        ucc = upe.cc if upe else None
        sbs = G.get("sideBySide") or {}
        spared = bool(ucc and in_window(sbs, self.date) and (ucc in sbs.get("upeCountries", []) or
                                                            iso(ucc) in sbs.get("upeCountries", [])))
        C = G.get("countries") or {}

        def has(cc, k):
            d = (C.get(cc) or {}).get(k)
            return bool(d and d <= self.date)
        out = []
        eur = FX.get("EUR", 0.885)
        for cc, j in J.items():
            if j["inc"] <= 0:
                continue
            fx = FX.get(cur_of(cc)) or 1
            if j["rev"] / fx * eur < int(G.get("deMinimisRevenueEur", 0)) and \
                    j["inc"] / fx * eur < int(G.get("deMinimisIncomeEur", 0)):
                notes.append(f"globe {cc}: de minimis")
                continue
            etr = j["tax"] * 10000 // j["inc"]
            pct = int(G.get("minimumBp", 1500)) - etr
            if pct <= 0:
                continue
            sbie = j["pay"] * pr // 10000 + j["tang"] * tr // 10000
            top = max(0, j["inc"] - sbie) * pct // 10000
            if top <= 0:
                notes.append(f"globe {cc}: ETR {etr / 100:.2f} %, top-up nil after the substance-based exclusion "
                             f"({sbie})")
                continue
            how, at = None, None
            if has(cc, "qdmtt"):
                how, at = "domestic minimum top-up tax", cc
            elif ucc and has(ucc, "iir") and not spared and ucc != cc:
                how, at = "income inclusion rule", ucc
            else:
                ks = [k for k in J if k != cc and has(k, "utpr")] if not spared else []
                if ks:
                    how, at = "undertaxed profits rule", ks[0]
            if not how:
                notes.append(f"globe {cc}: ETR {etr / 100:.2f} %, top-up {top} not collected (no rule applies"
                             f"{'; parent spared under the side-by-side package' if spared else ''})")
                continue
            due = cv(top, cc, at)
            cur = cur_of(at)
            out.append({"id": f"globe:{cc}@{at}", "kind": "rule", "country": at, "treatment": "composer",
                        "currency": cur, "tax": due, "net": due, "byOecd": {"1200": due},
                        "composer": [{"oecd": "1200", "tax": f"minimum tax: {how}", "event": f"jurisdiction {cc}",
                                      "bearer": "entity", "base": max(0, j["inc"] - sbie), "due": due,
                                      "statute": G.get("statute"), "by": "composer",
                                      "detail": {"income": j["inc"], "coveredTaxes": j["tax"], "etrBp": etr,
                                                 "sbie": sbie, "topUpBp": pct}}],
                        "taxUsd": to_usd(at, due, cur), "netUsd": to_usd(at, due, cur)})
        return out

    def result(self, res, explain=False, lines=None):
        ents, tot_by_cc, notes = [], {}, list(self.notes)
        for n in self.nodes.values():
            notes += [f"{n.id}: {x}" for x in n.notes]

        def book(e, cc, cur):
            b = tot_by_cc.setdefault(cc, {"tax": 0, "benefits": 0, "net": 0, "currency": cur})
            b["tax"] += e["tax"]
            b["benefits"] += e.get("benefits", 0)
            b["net"] += e["net"]

        for n in self.nodes.values():
            e = {"id": n.id, "kind": n.kind, "country": n.cc, "treatment": n.treat}
            comp = list(self.wcharges.get(n.id, []))
            ts = []
            cur = (meta(n.cc) or {}).get("currency")
            if n.id in self.keys:
                tag = "full" if n.id in self.relief else "p1"
                o = res.get(self.lid(n, tag), {"error": "not run"})
                e["yearKey"] = self.keys[n.id]
                if "error" in o:
                    e["error"] = o["error"]
                else:
                    ts = list(o.get("taxes", []) or [])
                    cur = o.get("currency") or cur
                    e["gradeC"] = gradec(o)
                    e["benefits"] = int(o.get("benefits", 0) or 0)
                    if explain:
                        e["taxes"] = [{k: t.get(k) for k in ("oecd", "tax", "event", "bearer", "base", "due",
                                                               "statute")} for t in ts if t.get("due")]
                        e["unsupported"] = (o.get("unsupported") or [])[:20]
                rl = self.relief.get(n.id)
                ss = self.sc.get("socialSecurity", "stateOfWork")
                if rl and ss == "stateOfWork" and "error" not in o and any(
                        n.foreign[j].get("srcRun") is not None and n.foreign[j]["char"] == "wages"
                        for j in rl["credit"] + rl["exempt"]) and rl["credit"]:
                    # wages taxed where the work is done: social security of that state only (Reg. (EC) 883/2004
                    # art. 11 (3) (a); the same rule in bilateral social security agreements)
                    o2 = res.get(self.lid(n, "nocredit"), {})
                    if "error" not in o2:
                        soc = ("2100", "2200", "2300", "3000")
                        ts = [t for t in ts if t.get("oecd") not in soc] + \
                             [t for t in o2.get("taxes", []) or [] if t.get("oecd") in soc]
                        notes.append(f"{n.id}: social contributions on foreign wages left to the state of work "
                                     f"(Reg. (EC) 883/2004 art. 11 (3) (a))")
                if rl and rl["credit"] and "error" not in o:
                    o2 = res.get(self.lid(n, "nocredit"), {})
                    if "error" not in o2:
                        wsum = sum(int(n.foreign[j].get("withheld", 0)) for j in rl["credit"])
                        names = (self.D["relief"].get(n.cc) or {}).get("creditAgainst")
                        lim = max(0, _itax(o, names) - _itax(o2, names))
                        cr = min(wsum, lim)
                        if cr:
                            comp.append({"oecd": "1100" if n.treat == "household" else "1200",
                                         "tax": "foreign tax credit", "event": "foreign income", "bearer": "entity",
                                         "due": -cr, "statute": f"relief.json: credit (foreign tax {wsum}, "
                                                                f"limit {lim})", "by": "composer"})
                if lines is not None:
                    lines.append(self.line(n, tag, rl["mode"] if rl else None,
                                           (rl["exempt"] if rl else range(len(n.foreign)))))
            elif n.zero is not None:
                rate, st, cur = n.zero
                co = n.spec.get("company") or {}
                prof = int(n.spec.get("peProfit", co.get("profit", 0))) + n.add.get("profit", 0) + sum(
                    fr["amount"] for fr in n.foreign)
                due = max(0, prof) * rate // 10000
                comp.append({"oecd": "1200", "tax": "corporate income tax (no model)", "event": "year",
                             "bearer": "entity", "due": due, "statute": st, "by": "composer"})
                e["treatment"] = f"{n.treat} (no_cit.json)"
            else:
                e["benefits"] = 0
            if n.foreign:
                e["foreign"] = [{k: fr.get(k) for k in ("kind", "char", "amount", "src", "withheld", "reliefMethod",
                                                        "reliefStatute", "creditBy", "via", "pe", "whtWhy")
                                 if fr.get(k) is not None} for fr in n.foreign]
            if getattr(n, "inv_home", None):
                n.inv_fed = sum(int(t.get("due", 0)) for t in ts
                                if t.get("oecd") == "1200" and "federal" in str(t.get("tax", "")).lower())
            allc = ts + comp
            e["currency"] = cur
            e["tax"] = sum(int(t.get("due", 0)) for t in allc)
            e["byOecd"] = heads(allc)
            e["withheldOnPayments"] = sum(int(t.get("due", 0)) for t in allc if t.get("bearer") == "withheld")
            if comp:
                e["composer"] = comp
            e["net"] = e["tax"] - e.get("benefits", 0)
            e["taxUsd"] = to_usd(n.cc, e["tax"], cur)
            e["netUsd"] = to_usd(n.cc, e["net"], cur)
            ents.append(e)
            book(e, n.cc if n.zero is None else n.cc, cur)
        for n in self.nodes.values():     # IRC s. 901 (b) (1), s. 904: the s. 7874 (b) corporation's home-country tax
            hc = getattr(n, "inv_home", None)
            if not hc:
                continue
            e_us = next((x for x in ents if x["id"] == n.id), None)
            e_h = next((x for x in ents if x["id"] == f"{n.id}@{hc}"), None)
            if not e_us or not e_h or e_us.get("error") or e_h.get("error"):
                continue
            fed = int(getattr(n, "inv_fed", 0))
            ft = cv(int((e_h.get("byOecd") or {}).get("1200", 0)), hc, "US")
            cr = max(0, min(ft, fed))
            if cr:
                e_us.setdefault("composer", []).append(
                    {"oecd": "1200", "tax": "foreign tax credit", "event": "foreign income", "bearer": "entity",
                     "due": -cr, "statute": f"IRC s. 901 (b) (1), s. 904: income tax of {hc} (foreign tax {ft}, "
                                            f"US federal tax {fed})", "by": "composer"})
                e_us["tax"] -= cr
                e_us["net"] -= cr
                e_us["byOecd"]["1200"] = e_us["byOecd"].get("1200", 0) - cr
                e_us["taxUsd"] = to_usd("US", e_us["tax"], e_us.get("currency"))
                e_us["netUsd"] = to_usd("US", e_us["net"], e_us.get("currency"))
                if "US" in tot_by_cc:
                    tot_by_cc["US"]["tax"] -= cr
                    tot_by_cc["US"]["net"] -= cr
        for nid, j, lid, s in self.src_lines:   # source runs are taxes of the source country
            o = res.get(lid, {"error": "not run"})
            cur = o.get("currency") or (meta(s["cc"]) or {}).get("currency")
            ts = list(o.get("taxes", []) or []) if "error" not in o else []
            if s["kind"] == "vatRegistration":
                ts = [t for t in ts if t.get("oecd") in ("5111", "5112")]
            e = {"id": f"{nid}@{s['cc']}", "kind": "source:" + s["kind"], "country": s["cc"],
                 "treatment": "source", "currency": cur, "tax": sum(int(t.get("due", 0)) for t in ts),
                 "benefits": 0, "byOecd": heads(ts), "gradeC": gradec(o) if "error" not in o else []}
            if "error" in o:
                e["error"] = o["error"]
            if explain:
                e["taxes"] = [{k: t.get(k) for k in ("oecd", "tax", "event", "bearer", "base", "due", "statute")}
                              for t in ts if t.get("due")]
            if lines is not None:
                lines.append({"sourceRun": lid})
            e["net"] = e["tax"]
            e["taxUsd"] = e["netUsd"] = to_usd(s["cc"], e["tax"], cur)
            ents.append(e)
            book(e, s["cc"], cur)
        for k, cs in self.wcharges.items():
            if k.startswith("outside:"):
                cc = k.split(":", 1)[1]
                w = sum(c["due"] for c in cs)
                cur = (meta(cc) or {}).get("currency")
                e = {"id": k, "kind": "outside", "country": cc, "treatment": "withholding", "tax": w, "net": w,
                     "currency": cur, "byOecd": heads(cs), "composer": cs, "taxUsd": to_usd(cc, w, cur),
                     "netUsd": to_usd(cc, w, cur)}
                ents.append(e)
                book(e, cc, cur)
        ex = {}
        for x in self.sc.get("_extra", []):
            ex.setdefault((x["id"], x["country"], x["currency"]), []).append(x["charge"])
        for (eid, cc, cur), cs in ex.items():
            t = sum(int(c.get("due", 0)) for c in cs)
            e = {"id": eid, "kind": "rule", "country": cc, "treatment": "composer", "currency": cur, "tax": t,
                 "net": t, "byOecd": heads(cs), "composer": cs, "taxUsd": to_usd(cc, t, cur),
                 "netUsd": to_usd(cc, t, cur)}
            ents.append(e)
            book(e, cc, cur)
        for e in self.globe(res, notes):
            ents.append(e)
            book(e, e["country"], e["currency"])
        out = {"entities": ents, "byCountry": {}, "notes": notes}
        tu = nu = bu = 0.0
        missing = []
        for cc, b in tot_by_cc.items():
            b["taxUsd"] = to_usd(cc, b["tax"], b["currency"])
            b["netUsd"] = to_usd(cc, b["net"], b["currency"])
            b["benefitsUsd"] = to_usd(cc, b["benefits"], b["currency"])
            if b["taxUsd"] is None:
                missing.append(cc)
            else:
                tu += b["taxUsd"]
                nu += b["netUsd"]
                bu += b["benefitsUsd"]
            out["byCountry"][cc] = b
        curs = {b["currency"] for b in tot_by_cc.values() if b["tax"] or b["benefits"]} or \
            {b["currency"] for b in tot_by_cc.values()}
        if len(curs) == 1:
            out["currency"] = curs.pop()
            out["tax"] = sum(b["tax"] for b in tot_by_cc.values())
            out["benefits"] = sum(b["benefits"] for b in tot_by_cc.values())
            out["net"] = sum(b["net"] for b in tot_by_cc.values())
        out["taxUsd"], out["benefitsUsd"], out["netUsd"] = round(tu, 2), round(bu, 2), round(nu, 2)
        if missing:
            out["usdMissing"] = missing
        out["errors"] = [f"{e['id']}: {e['error']}" for e in ents if e.get("error")] + ([self.err] if self.err else [])
        out["gradeC"] = sorted({f"{e['country']}:{h}" for e in ents for h in e.get("gradeC", [])})
        return out


def _scen_years(sc, year):
    if sc.get("years"):
        out = []
        for k, y in enumerate(sc["years"]):
            s = copy.deepcopy(y)
            fs = ["country", "household", "entities", "flows", "treaties", "date", "residenceDate", "lawBefore",
                  "law", "group", "socialSecurity"]
            if not off("scenario"):     # every other scenario key (lawAsOf, ...) is inherited by each year too
                fs += [f for f in sc if f not in fs and f not in ("years", "id", "year")]
            for f in fs:
                if f not in s and f in sc:
                    s[f] = copy.deepcopy(sc[f])
            s.setdefault("year", (sc.get("year") or year) + k)
            out.append(s)
        return out
    s = copy.deepcopy(sc)
    s.setdefault("year", year)
    return [s]


def compose_all(scenarios, year=2026, jobs=4, explain=False, lines=False, treaties=True):
    """compose many scenarios; each exe runs once per phase over every line of every scenario"""
    global REG, PASS_OFF
    PASS_OFF = {x.strip() for x in os.environ.get("COVER_PASS_OFF", "").split(",") if x.strip()}
    REG = Reg(f"{COVER}/registry/inputs.jsonl")
    D = data()
    plans = []
    for k, sc in enumerate(scenarios):
        sid = str(sc.get("id", f"s{k}"))
        ys = _scen_years(sc, year)
        plans.append((sc, [Plan(D, s, int(s["year"]), f"{sid}#{j}", treaties) for j, s in enumerate(ys)]))
    allp = [p for _, ps in plans for p in ps]

    def batch(pairs):
        b = {}
        for exe, l in pairs:
            b.setdefault(exe, []).append(l)
        return b
    res = run_batches(batch([x for p in allp for x in p.phase1()]), jobs)
    for p in allp:
        p.withholding(res)
    res.update(run_batches(batch([x for p in allp for x in p.phase2(res)]), jobs))
    outs = []
    for sc, ps in plans:
        per = []
        for p in ps:
            L = [] if lines else None
            r = p.result(res, explain, L)
            r["year"] = p.Y
            if lines:
                r["lines"] = L
            per.append(r)
        o = {"id": sc.get("id"), "country": sc.get("country"), "schema": "cover/2", "composer": VERSION}
        if len(per) == 1:
            o.update(per[0])
        else:
            o["year"] = [r["year"] for r in per]
            o["years"] = per
            for k in ("taxUsd", "benefitsUsd", "netUsd"):
                o[k] = round(sum(r[k] for r in per), 2)
            if all("tax" in r for r in per) and len({r.get("currency") for r in per}) == 1:
                o["currency"] = per[0]["currency"]
                for k in ("tax", "benefits", "net"):
                    o[k] = sum(r[k] for r in per)
            o["errors"] = [e for r in per for e in r["errors"]]
            o["gradeC"] = sorted({g for r in per for g in r["gradeC"]})
        outs.append(o)
    return outs


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--year", type=int, default=2026, help="year of scenarios that give none (default 2026)")
    ap.add_argument("--jobs", type=int, default=4, help="exes run at once (at most 4 on the build server)")
    ap.add_argument("--explain", action="store_true", help="list each entity's charges and unsupported notes")
    ap.add_argument("--lines", action="store_true", help="include the kernel lines that were run")
    ap.add_argument("--no-treaties", action="store_true", help="domestic withholding only (no treaty caps)")
    ap.add_argument("--version", action="store_true")
    a = ap.parse_args(argv)
    if a.version:
        print(json.dumps({"composer": VERSION}))
        return 0
    scen = [json.loads(l) for l in sys.stdin if l.strip()]
    for o in compose_all(scen, a.year, min(4, a.jobs), a.explain, a.lines, not a.no_treaties):
        print(json.dumps(o, ensure_ascii=False))
    return 0


if __name__ == "__main__":
    sys.exit(main())
