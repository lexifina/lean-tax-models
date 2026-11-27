#!/usr/bin/env python3
"""Generate <Ns>/CxeConcepts.lean for one country from cover/CXE/params.json and wire it into Main.lean.

usage: gen.py CC [--dry]      (run under flock cover/locks/<cc>.lock; backups in cover/CXE/backup/<cc>/)
params.json[CC]: rules (div gain ip ton grp hol rd ring turn reit coop loan don), byProfit, alias, flagAlias;
"y2026": rules that replace (or, with null, remove) the 2025 ones in the 2026 key.
"""
import json, os, re, sys, shutil, copy

CXE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
COVER = os.path.dirname(CXE)
META = json.load(open(f"{COVER}/data/meta.json"))
PARAMS = json.load(open(f"{CXE}/params.json"))
ENGINE = open(f"{CXE}/bin/engine.lean", encoding="utf-8").read()
RULES = ["div", "gain", "ip", "ton", "grp", "hol", "rd", "ring", "turn", "reit", "coop", "loan", "don", "nid", "assoc", "amort", "terr", "fdiv", "liq"]
NAMES = {"div": "participation exemption, dividends", "gain": "participation exemption, gains on shares",
         "ip": "IP regime", "ton": "tonnage regime", "grp": "group loss relief", "hol": "tax holiday", "rd": "R&D",
         "ring": "ring-fenced losses", "turn": "turnover-based regime", "reit": "property investment company regime",
         "coop": "cooperative refunds", "loan": "loans to shareholders", "don": "donations",
         "nid": "notional interest deduction", "assoc": "profit limits shared with associated companies",
         "amort": "purchased goodwill deducted in yearly parts",
         "terr": "profit from a source outside the country",
         "fdiv": "dividends from companies resident elsewhere",
         "liq": "gain on the liquidation of a company in which shares are held"}


def year_params(cc, year):
    p = {k: v for k, v in PARAMS[cc].items() if k != "y2026"}
    if year == 2026:
        for k, v in (PARAMS[cc].get("y2026") or {}).items():
            if v is None:
                p.pop(k, None)
            else:
                p[k] = v
    return p


def proj_of(cc):
    exe = META[cc]["exe"]
    return exe.split("/.lake/")[0], os.path.basename(exe)


def lake_exe(proj):
    t = open(f"{proj}/lakefile.toml").read()
    m = re.search(r'\[\[lean_exe\]\][^\[]*?name\s*=\s*"([^"]+)"[^\[]*?root\s*=\s*"([^"]+)"', t, re.S)
    return m.group(1), m.group(2)


def lstr(s):
    return '"' + s.replace("\\", "\\\\").replace('"', '\\"') + '"'


def lint(x):
    return f"({x})" if x < 0 else str(x)


def lean_val(v):
    if isinstance(v, bool):
        return "true" if v else "false"
    if isinstance(v, int):
        return lint(v)
    if isinstance(v, str):
        return lstr(v)
    if isinstance(v, list):
        return "[" + ", ".join(lean_val(tuple(x) if isinstance(x, list) else x) for x in v) + "]"
    if isinstance(v, tuple):
        return "(" + ", ".join(lean_val(x) for x in v) + ")"
    raise ValueError(v)


def lean_params(p):
    fields = []
    if p.get("byProfit"):
        fields.append("byProfit := true")
    if p.get("divAlways"):
        fields.append("divAlways := true")
    for k in ("alias", "flagAlias"):
        if p.get(k):
            fields.append(f"{k} := {lean_val(p[k])}")
    for r in RULES:
        if r in p:
            body = ", ".join(f"{k} := {lean_val(v)}" for k, v in p[r].items() if not k.startswith("_"))
            fields.append(f"{r} := some {{ {body} }}")
    return "{ " + ",\n    ".join(fields) + " }" if fields else "{}"


# ---- Python mirror of the engine's `deltas` (cross-checked by the #guards) ----
def has(co, k):
    return co.get(k) is not None


def num(co, k):
    v = co.get(k)
    return int(round(v)) if isinstance(v, (int, float)) and not isinstance(v, bool) else 0


def bpof(x, r):
    return (x * r) // 10000


def pos(x):
    return max(0, x)


def source_rate_ok(r, co):
    if not has(co, "dividendSourceTaxRateBp"):
        return True
    if num(co, "dividendSourceTaxRateBp") >= r.get("minSourceRateBp", 0):
        return True
    overrides = r.get("sourceRateOverrideValues", [])
    return bool(overrides) and all((co.get(key) if has(co, key) else "") in values for key, values in overrides)


def tiers_for(r, co):
    if has(co, "participationListed"):
        if co.get("participationListed") is True:
            return r.get("listedTiers") or r["tiers"]
        return r.get("unlistedTiers") or r["tiers"]
    return r["tiers"]


def part_bp(r, co):
    if any(co.get(k) is True for k in r.get("denyFlags", [])):
        return 0
    if not all((co.get(key) if has(co, key) else "") in values for key, values in r.get("requiredValues", [])):
        return 0
    best = 0
    for (st, cost, days, bp) in tiers_for(r, co):
        ok = (st <= num(co, "participationBp") or (cost >= 0 and has(co, "participationCost") and cost <= num(co, "participationCost")))
        ok = ok and (days <= 0 or not has(co, "participationHeldDays") or days <= num(co, "participationHeldDays"))
        if ok:
            best = max(best, bp)
    return best


def ton_deemed(t, nt):
    lo, s = 0, 0
    for (ub, rate) in t.get("bands", []):
        hi = nt if ub < 0 else min(nt, ub)
        s += pos(hi - lo) * rate * 365
        lo = max(lo, hi)
    return s // (t.get("perTons", 100) * 100)


def tiers(ts, x):
    lo, s = 0, 0
    for (ub, bp) in ts:
        hi = x if ub < 0 else min(x, ub)
        s += bpof(pos(hi - lo), bp)
        lo = max(lo, hi)
    return s


def kind_is(line, k):
    return line.get("entityKind") == k or k in (line.get("company", {}).get("flags") or [])


def cap_of(either, cs):
    cs = [c for c in cs if c >= 0]
    if not cs:
        return None
    return max(cs) if either else min(cs)


def don_parts(r, co, base0):
    d = pos(num(co, "charitableDonations"))
    if not r.get("deductible", True):
        return 0, d, 0
    inc = pos(base0 + d)
    turn = pos(num(co, "turnover")) + (pos(num(co, "payroll")) if r.get("withPayroll") else 0)
    cs = [bpof(inc, r["capProfitBp"]) if r.get("capProfitBp", -1) >= 0 else -1,
          bpof(turn, r["capTurnoverBp"]) if r.get("capTurnoverBp", -1) >= 0 else -1, r.get("capAbs", -1)]
    c = cap_of(r.get("either", False), cs)
    allowed = d if c is None else min(d, c)
    if r.get("floorProfitBp", -1) >= 0:
        allowed = pos(allowed - bpof(inc, r["floorProfitBp"]))
    return allowed, d - allowed, bpof(allowed, r.get("extraBp", 0))


def deltas(p, line):
    co = line.get("company", {})
    base0 = num(co, "profit") + num(co, "addBacks") - num(co, "exemptIncome")
    div_on = (has(co, "participationHeldDays") or has(co, "participationCost") or bool(p.get("divAlways"))) and "div" in p
    prop_ok = lambda r: not (r.get("noPropertyRich") and co.get("participationPropertyRich") is True)
    hyb_of = lambda r, x: pos(x - pos(num(co, "dividendsDeductibleAtSource"))) if r.get("antiHybrid") else x
    e_div = 0
    if div_on:
        tot = pos(num(co, "dividendsReceived"))
        if "fdiv" in p:
            f = p["fdiv"]
            fo = min(tot, pos(num(co, "foreignDividendsReceived")))
            e_div = bpof(tot - fo, part_bp(p["div"], co))
            if f.get("onlyFlag") and co.get(f["onlyFlag"]) is not True:
                e_div += fo
            elif source_rate_ok(f, co):
                e_div += bpof(hyb_of(f, fo), part_bp(f, co))
        else:
            e_div = bpof(hyb_of(p["div"], tot), part_bp(p["div"], co))
    e_gain = bpof(pos(num(co, "shareGain")), part_bp(p["gain"], co)) if "gain" in p and has(co, "shareGain") and prop_ok(p["gain"]) else 0
    e_liq = bpof(pos(num(co, "liquidationGain")), part_bp(p["liq"], co)) if "liq" in p and has(co, "liquidationGain") and prop_ok(p["liq"]) else 0
    e_ip = 0
    if "ip" in p and has(co, "ipRegimeIncome"):
        nx = max(0, min(10000, num(co, "ipNexusBp"))) if p["ip"].get("nexus", True) and has(co, "ipNexusBp") else 10000
        e_ip = tiers(p["ip"]["tiers"], bpof(pos(num(co, "ipRegimeIncome")), nx))
    e_ton = bpof(num(co, "shippingProfit"), p["ton"].get("exemptBp", 10000)) if "ton" in p and (has(co, "shippingProfit") or has(co, "netTonnage")) else 0
    a_ton = ton_deemed(p["ton"], pos(num(co, "netTonnage"))) if "ton" in p and has(co, "netTonnage") else 0
    e_rd = tiers(p["rd"].get("extra", []), pos(num(co, "rdSpend"))) if "rd" in p and has(co, "rdSpend") else 0
    a_ring = pos(num(co, "ringFencedLoss")) if "ring" in p and has(co, "ringFencedLoss") else 0
    e_coop = min(pos(num(co, "patronageRefunds")), pos(base0)) if "coop" in p and has(co, "patronageRefunds") and kind_is(line, "cooperative") else 0
    a_loan = 0
    if "loan" in p and has(co, "shareholderLoans") and p["loan"].get("deemedRateBp", -1) >= 0:
        a_loan = bpof(pos(num(co, "shareholderLoans")), pos(p["loan"]["deemedRateBp"] - num(co, "shareholderLoanRateBp")))
    e_don = a_don = 0
    if "don" in p and has(co, "charitableDonations"):
        _, a_don, e_don = don_parts(p["don"], co, base0)
    e_nid = 0
    if "nid" in p and has(co, "qualifyingEquity"):
        r = p["nid"]
        e_nid = bpof(pos(num(co, "qualifyingEquity")), r["rateBp"])
        if r.get("capProfitBp", -1) >= 0:
            e_nid = min(e_nid, bpof(pos(base0), r["capProfitBp"]))
        if r.get("capAbs", -1) >= 0:
            e_nid = min(e_nid, r["capAbs"])
    e_am = 0
    if "amort" in p and has(co, "acquiredIntangiblesCost"):
        r = p["amort"]
        e_am = pos(num(co, "acquiredIntangiblesCost")) * r.get("num", 1) // r["den"]
        if r.get("capProfitBp", -1) >= 0:
            e_am = min(e_am, bpof(pos(base0), r["capProfitBp"]))
    e_terr = 0
    if "terr" in p and has(co, "foreignSourceProfit"):
        e_terr = bpof(pos(num(co, "foreignSourceProfit")), p["terr"].get("exemptBp", 10000))
    e1 = e_div + e_gain + e_ip + e_ton + e_rd + e_coop + e_don + e_nid + e_am + e_terr + e_liq
    a1 = a_ton + a_ring + a_loan + a_don
    left = lambda e, a: pos(base0 + a - e)
    e_reit = 0
    if "reit" in p and has(co, "distributedBp") and kind_is(line, "reit") and p["reit"]["minDistBp"] <= num(co, "distributedBp") \
            and not (p["reit"].get("noDomesticProperty") and num(co, "domesticPropertyHeld") > 0):
        e_reit = left(e1, a1) if p["reit"].get("exempt", True) else min(left(e1, a1), bpof(pos(num(co, "profit")), min(10000, num(co, "distributedBp"))))
    e2 = e1 + e_reit
    e_grp = 0
    if "grp" in p and has(co, "groupLossClaimed") and p["grp"]["minStakeBp"] <= num(co, "groupStakeBp"):
        claimed = bpof(pos(num(co, "groupLossClaimed")), p["grp"].get("lossShareBp", 10000))
        if p["grp"].get("foreignCapProfitBp", -1) >= 0 and co.get("groupLossSource") == "foreign":
            claimed = 0 if has(co, "foreignGroupLosses") else min(claimed, bpof(pos(num(co, "profit")), p["grp"]["foreignCapProfitBp"]))
        e_grp = min(claimed, left(e2, a1))
    e3 = e2 + e_grp
    e_hol = 0
    if "hol" in p and has(co, "incentiveYear"):
        y = num(co, "incentiveYear")
        for (a, b, s) in p["hol"]["sched"]:
            if a <= y <= b:
                e_hol = bpof(left(e3, a1), s)
                break
    return e3 + e_hol, a1


def sample_lines(cc, p):
    fx = META[cc].get("fx") or 1
    U = lambda usd: int(usd * fx)
    base = {"turnover": U(5e6), "profit": U(1e6), "employees": 50, "payroll": U(1e6)}
    out = []
    if "div" in p:
        out.append({"company": {**base, "dividendsReceived": U(2e5), "participationBp": 2500, "participationHeldDays": 800, "participationCost": U(3e7)}})
        out.append({"company": {**base, "dividendsReceived": U(2e5), "participationBp": 400, "participationHeldDays": 100}})
    if "gain" in p:
        out.append({"company": {**base, "shareGain": U(3e5), "participationBp": 2500, "participationHeldDays": 800}})
        out.append({"company": {**base, "shareGain": U(3e5), "participationBp": 400, "participationHeldDays": 100}})
    if "ip" in p:
        out.append({"company": {**base, "ipRegimeIncome": U(4e5), "ipNexusBp": 8000}})
    if "ton" in p:
        out.append({"company": {**base, "shippingProfit": U(6e5), "netTonnage": 30000}})
    if "grp" in p:
        out.append({"company": {**base, "groupLossClaimed": U(3e5), "groupStakeBp": 10000}})
        if p["grp"].get("foreignCapProfitBp", -1) >= 0:
            out.append({"company": {**base, "groupLossClaimed": U(9e5), "groupStakeBp": 10000, "groupLossSource": "foreign"}})
    if "hol" in p:
        out.append({"company": {**base, "incentiveYear": p["hol"]["sched"][0][0]}})
    if "rd" in p:
        out.append({"company": {**base, "rdSpend": U(4e5)}})
    if "ring" in p:
        out.append({"company": {**base, "ringFencedLoss": U(2e5)}})
    if "reit" in p:
        out.append({"entityKind": "reit", "company": {**base, "distributedBp": 10000}})
    if "coop" in p:
        out.append({"entityKind": "cooperative", "company": {**base, "patronageRefunds": U(3e5)}})
    if "loan" in p:
        out.append({"company": {**base, "shareholderLoans": U(5e5)}})
    if "don" in p:
        out.append({"company": {**base, "charitableDonations": U(1.5e5)}})
    if "nid" in p:
        out.append({"company": {**base, "qualifyingEquity": U(5e6)}})
    if "amort" in p:
        out.append({"company": {**base, "acquiredIntangiblesCost": U(3e6)}})
    if "terr" in p:
        out.append({"company": {**base, "foreignSourceProfit": U(4e5)}})
    if p.get("divAlways") and "div" in p:
        out.append({"company": {**base, "dividendsReceived": U(2e5), "participationBp": 2500}})
        out.append({"company": {**base, "dividendsReceived": U(2e5), "foreignDividendsReceived": U(5e4), "participationBp": 10000}})
    if "fdiv" in p:
        fl = {p["fdiv"]["onlyFlag"]: True} if p["fdiv"].get("onlyFlag") else {}
        for rate in (2000, 500):
            out.append({"company": {**base, **fl, "dividendsReceived": U(2e5), "foreignDividendsReceived": U(1.2e5), "participationBp": 2500,
                                    "participationHeldDays": 800, "dividendSourceTaxRateBp": rate, "dividendsDeductibleAtSource": U(5e4)}})
        out.append({"company": {**base, "dividendsReceived": U(2e5), "foreignDividendsReceived": U(2e5), "participationBp": 2500, "participationHeldDays": 800}})
    if "div" in p and p["div"].get("antiHybrid"):
        out.append({"company": {**base, "dividendsReceived": U(2e5), "participationBp": 2500, "participationHeldDays": 800, "dividendsDeductibleAtSource": U(5e4)}})
    if "liq" in p:
        out.append({"company": {**base, "liquidationGain": U(3e5), "participationBp": 10000, "participationHeldDays": 800}})
        out.append({"company": {**base, "liquidationGain": U(3e5), "participationBp": 400, "participationHeldDays": 100}})
    for r, amt in (("gain", "shareGain"), ("liq", "liquidationGain")):
        if r in p and p[r].get("noPropertyRich"):
            out.append({"company": {**base, amt: U(3e5), "participationBp": 10000, "participationHeldDays": 800, "participationPropertyRich": True}})
    if "reit" in p and p["reit"].get("noDomesticProperty"):
        out.append({"entityKind": "reit", "company": {**base, "distributedBp": 10000, "domesticPropertyHeld": U(1e6)}})
    for r in ("div", "gain"):
        if r in p and (p[r].get("listedTiers") or p[r].get("unlistedTiers")):
            amt = "dividendsReceived" if r == "div" else "shareGain"
            for lst in (True, False):
                out.append({"company": {**base, amt: U(3e5), "participationBp": 500, "participationHeldDays": 100, "participationListed": lst}})
    return out


def header(cc, p25, p26):
    lines = [f"Statutes wired for {cc} (concept inputs on a company line; cover/CXE/CONCEPTS.md):"]
    for r in RULES:
        if r in p25:
            lines.append(f"* {NAMES[r]}: {p25[r]['statute']}")
        if r in p26 and p26.get(r) != p25.get(r):
            lines.append(f"* {NAMES[r]} (2026 key): {p26[r]['statute']}")
    for k, o in (p25.get("alias") or []) + (p25.get("flagAlias") or []):
        lines.append(f"* `{k}` is passed to the model's own input `{o}` (the model implements that statute already)")
    return "\n".join(lines)


def guards(cc, name, p):
    out = []
    for ln in sample_lines(cc, p):
        e, a = deltas(p, ln)
        js = json.dumps({"id": "t", "year": 2025, "entity": "company", **ln}, separators=(",", ":"))
        out.append(f"#guard (match Json.parse {lstr(js)} with | .ok j => (match parseGlobal j with | .ok g => (deltas {name} g).1 == {lint(e)} && (deltas {name} g).2.1 == {lint(a)} | .error _ => false) | .error _ => false)")
    return out


def call_args(s, i):
    """split the arguments of the application starting at s[i] (after the function name) into balanced groups"""
    args, j, n = [], i, len(s)
    while j < n:
        while j < n and s[j] in " \t\n":
            j += 1
        if j >= n or s[j] in ")\n" or s.startswith("args", j) and (j + 4 >= n or not s[j + 4].isalnum()):
            break
        k = j
        if s[j] == "(":
            depth = 0
            while k < n:
                depth += (s[k] == "(") - (s[k] == ")")
                k += 1
                if depth == 0:
                    break
        else:
            while k < n and s[k] not in " \t\n()":
                k += 1
        args.append((j, k))
        j = k
    return args


def main():
    cc = sys.argv[1]
    dry = "--dry" in sys.argv
    p25, p26 = year_params(cc, 2025), year_params(cc, 2026)
    proj, exe = proj_of(cc)
    exe_name, root = lake_exe(proj)
    ns = root.split(".")[0]
    main_path = f"{proj}/{root.replace('.', '/')}.lean"
    mod_path = f"{proj}/{ns}/CxeConcepts.lean"
    main_src = open(main_path, encoding="utf-8").read()
    imports = ["import TaxKernel.Global", "import TaxKernel.Global2.MultiYear"]   # kernel only: no cycle with model modules
    i0 = main_src.index("def main")
    m = re.search(r"TaxKernel\.Global\.(\w+Main)\b", main_src[i0:])
    if not m:
        # a Main that passes the wrapped model to its own runner: the wrapper already named tells the kind
        w = re.search(re.escape(ns) + r"\.CxeConcepts\.(wrapD|wrapM)\b", main_src[i0:])
        if not w:
            sys.exit(f"{cc}: no kernel runner in {main_path}")
    runner = m.group(1) if m else ("datedMain" if w.group(1) == "wrapD" else "globalMain")
    kind = "model" if runner == "globalMain" else "dated"
    fn = "wrapM" if kind == "model" else "wrapD"
    new_main = None
    if f"{ns}.CxeConcepts.{fn}" in main_src:
        wired = True                                        # current style: only the module is regenerated
    else:
        wired = f"{ns}.CxeConcepts" in main_src
        if wired:                                           # first style: `<ns>.CxeConcepts.dated` named the wrapped model
            old = re.search(r"-- cxe-wraps: (\S+) (\S+)", open(mod_path, encoding="utf-8").read())
            new_main = main_src.replace(f"{ns}.CxeConcepts.{old.group(2)}", f"({ns}.CxeConcepts.{fn} {old.group(1)})", 1)
        else:
            st = i0 + m.end()
            a = call_args(main_src, st)
            if len(a) < 2:
                sys.exit(f"{cc}: cannot read the runner's arguments in {main_path}")
            j, k = a[1]
            new_main = main_src[:j] + f"({ns}.CxeConcepts.{fn} {main_src[j:k]})" + main_src[k:]
    if kind == "dated":
        tail = "def wrapD (d : DatedModel) : DatedModel := { base := wrap params d.base, years := d.years.map (wrap params26) }"
    else:
        tail = "def wrapM (m : GlobalModel) : GlobalModel := wrap params m"
    leg = PARAMS[cc].get("legacyDated")      # another module builds on `<ns>.CxeConcepts.dated` (first style): keep it
    if leg:
        imports.append(f"import {leg[0]}")
        tail += f"\n\n/-- the wrapped model under its first name (another module of this model builds on it) -/\ndef dated : DatedModel := wrapD {leg[1]}"
        new_main, wired = None, True
    gl = guards(cc, "params", p25) + (guards(cc, "params26", p26) if p26 != p25 else [])
    src = "\n".join(imports) + "\n\n" + "/-!\n# " + cc + ": shared concept inputs on company lines (generated by cover/CXE/bin/gen.py)\n\n" \
        + header(cc, p25, p26) + f"\n\n`{fn}` wraps the model the exe runs (Main.lean); without concept keys it changes nothing.\n-/\n\n" \
        + f"namespace {ns}.CxeConcepts\nopen TaxKernel TaxKernel.Global Lean\n\n" + ENGINE + "\n\n" \
        + f"/-- the 2025 model -/\ndef params : P :=\n  {lean_params(p25)}\n\n" \
        + f"/-- the 2026 key -/\ndef params26 : P :=\n  {lean_params(p26)}\n\n{tail}\n\n" + "\n".join(gl) + f"\n\nend {ns}.CxeConcepts\n"
    if dry:
        print(src)
        print(new_main or "(Main unchanged)")
        return
    bk = f"{CXE}/backup/{cc}"
    os.makedirs(bk, exist_ok=True)
    if os.path.exists(mod_path):
        shutil.copy(mod_path, f"{bk}/CxeConcepts.lean.prev")
    if new_main is not None:
        shutil.copy(main_path, f"{bk}/Main.lean.before")
        if not wired:
            shutil.copy(main_path, f"{bk}/Main.lean.orig")
        lines = new_main.splitlines()
        if f"import {ns}.CxeConcepts" not in lines:
            last_imp = max(q for q, l in enumerate(lines) if l.startswith("import "))
            lines.insert(last_imp + 1, f"import {ns}.CxeConcepts")
        open(main_path, "w", encoding="utf-8").write("\n".join(lines) + ("\n" if new_main.endswith("\n") else ""))
    old_id = "(arg)"
    mod_existed = os.path.exists(mod_path)
    open(mod_path, "w", encoding="utf-8").write(src)
    print(json.dumps({"cc": cc, "proj": proj, "exe": exe, "exe_name": exe_name, "ns": ns, "kind": kind,
                      "was_wired": wired, "main": main_path, "mod": mod_path, "main_changed": new_main is not None,
                      "mod_existed": mod_existed}))


if __name__ == "__main__":
    main()
