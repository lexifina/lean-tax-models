#!/usr/bin/env python3
"""mf_gen.py <region/cc> [--cfgdir MF|MF2|MF3] [--check --out FILE]: write <Ns>/MF.lean from the country's MF config
and point Main.lean at <Ns>.MF.dated (keeps Main.lean.preMF). One generator for every MF layer (MF6, 2026-11-25): the
config is cover/MF3/work/cfg/<cc>.json, else cover/MF2/..., else cover/MF/... (the latest reviewer's copy is the
country's config); the header, doc fields and layout follow the generator version of that directory, so a
regeneration reproduces the live MF.lean byte for byte (cover/MF6/work/regen.txt). --check writes the text to --out
and touches nothing else. Config: {"doc": "...", "fixes": [{kind, ...}], "foldRecords": [kinds]?}; kinds:
  flat     {amt, rateBp, fracBp?, tax, statute, event, band?: [lo, hi], elseStack?, taxElse?, statuteElse?, years?}
  stack    {adds, tax, statute, event, years?}          (cumulative over the stack fixes, in order)
  sesoc    {rateBp, fracBp?, floor?, ceiling?, minAmt?, tax, statute, years?}
  particip {minBp, exemptBp, statute, years?}
  lean     {code, covers?, years?}                     (a Lean term of type List Charge; m args g h in scope)
amt/adds names: interest dividends rent gains se, or a Lean term.
  flat "records": true   the amount also takes the incomes[] records of that kind (interest, dividends, rent)
  "foldRecords": [...]   (config level) the household the year's income tax sees (`route`) adds the incomes[] records
                         of those kinds (interest, dividend, rent) to its aggregates (no family of the model reads them)"""
import json, os, re, sys, shutil
LEG = set()
G = os.path.expanduser("global")
LEGACY_STACKED = "/-- Income tax (the 1100 charges of the year's PIT line) with `prev ++ adds` added to the adults' wages, less with\n`prev` alone: the amounts taxed at the scale on top of the income already there. -/\ndef stackedFrom (m : GlobalModel) (args : List String) (g : CanonGlobal) (prev adds : List (Nat × Int)) : Int :=\n  if adds.all (·.2 == 0) then 0 else\n  let c := m.route g\n  let c0 := prev.foldl (fun c (i, d) => addWages c i d) c\n  jsonIncomeTax (m.pit args (adds.foldl (fun c (i, d) => addWages c i d) c0)) - jsonIncomeTax (m.pit args c0)\n"
COVER = os.path.join(G, "loopholes", "cover")
HEAD = {"MF": "cover/MF", "MF2": "cover/MF, cover/MF2", "MF3": "cover/MF, cover/MF2, cover/MF3", "MF6": "cover/MF, cover/MF6"}
RK = {"interest": "interest", "dividends": "dividend", "rent": "rent", "dividend": "dividend"}


def cfg_dir(cc, want=None):
    for v in ([want] if want else ["MF6", "MF3", "MF2", "MF"]):
        if os.path.exists(os.path.join(COVER, v, "work", "cfg", f"{cc}.json")):
            return v
    raise SystemExit(f"no MF config for {cc}")


def with_records(amt, name):
    k = RK.get(name)
    assert k, f"records: no incomes[] kind for {name}"
    return f"{amt} + isum ((g.incomes.filter (\u00b7.kind == .{k})).map (\u00b7.amount))"


def fold_block(ks):
    names = ", ".join(ks)
    return ("/-- MF4: `incomes[]` records of the kinds no family of this model reads (" + names + ") are the household's\n"
            "aggregates for the income tax (the composer lands such income as aggregates for this model; a line given records directly\n"
            "was taxed 0 on them). -/\n"
            "def foldRecords (ks : List IncomeKind) (g : CanonGlobal) (c : Canon) : Canon :=\n"
            "  let s (k : IncomeKind) : Int := if ks.contains k then isum ((g.incomes.filter (\u00b7.kind == k)).map (\u00b7.amount)) else 0\n"
            "  let i := s .interest\n"
            "  let d := s .dividend\n"
            "  let r := s .rent\n"
            "  if i == 0 && d == 0 && r == 0 then c else\n"
            "  { c with interest := c.interest + i, dividends := c.dividends + d, rentalIncome := c.rentalIncome + r,\n"
            "           raw := ((c.raw.setObjVal! \"interest\" (toJson (c.interest + i))).setObjVal! \"dividends\"\n"
            "             (toJson (c.dividends + d))).setObjVal! \"rentalIncome\" (toJson (c.rentalIncome + r)) }\n\n")
AMT = {"interest": "h.interest", "dividends": "h.dividends", "rent": "h.rentalIncome", "gains": "h.capitalGains",
       "se": "sumInts (h.adults.map (fun a => pos a.selfEmployment))"}
ADDS = {"interest": "split g h.interest", "dividends": "split g h.dividends", "rent": "split g h.rentalIncome",
        "gains": "split g h.capitalGains", "se": "seOf g"}


def q(s):
    return '"' + s.replace("\\", "\\\\").replace('"', '\\"') + '"'


def yrs(f):
    ys = f.get("years")
    if not ys:
        return '(m.year == "2025" || m.year == "2026")' if "yearsBoth" in LEG else "true"
    return "(" + " || ".join(f"m.year == {q(str(y))}" for y in ys) + ")"


def main():
    rel = sys.argv[1]
    cc = rel.split("/")[1]
    argv = sys.argv[2:]
    opt = lambda k: argv[argv.index(k) + 1] if k in argv else None
    check = "--check" in argv
    ver = cfg_dir(cc, opt("--cfgdir"))
    MF = os.path.join(COVER, ver)
    cfg = json.load(open(os.path.join(MF, "work", "cfg", f"{cc}.json")))
    LEG.clear()
    LEG.update(cfg.get("_legacy", []))
    into = lambda f: "" if "noAddSE" in LEG else q(f.get("into", "wages")) + " "
    d = os.path.join(G, rel, "lean")
    mains = [os.path.join(dp, "Main.lean") for dp, dn, fn in os.walk(d) if ".lake" not in dp and "Main.lean" in fn]
    mains = [p for p in mains if re.search(r"Global/Main\.lean$", p)]
    assert len(mains) == 1, mains
    mp = mains[0]
    ns = os.path.basename(os.path.dirname(mp))
    if not check and not os.path.exists(mp + ".preMF"):
        shutil.copy(mp, mp + ".preMF")
    src = open(mp).read()
    mfp = os.path.join(os.path.dirname(mp), "MF.lean")
    def one_arg(s, i):
        while s[i] in " \t\n":
            i += 1
        if s[i] == "(":
            dep, j = 0, i
            while True:
                dep += {"(": 1, ")": -1}.get(s[j], 0)
                j += 1
                if dep == 0:
                    break
            return i, j
        j = i
        while re.match(r"[\w.]", s[j]):
            j += 1
        return i, j

    def main_arg(s):
        k = s.find("def main")
        mm = re.compile(r"(?:datedMain|periodMain|headingMain|gainsMain)\s").search(s, k if k >= 0 else 0)
        assert mm, "no datedMain/periodMain in Main.lean"
        _, j1 = one_arg(s, mm.end())          # the legacy main
        return one_arg(s, j1)                  # the dated model
    if f"{ns}.MF.dated" in src and os.path.exists(mfp):
        old = open(mfp).read()
        mb = re.search(r"-- base: (.*)", old) or re.search(r"def dated : DatedModel := \{ ([\w.]+) with", old)
        base = mb.group(1).strip()
    else:
        i, j = main_arg(src)
        base = src[i:j]
    if opt("--base"):
        base = opt("--base")   # a new layer below the concept layers: the model without them (cover/MF6/bin/mf6cycle.py --new)
    imports = [l for l in src.splitlines() if l.startswith("import ") and l.strip() != f"import {ns}.MF"]
    if f"{ns}.MF.dated" in src and os.path.exists(mfp):
        # the live MF.lean's imports (layers added above MF since then change Main.lean's imports, not MF's)
        li = [l for l in old.split("/-!")[0].splitlines() if l.startswith("import ")]
        if li and li[-1].strip() == "import TaxKernel.Global2":
            li = li[:-1]
        imports = li
    fixes = cfg["fixes"]
    parts = []
    stack_prev = "[]"
    covers = []
    particip = []
    coparts = []
    for f in fixes:
        y = yrs(f)
        kind = f["kind"]
        if kind == "flat":
            amt = AMT.get(f["amt"], f["amt"])
            if f.get("records"):
                amt = with_records(amt, f["amt"])
            rel_ = f"(fun y => pct {f.get('fracBp', 10000)} (pos y))"
            ch = (f"[charge .pit {q(f['tax'])} x {rel_} (fun y => pct {f['rateBp']} y) (event := {q(f.get('event', 'year'))}) "
                  f"(statute := {q(f['statute'])})]")
            if "band" in f:
                lo, hi = f["band"]
                cond = f"(decide ({lo} < x) && (decide ({hi} < 0) || decide (x ≤ {hi})))"
                alt = "[]"
                if f.get("elseStack"):
                    adds = ADDS.get(f["amt"], f["amt"])
                    alt = (f"(let a := {adds}; [flatCharge .pit {q(f['taxElse'])} (stackedFrom m args g {into(f)}({stack_prev}) a) "
                           f"(event := {q(f.get('event', 'year'))}) (statute := {q(f['statuteElse'])}) (base := x)])")
                parts.append(f"(if {y} then (let x := {amt}; if 0 < x then (if {cond} then {ch} else {alt}) else []) else [])")
            else:
                parts.append(f"(if {y} then (let x := {amt}; if 0 < x then {ch} else []) else [])")
        elif kind == "stack":
            adds = " ++ ".join(ADDS.get(a, a) for a in f["adds"])
            if f.get("records"):
                adds = " ++ ".join(f"split g ({with_records(AMT[a], a)})" if a in RK else ADDS.get(a, a) for a in f["adds"])
            if f.get("fracBp"):
                adds = f"(({adds}).map fun (i, x) => (i, pct {f['fracBp']} x))"
            if f.get("when"):
                adds = f"(if {f['when']} then {adds} else [])"
            parts.append(f"(if {y} then (let a := {adds}; if a.any (0 < ·.2) then [flatCharge .pit {q(f['tax'])} "
                         f"(stackedFrom m args g {into(f)}({stack_prev}) a) (event := {q(f.get('event', 'year'))}) "
                         f"(statute := {q(f['statute'])}) (base := sumInts (a.map (·.2)))] else []) else [])")
            stack_prev = f"({stack_prev}) ++ (if {y} then {adds} else [])"
        elif kind == "sesoc":
            sched = f"pct {f['rateBp']} y"
            if f.get("minAmt"):
                sched = f"max {f['minAmt']} ({sched})"
            relief = f"pct {f.get('fracBp', 10000)} (pos y)"
            if f.get("floor") is not None:
                relief = f"max {f['floor']} ({relief})"
            if f.get("ceiling") is not None:
                relief = f"min {f['ceiling']} ({relief})"
            covers.append(".sscSelf")
            parts.append(f"(if {y} then (h.adults.zipIdx.filterMap fun (a, i) => if 0 < a.selfEmployment then "
                         f"some (charge .sscSelf {q(f['tax'])} (pos a.selfEmployment) (fun y => {relief}) (fun y => {sched}) "
                         f"(event := s!\"adult {{i + 1}}\") (level := .social) (statute := {q(f['statute'])})) else none) else [])")
        elif kind == "particip":
            particip.append(f)
        elif kind in ("cogains", "cobase"):
            pass
        elif kind == "lean":
            parts.append(f"(if {y} then ({f['code']}) else [])")
            covers += f.get("covers", [])
        elif kind == "colean":
            coparts.append(f"(if {y} then ({f['code']}) else [])")
            covers += f.get("covers", [])
        elif kind == "viaRecord":
            amt = AMT.get(f["amt"], f["amt"])
            cond = f.get("when", "true")
            parts.append(f"(if {y} && ({cond}) then viaRecord m args g {q(f['family'])} {f['recKind']} ({amt}) {q(f['event'])} else [])")
        else:
            raise SystemExit("unknown kind " + kind)
    body = "\n  ++ ".join(parts) if parts else "[]"
    pfun = ""
    cogains = [f for f in fixes if f["kind"] == "cogains"]
    cobase = [f for f in fixes if f["kind"] == "cobase"]
    if particip or cogains or cobase:
        conds = ["0"]
        for f in particip:
            condition = f"{yrs(f)} && decide ({f['minBp']} ≤ g.company.participationBp)"
            co_raw = '(g.raw.getObjValD "company")'
            additional_condition = ""
            for flag in f.get("denyFlags", []):
                additional_condition += f" && !boolField {co_raw} {q(flag)}"
            for key, values in f.get("requiredValues", []):
                allowed = " || ".join(f"strField {co_raw} {q(key)} == {q(value)}" for value in values)
                additional_condition += f" && ({allowed})"
            condition += additional_condition
            conds.append(f"(if {condition} then pct {f['exemptBp']} dom else 0)")
            if f.get("rateBp"):
                coparts.append(f"(if {yrs(f)} && g.entity == .company && decide ({f['minBp']} ≤ g.company.participationBp){additional_condition} then "
                               f"(let x := exemptDivs m g; if 0 < x then [charge .cit {q(f['tax'])} x id (fun y => pct {f['rateBp']} y) "
                               f"(event := \"dividends received\") (statute := {q(f['statute'])})] else []) else [])")
        cj = " + ".join(conds[1:] if ("dropDivs" in LEG and len(conds) > 1) else conds)
        gj = " + ".join([f"(if {yrs(f)} then pct {f.get('fracBp', 10000)} (pos (isum (g.disposals.map fun d => d.proceeds - divR .down (d.cost * d.indexBp) BP - d.costs))) else 0)" for f in cogains] or ["0"])
        pfun = f"""
/-- Dividends a company receives that the statute leaves out of its taxable profit (participation or intercorporate
dividend rule; see the module doc). `company.foreignDividendsReceived`: the part of `dividendsReceived` paid by
non-resident companies, outside the domestic rule (absent: 0). -/
def exemptDivs (m : GlobalModel) (g : CanonGlobal) : Int :=
  let co := g.company
  let dom := pos (co.dividendsReceived - pos (intField (match g.raw.getObjVal? "company" with | .ok j => j | _ => Json.null) "foreignDividendsReceived" 0))
  min (pos co.dividendsReceived) ({cj})

set_option linter.unusedVariables false in
/-- The taxable part of the net gain on a company line's `disposals` (proceeds less indexed cost and costs; a net
loss is not set off here: see the module doc). -/
def coGains (m : GlobalModel) (g : CanonGlobal) : Int :=
  {gj}

def adjust (m : GlobalModel) (g : CanonGlobal) : CanonGlobal :=
  let ex := exemptDivs m g
  let ga := coGains m g
  let co := g.company
  let co' : Company := {{ co with profit := co.profit - ex + ga, dividendsReceived := co.dividendsReceived - ex }}
  {{ g with company := co' }}

/-- The corporate income tax families see the company with the exempt dividends taken out of profit and the taxable
gains on its disposals added. -/
def wrapCit (m : GlobalModel) (f : Family) : Family :=
  if f.covers.any (· == .cit) then
    {{ f with run := fun a g p =>
        if g.entity == .company && (0 < exemptDivs m g || coGains m g != 0) then f.run a (adjust m g) p else f.run a g p }}
  else f
"""
    if cobase:
        cb = " + ".join(f"(if {yrs(f)} then ({f['code']}) else 0)" for f in cobase)
        st = "; ".join(f["statute"] for f in cobase)
        pfun = pfun.replace("def adjust (m : GlobalModel)", "set_option linter.unusedVariables false in" + chr(10) +
            "/-- Amounts the statute adds to or takes from the company's profit (" + st + "). -/" + chr(10) +
            "def coBase (m : GlobalModel) (g : CanonGlobal) : Int :=" + chr(10) + "  " + cb + chr(10) + chr(10) +
            "def adjust (m : GlobalModel)", 1)
        pfun = pfun.replace("  let ga := coGains m g" + chr(10), "  let ga := coGains m g + coBase m g" + chr(10), 1)
        pfun = pfun.replace("(0 < exemptDivs m g || coGains m g != 0)", "(0 < exemptDivs m g || coGains m g + coBase m g != 0)", 1)
    if "dropDivs" in LEG and pfun:
        a = pfun.index("set_option linter.unusedVariables false in" + chr(10) + "/-- The taxable part")
        b = pfun.index("  let co := g.company" + chr(10) + "  let co' : Company")
        pfun = pfun[:a] + "def dropDivs (g : CanonGlobal) (ex : Int) : CanonGlobal :=" + chr(10) + pfun[b:]
        pfun = pfun.replace("profit := co.profit - ex + ga,", "profit := co.profit - ex,")
        pfun = pfun.replace("taken out of profit and the taxable" + chr(10) + "gains on its disposals added. -/", "taken out of profit. -/")
        pfun = pfun.replace("        if g.entity == .company && (0 < exemptDivs m g || coGains m g != 0) then f.run a (adjust m g) p else f.run a g p }",
                            "        let ex := if g.entity == .company then exemptDivs m g else 0" + chr(10) +
                            "        if ex ≤ 0 then f.run a g p else f.run a (dropDivs g ex) p }")
    cobody = "(" + "\n    ++ ".join(coparts) + ")" if coparts else "[]"
    fam_map = "m.families.map (wrapCit m)" if (particip or cogains or cobase) else "m.families"
    cov = "[" + ", ".join(sorted(set(covers))) + "]"
    gcs = cfg.get("_gradeC", [])
    gc_def = ""
    gc_field = ""
    if gcs:
        items = " ++ ".join(f"(if {yrs(x)} then [{q(x['note'])}] else [])" for x in gcs)
        gc_def = ("/-- Headings whose tax this model does not compute from a statute (grade C), listed in `unsupported` so that "
                  "no reader takes the year's 0 for the law. -/" + chr(10) +
                  f"def gradeC (m : GlobalModel) : List String := {items}" + chr(10))
        gc_field = ", unsupported := fun args g => m.unsupported args g ++ gradeC m"
    doc = (cfg.get("doc", "").strip() + chr(10) + chr(10) + cfg.get("doc2", "").strip() + chr(10) + chr(10) + cfg.get("doc3", "").strip()).strip()
    if ver == "MF":
        doc = cfg.get("doc", "").strip()
    elif ver == "MF2":
        doc = (cfg.get("doc", "").strip() + chr(10) + chr(10) + cfg.get("doc2", "").strip()).strip()
    pre_with = gc_def + chr(10) if gc_def else (chr(10) if "blankBeforeWithMF" in LEG else "")
    fold = cfg.get("foldRecords") or []
    route_field = ""
    route_after = ""
    if fold:
        pre_with += fold_block(fold)
        rf = "route := fun g => foldRecords [" + ", ".join("." + k for k in fold) + "] g (m.route g)"
        if cfg.get("foldStyle") == "after":
            route_after = ", " + rf
        else:
            route_field = rf + ", "
    with_mf = f"def withMF (m : GlobalModel) : GlobalModel := {{ m with {route_field}families := {fam_map} ++ [family m]{gc_field} }}"
    if route_after:
        with_mf = f"def withMF (m : GlobalModel) : GlobalModel :={chr(10)}  {{ m with families := {fam_map} ++ [family m]{gc_field}{route_after} }}"
    if fold and cfg.get("foldStyle") == "household":
        # every family of the model sees the household with the records added (for models whose capital-income
        # families read the household aggregates, not the line `route` builds)
        pre_with += ("/-- MF6: each family of the model runs on the line whose household aggregates include those records. -/" + chr(10) +
                     "def foldFam (ks : List IncomeKind) (f : Family) : Family :=" + chr(10) +
                     "  { f with run := fun a g p => f.run a { g with household := foldRecords ks g g.household } p }" + chr(10) + chr(10))
        kl = "[" + ", ".join("." + k for k in fold) + "]"
        ra = cfg.get("routeAlso") or []
        rr = ("route := fun g => foldRecords [" + ", ".join("." + k for k in ra) + "] g (m.route g), ") if ra else ""
        with_mf = f"def withMF (m : GlobalModel) : GlobalModel := {{ m with {rr}families := ({fam_map}).map (foldFam {kl}) ++ [family m]{gc_field} }}"
    header = HEAD[ver]
    B_addse = f"""/-- An adult's self-employment income raised by `d` (for models whose PIT taxes it at the scale). -/
def addSE (c : Canon) (i : Nat) (d : Int) : Canon :=
  {{ c with adults := c.adults.zipIdx.map (fun (a, k) => if k == i then {{ a with selfEmployment := a.selfEmployment + d }} else a),
           raw := let as := arrField c.raw "adults"
                  if i < as.size then c.raw.setObjVal! "adults" (Json.arr (as.modify i fun a => a.setObjVal! "selfEmployment" (toJson (intField a "selfEmployment" + d)))) else c.raw }}

"""
    if "noAddSE" in LEG:
        B_addse = ""
    B_stacked = f"""/-- Income tax (the 1100 charges of the year's PIT line) with `prev ++ adds` added to the adults' wages, less with
`prev` alone: the amounts taxed at the scale on top of the income already there. -/
def stackedFrom (m : GlobalModel) (args : List String) (g : CanonGlobal) (fld : String) (prev adds : List (Nat × Int)) : Int :=
  if adds.all (·.2 == 0) then 0 else
  let add := fun (c : Canon) (p : Nat × Int) => if fld == "selfEmployment" then addSE c p.1 p.2 else addWages c p.1 p.2
  let c0 := prev.foldl add (m.route g)
  jsonIncomeTax (m.pit args (adds.foldl add c0)) - jsonIncomeTax (m.pit args c0)
"""
    if "noAddSE" in LEG:
        B_stacked = LEGACY_STACKED
    B_payer = f"""/-- Who pays a household aggregate (`incomePayers.<k>.payer`: bank, company, government, fund, individual, other;
"" when not given). -/
def payerOf (g : CanonGlobal) (k : String) : String :=
  match g.raw.getObjVal? "incomePayers" with
  | .ok o => (match o.getObjVal? k with
      | .ok f => (match f.getObjVal? "payer" with | .ok (.str s) => s | _ => "")
      | _ => "")
  | _ => ""

"""
    if "noPayerOf" in LEG:
        B_payer = ""
    B_other = f"""/-- The aggregate is paid by someone other than a bank or the government (a company, an individual, a fund). -/
def otherPayer (g : CanonGlobal) (k : String) : Bool :=
  let p := payerOf g k
  p == "company" || p == "individual" || p == "fund" || p == "other"

"""
    if "noOtherPayer" in LEG:
        B_other = ""
    B_via = f"""/-- The year's own family of that name run on a household aggregate as one more `incomes` record of the kind: the
charges of that record (rates, bands and dates as the family applies them), booked under `event`. -/
def viaRecord (m : GlobalModel) (args : List String) (g : CanonGlobal) (name : String) (k : IncomeKind) (x : Int)
    (event : String) : List Charge :=
  if x ≤ 0 then [] else
  match m.families.find? (·.name == name) with
  | none => []
  | some f =>
    let n := g.incomes.length
    let g' : CanonGlobal := {{ g with incomes := g.incomes ++ [{{ kind := k, amount := x }}] }}
    let ev := s!"income {{n + 1}}"
    ((f.run args g' []).filter (fun c => c.event == ev || c.event.startsWith (ev ++ " "))).map fun c => {{ c with event := event }}

"""
    if "noViaRecord" in LEG:
        B_via = ""
    B_cochg = f"""set_option linter.unusedVariables false in
def coCharges (m : GlobalModel) (args : List String) (g : CanonGlobal) : List Charge :=
  if g.entity == .company then {cobody} else []

"""
    if "noCoCharges" in LEG:
        B_cochg = ""
    B_family = f"""def family (m : GlobalModel) : Family :=
  {{ name := "statutory corrections (household heads)", covers := {cov},
     run := fun args g _ => charges m args g ++ coCharges m args g }}
"""
    if "noCoCharges" in LEG:
        B_family = f"""def family (m : GlobalModel) : Family :=
  {{ name := \"statutory corrections (household heads)\", covers := {cov}, run := fun args g _ => charges m args g }}
"""
    B_dated = f"""-- base: {base}
def before : DatedModel := {base}

def dated : DatedModel := {{ before with base := withMF before.base, years := before.years.map withMF }}
"""
    if "oldDated" in LEG:
        B_dated = f"""def dated : DatedModel := {{ {base} with base := withMF {base}.base, years := {base}.years.map withMF }}
"""
    nl = "\n"
    lean = f"""{nl.join(imports)}
import TaxKernel.Global2

/-!
# {cc.upper()}: statutory corrections to the household and company lines ({header}), 2025 and the 2026 key

{doc}

Every rule below reads the year's own model (`m.pit` is the PIT line of that tax year) and applies to the years listed
with it. Lines without the heads named below compute exactly as before.
-/

namespace {ns}.MF
open TaxKernel TaxKernel.Global Lean

def pct (bp x : Int) : Int := divR .down (bp * x) BP

/-- An adult's wages raised by `d` (the year's own PIT then taxes the amount at its scale). -/
def addWages (c : Canon) (i : Nat) (d : Int) : Canon :=
  {{ c with adults := c.adults.zipIdx.map (fun (a, k) => if k == i then {{ a with wages := a.wages + d }} else a),
           raw := let as := arrField c.raw "adults"
                  if i < as.size then c.raw.setObjVal! "adults" (Json.arr (as.modify i fun a => a.setObjVal! "wages" (toJson (intField a "wages" + d)))) else c.raw }}

{B_addse}{B_stacked}
/-- A household total split between the adults as the kernel splits investment income (half each for a couple). -/
def split (g : CanonGlobal) (x : Int) : List (Nat × Int) :=
  if 2 ≤ g.household.adults.length then [(0, half1 (pos x)), (1, half2 (pos x))] else [(0, pos x)]

/-- Each adult's self-employment income. -/
def seOf (g : CanonGlobal) : List (Nat × Int) := g.household.adults.zipIdx.map fun (a, i) => (i, pos a.selfEmployment)

{B_payer}{B_other}{B_via}set_option linter.unusedVariables false in
def charges (m : GlobalModel) (args : List String) (g : CanonGlobal) : List Charge :=
  if g.companyOnly then [] else
  let h := g.household
  {body}
{pfun}
{B_cochg}{B_family}
{pre_with}{with_mf}

{B_dated}
end {ns}.MF
"""
    if check:
        open(opt("--out"), "w").write(lean)
        print(json.dumps({"ns": ns, "cfg": ver, "mf": mfp, "out": opt("--out")}))
        return
    open(os.path.join(os.path.dirname(mp), "MF.lean"), "w").write(lean)
    # the diff tool's explanation table: one entry per fix id
    TRIG = {"interest": "H.interest > 0", "dividends": "H.dividends > 0", "rent": "H.rentalIncome > 0",
            "gains": "H.capitalGains > 0", "se": "SE > 0"}
    fj = {}
    for f in fixes:
        fid = f.get("id")
        if not fid or (ver != "MF" and f.get("by") != ver):
            continue
        e = fj.setdefault(fid, {"trigger": [], "charges": []})
        if f["kind"] == "particip":
            e["trigger"].append(f"company and C.dividendsReceived > 0 and C.participationBp >= {f['minBp']}")
            e["charges"].append("\\|1200$")
        elif f["kind"] == "cogains":
            e["trigger"].append("company and len(L.get('disposals') or []) > 0")
            e["charges"].append("\\|1200$")
        elif "trigger" in f:
            e["trigger"].append(f["trigger"])
        elif f["kind"] == "sesoc":
            e["trigger"].append("SE > 0")
        elif f["kind"] == "stack":
            e["trigger"].append(" or ".join(TRIG.get(a, "True") for a in f["adds"]))
        else:
            e["trigger"].append(TRIG.get(f.get("amt"), "True"))
        for k in ("tax", "taxElse"):
            if f.get(k):
                e["charges"].append("^" + re.escape(f[k]) + "\\|")
        if f["kind"] == "viaRecord" and not f.get("tax") and not f.get("charges"):
            e["charges"].append("\\|" + re.escape(f["event"]) + "\\|")
        e["charges"] += f.get("charges", [])
    out = {k: {"trigger": " or ".join(f"({t})" for t in v["trigger"]), "charges": v["charges"]} for k, v in fj.items()}
    if (covers if ver == "MF" else any(f.get("by") == ver and (f["kind"] == "sesoc" or f.get("covers")) for f in fixes)):
        out["_allow_other"] = ["covered", "notModelled"]
    if cfg.get("_gradeC"):
        out["_allow_other"] = sorted(set(out.get("_allow_other", []) + ["unsupported"]))
    if cfg.get("_extra_lines"):
        out["_extra_lines"] = cfg["_extra_lines"]
    json.dump(out, open(os.path.join(MF, "work", "cfg", f"{cc}.fixes.json"), "w"), indent=1)
    if f"{ns}.MF.dated" in src:
        new_main = src
    else:
        i, j = main_arg(src)
        new_main = src[:i] + f"{ns}.MF.dated" + src[j:]
    imp = f"import {ns}.MF"
    if imp not in new_main:
        lines = new_main.splitlines()
        last = max(i for i, l in enumerate(lines) if l.startswith("import "))
        lines.insert(last + 1, imp)
        lines.insert(last + 2, f"-- statutory corrections (cover/MF): {ns}.MF.dated wraps {base}; further layers build on {ns}.MF.dated")
        new_main = "\n".join(lines) + "\n"
    open(mp, "w").write(new_main)
    print(json.dumps({"ns": ns, "base": base, "main": mp, "fixes": len(fixes)}))


if __name__ == "__main__":
    main()
