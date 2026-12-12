#!/usr/bin/env python3
"""Build cover/MF6/bin/mf_gen.py from cover/MF3/bin/mf_gen.py (template text kept verbatim) with:
config resolved across MF3 > MF2 > MF (or --cfgdir), header/doc/layout of the generator version that owns the config,
fix key "records" (flat rules on interest/dividends/rent also take the incomes[] records of that kind), config key
"foldRecords" (the household the income tax sees adds the incomes[] records of those kinds; MF4), and --check
(write the text to --out, touch nothing in the model)."""
import os
C = os.path.expanduser("global/loopholes/cover")
s = open(f"{C}/MF3/bin/mf_gen.py.preMF6").read()   # MF3/bin/mf_gen.py now forwards to MF6's


def rep(old, new, n=1):
    global s
    assert s.count(old) == n, (old, s.count(old))
    s = s.replace(old, new)


rep('''"""mf_gen.py <region/cc>: write <Ns>/MF.lean from cover/MF/work/cfg/<cc>.json and point Main.lean at <Ns>.MF.dated
(keeps Main.lean.preMF). Config: {"doc": "...", "fixes": [{kind, ...}]}; kinds:''',
    '''"""mf_gen.py <region/cc> [--cfgdir MF|MF2|MF3] [--check --out FILE]: write <Ns>/MF.lean from the country's MF config
and point Main.lean at <Ns>.MF.dated (keeps Main.lean.preMF). One generator for every MF layer (MF6, 2026-11-25): the
config is cover/MF3/work/cfg/<cc>.json, else cover/MF2/..., else cover/MF/... (the latest reviewer's copy is the
country's config); the header, doc fields and layout follow the generator version of that directory, so a
regeneration reproduces the live MF.lean byte for byte (cover/MF6/work/regen.txt). --check writes the text to --out
and touches nothing else. Config: {"doc": "...", "fixes": [{kind, ...}], "foldRecords": [kinds]?}; kinds:''')
rep('''amt/adds names: interest dividends rent gains se, or a Lean term."""''',
    '''amt/adds names: interest dividends rent gains se, or a Lean term.
  flat "records": true   the amount also takes the incomes[] records of that kind (interest, dividends, rent)
  "foldRecords": [...]   (config level) the household the year's income tax sees (`route`) adds the incomes[] records
                         of those kinds (interest, dividend, rent) to its aggregates (no family of the model reads them)"""''')
rep('''MF = os.path.join(G, "loopholes", "cover", "MF3")''',
    '''COVER = os.path.join(G, "loopholes", "cover")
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
    return f"{amt} + isum ((g.incomes.filter (\\u00b7.kind == .{k})).map (\\u00b7.amount))"


def fold_block(ks):
    names = ", ".join(ks)
    return ("/-- MF4: `incomes[]` records of the kinds no family of this model reads (" + names + ") are the household's\\n"
            "aggregates for the income tax (the composer lands such income as aggregates for this model; a line given records directly\\n"
            "was taxed 0 on them). -/\\n"
            "def foldRecords (ks : List IncomeKind) (g : CanonGlobal) (c : Canon) : Canon :=\\n"
            "  let s (k : IncomeKind) : Int := if ks.contains k then isum ((g.incomes.filter (\\u00b7.kind == k)).map (\\u00b7.amount)) else 0\\n"
            "  let i := s .interest\\n"
            "  let d := s .dividend\\n"
            "  let r := s .rent\\n"
            "  if i == 0 && d == 0 && r == 0 then c else\\n"
            "  { c with interest := c.interest + i, dividends := c.dividends + d, rentalIncome := c.rentalIncome + r,\\n"
            "           raw := ((c.raw.setObjVal! \\"interest\\" (toJson (c.interest + i))).setObjVal! \\"dividends\\"\\n"
            "             (toJson (c.dividends + d))).setObjVal! \\"rentalIncome\\" (toJson (c.rentalIncome + r)) }\\n\\n")''')
rep('''    rel = sys.argv[1]
    cc = rel.split("/")[1]
    cfg = json.load(open(os.path.join(MF, "work", "cfg", f"{cc}.json")))''',
    '''    rel = sys.argv[1]
    cc = rel.split("/")[1]
    argv = sys.argv[2:]
    opt = lambda k: argv[argv.index(k) + 1] if k in argv else None
    check = "--check" in argv
    ver = cfg_dir(cc, opt("--cfgdir"))
    MF = os.path.join(COVER, ver)
    cfg = json.load(open(os.path.join(MF, "work", "cfg", f"{cc}.json")))''')
rep('''    imports = [l for l in src.splitlines() if l.startswith("import ") and l.strip() != f"import {ns}.MF"]''',
    '''    imports = [l for l in src.splitlines() if l.startswith("import ") and l.strip() != f"import {ns}.MF"]
    if f"{ns}.MF.dated" in src and os.path.exists(mfp):
        # the live MF.lean's imports (layers added above MF since then change Main.lean's imports, not MF's)
        li = [l for l in old.split("/-!")[0].splitlines() if l.startswith("import ")]
        if li and li[-1].strip() == "import TaxKernel.Global2":
            li = li[:-1]
        imports = li''')
rep('''    if not os.path.exists(mp + ".preMF"):''', '''    if not check and not os.path.exists(mp + ".preMF"):''')
rep('''    imports = [l for l in src.splitlines() if l.startswith("import ") and l.strip() != f"import {ns}.MF"]
''', '''    if opt("--base"):
        base = opt("--base")   # a new layer below the concept layers: the model without them (cover/MF6/bin/mf6cycle.py --new)
    imports = [l for l in src.splitlines() if l.startswith("import ") and l.strip() != f"import {ns}.MF"]
''')
rep('''        if kind == "flat":
            amt = AMT.get(f["amt"], f["amt"])''',
    '''        if kind == "flat":
            amt = AMT.get(f["amt"], f["amt"])
            if f.get("records"):
                amt = with_records(amt, f["amt"])''')
rep('''        elif kind == "stack":
            adds = " ++ ".join(ADDS.get(a, a) for a in f["adds"])''',
    '''        elif kind == "stack":
            adds = " ++ ".join(ADDS.get(a, a) for a in f["adds"])
            if f.get("records"):
                adds = " ++ ".join(f"split g ({with_records(AMT[a], a)})" if a in RK else ADDS.get(a, a) for a in f["adds"])''')
rep('''    doc = (cfg.get("doc", "").strip() + chr(10) + chr(10) + cfg.get("doc2", "").strip() + chr(10) + chr(10) + cfg.get("doc3", "").strip()).strip()''',
    '''    doc = (cfg.get("doc", "").strip() + chr(10) + chr(10) + cfg.get("doc2", "").strip() + chr(10) + chr(10) + cfg.get("doc3", "").strip()).strip()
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
    header = HEAD[ver]''')
rep('''statutory corrections to the household and company lines (cover/MF, cover/MF2, cover/MF3), 2025 and the 2026 key''',
    '''statutory corrections to the household and company lines ({header}), 2025 and the 2026 key''')
rep('''{gc_def}
def withMF (m : GlobalModel) : GlobalModel := {{ m with families := {fam_map} ++ [family m]{gc_field} }}''',
    '''{pre_with}{with_mf}''')
rep('''    open(os.path.join(os.path.dirname(mp), "MF.lean"), "w").write(lean)''',
    '''    if check:
        open(opt("--out"), "w").write(lean)
        print(json.dumps({"ns": ns, "cfg": ver, "mf": mfp, "out": opt("--out")}))
        return
    open(os.path.join(os.path.dirname(mp), "MF.lean"), "w").write(lean)''')
rep('''        if not fid or f.get("by") != "MF3":''', '''        if not fid or (ver != "MF" and f.get("by") != ver):''')
rep('''    if any(f.get("by") == "MF3" and (f["kind"] == "sesoc" or f.get("covers")) for f in fixes):''',
    '''    if (covers if ver == "MF" else any(f.get("by") == ver and (f["kind"] == "sesoc" or f.get("covers")) for f in fixes)):''')
# ---- legacy layouts of MF.lean files written by earlier versions of the MF generator (config "_legacy": [flags]) ----
LEGACY_STACKED = '''/-- Income tax (the 1100 charges of the year's PIT line) with `prev ++ adds` added to the adults' wages, less with
`prev` alone: the amounts taxed at the scale on top of the income already there. -/
def stackedFrom (m : GlobalModel) (args : List String) (g : CanonGlobal) (prev adds : List (Nat × Int)) : Int :=
  if adds.all (·.2 == 0) then 0 else
  let c := m.route g
  let c0 := prev.foldl (fun c (i, d) => addWages c i d) c
  jsonIncomeTax (m.pit args (adds.foldl (fun c (i, d) => addWages c i d) c0)) - jsonIncomeTax (m.pit args c0)
'''
blocks = [
    ("B_addse", "/-- An adult's self-employment income raised by `d`", "else c.raw }}\n\n", "noAddSE", '""'),
    ("B_stacked", "/-- Income tax (the 1100 charges", "jsonIncomeTax (m.pit args c0)\n", "noAddSE", "LEGACY_STACKED"),
    ("B_payer", "/-- Who pays a household aggregate", '  | _ => ""\n\n', "noPayerOf", '""'),
    ("B_other", "/-- The aggregate is paid by someone other", 'p == "other"\n\n', "noOtherPayer", '""'),
    ("B_via", "/-- The year's own family of that name", "{{ c with event := event }}\n\n", "noViaRecord", '""'),
    ("B_cochg", "set_option linter.unusedVariables false in\ndef coCharges", "else []\n\n", "noCoCharges", '""'),
    ("B_family", "def family (m : GlobalModel) : Family :=", "charges m args g ++ coCharges m args g }}\n", "noCoCharges",
     'f"""def family (m : GlobalModel) : Family :=\n  {{ name := \\"statutory corrections (household heads)\\", covers := {cov}, run := fun args g _ => charges m args g }}\n"""'),
    ("B_dated", "-- base: {base}", "years := before.years.map withMF }}\n", "oldDated",
     'f"""def dated : DatedModel := {{ {base} with base := withMF {base}.base, years := {base}.years.map withMF }}\n"""'),
]
tpl_at = s.index('    nl = "\\n"\n    lean = f"""')
defs = []
for name, a_, b_, flag, legacy in blocks:
    a = s.index(a_, tpl_at)
    b = s.index(b_, a) + len(b_)
    blk = s[a:b]
    assert '"""' not in blk and not blk.endswith('"')
    s = s[:a] + "{" + name + "}" + s[b:]
    defs.append(f'    {name} = f"""{blk}"""\n    if "{flag}" in LEG:\n        {name} = {legacy}\n')
s = s[:tpl_at] + "".join(defs) + s[tpl_at:]
s = s.replace('''import json, os, re, sys, shutil''', '''import json, os, re, sys, shutil
LEG = set()''', 1)
s = s.replace("\nCOVER = ", "\nLEGACY_STACKED = " + repr(LEGACY_STACKED) + "\nCOVER = ", 1)
rep('''    ys = f.get("years")
    if not ys:
        return "true"''', '''    ys = f.get("years")
    if not ys:
        return '(m.year == "2025" || m.year == "2026")' if "yearsBoth" in LEG else "true"''')
rep('''    cfg = json.load(open(os.path.join(MF, "work", "cfg", f"{cc}.json")))''',
    '''    cfg = json.load(open(os.path.join(MF, "work", "cfg", f"{cc}.json")))
    LEG.clear()
    LEG.update(cfg.get("_legacy", []))
    into = lambda f: "" if "noAddSE" in LEG else q(f.get("into", "wages")) + " "''')
rep('''(stackedFrom m args g {q(f.get("into", "wages"))} ({stack_prev}) a)''', '''(stackedFrom m args g {into(f)}({stack_prev}) a)''', 2)
rep('''        cj = " + ".join(conds)''', '''        cj = " + ".join(conds[1:] if ("dropDivs" in LEG and len(conds) > 1) else conds)''')
rep('''    cobody = "(" + "\\n    ++ ".join(coparts) + ")" if coparts else "[]"''',
    '''    if "dropDivs" in LEG and pfun:
        a = pfun.index("set_option linter.unusedVariables false in" + chr(10) + "/-- The taxable part")
        b = pfun.index("  let co := g.company" + chr(10) + "  let co' : Company")
        pfun = pfun[:a] + "def dropDivs (g : CanonGlobal) (ex : Int) : CanonGlobal :=" + chr(10) + pfun[b:]
        pfun = pfun.replace("profit := co.profit - ex + ga,", "profit := co.profit - ex,")
        pfun = pfun.replace("taken out of profit and the taxable" + chr(10) + "gains on its disposals added. -/", "taken out of profit. -/")
        pfun = pfun.replace("        if g.entity == .company && (0 < exemptDivs m g || coGains m g != 0) then f.run a (adjust m g) p else f.run a g p }",
                            "        let ex := if g.entity == .company then exemptDivs m g else 0" + chr(10) +
                            "        if ex ≤ 0 then f.run a g p else f.run a (dropDivs g ex) p }")
    cobody = "(" + "\\n    ++ ".join(coparts) + ")" if coparts else "[]"''')
# ---- fix kind "cobase" {code, statute}: an Int term added to the company's profit the CIT families see (MF6) ----
rep('''        elif kind == "cogains":
            pass''', '''        elif kind in ("cogains", "cobase"):
            pass''')
rep('''    cogains = [f for f in fixes if f["kind"] == "cogains"]
    if particip or cogains:''', '''    cogains = [f for f in fixes if f["kind"] == "cogains"]
    cobase = [f for f in fixes if f["kind"] == "cobase"]
    if particip or cogains or cobase:''')
rep('''    fam_map = "m.families.map (wrapCit m)" if (particip or cogains) else "m.families"''',
    '''    fam_map = "m.families.map (wrapCit m)" if (particip or cogains or cobase) else "m.families"''')
rep('''    if "dropDivs" in LEG and pfun:''', '''    if cobase:
        cb = " + ".join(f"(if {yrs(f)} then ({f['code']}) else 0)" for f in cobase)
        st = "; ".join(f["statute"] for f in cobase)
        pfun = pfun.replace("def adjust (m : GlobalModel)", "set_option linter.unusedVariables false in" + chr(10) +
            "/-- Amounts the statute adds to or takes from the company's profit (" + st + "). -/" + chr(10) +
            "def coBase (m : GlobalModel) (g : CanonGlobal) : Int :=" + chr(10) + "  " + cb + chr(10) + chr(10) +
            "def adjust (m : GlobalModel)", 1)
        pfun = pfun.replace("  let ga := coGains m g" + chr(10), "  let ga := coGains m g + coBase m g" + chr(10), 1)
        pfun = pfun.replace("(0 < exemptDivs m g || coGains m g != 0)", "(0 < exemptDivs m g || coGains m g + coBase m g != 0)", 1)
    if "dropDivs" in LEG and pfun:''')
open(f"{C}/MF6/bin/mf_gen.py", "w").write(s)
print("ok", len(s))
