#!/usr/bin/env python3
"""evidence that each concept key set in a cover/2 scenario changes the composed total as it changes the single line.

For each concept key of the registry: search the countries that read it for inputs where the key changes the single
kernel line's tax (candidates: contexts x values), then compose the same inputs as a cover/2 scenario (with a second
entity in another country) and compare the composed change in that country with the line's change.
usage: evidence.py <out.jsonl> [year]"""
import json, os, sys, copy, collections
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import compose_new as C

OUT = sys.argv[1]
Y = int(sys.argv[2]) if len(sys.argv) > 2 else 2026
REGP = f"{C.COVER}/registry/inputs.jsonl"
rows = [json.loads(l) for l in open(REGP) if l.strip()]
concepts, readers, info = [], collections.defaultdict(list), {}
for r in rows:
    if not r.get("concept") or not r.get("record") or not r.get("key"):
        continue
    k = (r["record"], r["key"])
    if not r.get("extends") and k not in info:
        concepts.append(k)
        info[k] = r
    for c in r.get("read_by") or []:
        if c not in readers[k]:
            readers[k].append(c)
FILL = ["LU", "AT", "BE", "CZ", "SE", "NO", "FI", "PT"]


def tax(o):
    return sum(int(t.get("due", 0)) for t in o.get("taxes", []) or []) if "error" not in o else None


def net(o):
    t = tax(o)
    return None if t is None else t - int(o.get("benefits", 0) or 0)


def W(cc):
    return C.ref_wage(cc)


DATES = ["2012-06-30", "2016-06-30", "2019-06-30", "2021-06-30", "2010-06-30", "2000-06-30", "1984-06-30",
         "2013-06-30", "2014-06-30", "2017-06-30", "2020-06-30", "2022-06-30", "2023-06-30", "2024-06-30"]


def values(rec, key, typ, w):
    e = info[(rec, key)]
    if key == "participationCost":
        return [100 * w, 10 * w, 1000 * w]
    if typ == "amount":
        return [w // 2, 2 * w, w // 10, 10 * w]
    if typ == "flag":
        return [True, False]
    if typ == "bp":
        return [5000, 10000, 2000, 9000, 7500]
    if typ == "enum":
        return list(e.get("values") or [])
    if typ == "date":
        if key == "lawAsOf":
            return DATES
        if key == "departureDate":
            return [f"{Y}-06-30"]
        return ["2000-01-01", "1984-06-30", "2010-01-01", "2008-06-30", "1988-06-30", "2001-06-30",
                f"{Y - 1}-01-15", f"{Y}-01-15", f"{Y - 3}-06-30", f"{Y - 6}-06-30", "1997-06-30", "2005-06-30"]
    if typ == "count":
        return {"participationHeldDays": [30, 400], "dividendHoldingDays": [10, 60], "netTonnage": [20000, 5000],
                "incentiveYear": [1, 3, 6], "companyCarEngineCc": [1000, 1600, 2500], "yearsResident": [1, 0, 3, 6],
                "yearsNonResidentBefore": [10, 1], "daysOutsideCountry": [200, 60],
                "donorYearsNonResident": [15, 5], "heirYearsNonResident": [15, 5]}.get(key, [1, 3, 10, 200])
    return [True]


def contexts(rec, key, w):
    """context dicts: {adult, household, child, rec (base of the list record), company, line, assets}"""
    A = {"terminationPayment": [{"adult": {"serviceYears": 10}}, {}],
         "retirementLumpSum": [{"adult": {"age": 66}}, {"adult": {"age": 60}}],
         "companyCarListPrice": [{"adult": {"carCo2": 120, "carFuelType": "petrol", "companyCarEngineCc": 1800}}, {}],
         "employeeShareScheme": [{"adult": {"employeeShareBenefit": w // 2}}],
         "businessCosts": [{"adult": {"businessRevenue": 2 * w}}],
         "businessActivity": [{"adult": {"businessRevenue": w, "simplifiedRegime": True}},
                              {"adult": {"businessRevenue": w}}],
         "companyCarEngineCc": [{"adult": {"companyCarListPrice": w // 2}}],
         "simplifiedRegime": [{"adult": {"businessRevenue": w, "businessCosts": w // 2}},
                              {"adult": {"businessRevenue": w, "businessCosts": w // 10}}],
         "childEmployedByParent": [{"child": {"childEarnings": w // 5}, "adult": {"selfEmployment": w, "wages": 0}}],
         "homeLoanInterest": [{"household": {"homeLoanBalance": 3 * w}}, {}],
         "investmentLoanInterest": [{"household": {"dividends": w // 2, "interest": w // 4}}, {}],
         "homeLoanBalance": [{"household": {"homeLoanInterest": w // 20}, "adult": {"homeKind": "certified",
                                                                                   "homeMovedInYear": Y - 1}},
                             {"household": {"homeLoanInterest": w // 20}}],
         "ringFencedLoss": [{"line": {"lawAsOf": "2015-06-30"}}, {}],
         "yearsResident": [{"adult": {"inboundRegimeElected": True, "yearsNonResidentBefore": 10, "wages": 3 * w}}],
         "yearsNonResidentBefore": [{"adult": {"inboundRegimeElected": True, "yearsResident": 1, "wages": 3 * w}}],
         "inboundRegimeElected": [{"adult": {"yearsResident": 1, "yearsNonResidentBefore": 10, "wages": 3 * w}}],
         "daysOutsideCountry": [{"adult": {"wagesForWorkAbroad": w}}],
         "wagesForWorkAbroad": [{"adult": {"daysOutsideCountry": 200}}, {}],
         "departureDate": [{"adult": {"yearsResident": 20}, "assets": [
             {"kind": k, "value": 200 * w, "cost": w, "stakeBp": 3000, "person": 0}]}
             for k in ("unlistedShares", "listedShares", "shares", "other")],
         "buyerConnected": [{"rec": {"marketValueAtDisposal": 3 * w}}, {"rec": {"marketValueAtDisposal": w // 2}}],
         "marketValueAtDisposal": [{"rec": {"buyerConnected": True}}],
         "acquiredBy": [{"rec": {"valueWhenAcquired": w // 2, "priorOwnerCost": w // 10}}],
         "valueWhenAcquired": [{"rec": {"acquiredBy": "inheritance"}}, {"rec": {"acquiredBy": "gift"}}],
         "priorOwnerCost": [{"rec": {"acquiredBy": "spouseGift"}}, {"rec": {"acquiredBy": "gift"}}],
         "acquisitionDate": [{"rec": {"heldMonths": None}}],
         "donorYearsNonResident": [{"rec": {"foreignAsset": True, "heirYearsNonResident": 15}}],
         "heirYearsNonResident": [{"rec": {"foreignAsset": True, "donorYearsNonResident": 15}}],
         "participationHeldDays": [{"company": {"dividendsReceived": w, "participationBp": 2500, "shareGain": w}},
                                   {"company": {"dividendsReceived": w, "participationBp": 1000}}],
         "participationCost": [{"company": {"shareGain": 10 * w, "participationBp": 500,
                                            "participationHeldDays": 400, "dividendsReceived": 10 * w}}],
         "shareGain": [{"company": {"participationBp": 2500, "participationHeldDays": 400}}],
         "ipRegimeIncome": [{"company": {"ipNexusBp": 10000}}, {}],
         "ipNexusBp": [{"company": {"ipRegimeIncome": w}}],
         "shippingProfit": [{"company": {"netTonnage": 20000}}, {}],
         "netTonnage": [{"company": {"shippingProfit": w}}],
         "groupLossClaimed": [{"company": {"groupStakeBp": 10000}}],
         "groupStakeBp": [{"company": {"groupLossClaimed": w // 2}}],
         "incentiveYear": [{}, {"company": {"flags": ["pioneer"]}}, {"company": {"flags": ["pioneerStatus"]}}],
         "turnoverRegime": [{"company": {"turnover": w, "profit": w // 2}}, {}],
         "distributedBp": [{"line": {"entityKind": "reit"}}, {"company": {"flags": ["reit"]}}],
         "patronageRefunds": [{"line": {"entityKind": "cooperative"}}, {"company": {"flags": ["cooperative"]}}],
         "shareholderLoans": [{}, {"company": {"flags": ["closeCompany"]}}],
         "shareholderLoanRateBp": [{"company": {"shareholderLoans": 5 * w}}],
         "dividendHoldingDays": ([{"company": {"dividendsReceived": 5 * w, "participationBp": 50,
                                               "kapEStWithheld": w // 2, "minValueRiskBp": 10000}}]
                                 if rec == "company" else [{}])}
    return A.get(key, [{}])


LIST = {"incomes[]": "incomes", "disposals[]": "disposals", "transfers[]": "transfers", "purchases[]": "purchases",
        "assets[]": "assets"}
VARIANTS = {"disposals[]": ["shares", "realEstate", "other"], "incomes[]": ["dividend", "frankedDividend"],
            "purchases[]": ["home", "residential", "realEstate", "land", "dwelling"],
            "transfers[]": ["inheritance", "gift"]}


def base_rec(rec, w, variant):
    if rec == "disposals[]":
        return {"kind": variant, "proceeds": 2 * w, "cost": w, "heldMonths": 24, "person": 0}
    if rec == "purchases[]":
        return {"kind": variant, "price": 10 * w}
    if rec == "transfers[]":
        return {"kind": variant, "value": 30 * w, "relation": "child", "person": 0}
    if rec == "incomes[]":
        return {"kind": variant, "amount": w, "person": 0}
    return {}


def build(rec, key, cc, ctx, val, with_key, template, variant=None, lid="x"):
    """(reference kernel line, cover/2 scenario) for one case"""
    w = W(cc)
    adult = {"age": 45, "wages": w, "selfEmployment": 0, "pension": 0}
    adult.update(ctx.get("adult", {}))
    hh = {"adults": [adult], "married": False, "children": [], "interest": 0, "dividends": 0, "capitalGains": 0,
          "rentalIncome": 0, "charitable": 0, "pensionContributions": 0}
    hh.update(ctx.get("household", {}))
    if rec == "child" or ctx.get("child"):
        hh["children"] = [dict({"age": 10}, **ctx.get("child", {}))]
    lists = {}
    if rec in LIST:
        r0 = base_rec(rec, w, variant)
        r0.update(ctx.get("rec", {}))
        r0 = {k: v for k, v in r0.items() if v is not None}
        lists[LIST[rec]] = [r0]
    if ctx.get("assets"):
        lists["assets"] = copy.deepcopy(ctx["assets"])
    co = {"turnover": 10 * w, "profit": 2 * w}
    co.update(ctx.get("company", {}))
    if with_key:
        if rec == "adult":
            adult[key] = val
        elif rec == "household":
            hh[key] = val
        elif rec == "child":
            hh["children"][0][key] = val
        elif rec in LIST:
            lists[LIST[rec]][0][key] = val
        elif rec == "company":
            co[key] = val
    top = dict(ctx.get("line", {}))
    if template == "company":
        line = dict({"id": lid, "schema": "global/2.0", "entity": "company", "year": Y, "company": copy.deepcopy(co)},
                    **top)
        ent = dict({"id": "co", "kind": "company", "country": cc, "company": copy.deepcopy(co)}, **top)
        sc = {"country": cc, "year": Y, "entities": [ent]}
    else:
        inner = dict(copy.deepcopy(hh), year=Y, id=lid)
        line = dict({"id": lid, "schema": "global/2.0", "entity": "household", "year": Y, "household": inner},
                    **copy.deepcopy(lists), **top)
        shh = copy.deepcopy(hh)
        shh.update(copy.deepcopy(lists))
        sc = {"country": cc, "year": Y, "household": shh}
    if with_key and rec == "scenario":
        sc[key] = val
        line[key] = val
    return line, sc


def filler(cc, key):
    for f in FILL:
        if f != cc and f not in readers.get(("scenario", key), []) and C.exe_of(f):
            return {"id": "other", "kind": "company", "country": f, "company": {"turnover": 10 ** 7, "profit": 10 ** 6}}
    return None


# ------------------------------------------------------------------ search
cases = []
for k in concepts:
    rec, key = k
    typ = info[k].get("type")
    for cc in readers[k]:
        cc = C.cc_norm(cc)
        if not C.exe_of(cc):
            continue
        w = W(cc)
        tmpls = ["company"] if rec == "company" else (["household", "company"] if rec == "scenario" else
                                                      ["household"])
        for t in tmpls:
            for ci, ctx in enumerate(contexts(rec, key, w)):
                for var in VARIANTS.get(rec, [None]):
                    for v in values(rec, key, typ, w):
                        cases.append((k, cc, t, ci, var, v))
print(len(cases), "candidate pairs", file=sys.stderr)
batches = collections.defaultdict(list)
for n, (k, cc, t, ci, var, v) in enumerate(cases):
    ctx = contexts(k[0], k[1], W(cc))[ci]
    l0, _ = build(k[0], k[1], cc, ctx, v, False, t, var, f"c{n}|0")
    l1, _ = build(k[0], k[1], cc, ctx, v, True, t, var, f"c{n}|1")
    batches[C.meta(cc)["exe"]] += [l0, l1]
res = C.run_batches(batches, 4)
hits = {}
for n, (k, cc, t, ci, var, v) in enumerate(cases):
    if k in hits:
        continue
    a, b = res.get(f"c{n}|0", {"error": 1}), res.get(f"c{n}|1", {"error": 1})
    if tax(a) is not None and tax(b) is not None and (tax(a) != tax(b) or net(a) != net(b)):
        hits[k] = n
print(len(hits), "of", len(concepts), "keys with a triggering input", file=sys.stderr)


# ------------------------------------------------------------------ compose the hits
def flow_form(k, cc, ctx, s0, s1):
    """the same record built by the composer from a flow instead of given on the household or the company"""
    rec, key = k
    w = W(cc)
    out = []
    for s in (s0, s1):
        s = copy.deepcopy(s)
        if rec in LIST:
            r = s["household"].pop(LIST[rec])[0]
            extra = {x: y for x, y in r.items() if x not in ("kind", "proceeds", "cost", "heldMonths", "person",
                                                              "price", "value", "relation", "amount")}
            if rec == "disposals[]":
                asset = dict({"kind": r["kind"], "stakeBp": 0}, **({"heldMonths": r["heldMonths"]}
                                                                     if "heldMonths" in r else {}), **extra)
                if "acquisitionDate" in asset:          # given as the composer's flow key asset.acquired
                    asset["acquired"] = asset.pop("acquisitionDate")
                f = {"from": "outside", "to": "adult1", "kind": "sale", "amount": r["proceeds"], "basis": r["cost"],
                     "asset": asset}
            elif rec == "purchases[]":
                f = {"from": "adult1", "to": "outside", "kind": "sale", "amount": r["price"],
                     "asset": dict({"kind": r["kind"]}, **extra)}
            elif rec == "transfers[]":
                f = dict({"from": "outside", "to": "adult1", "kind": r["kind"], "amount": r["value"],
                          "relation": r["relation"]}, **extra)
            else:
                f = dict({"from": "outside", "to": "adult1", "kind": "dividend", "amount": r["amount"]},
                         **({"character": r["kind"]} if r["kind"] != "dividend" else {}), **extra)
            s["flows"] = [f]
        elif rec == "company":
            co = s["entities"][0]["company"]
            d = co.pop("dividendsReceived", w)
            co["profit"] = co["profit"] - d
            extra = {key: co.pop(key)} if key in co else {}
            co.pop("participationBp", None)
            s["flows"] = [dict({"from": "outside", "to": "co", "kind": "dividend", "amount": d,
                                "stakeBp": int(ctx.get("company", {}).get("participationBp", 2500))}, **extra)]
        out.append(s)
    return out[0], out[1]


def scen_pair(n, form):
    k, cc, t, ci, var, v = cases[n]
    ctx = contexts(k[0], k[1], W(cc))[ci]
    _, s0 = build(k[0], k[1], cc, ctx, v, False, t, var)
    _, s1 = build(k[0], k[1], cc, ctx, v, True, t, var)
    if form == "flow":
        s0, s1 = flow_form(k, cc, ctx, s0, s1)
    fl = filler(cc, k[1])
    for s in (s0, s1):
        if fl:
            s.setdefault("entities", []).append(copy.deepcopy(fl))
    return s0, s1


todo = []
for k in concepts:
    if k not in hits:      # no input found where the key changes the line: show it still reaches the line
        n = next((m for m in range(len(cases)) if cases[m][0] == k), None)
        if n is not None:
            todo.append((k, n, "direct"))
        continue
    n = hits[k]
    todo.append((k, n, "direct"))
    if k[0] in ("disposals[]", "purchases[]", "transfers[]", "incomes[]") or (
            k[0] == "company" and k[1] in ("participationHeldDays", "participationCost", "dividendHoldingDays")):
        todo.append((k, n, "flow"))
scens = []
for j, (k, n, form) in enumerate(todo):
    s0, s1 = scen_pair(n, form)
    s0["id"], s1["id"] = f"e{j}|0", f"e{j}|1"
    scens += [s0, s1]
outs = {o["id"]: o for o in C.compose_all(scens, Y, 4, lines=True)}
ev = []
for j, (k, n, form) in enumerate(todo):
    kk, cc, t, ci, var, v = cases[n]
    a, b = res[f"c{n}|0"], res[f"c{n}|1"]
    o0, o1 = outs[f"e{j}|0"], outs[f"e{j}|1"]
    g0, g1 = (o0.get("byCountry", {}).get(cc) or {}), (o1.get("byCountry", {}).get(cc) or {})
    others_same = all((o0["byCountry"].get(c) or {}).get("tax") == (o1["byCountry"].get(c) or {}).get("tax")
                      for c in set(o0["byCountry"]) | set(o1["byCountry"]) if c != cc)
    ld, lnd = tax(b) - tax(a), net(b) - net(a)
    cd = (g1.get("tax") or 0) - (g0.get("tax") or 0)
    cnd = (g1.get("net") or 0) - (g0.get("net") or 0)
    ctx = contexts(k[0], k[1], W(cc))[ci]
    line1, _ = build(k[0], k[1], cc, ctx, v, True, t, var, "ref")
    s0, s1 = scens[2 * j], scens[2 * j + 1]
    cl = [l for l in o1.get("lines", []) if "schema" in l and str(l.get("id", "")).split("|")[-2] in ("household", "co")]
    where = {"scenario": lambda l: l.get(k[1]), "household": lambda l: l["household"].get(k[1]),
             "adult": lambda l: l["household"]["adults"][0].get(k[1]),
             "child": lambda l: l["household"]["children"][0].get(k[1]),
             "company": lambda l: l["company"].get(k[1])}
    try:
        got = where[k[0]](cl[0]) if k[0] in where else (cl[0].get(LIST[k[0]]) or [{}])[0].get(
            "acquisitionDate" if k[1] == "acquisitionDate" else k[1])
    except Exception:
        got = None
    ev.append({"key": k[1], "record": k[0], "form": form, "country": cc, "year": Y, "value": v,
               "effect": ld != 0 or lnd != 0, "keyOnComposedLine": got == v,
               "line": {"tax": [tax(a), tax(b)], "net": [net(a), net(b)], "delta": ld, "netDelta": lnd},
               "composed": {"tax": [g0.get("tax"), g1.get("tax")], "net": [g0.get("net"), g1.get("net")],
                            "delta": cd, "netDelta": cnd, "currency": g1.get("currency"),
                            "otherCountriesUnchanged": others_same, "countries": sorted(o1["byCountry"]),
                            "errors": o0.get("errors", []) + o1.get("errors", [])},
               "match": ld == cd and lnd == cnd and others_same and got == v,
               **({} if k in hits else {"note": "no test input found where the key changes the single line (see "
                                                "REPORT.md); the composed line carries the key and both deltas are 0"}),
               "scenario_without": {x: y for x, y in s0.items() if x != "id"},
               "scenario_with": {x: y for x, y in s1.items() if x != "id"},
               "line_with": {x: y for x, y in line1.items() if x != "id"},
               "composed_lines_with": cl})

# ------------------------------------------------------------------ translation: source-country lines (taxResident)
def hh_line(cc, yr, adult, lid, top=None):
    inner = {"adults": [adult], "married": False, "children": [], "interest": 0, "dividends": 0, "capitalGains": 0,
             "rentalIncome": 0, "charitable": 0, "pensionContributions": 0, "year": yr, "id": lid}
    return dict({"id": lid, "schema": "global/2.0", "entity": "household", "year": yr, "household": inner},
                **(top or {}))


RES = "UK"
src_cases = [C.cc_norm(c) for c in readers[("adult", "taxResident")] if C.exe_of(C.cc_norm(c)) and
             C.cc_norm(c) != RES]
refl, scs = collections.defaultdict(list), []
for cc in src_cases:
    w = W(cc)
    base = {"age": 45, "wages": w, "selfEmployment": 0, "pension": 0, "resident": False}
    refl[C.meta(cc)["exe"]] += [hh_line(cc, Y, dict(base), f"s|{cc}|0", {"resident": False}),
                                hh_line(cc, Y, dict(base, taxResident=False, residenceCountry=C.iso(RES)),
                                        f"s|{cc}|1", {"resident": False})]
    scs.append({"id": f"s|{cc}", "country": RES, "year": Y,
                "household": {"adults": [{"age": 45, "wages": 0, "residence": C.iso(RES)}]},
                "entities": [{"id": "payer", "kind": "company", "country": cc,
                              "company": {"turnover": 20 * w, "profit": 4 * w}}],
                "flows": [{"from": "payer", "to": "adult1", "kind": "salary", "amount": w}]})
rres = C.run_batches(refl, 4)
os.environ["COVER_PASS_OFF"] = "source"
o_off = {o["id"]: o for o in C.compose_all(scs, Y, 4)}
os.environ.pop("COVER_PASS_OFF")
o_on = {o["id"]: o for o in C.compose_all(scs, Y, 4, lines=True)}
for s in scs:
    cc = s["entities"][0]["country"]
    a, b = rres[f"s|{cc}|0"], rres[f"s|{cc}|1"]
    g0, g1 = o_off[s["id"]]["byCountry"].get(cc, {}), o_on[s["id"]]["byCountry"].get(cc, {})
    e0 = next((e for e in o_off[s["id"]]["entities"] if e["id"].endswith("@" + cc)), {})
    e1 = next((e for e in o_on[s["id"]]["entities"] if e["id"].endswith("@" + cc)), {})
    ld, cd = tax(b) - tax(a), (g1.get("tax") or 0) - (g0.get("tax") or 0)
    ev.append({"key": "taxResident", "record": "adult", "form": "source", "country": cc, "residence": RES, "year": Y,
               "value": False, "line": {"tax": [tax(a), tax(b)], "delta": ld},
               "composed": {"sourceEntity": [e0.get("tax"), e1.get("tax")], "tax": [g0.get("tax"), g1.get("tax")],
                            "delta": cd, "currency": g1.get("currency"),
                            "errors": o_on[s["id"]].get("errors", [])},
               "match": ld == cd and e0.get("tax") == tax(a) and e1.get("tax") == tax(b),
               "note": "salary paid from the source country to a resident of another: the source line's adult is "
                       "taxResident false with residenceCountry; without: the composer 2.1 source line",
               "scenario": {x: y for x, y in s.items() if x != "id"},
               "line_with": {x: y for x, y in hh_line(cc, Y, {"age": 45, "wages": W(cc), "selfEmployment": 0,
                                                              "pension": 0, "resident": False, "taxResident": False,
                                                              "residenceCountry": C.iso(RES)}, "ref",
                                                      {"resident": False}).items() if x != "id"}})

# ------------------------------------------------------------------ lawAsOf over two years and two entities
k = ("scenario", "lawAsOf")
if k in hits:
    n = hits[k]
    _, cc, t, ci, var, v = cases[n]
    w = W(cc)
    yrs = [y for y in (Y - 1, Y) if y in (C.meta(cc) or {}).get("years", [])]
    refl = collections.defaultdict(list)
    for yr in yrs:
        for wk in (0, 1):
            top = {"lawAsOf": v} if wk else {}
            refl[C.meta(cc)["exe"]] += [
                hh_line(cc, yr, {"age": 45, "wages": w, "selfEmployment": 0, "pension": 0}, f"m|h|{yr}|{wk}", top),
                dict({"id": f"m|c|{yr}|{wk}", "schema": "global/2.0", "entity": "company", "year": yr,
                      "company": {"turnover": 10 * w, "profit": 2 * w}}, **top)]
    rr = C.run_batches(refl, 4)
    ld = sum(tax(rr[f"m|{e}|{yr}|1"]) - tax(rr[f"m|{e}|{yr}|0"]) for e in "hc" for yr in yrs)
    fl = filler(cc, "lawAsOf")
    base = {"country": cc, "household": {"adults": [{"age": 45, "wages": w}]},
            "entities": [{"id": "co", "kind": "company", "country": cc, "company": {"turnover": 10 * w,
                                                                                    "profit": 2 * w}}] +
            ([fl] if fl else []), "years": [{"year": yr} for yr in yrs]}
    s0, s1 = dict(base, id="m0"), dict(base, id="m1", lawAsOf=v)
    oo = {o["id"]: o for o in C.compose_all([s0, s1], Y, 4)}
    cd = sum((r["byCountry"].get(cc) or {}).get("tax", 0) for r in oo["m1"]["years"]) - \
        sum((r["byCountry"].get(cc) or {}).get("tax", 0) for r in oo["m0"]["years"])
    oth = all((r1["byCountry"].get(c) or {}).get("tax") == (r0["byCountry"].get(c) or {}).get("tax")
              for r0, r1 in zip(oo["m0"]["years"], oo["m1"]["years"]) for c in r1["byCountry"] if c != cc)
    ev.append({"key": "lawAsOf", "record": "scenario", "form": "multiYear", "country": cc, "years": yrs, "value": v,
               "line": {"delta": ld, "lines": 4 * len(yrs)}, "composed": {"delta": cd, "otherCountriesUnchanged": oth,
                                                                          "errors": oo["m1"].get("errors", [])},
               "match": ld == cd and oth, "scenario_with": {x: y for x, y in s1.items() if x != "id"},
               "note": "one scenario-level lawAsOf reaches the household and the company line of each year"})

# ------------------------------------------------------------------ a record of the second adult of a split household
k = ("disposals[]", "acquisitionDate")
if k in hits:
    n = hits[k]
    _, cc, t, ci, var, v = cases[n]
    w, wu = W(cc), W("UK")
    rec = {"kind": var, "proceeds": 2 * w, "cost": w, "person": 1}
    a2 = {"age": 44, "wages": w, "selfEmployment": 0, "pension": 0}
    refl = collections.defaultdict(list)
    for wk in (0, 1):
        r = dict(rec, person=0, **({"acquisitionDate": v} if wk else {}))
        refl[C.meta(cc)["exe"]].append(dict(hh_line(cc, Y, dict(a2), f"p|{wk}"), disposals=[r]))
    rr = C.run_batches(refl, 4)
    ld = tax(rr["p|1"]) - tax(rr["p|0"])
    sp = []
    for wk in (0, 1):
        sp.append({"id": f"p{wk}", "country": "UK", "year": Y,
                   "household": {"adults": [{"age": 45, "wages": wu, "residence": "GB"},
                                            {"age": 44, "wages": w, "residence": C.iso(cc)}],
                                 "married": True, "disposals": [dict(rec, **({"acquisitionDate": v} if wk else {}))]}})
    oo = {o["id"]: o for o in C.compose_all(sp, Y, 4)}
    os.environ["COVER_PASS_OFF"] = "split"
    ol = {o["id"]: o for o in C.compose_all(sp, Y, 4)}
    os.environ.pop("COVER_PASS_OFF")
    g = lambda o, c: (o["byCountry"].get(c) or {}).get("tax", 0)
    cd = g(oo["p1"], cc) - g(oo["p0"], cc)
    ev.append({"key": "acquisitionDate", "record": "disposals[]", "form": "splitHousehold", "country": cc,
               "year": Y, "value": v, "line": {"tax": [tax(rr["p|0"]), tax(rr["p|1"])], "delta": ld},
               "composed": {"delta": cd, "residenceOfAdult1": "UK", "adult1Unchanged": g(oo["p1"], "UK") ==
                            g(oo["p0"], "UK"), "errors": oo["p1"].get("errors", []),
                            "composer2.1": {"deltaAdult2Line": g(ol["p1"], cc) - g(ol["p0"], cc),
                                            "deltaAdult1Line": g(ol["p1"], "UK") - g(ol["p0"], "UK")}},
               "match": ld == cd and g(oo["p1"], "UK") == g(oo["p0"], "UK"),
               "scenario_with": {x: y for x, y in sp[1].items() if x != "id"},
               "note": "adults resident in two countries: the second adult's record (person 1) reaches that adult's "
                       "line (as person 0); composer 2.1 left it on the first adult's line"})

with open(OUT, "w") as fo:
    for e in ev:
        fo.write(json.dumps(e, ensure_ascii=False) + "\n")
c = collections.Counter((e.get("form"), e.get("match")) for e in ev)
print(dict(c), file=sys.stderr)
for e in ev:
    print(e["record"], e["key"], e.get("form"), e.get("country"), e.get("value"), (e.get("line") or {}).get("delta"),
          (e.get("composed") or {}).get("delta"), e.get("match"), file=sys.stderr)
