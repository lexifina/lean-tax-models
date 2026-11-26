import json, os, copy
H = os.path.expanduser("global")
LA = 'strField g.raw "lawAsOf" (strField g.household.raw "lawAsOf" (strField (g.raw.getObjValD "company") "lawAsOf" "9999-12-31"))'
DOC = '/-- concept `lawAsOf` (CXX): the date whose law applies, read on the line, the household or the company (absent: the law of the tax year) -/\n'
HELP = DOC + 'def lawAsOf (g : CanonGlobal) : String :=\n  ' + LA + '\ndef lawBeforeD (g : CanonGlobal) (d : String) : Bool := decide (lawAsOf g < d)\n'
REC = ('/-- a record carries the line\'s `lawAsOf` (only when the line gives one) -/\n'
       'def withLaw (g : CanonGlobal) (r : Json) : Json :=\n'
       '  if lawAsOf g == "9999-12-31" then r else match r with | .obj _ => r.setObjVal! "lawAsOf" (Json.str (lawAsOf g)) | _ => r\n'
       'def recBefore (r : Json) (x : String) : Bool := decide (strField r "lawAsOf" "9999-12-31" < x)\n')
S = {}
S["ca"] = ("americas/ca", [("CaGlobal/Cover.lean", [
  ('def disposalsJ (g : CanonGlobal) : List Json := arr (g.raw.getObjValD "disposals")',
   HELP + REC + 'def disposalsJ (g : CanonGlobal) : List Json := (arr (g.raw.getObjValD "disposals")).map (withLaw g)'),
  ('&& !boolField d "dfaRuleBefore2013"', '&& !(boolField d "dfaRuleBefore2013" || recBefore d "2013-03-21")'),
  ('|| boolField d "fundSwitchRuleBefore2017")', '|| boolField d "fundSwitchRuleBefore2017" || recBefore d "2017-01-01")'),
  ('!boolField d "straddleRuleBefore2017"', '!(boolField d "straddleRuleBefore2017" || recBefore d "2017-03-22")'),
  ('|| boolField c "sbdRulesBefore2016" then', '|| boolField c "sbdRulesBefore2016" || lawBeforeD g "2016-03-22" then'),
  ('if boolField c "tenEightRuleBefore2014" then', 'if boolField c "tenEightRuleBefore2014" || lawBeforeD g "2014-01-01" then'),
  ('let old := boolField c "dividendRulesBefore2019"', 'let old := boolField c "dividendRulesBefore2019" || lawBeforeD g "2019-05-01"'),
  ('(boolField icd "markToMarket" && y ≥ 2024)', '(boolField icd "markToMarket" && y ≥ 2024 && !lawBeforeD g "2024-01-01")'),
  ('!boolField p "couponRuleBefore2022"', '!(boolField p "couponRuleBefore2022" || lawBeforeD g "2022-04-07")'),
])])
S["br"] = ("americas/br", [("BrGlobal/Cover.lean", [
  ('/-- Lei 12.973/2014 arts. 20, 22, 25:', HELP + '/-- Lei 12.973/2014 arts. 20, 22, 25:'),
  ('if !boolField (co g) "goodwillRuleBefore2015" &&', 'if !(boolField (co g) "goodwillRuleBefore2015" || lawBeforeD g "2015-01-01") &&'),
])])
S["de"] = ("europe/de", [("DeGlobal/Cover.lean", [
  ('/-! ## Kapitalertragsteuer credit for a company -/', HELP + '/-! ## Kapitalertragsteuer credit for a company -/'),
  ('if certOnly && flag j "pre2012CumExRule" then', 'if certOnly && (flag j "pre2012CumExRule" || lawBeforeD g "2012-01-01") then'),
  ('let fails := !flag j "pre2016CumCumRule" &&', 'let fails := !(flag j "pre2016CumCumRule" || lawBeforeD g "2016-01-01") &&'),
])])
S["hu"] = ("europe/hu", [("HuGlobal/Cover.lean", [
  ('def coverF (m : GlobalModel) : Family :=', HELP + 'def coverF (m : GlobalModel) : Family :='),
  ('let old := boolField a "kataRulesBefore2022"', 'let old := boolField a "kataRulesBefore2022" || lawBeforeD g "2022-09-01"'),
])])
S["ie"] = ("europe/ie", [("IeGlobal/Cover.lean", [
  ('def s291A (g : CanonGlobal) : Int :=', HELP + 'def s291A (g : CanonGlobal) : Int :='),
  ('if flag j "pre2017IntangibleCap" then', 'if flag j "pre2017IntangibleCap" || lawBeforeD g "2017-10-11" then'),
])])
S["nl"] = ("europe/nl", [("NlGlobal/Cover.lean", [
  ('/-! ## Ontslagvergoeding naar eigen vennootschap (stamrecht) -/', HELP + '/-! ## Ontslagvergoeding naar eigen vennootschap (stamrecht) -/'),
  ('&& !flag a "pre2014StamrechtRule")', '&& !(flag a "pre2014StamrechtRule" || lawBeforeD g "2014-04-01"))'),
  ('|| flag j "pre2022InformalCapitalRule" then', '|| flag j "pre2022InformalCapitalRule" || lawBeforeD g "2022-01-01" then'),
])])
S["pl"] = ("europe/pl", [("PlGlobal/Cover.lean", [
  ('def wrapFam (f : Family) : Family :=', HELP + 'def wrapFam (f : Family) : Family :='),
  ('boolField (co g) "skaRulesBefore2014"))', '(boolField (co g) "skaRulesBefore2014" || lawBeforeD g "2014-01-01")))'),
])])
S["uk"] = ("europe/uk", [("UkGlobal/Cover2.lean", [
  ('def purchasesX (g : CanonGlobal) : List (Purchase × Json) :=\n  let rs := rawList g "purchases"\n  g.purchases.zipIdx.map (fun (p, i) => (p, rs.getD i Json.null))',
   HELP + REC + 'def purchasesX (g : CanonGlobal) : List (Purchase × Json) :=\n  let rs := rawList g "purchases"\n  g.purchases.zipIdx.map (fun (p, i) => (p, withLaw g (rs.getD i Json.null)))'),
  ('&& !flag r "pre2013SubSaleRule" then', '&& !(flag r "pre2013SubSaleRule" || recBefore r "2013-07-17") then'),
  ('&& flag r "pre2024MultipleDwellingsRule" &&', '&& (flag r "pre2024MultipleDwellingsRule" || recBefore r "2024-06-01") &&'),
  ('(flag r "cancellationScheme" && flag r "pre2015CancellationRule")', '(flag r "cancellationScheme" && (flag r "pre2015CancellationRule" || recBefore r "2015-03-04"))'),
  ('let lineDate := if has g.raw "lawDate" then', 'let lineDate := if lawAsOf g != "9999-12-31" then lawAsOf g else if has g.raw "lawDate" then'),
  ('def lvcr (r : Json) : Bool := flag r "pre2021LowValueConsignmentRule" && num r "amount" ≤ 15',
   'def lvcr (r : Json) : Bool := (flag r "pre2021LowValueConsignmentRule" || (recBefore r "2021-01-01" && flag r "imported")) && num r "amount" ≤ 15'),
  ('(arr g.raw "consumption").any (fun r => lvcr r ||', '(arr g.raw "consumption").any (fun r => lvcr (withLaw g r) ||'),
  ('!lvcr (rs.getD i Json.null)', '!lvcr (withLaw g (rs.getD i Json.null))'),
])])
S["us"] = ("americas/us", [("Compare/Extra.lean", [
  ('  if s.startsWith "pre-" then ((s.drop 4).toString.toNat?).getD 0 else 0',
   '  if s.startsWith "pre-" then ((s.drop 4).toString.toNat?).getD 0 else\n'
   '  -- concept `lawAsOf` (CXX): the law of that date; rules changed in a later year apply as before the change\n'
   '  let d := gs j "lawAsOf"\n'
   '  if d.length < 10 then 0 else (((d.take 4).toString.toNat?).map (· + 1)).getD 0'),
 ]), ("UsGlobal/States.lean", [
  ('let caBase := if boolField h "ingRulesBefore2023" then', 'let caBase := if boolField h "ingRulesBefore2023" || decide (strField g.raw "lawAsOf" (strField h "lawAsOf" "9999-12-31") < "2023-01-01") then'),
])])
for cc, (r, files) in S.items():
    spec = {"root": f"{H}/{r}/lean", "edits": [{"file": f, "replace": [list(x) for x in reps]} for f, reps in files]}
    json.dump(spec, open(f"specs/law_{cc}.json", "w"), ensure_ascii=False)
EV = {
 "ca": ("2013-06-30", {"entity": "company", "company": {"turnover": 5000000, "profit": 1000000, "tenEightPolicyInterest": 200000}}, {"company": {"tenEightRuleBefore2014": True}}),
 "br": ("2014-06-30", {"entity": "company", "company": {"turnover": 50000000, "profit": 10000000, "mergerGoodwill": {"amount": 6000000, "months": 12, "relatedParties": True}}}, {"company": {"goodwillRuleBefore2015": True}}),
 "de": ("2015-06-30", {"entity": "company", "company": {"turnover": 2000000, "profit": 500000, "dividendsReceived": 100000, "kapEStWithheld": 26375, "holdingDaysAroundDividend": 10, "minValueRiskBp": 5000}}, {"company": {"pre2016CumCumRule": True}}),
 "hu": ("2022-06-30", {"household": {"adults": [{"age": 40, "wages": 0, "kataRevenue": 10000000, "kataBusinessClients": True}]}}, {"adult": {"kataRulesBefore2022": True}}),
 "ie": ("2017-06-30", {"entity": "company", "company": {"turnover": 5000000, "profit": 1000000, "specifiedIntangibleAllowance": 1000000, "relevantTradeIncome": 1000000}}, {"company": {"pre2017IntangibleCap": True}}),
 "nl": ("2013-06-30", {"household": {"adults": [{"age": 55, "wages": 80000, "severanceToOwnCompany": 100000}]}}, {"adult": {"pre2014StamrechtRule": True}}),
 "pl": ("2013-06-30", {"entity": "company", "entityKind": "ska", "company": {"turnover": 10000000, "profit": 2000000}}, {"company": {"skaRulesBefore2014": True}}),
 "uk": ("2013-01-01", {"household": {"adults": [{"age": 45, "wages": 90000}]}, "purchases": [{"kind": "home", "price": 500000, "largestSchemeConsideration": 800000}]}, {"purchase": {"pre2013SubSaleRule": True}}),
 "us": ("2022-06-30", {"household": {"adults": [{"age": 50, "wages": 100000}], "usState": "CA", "ingTrustIncome": 1000000}}, {"household": {"ingRulesBefore2023": True}}),
}
for cc, (d, l, alias) in EV.items():
    with open(f"specs/law_{cc}.extra.jsonl", "w") as f:
        for y in (2025, 2026):
            a = dict(copy.deepcopy(l), id=f"{cc}-law-concept-{y}", year=y, lawAsOf=d, cxx="concept")
            f.write(json.dumps(a) + "\n")
            b = dict(copy.deepcopy(l), id=f"{cc}-law-flag-{y}", year=y, cxx="concept")
            if "company" in alias: b["company"].update(alias["company"])
            if "adult" in alias: b["household"]["adults"][0].update(alias["adult"])
            if "household" in alias: b["household"].update(alias["household"])
            if "purchase" in alias: b["purchases"][0].update(alias["purchase"])
            b["id"] = f"{cc}-law-flag-{y}"
            b["cxx"] = "alias"
            f.write(json.dumps(b) + "\n")
print("ok")
