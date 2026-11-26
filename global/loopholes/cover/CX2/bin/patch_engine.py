#!/usr/bin/env python3
"""CX2: extend the CXE concept engine (engine.lean + gen.py mirror) with backward-compatible fields and two rules.
All new fields default to the old behaviour; a line without the new keys computes exactly as before."""
import os, sys
CXE = os.path.expanduser("global/loopholes/cover/CXE")


def rep(src, old, new, path):
    if src.count(old) != 1:
        sys.exit(f"{path}: pattern found {src.count(old)} times: {old[:80]!r}")
    return src.replace(old, new)


p = f"{CXE}/bin/engine.lean"
s = open(p, encoding="utf-8").read()
if "qualifyingEquity" in s:
    sys.exit("engine already patched")
s = rep(s, '''   "turnoverRegime", "distributedBp", "patronageRefunds", "shareholderLoans", "shareholderLoanRateBp",
   "charitableDonations"]''', '''   "turnoverRegime", "distributedBp", "patronageRefunds", "shareholderLoans", "shareholderLoanRateBp",
   "charitableDonations", "qualifyingEquity", "associatedCompanies"]''', p)
s = rep(s, '''structure Part where
  tiers : List (Int × Int × Int × Int)
  statute : String''', '''structure Part where
  tiers : List (Int × Int × Int × Int)
  /-- tiers for shares admitted to trading on a regulated market (`participationListed` true) and for other shares
  (`participationListed` false); empty: `tiers`. Without `participationListed`, `tiers` applies. -/
  listedTiers : List (Int × Int × Int × Int) := []
  unlistedTiers : List (Int × Int × Int × Int) := []
  statute : String''', p)
s = rep(s, '''structure Reit where
  minDistBp : Int
  exempt : Bool := true
  statute : String''', '''structure Reit where
  minDistBp : Int
  exempt : Bool := true
  /-- the regime is not available when the company holds immovable property located in the country
  (`domesticPropertyHeld` above 0) -/
  noDomesticProperty : Bool := false
  statute : String''', p)
s = rep(s, '''  creditEither : Bool := true
  tax : String := "credit for donations"
  statute : String
''', '''  creditEither : Bool := true
  /-- deduction only for donations above this share of the income before them (-1: none) -/
  floorProfitBp : Int := -1
  /-- credit by tiers of the donations retained (upper bound or -1, bp); empty: `creditBp` on all -/
  creditTiers : List (Int × Int) := []
  /-- donations retained for the credit: at most this share of turnover or this amount, the higher (-1: none) -/
  creditBaseCapTurnoverBp : Int := -1
  creditBaseCapAbs : Int := -1
  tax : String := "credit for donations"
  statute : String
/-- notional interest deduction: `rateBp` of the qualifying equity (`qualifyingEquity`), at most `capProfitBp` of the
income before it and `capAbs` -/
structure Nid where
  rateBp : Int
  capProfitBp : Int := -1
  capAbs : Int := -1
  statute : String
/-- profit bands whose limits are shared with associated companies: marginal rates by bands (upper bound or -1, bp);
with n associated companies (`associatedCompanies`) each limit is divided by n + 1, and the difference is booked -/
structure Shared where
  bands : List (Int × Int)
  tax : String := "profit limits shared with associated companies"
  statute : String
''', p)
s = rep(s, '''  don : Option Don := none
''', '''  don : Option Don := none
  nid : Option Nid := none
  assoc : Option Shared := none
''', p)
s = rep(s, '''def partBp (r : Part) (co : Json) : Int :=
  r.tiers.foldl''', '''def tiersFor (r : Part) (co : Json) : List (Int × Int × Int × Int) :=
  if has co "participationListed" then
    (if boolField co "participationListed" then (if r.listedTiers.isEmpty then r.tiers else r.listedTiers)
     else (if r.unlistedTiers.isEmpty then r.tiers else r.unlistedTiers))
  else r.tiers

def partBp (r : Part) (co : Json) : Int :=
  (tiersFor r co).foldl''', p)
s = rep(s, '''  let allowed := match capOf r.either cs with | some c => min d c | none => d
  (allowed, d - allowed, bpOf allowed r.extraBp)''', '''  let allowed0 := match capOf r.either cs with | some c => min d c | none => d
  let allowed := if r.floorProfitBp < 0 then allowed0 else pos (allowed0 - bpOf inc r.floorProfitBp)
  (allowed, d - allowed, bpOf allowed r.extraBp)''', p)
s = rep(s, '''  let e1 := eDiv + eGain + eIp + eTon + eRd + eCoop + eDon''', '''  let eNid := match p.nid with
    | some r => if has co "qualifyingEquity" then
        let n0 := bpOf (pos (num co "qualifyingEquity")) r.rateBp
        let n1 := if r.capProfitBp < 0 then n0 else min n0 (bpOf (pos base0) r.capProfitBp)
        if r.capAbs < 0 then n1 else min n1 r.capAbs
      else 0
    | none => 0
  let e1 := eDiv + eGain + eIp + eTon + eRd + eCoop + eDon + eNid''', p)
s = rep(s, '''    | some r => if has co "distributedBp" && kindIs g "reit" && decide (r.minDistBp ≤ num co "distributedBp") then''',
        '''    | some r => if has co "distributedBp" && kindIs g "reit" && decide (r.minDistBp ≤ num co "distributedBp")
        && !(r.noDomesticProperty && decide (0 < num co "domesticPropertyHeld")) then''', p)
s = rep(s, '''        let b1 := if r.creditBaseCapProfitBp < 0 then d else min d (bpOf inc r.creditBaseCapProfitBp)
        let c0 := bpOf b1 r.creditBp''', '''        let b0 := if r.creditBaseCapProfitBp < 0 then d else min d (bpOf inc r.creditBaseCapProfitBp)
        let b1 := match capOf true [if r.creditBaseCapTurnoverBp < 0 then -1 else bpOf (pos (num co "turnover")) r.creditBaseCapTurnoverBp,
            r.creditBaseCapAbs] with | some m => min b0 m | none => b0
        let c0 := if r.creditTiers.isEmpty then bpOf b1 r.creditBp else tiers r.creditTiers b1''', p)
s = rep(s, '''  rdC ++ donC ++ tC ++ lC''', '''  let sC := match p.assoc with
    | some r => if has co "associatedCompanies" && decide (0 < num co "associatedCompanies") then
        let k := 1 + num co "associatedCompanies"
        let b := pos base0
        let d := tiers (r.bands.map (fun (q : Int × Int) => (if q.1 < 0 then q.1 else q.1 / k, q.2))) b - tiers r.bands b
        if d == 0 then [] else [flatCharge .cit r.tax d (statute := r.statute) (base := b)]
      else []
    | none => []
  rdC ++ donC ++ tC ++ lC ++ sC''', p)
open(p, "w", encoding="utf-8").write(s)

g = f"{CXE}/bin/gen.py"
s = open(g, encoding="utf-8").read()
s = rep(s, '''RULES = ["div", "gain", "ip", "ton", "grp", "hol", "rd", "ring", "turn", "reit", "coop", "loan", "don"]''',
        '''RULES = ["div", "gain", "ip", "ton", "grp", "hol", "rd", "ring", "turn", "reit", "coop", "loan", "don", "nid", "assoc"]''', g)
s = rep(s, '''"coop": "cooperative refunds", "loan": "loans to shareholders", "don": "donations"}''',
        '''"coop": "cooperative refunds", "loan": "loans to shareholders", "don": "donations",
         "nid": "notional interest deduction", "assoc": "profit limits shared with associated companies"}''', g)
s = rep(s, '''def part_bp(r, co):
    best = 0
    for (st, cost, days, bp) in r["tiers"]:''', '''def tiers_for(r, co):
    if has(co, "participationListed"):
        if co.get("participationListed") is True:
            return r.get("listedTiers") or r["tiers"]
        return r.get("unlistedTiers") or r["tiers"]
    return r["tiers"]


def part_bp(r, co):
    best = 0
    for (st, cost, days, bp) in tiers_for(r, co):''', g)
s = rep(s, '''    allowed = d if c is None else min(d, c)
    return allowed, d - allowed, bpof(allowed, r.get("extraBp", 0))''', '''    allowed = d if c is None else min(d, c)
    if r.get("floorProfitBp", -1) >= 0:
        allowed = pos(allowed - bpof(inc, r["floorProfitBp"]))
    return allowed, d - allowed, bpof(allowed, r.get("extraBp", 0))''', g)
s = rep(s, '''    e1 = e_div + e_gain + e_ip + e_ton + e_rd + e_coop + e_don''', '''    e_nid = 0
    if "nid" in p and has(co, "qualifyingEquity"):
        r = p["nid"]
        e_nid = bpof(pos(num(co, "qualifyingEquity")), r["rateBp"])
        if r.get("capProfitBp", -1) >= 0:
            e_nid = min(e_nid, bpof(pos(base0), r["capProfitBp"]))
        if r.get("capAbs", -1) >= 0:
            e_nid = min(e_nid, r["capAbs"])
    e1 = e_div + e_gain + e_ip + e_ton + e_rd + e_coop + e_don + e_nid''', g)
s = rep(s, '''    if "reit" in p and has(co, "distributedBp") and kind_is(line, "reit") and p["reit"]["minDistBp"] <= num(co, "distributedBp"):''',
        '''    if "reit" in p and has(co, "distributedBp") and kind_is(line, "reit") and p["reit"]["minDistBp"] <= num(co, "distributedBp") \\
            and not (p["reit"].get("noDomesticProperty") and num(co, "domesticPropertyHeld") > 0):''', g)
s = rep(s, '''    if "don" in p:
        out.append({"company": {**base, "charitableDonations": U(1.5e5)}})
    return out''', '''    if "don" in p:
        out.append({"company": {**base, "charitableDonations": U(1.5e5)}})
    if "nid" in p:
        out.append({"company": {**base, "qualifyingEquity": U(5e6)}})
    if "reit" in p and p["reit"].get("noDomesticProperty"):
        out.append({"entityKind": "reit", "company": {**base, "distributedBp": 10000, "domesticPropertyHeld": U(1e6)}})
    for r in ("div", "gain"):
        if r in p and (p[r].get("listedTiers") or p[r].get("unlistedTiers")):
            amt = "dividendsReceived" if r == "div" else "shareGain"
            for lst in (True, False):
                out.append({"company": {**base, amt: U(3e5), "participationBp": 500, "participationHeldDays": 100, "participationListed": lst}})
    return out''', g)
open(g, "w", encoding="utf-8").write(s)
print("patched engine.lean and gen.py")
