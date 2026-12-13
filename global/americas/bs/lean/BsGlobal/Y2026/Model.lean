import BsGlobal.Model
import BsGlobal.Y2026.Social
import BsGlobal.Y2026.Consumption
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# BS: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: y2026/research/bs.json. Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/bs_cfg.json`.

| 2025 family | 2026 |
|---|---|
| all | unknown (C; 4100 and 6000 changes B in research: builder_query) | |
-/

namespace BsGlobal.Y2026
open TaxKernel TaxKernel.Global


open AmerCommon in
/-- BS 0 (builder Z3): the 2025 withStack family rebuilt on the 2026 PIT (PATTERN 2): charge = the 2026 income tax with the stacked income less without it. -/
def capF26 : Family :=
  stackFamily (fun args c => jsonIncomeTax ((k26.computeWith args c).toJson))
    "1.x model income tax on household interest, dividends, rentalIncome, capitalGains (stackedTax); 2026: no personal income tax in the Bahamas: the 2026 budget introduces none (research bs 0, reviewer R9, B); the stacked tax follows the 2026 PIT line (builder Z3)"

set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "Value Added Tax" =>
    .replace BsGlobal.Y2026.Consumption.families
  | "Withholding on payments abroad (none levied)" =>
    .same "Complete list of 2026 measures (reviewer R9): Budget Communication FY2026/27 \"Key Revenue Measures\" and its revenue review: VAT removed from unprepared and uncooked grocery food from 1.4.2026 (VAT Act amended); FY2026/27: zero-rating for first-time homeowners extended to multi-unit buildings; duty cuts (chair lifts 45 % to 0, wigs and human hair, household plastics, paper goods, sanitary products) an (research bs 4, reviewer R9, B; builder B14: class (d) resolved by hand: the Budget Communication FY2026/27 list of measures names no income tax, payroll tax, excise, stamp duty or inheritance measure)"
  | "2200 National Insurance employer" =>
    .replace [BsGlobal.Y2026.sscF26]
  | "2300 Self-employed National Insurance (reviewer G3)" => .replace [BsGlobal.Y2026.seF26]
  | "1100 capital income and gains stacked on the 1.x model" => .replace [capF26]
  | "5200 Business licence tax" =>
    .same "Business Licence Act, 2023 Second Schedule Part I unchanged for 2026; the Business Licence (Amendment) Act, 2025 adds a credit for DMTT payers only (PwC The Bahamas, reviewed 21 July 2026) (tab corprate)"
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun args c => (BsGlobal.Y2026.k26.computeWith args c).toJson) BsGlobal.Y2026.pitEvidence26,
    families := familyYear,
    absent := [{ oecd := .estate, why := "Complete list of 2026 measures (reviewer R9): Budget Communication FY2026/27 \"Key Revenue Measures\" and its revenue review: VAT removed from unprepared and uncooked grocery food from 1.4.2026 (VAT Act amended); FY2026/27: zero-rating for first-time homeowners extended to multi-unit buildings; duty cuts (research bs 14, reviewer R9, B; builder B14: class (d) resolved by hand: the Budget Communication FY2026/27 list of measures names no income tax, payroll tax, excise, stamp duty or inheritance measure)" }, { oecd := .wealth, why := "Complete list of 2026 measures (reviewer R9): Budget Communication FY2026/27 \"Key Revenue Measures\" and its revenue review: VAT removed from unprepared and uncooked grocery food from 1.4.2026 (VAT Act amended); FY2026/27: zero-rating for first-time homeowners extended to multi-unit buildings; duty cuts (research bs 15, reviewer R9, B; builder B14: class (d) resolved by hand: the Budget Communication FY2026/27 list of measures names no income tax, payroll tax, excise, stamp duty or inheritance measure)" }],
    notes := ["BS 2026: kernel 2.10.0 dated model; family statuses in BsGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => BsGlobal.Y2026.seNotes26 g ++ [] ++ (BsGlobal.Y2026.Consumption.unsupported26 g) ++ (BsGlobal.Y2026.notes26 g ++ BsGlobal.Corporate.unsupported args g ++ BsGlobal.Capital.unsupported args g ++ BsGlobal.Transfers.unsupported args g) }

/-- Real property tax on an owner-occupied home (3 Dec 2026). Real Property Tax Act (Ch. 375) s. 3 (2) (a), as it
stands after the amending Acts posted by the Department of Inland Revenue (inlandrevenue.finance.gov.bs, read
3 Dec 2026): Act No. 22 of 2022 s. 3 («two hundred and fifty» replaced by «three hundred»), the 2015 amendment
(«three quarters» replaced by «five-eighths»), Act No. 14 of 2023 s. 2 and Act No. 43 of 2025 s. 3: owner-occupied
property, other than the part exempt under s. 42: «upon that part of the market value which exceeds three hundred
thousand dollars but does not exceed five hundred thousand dollars ... five-eighths of one per centum per annum»;
above five hundred thousand dollars one per centum; «Provided that where the property has been occupied and resided
in by the owner for a period not less than one hundred and eighty-three days in the year, the maximum annual tax
shall not exceed one hundred and fifty thousand dollars». The Department's own table gives the same: first $300,000
exempt, next $200,000 0.625 %, balance 1 %. The 2013 amending Act and the consolidated chapter after 2010 were not
readable; the text is assembled from the amending Acts. Applied to a `home` (taken as occupied by the owner for 183
days or more) on its `assessed` value, else its market value. Other residential, vacant and commercial property
(s. 3 (2) (b) onwards) is not computed and is listed. -/
def bsRpt (v : Int) : Int :=
  let sl (lo hi : Int) : Int := max 0 (min v hi - lo)
  min 150000 (divR .down (625 * sl 300000 500000 + 1000 * max 0 (v - 500000)) 100000)

def realPropertyTax26 : Family :=
  { name := "4100 Real property tax (owner-occupied)", covers := [.propertyRecurrent],
    run := fun _ g _ =>
      if g.entity == .company then [] else
      g.assets.zipIdx.filterMap fun (a, i) =>
        if a.kind != .home then none else
        let due := bsRpt a.statutoryValue
        if due ≤ 0 then none else
        some (flatCharge .propertyRecurrent "Real property tax, owner-occupied property" due (event := s!"asset {i + 1}") (base := a.statutoryValue)
          (statute := "Real Property Tax Act (Ch. 375) s. 3 (2) (a) as amended to Act No. 43 of 2025: first $300,000 exempt, 0.625 % to $500,000, 1 % above, at most $150,000")) }

/-- Value added tax on a conveyance of real property (3 Dec 2026). Value Added Tax Act (reprint of 1 July 2024,
with Acts No. 3 and No. 45 of 2025, read 3 Dec 2026) s. 4 (1) (c): the tax is chargeable on every «supply of real
property made to any person»; Third Schedule, a conveyance to a Bahamian individual: 2.5 % where the value does
not exceed $100,000; 4 % to $300,000; 6 % to $500,000; 8 % to $700,000; 9 % to $1,000,000; 10 % above, on the whole
value; First Schedule (zero rate): «an acquisition of a dwelling for the first time by a citizen of The Bahamas
where the value does not exceed $300,000»; item (3): a citizen's first home above $300,000 to $500,000, 4 %. Other
acquirers pay the standard 10 %. S. 5 (1) (d): liability «in the
case of a supply of real property, falls jointly and severally on the supplier and the recipient of the supply»:
the Act fixes no split between them. This model books on the purchaser the share given in the purchase's
`bsVatBuyerSharePercent`, and half where none is given (an assumption of the model, not a rule of the Act).
`firstHome` marks the first dwelling of a citizen; `nonResident` an acquirer who is not Bahamian. -/
def bsPurchaseJson (g : CanonGlobal) (i : Nat) : Lean.Json := (TaxKernel.K.«purchases».arr g.raw).toList.getD i Lean.Json.null

def bsConveyanceVat (v : Int) (bahamian first : Bool) : Int :=
  if !bahamian then divR .down (10 * v) 100 else
  if first && v ≤ 300000 then 0 else
  -- Third Schedule item (3) (reprint 4.11.2024, unchanged by Acts No. 3 and No. 45 of 2025): «Acquisition of a first
  -- home by a citizen of The Bahamas 4% where the value exceeds $300,000 but does not exceed $500,000» (A13 law fix,
  -- 12 Dec 2026; before: the item (2) 6 % band)
  if first && v ≤ 500000 then divR .down (400 * v) 10000 else
  let bp : Int := if v ≤ 100000 then 250 else if v ≤ 300000 then 400 else if v ≤ 500000 then 600
    else if v ≤ 700000 then 800 else if v ≤ 1000000 then 900 else 1000
  divR .down (bp * v) 10000

def conveyanceVat26 : Family :=
  { name := "4400 Value added tax on a conveyance of real property (purchaser's share)", covers := [.transactions],
    run := fun _ g _ =>
      if g.entity == .company then [] else
      g.purchases.zipIdx.filterMap fun (p, i) =>
        if !p.kind.isRealEstate then none else
        let v := max p.price p.assessed
        let sh := TaxKernel.K.«bsVatBuyerSharePercent».int (bsPurchaseJson g i) (-1)
        let share : Int := if sh < 0 || sh > 100 then 50 else sh
        let due := divR .down (share * bsConveyanceVat v (!p.nonResident) (p.kind == .home && p.firstHome)) 100
        if due ≤ 0 then none else
        some (flatCharge .transactions "Value added tax on a conveyance of real property, purchaser's share" due (event := s!"purchase {i + 1}") (base := v)
          (statute := "Value Added Tax Act s. 4 (1) (c), s. 5 (1) (d) (joint and several liability; half booked on the purchaser unless a share is given), Third Schedule: 2.5 % to 10 % by value band; first dwelling of a citizen to $300,000 zero-rated")) }

def bsPropertyNotes26 (g : CanonGlobal) : List String :=
  if g.entity != .company && g.assets.any (fun a => a.kind.isRealEstate && a.kind != .home) then
    ["4100 Real property tax: property other than the owner-occupied home (Real Property Tax Act s. 3 (2) (b) onwards) is not computed"] else []

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard bsRpt 500000 == 1250
#guard bsRpt 1000000 == 6250
#guard bsConveyanceVat 400000 true false == 24000
#guard bsConveyanceVat 250000 true true == 0

-- provenance: statute (Real Property Tax Act s. 3 (2) (a): first $300,000 exempt, 0.625 % to $500,000, 1 % above, cap $150,000; VAT Act Third Schedule items (2), (3), (3A), First Schedule (d))
-- bsRpt 437913: 137913*625/100000 = 861.95 -> 861; 1234567: (200000*625 + 734567*1000)/100000 = 8595.67 -> 8595
-- bsRpt 30000000: (125000000 + 29500000*1000)/100000 = 296250 -> cap 150000; 300000 and 300001: 0
#guard bsRpt 437913 == 861
#guard bsRpt 1234567 == 8595
#guard bsRpt 30000000 == 150000
#guard bsRpt 300000 == 0 && bsRpt 300001 == 0
-- Bahamian, not first home: 87654*2.5 % = 2191.35 -> 2191; 100000 -> 2500; 287654*4 % = 11506.16 -> 11506; 487654*6 % = 29259.24 -> 29259;
-- 687654*8 % = 55012.32 -> 55012; 987654*9 % = 88888.86 -> 88888; 1234567*10 % = 123456.7 -> 123456
#guard bsConveyanceVat 87654 true false == 2191
#guard bsConveyanceVat 100000 true false == 2500
#guard bsConveyanceVat 287654 true false == 11506
#guard bsConveyanceVat 487654 true false == 29259
#guard bsConveyanceVat 687654 true false == 55012
#guard bsConveyanceVat 987654 true false == 88888
#guard bsConveyanceVat 1234567 true false == 123456
-- first home: 287654 -> 0 (zero-rated); 487654*4 % = 19506.16 -> 19506; 587654*8 % = 47012.32 -> 47012; foreign: 287654*10 % = 28765.4 -> 28765
#guard bsConveyanceVat 287654 true true == 0
#guard bsConveyanceVat 487654 true true == 19506
#guard bsConveyanceVat 587654 true true == 47012
#guard bsConveyanceVat 287654 false false == 28765
-- provenance: independent (model rule: half booked on the purchaser when no share is given; VAT Act s. 5 (1) (d) joint and several)
-- 487654 home, Bahamian: 29259*50/100 = 14629.5 -> 14629; share 100 %: 29259; 0 %: no charge
#guard (conveyanceVat26.run [] { id := "t", household := { id := "t" }, purchases := [{ kind := .home, price := 487654 }] } []).map (·.due) == [14629]
#guard (conveyanceVat26.run [] { id := "t", household := { id := "t" }, purchases := [{ kind := .home, price := 487654 }], raw := Lean.Json.mkObj [("purchases", Lean.Json.arr #[Lean.Json.mkObj [("bsVatBuyerSharePercent", (100 : Int))]])] } []).map (·.due) == [29259]
#guard (conveyanceVat26.run [] { id := "t", household := { id := "t" }, purchases := [{ kind := .home, price := 487654 }], raw := Lean.Json.mkObj [("purchases", Lean.Json.arr #[Lean.Json.mkObj [("bsVatBuyerSharePercent", (101 : Int))]])] } []).map (·.due) == [14629]
#guard (conveyanceVat26.run [] { id := "t", household := { id := "t" }, purchases := [{ kind := .home, price := 487654 }], raw := Lean.Json.mkObj [("purchases", Lean.Json.arr #[Lean.Json.mkObj [("bsVatBuyerSharePercent", (37 : Int))]])] } []).map (·.due) == [10825]

def model : GlobalModel :=
  { BsGlobal.model.forYear plan with
    families := (BsGlobal.model.forYear plan).families ++ [realPropertyTax26, conveyanceVat26],
    unsupported := fun args g => (BsGlobal.model.forYear plan).unsupported args g ++ bsPropertyNotes26 g }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (BsGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard ((BsGlobal.model.families.filter (·.name == "1100 capital income and gains stacked on the 1.x model")).map (·.name)) == [capF26.name]
#guard model.year == 2026

end BsGlobal.Y2026

namespace BsGlobal
open TaxKernel TaxKernel.Global

/-- BS with its tax years: 2025 (the released model, unchanged) and 2026. -/
def dated : DatedModel := { base := model, years := [Y2026.model] }
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)

theorem dated_base : dated.base = model := rfl

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- For every 2025 line the dated exe prints the 2025 model's line, byte for byte. -/
theorem dated_line_2025 (args : List String) (line : String) (h : Line2025 line) :
    yearsLine dated.base dated.forYear args none line = globalLineV29 model args line :=
  DatedModel.line_2025 dated args line h

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard modelledYears dated.forYear == [2025, 2026]

end BsGlobal
