import JmGlobal.Model
import TaxKernel.Global2
import JmGlobal.Y2026.PitLine
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Jamaica: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: `y2026/research/jm.json`. Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/jm_cfg.json`.

| 2025 family | 2026 |
|---|---|
| PIT | changed (threshold, A) | Y2026/PitLine.lean, Y2026/Pit/ |
| GCT | unchanged (B) | |
| SCT, customs, others | unknown | |

L057 (reviewer D12 2026-12-12): converted in place by `the build tools`: an arm that rewrites its own 2025 family is `.rework` (the kernel hands it the family), not a second look-up by name. This file carries hand edits made after `y2026/build/b1/mkmodel.py` wrote it, and that generator reads `results/`: it is maintained by hand from now (mkmodel.py writes the same `.rework` form).
-/

namespace JmGlobal.Y2026
open TaxKernel TaxKernel.Global


open AmerCommon in
/-- JM 0 (builder Z3): the 2025 withStack family rebuilt on the 2026 PIT (PATTERN 2): charge = the 2026 income tax with the stacked income less without it. -/
def capF26 : Family :=
  stackFamily (fun args c => jsonIncomeTax ((JmTax26.country.computeWith args c).toJson))
    "1.x model income tax on household interest, dividends, rentalIncome, capitalGains (stackedTax); 2026: Income Tax Act: threshold J$1,902,360 from 1.4.2026 (JIS, official; research jm 0, reviewer R9, B): the stacked tax follows the 2026 PIT (builder Z3)"

set_option linter.unusedVariables false in
def y26StaticRaw (j : Lean.Json) : Lean.Json :=
  match Lean.Json.parse ((j.compress.replace "\"year\":2026" "\"year\":2025").replace "\"date\":\"2026-" "\"date\":\"2025-") with
  | .ok r => r
  | .error _ => j

def y26StaticInput (g : CanonGlobal) : CanonGlobal :=
  { g with year := 2025, raw := y26StaticRaw g.raw, household := { g.household with year := 2025, raw := y26StaticRaw g.household.raw } }

def familyYear (n : String) : FamilyYear :=
  match n with
  | "General Consumption Tax" =>
    .same "GCT 15 % and tourism 10 % unchanged in 2026 (15 % tourism only from April 2027); research jm.json (B)"
  | "3000 Education Tax and HEART" =>
    .same "Education Tax and HEART contribution rates not touched. (builder B12, B)"
  | "1200 Income tax (companies)" =>
    .same "Complete list of measures (reviewer R9): Ministry Paper 17/2026 (FY2026/27, 12.2.2026) and its amendment (28.4.2026) list every revenue measure: GCT on imported digital services (Q4 FY2026/27, i.e. (research B; builder B12, hand tie)"
  | "2200 NIS and NHT (employer)" =>
    .same "Education Tax 3.5 % and HEART 3 % (3000) also unchanged. (builder B13, B)"
  | "5121 Special consumption tax (alcohol and cigarettes) (reviewer F1)" => .replace [JmGlobal.F1Excise2.family26]
  | "4400 Transfer tax on land and buildings (reviewer F2)" => .same "Reviewer R21 (NEEDS25): PwC WWTS Jamaica individual other taxes reviewed 2025 (an archived copy) and 29.9.2026 and Deloitte Highlights 2025 and 2026: transfer tax 2 % of the consideration (or market value) borne by the transferor, with a refund where it exceeds 37.5 % of the gain; stamp duty JMD 100 per document below JMD 500,000 and JMD 5,000 per document at or above it. Same in both years. Grade B. (reviewer F2)"
  | "1200 Withholding on dividends to non-residents (reviewer G2)" => .replace [JmGlobal.G2Company6.family26]
  | "2300 Self-employed NIS, NHT and education tax (reviewer G2)" => .replace [JmGlobal.G2Wages7.family26]
  | "1100 capital income and gains stacked on the 1.x model" => .replace [capF26]
  | "5123 customs import duties (JCA integrated tariff)" => .rework (fun f =>
      { f with run := fun a g p => (f.run a (y26StaticInput g) p).map fun ch =>
          { ch with statute := ch.statute ++ "; carried forward, 2026 unverified; excluded2025 family retained with2025 calendar input" } })
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun args c => pitLine26 args c.raw) "JIS (official): threshold 1,902,360 from 1. 4. 2026 (1,799,376 before): YA 2026 effective threshold 1,876,614 (A); 25 % / 30 % above 6,000,000, NIS, NHT, Education Tax at 2025 values (not re-read, C); 1.x copy JmGlobal/Y2026/Pit (build/b2/jm_patch26.py)",
    families := familyYear,
    absent := [],
    notes := ["Jamaica 2026: kernel 2.10.0 dated model; family statuses in JmGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => JmGlobal.G2Wages7.notes26 g ++ JmGlobal.G2Company6.notes26 g ++ JmGlobal.F2Property17.notes26 g ++ JmGlobal.F1Excise2.notes26 g ++ [] }

def modelPreHome : GlobalModel := JmGlobal.model.forYear plan

/-- The standard home as property facts (2 Dec 2026). The property levies of this model read the line's "property"
object. A household line without that object that holds a home (`assets[]` kind home) or buys one (`purchases[]`
kind home) is read as the same facts: the home's assessed value where given, else its market value, as the
property's market, assessed and cadastral value; use residential, owner-occupied; its region as the zone; a purchase
as a transfer of an existing dwelling with the household as buyer (`firstHome` carried). The yearly levies are
computed on the home owned, the transfer levies on the home bought. A line with a "property" object is left as it
is. -/
def homeFacts (value assessed : Int) (zone : String) (transfer : Option Purchase) : Lean.Json :=
  let v := if assessed < 0 then value else assessed
  Lean.Json.mkObj ([("marketValue", Lean.toJson value), ("assessedValue", Lean.toJson v), ("cadastralValue", Lean.toJson v),
      ("use", Lean.Json.str "residential"), ("ownerOccupied", Lean.Json.bool true)]
    ++ (if zone == "" then [] else [("zone", Lean.Json.str zone)])
    ++ (match transfer with
        | some p => [("transfers", Lean.Json.arr #[Lean.Json.mkObj [("price", Lean.toJson p.price), ("firstHome", Lean.Json.bool p.firstHome),
            ("newBuild", Lean.Json.bool false), ("role", Lean.Json.str "buyer"), ("buyerType", Lean.Json.str (if p.nonResident then "nonResident" else "individual"))]])]
        | none => []))

def withProperty (g : CanonGlobal) (o : Lean.Json) : CanonGlobal :=
  { g with raw := match g.raw with
      | .obj _ => g.raw.setObjVal! TaxKernel.K.«property».name o
      | _ => Lean.Json.mkObj [("property", o)] }

/-- (the line as the home owned, the line as the home bought); `none` when the line is not bridged. -/
def homeLines (g : CanonGlobal) : Option (Option CanonGlobal × Option CanonGlobal) :=
  if g.entity == .company || (propObj? g.raw).isSome then none else
  let own := (g.assets.find? (·.kind == .home)).map fun a => withProperty g (homeFacts a.value a.assessed a.region none)
  let buy := (g.purchases.find? (·.kind == .home)).map fun p => withProperty g (homeFacts p.price p.assessed p.region (some p))
  if own.isNone && buy.isNone then none else some (own, buy)

def homeFamilies : List String := ["4400 Transfer tax on land and buildings (reviewer F2)"]

def modelBase26 : GlobalModel :=
  { modelPreHome with
    families := modelPreHome.families.map fun f =>
      if homeFamilies.contains f.name then
        { f with run := fun a g p =>
            match homeLines g with
            | none => f.run a g p
            | some (own, buy) =>
              (match own with | some x => (f.run a x p).filter (fun ch => ch.transfer.isNone) | none => [])
              ++ (match buy with | some x => (f.run a x p).filter (fun ch => ch.transfer.isSome) | none => []) }
      else f,
    unsupported := fun args g =>
      match homeLines g with
      | none => modelPreHome.unsupported args g
      | some (own, buy) => modelPreHome.unsupported args ((buy.orElse fun _ => own).getD g) }

/-- Property tax on the unimproved value of land (2 Dec 2026). Property Tax Act s. 4: «The property tax shall be
payable by the person in possession of the property» (laws.moj.gov.jm); First Schedule as substituted by the
Property Tax (Amendment) Act, 2017 (Act No. 6 of 2017, japarliament.gov.jm, read 2 Dec 2026 through OCR), all
parishes: «On property the unimproved value of which is $400,000.00 or less: $1,000.00»; above that, $1,000.00 for
the first $400,000.00 and then by slice 0.50 % to $800,000, 0.55 % to $1,500,000, 0.60 % to $3,000,000, 0.65 % to
$4,500,000, 0.70 % to $7,000,000, 0.75 % to $12,000,000, 0.80 % to $30,000,000 and 0.90 % above. An amendment of
the Schedule after 2017 was not found; the exemptions of s. 10 were not readable. The unimproved value is the
asset's `landValue` (the valuation roll figure, land without buildings); without it nothing is booked and the line
is listed, since a home's market value is not its unimproved value. -/
def jmAssetJson (g : CanonGlobal) (i : Nat) : Lean.Json := (TaxKernel.K.«assets».arr g.raw).toList.getD i Lean.Json.null

/-- First band of the Property Tax Act First Schedule (Act No. 6 of 2017): "for the first $400,000.00 $1,000.00". -/
def jmPropertyFirstBand : Int := 400000

/-- Tax in dollars on an unimproved value. -/
def jmPropertyTax (v : Int) : Int :=
  if v ≤ jmPropertyFirstBand then 1000 else
  let sl (lo hi : Int) : Int := max 0 (min v hi - lo)
  1000 + divR .down (50 * sl jmPropertyFirstBand 800000 + 55 * sl 800000 1500000 + 60 * sl 1500000 3000000 + 65 * sl 3000000 4500000
    + 70 * sl 4500000 7000000 + 75 * sl 7000000 12000000 + 80 * sl 12000000 30000000 + 90 * max 0 (v - 30000000)) 10000

def propertyTax26 : Family :=
  { name := "4100 Property tax (unimproved value)", covers := [.propertyRecurrent],
    run := fun _ g _ =>
      g.assets.zipIdx.filterMap fun (a, i) =>
        if !a.kind.isRealEstate then none else
        let v := TaxKernel.K.«landValue».int (jmAssetJson g i)
        if v ≤ 0 then none else
        some (flatCharge .propertyRecurrent "Property tax (unimproved value of land)" (jmPropertyTax v) (event := s!"asset {i + 1}") (base := v)
          (statute := "Property Tax Act s. 4 and First Schedule (Act No. 6 of 2017): $1,000 on the first $400,000 of unimproved value, then 0.50 % to 0.90 % by slice")) }

def propertyTaxNotes26 (g : CanonGlobal) : List String :=
  let js := (TaxKernel.K.«assets».arr g.raw).toList
  if (g.assets.zipIdx.any fun (a, i) => a.kind.isRealEstate && TaxKernel.K.«landValue».int (js.getD i Lean.Json.null) ≤ 0) then
    ["4100 Property tax: a property without landValue (the unimproved value on the valuation roll) is not computed"] else []

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard jmPropertyTax 400000 == 1000
#guard jmPropertyTax 2000000 == 9850
/- Property Tax Act First Schedule as substituted by the Property Tax (Amendment) Act 2017 (No. 6), items 1-9
(law/propertytax_sched1_gl_2017.txt; law/propertytax_act6_2017_items6-9.txt, item 9: "(a) - for the first $400,000.00
$1,000.00 ... (b) for the next $400,000.00 0.50% (c) for the next $700,000.00 0.55% (d) for the next $1,500,000.00 0.60%
(e) for the next $1,500,000.00 0.65% (f) for the next $2,500,000.00 0.70% (g) for the next $5,000,000.00 0.75%
(h) for the next $18,000,000.00 0.80% for every dollar thereafter ... 0.90%"), in force 2026 (no later amendment found).
Hand arithmetic, fractions of a dollar dropped:
  bands below 30,000,000: 1,000 + 0.5% x 400,000 = 2,000 + 0.55% x 700,000 = 3,850 + 0.6% x 1,500,000 = 9,000
    + 0.65% x 1,500,000 = 9,750 + 0.7% x 2,500,000 = 17,500 + 0.75% x 5,000,000 = 37,500 + 0.8% x 18,000,000 = 144,000
    = 224,600;
  31,234,000: 224,600 + 0.9% x 1,234,000 = 11,106 -> 235,706 (exact);
  30,000,111: 224,600 + 0.9% x 111 = 0.999 -> 224,600;
  9,876,000: 1,000 + 2,000 + 3,850 + 9,000 + 9,750 + 17,500 + 0.75% x 2,876,000 = 21,570 -> 64,670;
  5,556,000: 1,000 + 2,000 + 3,850 + 9,000 + 9,750 + 0.7% x 1,056,000 = 7,392 -> 32,992;
  23,458,000: 1,000 + ... + 37,500 (= 80,600) + 0.8% x 11,458,000 = 91,664 -> 172,264;
  3,878,000: 1,000 + 2,000 + 3,850 + 9,000 + 0.65% x 878,000 = 5,707 -> 21,557;
  2,346,000: 1,000 + 2,000 + 3,850 + 0.6% x 846,000 = 5,076 -> 11,926;
  1,234,000: 1,000 + 2,000 + 0.55% x 434,000 = 2,387 -> 5,387;  654,000: 1,000 + 0.5% x 254,000 = 1,270 -> 2,270. -/
-- provenance: statute (Property Tax Act First Schedule, items 1-9 as substituted by Act No. 6 of 2017; values by hand above)
#guard jmPropertyTax 31234000 == 235706 && jmPropertyTax 30000111 == 224600 && jmPropertyTax 9876000 == 64670
#guard jmPropertyTax 5556000 == 32992 && jmPropertyTax 23458000 == 172264 && jmPropertyTax 3878000 == 21557
#guard jmPropertyTax 2346000 == 11926 && jmPropertyTax 1234000 == 5387 && jmPropertyTax 654000 == 2270


def model : GlobalModel :=
  { modelBase26 with
    families := modelBase26.families ++ [propertyTax26],
    unsupported := fun args g => modelBase26.unsupported args g ++ propertyTaxNotes26 g }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (JmGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard ((JmGlobal.model.families.filter (·.name == "1100 capital income and gains stacked on the 1.x model")).map (·.name)) == [capF26.name]
#guard model.year == 2026

-- provenance: property (each reworked arm is keyed to exactly one 2025 family: `.rework` = the generated by-name `.replace`, FamilyYear.rework_eq_replace)
#guard ["5123 customs import duties (JCA integrated tariff)"].all fun n => (JmGlobal.model.families.filter (·.name == n)).length == 1
end JmGlobal.Y2026

namespace JmGlobal
open TaxKernel TaxKernel.Global

/-- Jamaica with its tax years: 2025 (the released model, unchanged) and 2026. -/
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

end JmGlobal
