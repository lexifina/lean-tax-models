import AgGlobal.Model
import TaxKernel.Global2
import TaxKernel.Keys

/-!
# AG: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: y2026/research/ag.json. Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/ag_cfg.json`.

| 2025 family | 2026 |
|---|---|
| ABST, company income tax | unchanged (B) | same |
| PIT, others | unknown | |

L057 (reviewer D12 2026-12-12): converted in place by `the build tools`: an arm that rewrites its own 2025 family is `.rework` (the kernel hands it the family), not a second look-up by name. This file carries hand edits made after `y2026/build/b1/mkmodel.py` wrote it, and that generator reads `results/`: it is maintained by hand from now (mkmodel.py writes the same `.rework` form).
-/

namespace AgGlobal.Y2026
open TaxKernel TaxKernel.Global

set_option linter.unusedVariables false in
/-- Charges the 2025 code of a filtered family books for taxes not read for 2026: listed grade C. -/
def droppedNotes (args : List String) (g : CanonGlobal) : List String :=
  (((AgGlobal.model.families.filter fun f => ["Antigua and Barbuda Sales Tax", "1200 Income tax (companies)"].contains f.name).flatMap fun f => f.run args g []).filter
    fun ch => [].any fun t => ch.tax.startsWith t).map (fun ch => ch.tax) |>.eraseDups.map
    fun t => s!"{t}: 2026 not modelled (grade C)"

set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "Antigua and Barbuda Sales Tax" => .rework (fun f =>
      { f with run := fun a g p => (f.run a g p).map fun ch => { ch with statute := ch.statute ++ "; 2026: ABST 17 % unchanged for 2026 (research ag.json, B)" } })
  | "1200 Income tax (companies)" => .rework (fun f =>
      { f with run := fun a g p => (f.run a g p).map fun ch => { ch with statute := ch.statute ++ (if ch.tax.startsWith "Withholding tax (non-residents)" then "; 2026: 2026 measures (reviewer R9): the 2026 Budget Statement (4.12.2025) creates no tax and changes no rate: it keeps ABST zero-rating of essential foods, fuel, LPG and electricity subsidies, suspends the CET on selected foods, and relies on compliance (ABST digitisation, e-invoicing, customs scanning, a new IRD system). The 2025 laws on laws.gov.ag (Acts 1-23, S.R.O. (research B; builder B12)" else "; 2026: Company income tax 25 % unchanged for 2026 (research ag.json, B)") } })
  | "2200 Social Security and Medical Benefits (employer)" =>
    .same "S.I. 60 of 2016 Schedule 1 ends at the 2025 row (rates reach the stated maximum by 1.1.2025), so 2026 keeps the 2025 rates: private employee 7 %, employer 9 % (public 6 % / 9 %), ceiling $6,500 a month (Schedule 2); (builder B15, B)"
  | "1100 capital income and gains stacked on the 1.x model" =>
    .replace ([AgGlobal.Capital.capF].map fun f => { f with run := fun a g p => (f.run a g p).map fun ch => { ch with statute := ch.statute ++ "; 2026: 2026 measures (reviewer R9): the 2026 Budget Statement (4.12.2025) creates no tax and changes no rate: it keeps ABST zero-rating of essential foods, fuel, LPG and electricity subsidies, suspends the CET on selected foods, and relies on compliance (ABST digitisation, e-invoicing, customs scanning, a new IRD system). The 2025 laws on laws.gov.ag (Acts 1-23, S.R.O. (research B; builder B15: withStack family rebuilt on the 2026 PIT, which is .same)" } })
  | "4400 Stamp tax on the sale of real property (reviewer F2)" => .same "Reviewer R21 (NEEDS25): Deloitte Highlights 2025 (updated January 2025) and 2026 (updated January 2026) print the same text: stamp tax on the sale of real property 7.5 % for the seller and 2.5 % for the purchaser on the value; a non-resident purchaser also needs an alien landholding licence at 5 % of the value; non-resident sellers pay a further 5 % stamp tax on the appreciation. Grade B. (reviewer F2)"
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .same "S.I. 60 of 2016 Schedule 1 ends at the 2025 row (rates reach the stated maximum by 1.1.2025), so 2026 keeps the 2025 rates: private employee 7 %, employer 9 % (public 6 % / 9 %), ceiling $6,500 a month (Schedule 2); Medical Benefits Regulations 2011: employee 3.5 % (2.5 % aged 60-70), employer 3.5 %. (research B; builder B15)",
    families := familyYear,
    absent := [{ oecd := .estate, why := "2026 measures (reviewer R9): the 2026 Budget Statement (4.12.2025) creates no tax and changes no rate: it keeps ABST zero-rating of essential foods, fuel, LPG and electricity subsidies, suspends the ... (builder B12)" }, { oecd := .wealth, why := "2026 measures (reviewer R9): the 2026 Budget Statement (4.12.2025) creates no tax and changes no rate: it keeps ABST zero-rating of essential foods, fuel, LPG and electricity subsidies, suspends the ... (builder B12)" }],
    notes := ["AG 2026: kernel 2.10.0 dated model; family statuses in AgGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => AgGlobal.F2Property16.notes26 g ++ [] ++ droppedNotes args g }

/-- Unincorporated Business Tax (2 Dec 2026). Unincorporated Business Tax Act, 2016 (No. 7 of 2016) s. 3 (1): the tax
«shall be levied at the rate or rates specified in this Act in relation to each income year upon the chargeable
income of an individual ... in respect of (a) self-employment income; (b) other income to include partnership
income»; s. 3 (2): «The tax shall be paid at the rates specified in Schedule I». Schedule I, «income year 2017 and
subsequent years», sole trader: $0.00 to $42,000.00 0 %; $42,001.00 to $186,000.00 8 %; over $186,000 25 %. Act
No. 33 of 2019 amends s. 7 (registration) only. `selfEmployment` of an adult is the year's chargeable business
income of a sole trader; the partnership bands (per number of partners) are not applied. -/
def ubt (profit : Int) : Int :=
  let x := pos profit
  divR .down (800 * pos (min x 186000 - 42000)) BP + divR .down (2500 * pos (x - 186000)) BP

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ubt 42000 == 0 ∧ ubt 120000 == 6240 ∧ ubt 186000 == 11520 ∧ ubt 286000 == 36520 ∧ ubt (-5) == 0

-- provenance: statute (UBT Act 2016 Schedule I, income year 2017 and subsequent years, sole trader: "$0.00 to $42,000.00 0%", "$42,001.00 to $186,000.00 8%", "$186,000.00 and over 25%")
/- 123,457: (123,457 - 42,000) x 8 % = 6,516.56 -> 6,516; 200,000: 144,000 x 8 % = 11,520 + 14,000 x 25 % = 3,500 -> 15,020;
286,001: 11,520 + 100,001 x 25 % = 25,000.25 -> 36,520. -/
#guard ubt 123457 == 6516 ∧ ubt 200000 == 15020 ∧ ubt 286001 == 36520

def ubtFamily26 : Family :=
  { name := "1100 Unincorporated Business Tax", covers := [.pit],
    run := fun _ g _ =>
      if g.entity == .company then [] else
      g.household.adults.zipIdx.filterMap fun (a, i) =>
        if a.selfEmployment ≤ 0 then none else
        some (charge .pit "Unincorporated Business Tax (sole trader)" a.selfEmployment pos ubt
          (event := s!"adult {i + 1}") (level := .central)
          (statute := "Unincorporated Business Tax Act, 2016 (No. 7 of 2016) s. 3 and Schedule I (income year 2017 and subsequent years), sole trader: 0 % to $42,000, 8 % from $42,001 to $186,000, 25 % above")) }

def modelPreHome : GlobalModel :=
  { AgGlobal.model.forYear plan with
    families := (AgGlobal.model.forYear plan).families ++ [ubtFamily26] }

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

def homeFamilies : List String := ["4400 Stamp tax on the sale of real property (reviewer F2)"]

def model : GlobalModel :=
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

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (AgGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == 2026

-- withStack family (PATTERN 2): rebuilt on this key's PIT (.same: the 1.x pitOf), never reused by .same
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((AgGlobal.model.families.filter (·.name == "1100 capital income and gains stacked on the 1.x model")).map (·.name)) == [AgGlobal.Capital.capF.name]

-- provenance: property (each reworked arm is keyed to exactly one 2025 family: `.rework` = the generated by-name `.replace`, FamilyYear.rework_eq_replace)
#guard ["Antigua and Barbuda Sales Tax", "1200 Income tax (companies)"].all fun n => (AgGlobal.model.families.filter (·.name == n)).length == 1
end AgGlobal.Y2026

namespace AgGlobal
open TaxKernel TaxKernel.Global

/-- AG with its tax years: 2025 (the released model, unchanged) and 2026. -/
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

end AgGlobal
