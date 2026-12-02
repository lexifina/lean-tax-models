import AgGlobal.Model
import TaxKernel.Global2

/-!
# AG: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)



| 2025 family | 2026 |
|---|---|
| ABST, company income tax | unchanged | same |
| PIT, others | unknown | |
-/

namespace AgGlobal.Y2026
open TaxKernel TaxKernel.Global

set_option linter.unusedVariables false in
/-- Charges the 2025 code of a filtered family books for taxes not read for 2026: listed incomplete. -/
def droppedNotes (args : List String) (g : CanonGlobal) : List String :=
  (((AgGlobal.model.families.filter fun f => ["Antigua and Barbuda Sales Tax", "1200 Income tax (companies)"].contains f.name).flatMap fun f => f.run args g []).filter
    fun ch => [].any fun t => ch.tax.startsWith t).map (fun ch => ch.tax) |>.eraseDups.map
    fun t => s!"{t}: 2026 not modelled (incomplete)"

set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "Antigua and Barbuda Sales Tax" => .replace ((AgGlobal.model.families.filter (·.name == "Antigua and Barbuda Sales Tax")).map fun f =>
      { f with run := fun a g p => ((f.run a g p).filter fun ch => !([].any fun t => ch.tax.startsWith t)).map fun ch => { ch with statute := ch.statute ++ "; 2026: ABST 17 % unchanged for 2026" } })
  | "1200 Income tax (companies)" => .replace ((AgGlobal.model.families.filter (·.name == "1200 Income tax (companies)")).map fun f =>
      { f with run := fun a g p => ((f.run a g p).filter fun ch => !([].any fun t => ch.tax.startsWith t)).map fun ch => { ch with statute := ch.statute ++ (if ch.tax.startsWith "Withholding tax (non-residents)" then "; 2026: 2026 measures: the 2026 Budget Statement (4.12.2025) creates no tax and changes no rate: it keeps ABST zero-rating of essential foods, fuel, LPG and electricity subsidies, suspends the CET on selected foods, and relies on compliance (ABST digitisation, e-invoicing, customs scanning, a new IRD system). The 2025 laws on laws.gov.ag (Acts 1-23, S.R.O." else "; 2026: Company income tax 25 % unchanged for 2026") } })
  | "2200 Social Security and Medical Benefits (employer)" =>
    .same "S.I. 60 of 2016 Schedule 1 ends at the 2025 row (rates reach the stated maximum by 1.1.2025), so 2026 keeps the 2025 rates: private employee 7 %, employer 9 % (public 6 % / 9 %), ceiling $6,500 a month (Schedule 2)"
  | "1100 capital income and gains stacked on the 1.x model" =>
    .replace ([AgGlobal.Capital.capF].map fun f => { f with run := fun a g p => (f.run a g p).map fun ch => { ch with statute := ch.statute ++ "; 2026: 2026 measures: the 2026 Budget Statement (4.12.2025) creates no tax and changes no rate: it keeps ABST zero-rating of essential foods, fuel, LPG and electricity subsidies, suspends the CET on selected foods, and relies on compliance (ABST digitisation, e-invoicing, customs scanning, a new IRD system). The 2025 laws on laws.gov.ag (Acts 1-23, S.R.O. (withStack family rebuilt on the 2026 PIT, which is .same)" } })
  | "4400 Stamp tax on the sale of real property (F2)" => .same "Deloitte Highlights 2025 (updated January 2025) and 2026 (updated January 2026) print the same text: stamp tax on the sale of real property 7.5 % for the seller and 2.5 % for the purchaser on the value; a non-resident purchaser also needs an alien landholding licence at 5 % of the value; non-resident sellers pay a further 5 % stamp tax on the appreciation."
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .same "S.I. 60 of 2016 Schedule 1 ends at the 2025 row (rates reach the stated maximum by 1.1.2025), so 2026 keeps the 2025 rates: private employee 7 %, employer 9 % (public 6 % / 9 %), ceiling $6,500 a month (Schedule 2); Medical Benefits Regulations 2011: employee 3.5 % (2.5 % aged 60-70), employer 3.5 %.",
    families := familyYear,
    absent := [{ oecd := .estate, why := "2026 measures: the 2026 Budget Statement (4.12.2025) creates no tax and changes no rate: it keeps ABST zero-rating of essential foods, fuel, LPG and electricity subsidies, suspends the ..." }, { oecd := .wealth, why := "2026 measures: the 2026 Budget Statement (4.12.2025) creates no tax and changes no rate: it keeps ABST zero-rating of essential foods, fuel, LPG and electricity subsidies, suspends the ..." }],
    notes := ["AG 2026: kernel 2.10.0 dated model; family statuses in AgGlobal/Y2026/Model.lean"],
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

#guard ubt 42000 == 0 ∧ ubt 120000 == 6240 ∧ ubt 186000 == 11520 ∧ ubt 286000 == 36520 ∧ ubt (-5) == 0

def ubtFamily26 : Family :=
  { name := "1100 Unincorporated Business Tax", covers := [.pit],
    run := fun _ g _ =>
      if g.entity == .company then [] else
      g.household.adults.zipIdx.filterMap fun (a, i) =>
        if a.selfEmployment ≤ 0 then none else
        some (charge .pit "Unincorporated Business Tax (sole trader)" a.selfEmployment pos ubt
          (event := s!"adult {i + 1}") (level := .central)
          (statute := "Unincorporated Business Tax Act, 2016 (No. 7 of 2016) s. 3 and Schedule I (income year 2017 and subsequent years), sole trader: 0 % to $42,000, 8 % from $42,001 to $186,000, 25 % above")) }

def model : GlobalModel :=
  { AgGlobal.model.forYear plan with
    families := (AgGlobal.model.forYear plan).families ++ [ubtFamily26] }

#guard (AgGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == "2026"

-- withStack family (PATTERN 2): rebuilt on this key's PIT (.same: the 1.x pitOf), never reused by .same
#guard ((AgGlobal.model.families.filter (·.name == "1100 capital income and gains stacked on the 1.x model")).map (·.name)) == [AgGlobal.Capital.capF.name]

end AgGlobal.Y2026

namespace AgGlobal
open TaxKernel TaxKernel.Global

/-- AG with its tax years: 2025 (the released model, unchanged) and 2026. -/
def dated : DatedModel := { base := model, years := [Y2026.model] }

theorem dated_base : dated.base = model := rfl

/-- For every 2025 line the dated exe prints the 2025 model's line, byte for byte. -/
theorem dated_line_2025 (args : List String) (line : String) (h : Line2025 line) :
    yearsLine dated.base dated.forYear args none line = globalLineV29 model args line :=
  DatedModel.line_2025 dated args line h

#guard modelledYears dated.forYear == [2025, 2026]

end AgGlobal
