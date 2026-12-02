import KnGlobal.Model
import KnGlobal.Y2026.PitLine
import TaxKernel.Global2

/-!
# KN: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)



| 2025 family | 2026 |
|---|---|
| all | unknown (C; 5121 fuel change B in research: builder_query) | |
-/

namespace KnGlobal.Y2026
open TaxKernel TaxKernel.Global


set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "1200 Corporation tax" =>
    .same "Complete list of 2026 measures: the Budget Address 2026 (16.12.2025) changes no tax rate for 2026 (tax reform of VAT, corporate income tax, property tax and stamp du ...; Complete list of 2026 measures: the Budget Address 2026 (16.12.2025) changes no tax rate for 2026 (tax reform of VAT, corporate income tax, property tax and stamp du ..."
  | "3000 Housing and Social Development Levy (employer 3 %)" =>
    .same "Complete list of 2026 measures: the Budget Address 2026 (16.12.2025) changes no tax rate for 2026 (tax reform of VAT, corporate income tax, property tax and stamp duty only announced"
  | "2200 Social Security employer" =>
    .same "Deloitte KN Highlights 2026 (updated January 2026): employer social security 5 % to XCD 6,500 a month, as modelled (employment injury 1 % and severance 1 % not modelled in 2025 either); Budget Address 2026 (R9): pension reform only announced."
  | "1100 capital income and gains stacked on the 1.x model" =>
    .replace [KnGlobal.Y2026.capF26]
  | "Value Added Tax" =>
    .replace [{ KnGlobal.Consumption.vatF17 with run := fun a g p => (KnGlobal.Consumption.vatF17.run a g p).map fun ch => { ch with statute := ch.statute ++ "; 2026: standard rate 17 % all year (Budget Address 2026 para. 127 and no 2026 rate measure); the 2025 reduction to 13 % ended 30.6.2025" } }]
  | _ => .unknown

/-- 2026 VAT measures read but not buildable: discounted-VAT days (dates and rate not read) and the VAT-free alternative-energy equipment from 20.4.2026. -/
def vatNotes26 (g : CanonGlobal) : List String :=
  if g.consumption.isEmpty then [] else
  ["VAT 2026: discounted-VAT days announced for 2026 (dates and rate not read) and alternative-energy equipment VAT-free from 20.4 to 31.12.2026 (good not separable) not applied: 17 % charged"]

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun args c => pitLine26 args c.raw) pitEvidence26,
    families := familyYear,
    absent := [{ oecd := .salesTax, why := "Complete list of 2026 measures: the Budget Address 2026 (16.12.2025) changes no tax rate for 2026 (tax reform of VAT, corporate income tax, property tax and stamp duty only announced" }, { oecd := .wealth, why := "Complete list of 2026 measures: the Budget Address 2026 (16.12.2025) changes no tax rate for 2026 (tax reform of VAT, corporate income tax, property tax and stamp duty only announced" }] ++ [{ oecd := .estate, why := "4300: not levied in 2025 and 2026: not levied in 2025 and 2026: Deloitte Highlights 2025 (updated January 2025) and 2026 (updated January 2026) print the same text: \"There is no inheritance tax or estate tax.\"." }],
    notes := ["KN 2026: kernel 2.10.0 dated model; family statuses in KnGlobal/Y2026/Model.lean"],
    keepUnsupported := false,
    unsupported := fun args g => KnGlobal.Y2026.vatNotes26 g }

/-- Social security contributions of a self-employed person (2 Dec 2026). Social Security Act Cap. 22.10 (Revised
Edition at 31 December 2017) s. 19 (5): «every person who, being over the age of sixteen years and under the age of
sixty-two years, is a self-employed person, shall be insured»; the self-employed persons regulations reg. 7 (3) (a):
the person shall «select one of the categories of weekly income (A) to (L) listed in Schedule 2»; Schedule 2 Part
One: weekly income $200 (A) to $1,200 (K) in steps of $100 and $1,350 (L), weekly contribution one tenth of it
($20 to $135); «Special» $100 for mobile sole traders. The category is taken as the highest listed weekly income
not above `selfEmployment` / 52 (at least category A), 52 contribution weeks; `adults[].knWeeklyIncomeCategory`
(100, 200 ... 1200, 1350) states the category selected instead. The Part Two minimum by profession ($400 class II,
$900 class III) is not applied. -/
def seCategory (weekly : Int) : Int :=
  if weekly ≥ 1350 then 1350 else max 200 (min 1200 (weekly / 100 * 100))

def seContribution (annual selected : Int) : Int :=
  let cat := if selected > 0 then (if selected ≥ 1350 then 1350 else max 100 (min 1200 (selected / 100 * 100))) else seCategory (pos annual / 52)
  divR .down (cat * 52 * 1000) BP

#guard seContribution 80000 0 == 7020 ∧ seContribution 30000 0 == 2600 ∧ seContribution 5000 0 == 1040 ∧ seContribution 80000 400 == 2080

def selfEmployedFamily26 : Family :=
  { name := "2300 Social Security (self-employed)", covers := [.sscSelf],
    run := fun _ g _ =>
      if g.entity == .company then [] else
      let records := ((g.household.raw.getObjVal? "adults").bind Lean.Json.getArr?).toOption.getD #[]
      g.household.adults.zipIdx.filterMap fun (a, i) =>
        if a.selfEmployment ≤ 0 || a.age ≤ 16 || a.age ≥ 62 then none else
        let sel := ((records[i]?.getD Lean.Json.null).getObjValAs? Int "knWeeklyIncomeCategory").toOption.getD 0
        some (charge .sscSelf "Social Security (self-employed)" a.selfEmployment pos (fun x => seContribution x sel)
          (event := s!"adult {i + 1}") (level := .social)
          (statute := "Social Security Act Cap. 22.10 s. 19 (5), self-employed persons regulations reg. 7 (3) (a) and Schedule 2 Part One: one tenth of the selected category of weekly income ($200 to $1,350), 52 weeks")) }

def model : GlobalModel :=
  { KnGlobal.model.forYear plan with
    families := (KnGlobal.model.forYear plan).families ++ [selfEmployedFamily26] }

#guard (KnGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == "2026"

end KnGlobal.Y2026

namespace KnGlobal
open TaxKernel TaxKernel.Global

/-- KN with its tax years: 2025 (the released model, unchanged) and 2026. -/
def dated : DatedModel := { base := model, years := [Y2026.model] }

theorem dated_base : dated.base = model := rfl

/-- For every 2025 line the dated exe prints the 2025 model's line, byte for byte. -/
theorem dated_line_2025 (args : List String) (line : String) (h : Line2025 line) :
    yearsLine dated.base dated.forYear args none line = globalLineV29 model args line :=
  DatedModel.line_2025 dated args line h

#guard modelledYears dated.forYear == [2025, 2026]

end KnGlobal
