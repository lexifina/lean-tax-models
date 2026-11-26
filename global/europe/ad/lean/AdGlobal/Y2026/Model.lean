import AdGlobal.Model
import AdGlobal.Y2026.Consumption
import TaxKernel.Global2

/-!
# AD: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)


Employer contribution evidence refreshed.

| 2025 family | 2026 |
|---|---|
| IGI, IRNR, IS, CASS employer | unchanged | same |
| PIT | unchanged | |
| others | unknown | |
-/

namespace AdGlobal.Y2026
open TaxKernel TaxKernel.Global

set_option linter.unusedVariables false in
/-- Charges the 2025 code of a filtered family books for taxes not read for 2026: listed incomplete. -/
def droppedNotes (args : List String) (g : CanonGlobal) : List String :=
  (((AdGlobal.model.families.filter fun f => ["5111 Impost general indirecte (9)", "1200 Impost sobre la renda dels no-residents fiscals (retenció) (9)", "1200 Impost sobre societats (9)", "2200 employer contributions (gap)"].contains f.name).flatMap fun f => f.run args g []).filter
    fun ch => ["Impost sobre els carburants (gasoil de calefacció)", "Impost sobre els carburants (gasoil)", "Impost sobre els carburants (gasolina 95-98)", "Impost sobre l'alcohol", "Impost sobre l'alcohol (cervesa)", "Impost sobre l'alcohol (vi)"].any fun t => ch.tax.startsWith t).map (fun ch => ch.tax) |>.eraseDups.map
    fun t => s!"{t}: 2026 not modelled (incomplete)"

set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "5111 Impost general indirecte (9)" => .replace AdGlobal.Y2026.Consumption.families
  | "1200 Impost sobre la renda dels no-residents fiscals (retenció) (9)" => .replace ((AdGlobal.model.families.filter (·.name == "1200 Impost sobre la renda dels no-residents fiscals (retenció) (9)")).map fun f =>
      { f with run := fun a g p => ((f.run a g p).filter fun ch => !(["Impost sobre els carburants (gasoil de calefacció)", "Impost sobre els carburants (gasoil)", "Impost sobre els carburants (gasolina 95-98)", "Impost sobre l'alcohol", "Impost sobre l'alcohol (cervesa)", "Impost sobre l'alcohol (vi)"].any fun t => ch.tax.startsWith t)).map fun ch => { ch with statute := ch.statute ++ "; 2026: IRNR withholding rates (Llei 94/2010 art. 15) unchanged for 2026:, BOPA enactment list 2025-26 read" } })
  | "1200 Impost sobre societats (9)" => .replace ((AdGlobal.model.families.filter (·.name == "1200 Impost sobre societats (9)")).map fun f =>
      { f with run := fun a g p => ((f.run a g p).filter fun ch => !(["Impost sobre els carburants (gasoil de calefacció)", "Impost sobre els carburants (gasoil)", "Impost sobre els carburants (gasolina 95-98)", "Impost sobre l'alcohol", "Impost sobre l'alcohol (cervesa)", "Impost sobre l'alcohol (vi)"].any fun t => ch.tax.startsWith t)).map fun ch => { ch with statute := ch.statute ++ "; 2026: IS 10 % and 30 % minimum (Llei 95/2010 art. 41.1, 43.2) unchanged for 2026: Llei 1/2026 amends only art. 8 (exemptions)" } })
  | "2200 employer contributions (gap)" => .replace ((AdGlobal.model.families.filter (·.name == "2200 employer contributions (gap)")).map fun f =>
      { f with run := fun a g p => ((f.run a g p).filter fun ch => !(["Impost sobre els carburants (gasoil de calefacció)", "Impost sobre els carburants (gasoil)", "Impost sobre els carburants (gasolina 95-98)", "Impost sobre l'alcohol", "Impost sobre l'alcohol (cervesa)", "Impost sobre l'alcohol (vi)"].any fun t => ch.tax.startsWith t)).map fun ch => { ch with statute := ch.statute ++ "; 2026: CASS2026 employer: ordinary7% general+8.5% retirement; eligible working retirement beneficiaries7% general only. Llei17/2008 arts100,103,205(3); no2025/2026 rate amendment; owners/AD/RETIREE_REVIEW.md" } })
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .same "IRPF2025/2026: owner source corrections in AdTax/Basic.lean; CASS ordinary employee6.5%, eligible working retirement beneficiary3% (Llei17/2008 arts100,103,205); owners/AD/FIXES.md",
    families := familyYear,
    absent := [] ++ [{ oecd := .estate, why := "4300: no inheritance or gift tax in 2026: Deloitte Andorra Highlights 2026 (updated February 2026), the same wording; no Llei 1-22 of 2026 (BOPA to 28.10.2026) creates one (R19)" }] ++ [{ oecd := .wealth, why := "4200: not levied in 2025 and 2026: Not levied in 2025 and 2026: Deloitte Andorra Highlights 2025 (updated April 2025) and 2026 (updated February 2026), Other taxes, identical wording in both; consistent with R19 andorra-law laws.csv screen (no Llei of 2025 or 2026 creates such a tax)." }] ++ [{ oecd := .other, why := "6000: not levied in 2025 and 2026: Not levied as a separate residual tax in 2025 and 2026: the Deloitte Andorra Highlights 2025 (April 2025) and 2026 (February 2026) list of other taxes names only social contributions (employer 14.5 %), the local real property tax (4100) and the real-estate transfer tax (4400), with no capital, stamp, wealth or inheritance tax; no Llei of 2025-26 creates a tax (laws.csv screen of every Llei 2025: 1-30 and 2026: 1-22). The registry row names no statute." }],
    notes := ["AD 2026: kernel 2.10.0 dated model; family statuses in AdGlobal/Y2026/Model.lean"],
    keepUnsupported := false,
    unsupported := fun args g => AdGlobal.Y2026.Consumption.unsupported g }

def model : GlobalModel := AdGlobal.model.forYear plan

#guard (AdGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == "2026"

end AdGlobal.Y2026

namespace AdGlobal
open TaxKernel TaxKernel.Global

/-- AD with its tax years: 2025 (the released model, unchanged) and 2026. -/
def dated : DatedModel := { base := model, years := [Y2026.model] }

theorem dated_base : dated.base = model := rfl

/-- For every 2025 line the dated exe prints the 2025 model's line, byte for byte. -/
theorem dated_line_2025 (args : List String) (line : String) (h : Line2025 line) :
    yearsLine dated.base dated.forYear args none line = globalLineV29 model args line :=
  DatedModel.line_2025 dated args line h

#guard modelledYears dated.forYear == [2025, 2026]

end AdGlobal
