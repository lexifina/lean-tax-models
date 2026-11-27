import TaxKernel.Global2
import MhGlobal.Model
import MhGlobal.Y2026.PitLine
import MhGlobal.Y2026.Corporate
import MhGlobal.Y2026.RegisteredBusiness

/-!
# MH: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)



| 2025 family | 2026 |
|---|---|
| 2200 employer social contributions | same: Social Security Act 1990 not amended (employer 8 %). |
| 5120 import duties (specific) | same: P.L. 2025-39 adds s. 209A (sporting equipment exempt) and P.L. 2026-69 (from 13.4.2026) allows betelnut imports subject  |
-/

namespace MhGlobal.Y2026
open TaxKernel TaxKernel.Global

set_option linter.unusedVariables false in
/-- Charges the 2025 code of a filtered family books for taxes not read for 2026: listed incomplete. -/
def droppedNotes (args : List String) (g : CanonGlobal) : List String :=
  (((MhGlobal.model.families.filter fun f => ["2200 employer social contributions", "5120 import duties (specific)"].contains f.name).flatMap fun f => f.run args g []).filter
    fun ch => ["Non-resident tax (Income Tax Act 1989 § 117)", "Tax on gross revenues (§ 109)"].any fun t => ch.tax.startsWith t).map (fun ch => ch.tax) |>.eraseDups.map
    fun t => s!"{t}: 2026 not modelled (incomplete)"

set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "2200 employer social contributions" => .replace ((MhGlobal.model.families.filter (·.name == "2200 employer social contributions")).map fun f =>
      { f with run := fun a g p => ((f.run a g p).filter fun ch => !(["Non-resident tax (Income Tax Act 1989 § 117)", "Tax on gross revenues (§ 109)"].any fun t => ch.tax.startsWith t)).map fun ch => { ch with statute := ch.statute ++ "; 2026: Social Security Act 1990 not amended (employer 8 %)." } })
  | "5120 import duties (specific)" => .replace ((MhGlobal.model.families.filter (·.name == "5120 import duties (specific)")).map fun f =>
      { f with run := fun a g p => ((f.run a g p).filter fun ch => !(["Non-resident tax (Income Tax Act 1989 § 117)", "Tax on gross revenues (§ 109)"].any fun t => ch.tax.startsWith t)).map fun ch => { ch with statute := ch.statute ++ "; 2026: P.L. 2025-39 adds s. 209A (sporting equipment exempt) and P.L. 2026-69 (from 13.4.2026) allows betelnut imports subject to import duty at Schedule 1 rates: neither touches a modelled line." } })
  | "1200 corporate income tax and withholding" =>
    .replace MhGlobal.ServiceFees.families26
  | "5111 Consumption tax (12 %) (G2)" => .replace [MhGlobal.Y2026.RegisteredBusiness.vatFamily]
  | "1200 Net profit tax (Net Profit Tax Act 2025) (G2)" => .replace [MhGlobal.Y2026.RegisteredBusiness.profitFamily]
  | "5121 Excise tax (Excise Tax Act 2025) (G2)" => .replace [MhGlobal.G2Excise3.family26]
  | "1100 Land lease income" => .replace [MhGlobal.LandLease.family26]
  | "Health Fund contributions" => .replace [MhGlobal.HealthFund.family26]
  | "Sole-trader social contributions" => .replace [MhGlobal.SoleTrade.family26]
  | "Individual business receipts and taxable income" => .replace [MhGlobal.PersonalTrade.family26]
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun args c => pitLine26 args c.raw) "Income Tax Act 1989 s. 103 (1): 8 % on the first $866.67 a month, 12 % above, all of 2026 (P.L. 2025-34 from 1.10.2025, re-enacted by P.L. 2026-68); s. 103 (3): the 2025 cliff January-March 2026, from April 2026 (P.L. 2026-68, certified 1.4.2026) the first $693.33 a month exempt for every employee, the 8 % band counted on gross wages (switch mhExemption2026 = bandsOnNet); social security 8 % unchanged; 2026-only copy MhGlobal/Y2026/Pit (pit, A; B: the band reading)",
    families := familyYear,
    absent := [{ oecd := .payroll, why := "Complete list screen: Nitijela Public Laws by year, P.L. 2024-1..18, 2025-19..55, 2026-56..81 (contiguous; last P.L. 2026-81 Appropriations FY2027)." },
               { oecd := .propertyRecurrent, why := "Complete list screen: Nitijela Public Laws by year, P.L. 2024-1..18, 2025-19..55, 2026-56..81 (contiguous; last P.L. 2026-81 Appropriations FY2027)." },
               { oecd := .wealth, why := "Complete list screen: Nitijela Public Laws by year, P.L. 2024-1..18, 2025-19..55, 2026-56..81 (contiguous; last P.L. 2026-81 Appropriations FY2027)." },
               { oecd := .estate, why := "Complete list screen: Nitijela Public Laws by year, P.L. 2024-1..18, 2025-19..55, 2026-56..81 (contiguous; last P.L. 2026-81 Appropriations FY2027)." },
               { oecd := .transactions, why := "Complete list screen: Nitijela Public Laws by year, P.L. 2024-1..18, 2025-19..55, 2026-56..81 (contiguous; last P.L. 2026-81 Appropriations FY2027)." }],
    notes := ["MH 2026: kernel 2.10.0 dated model; family statuses in MhGlobal/Y2026/Model.lean"],
    keepUnsupported := false,
    unsupported := fun args g => MhGlobal.PersonalTrade.notes26 g ++ MhGlobal.SoleTrade.notes26 g ++ MhGlobal.Y2026.FinancialVat.inputNotes g ++ MhGlobal.Consumption.importNotes g ++ MhGlobal.SoleTrade.wageHealthNotes g ++ MhGlobal.LandLease.notes26 g ++ MhGlobal.G2Excise3.notes26 g ++ MhGlobal.Y2026.RegisteredBusiness.profitNotes g ++ MhGlobal.Y2026.RegisteredBusiness.vatNotes g ++ [] ++ droppedNotes args g ++ (MhGlobal.ServiceFees.notes true g) }

def model : GlobalModel := MhGlobal.model.forYear plan

#guard (MhGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == "2026"

end MhGlobal.Y2026

namespace MhGlobal
open TaxKernel TaxKernel.Global

/-- MH with its tax years: 2025 (the released model, unchanged) and 2026. -/
def dated : DatedModel := { base := model, years := [Y2026.model] }

theorem dated_base : dated.base = model := rfl

/-- For every 2025 line the dated exe prints the 2025 model's line, byte for byte. -/
theorem dated_line_2025 (args : List String) (line : String) (h : Line2025 line) :
    yearsLine dated.base dated.forYear args none line = globalLineV29 model args line :=
  DatedModel.line_2025 dated args line h

#guard modelledYears dated.forYear == [2025, 2026]

end MhGlobal
