import TaxKernel.Global2
import MdGlobal.Model
import MdGlobal.Y2026.Consumption

/-!
# MD: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)



| 2025 family | 2026 |
|---|---|
| 1200 Impozitul pe venit (persoane juridice) | same: Codul fiscal consolidated text of 20.11.2026 (MF link) screened article by article for amendment notes in force 2025-202 |
| 1200 Impozit reținut la sursă (servicii) | same: Codul fiscal consolidated text of 20.11.2026 (MF link) screened article by article for amendment notes in force 2025-202 |
-/

namespace MdGlobal.Y2026
open TaxKernel TaxKernel.Global

set_option linter.unusedVariables false in
/-- Charges the 2025 code of a filtered family books for taxes not read for 2026: listed incomplete. -/
def droppedNotes (args : List String) (g : CanonGlobal) : List String :=
  (((MdGlobal.model.families.filter fun f => ["1200 Impozitul pe venit (persoane juridice)", "1200 Impozit reținut la sursă (servicii) (9)"].contains f.name).flatMap fun f => f.run args g []).filter
    fun ch => ["withholding tax on payments abroad", "Taxa pe valoarea adăugată"].any fun t => ch.tax.startsWith t).map (fun ch => ch.tax) |>.eraseDups.map
    fun t => s!"{t}: 2026 not modelled (incomplete)"

set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "1200 Impozitul pe venit (persoane juridice)" => .replace ((MdGlobal.model.families.filter (·.name == "1200 Impozitul pe venit (persoane juridice)")).map fun f =>
      { f with run := fun a g p => ((f.run a g p).filter fun ch => !(["withholding tax on payments abroad", "Taxa pe valoarea adăugată"].any fun t => ch.tax.startsWith t)).map fun ch => { ch with statute := ch.statute ++ "; 2026: Codul fiscal consolidated text of 20.11.2026 (MF link) screened article by article for amendment notes in force 2025-2027 (Laws 214/2024, 187/2025, 139/2025, 140/2025, 228/2025, 318/2025, 12/2026, 41/2026, 54/2026, 111/2026, 112/2026, 235/2026, 247/2026)." } })
  | "1200 Impozit reținut la sursă (servicii) (9)" => .replace ((MdGlobal.model.families.filter (·.name == "1200 Impozit reținut la sursă (servicii) (9)")).map fun f =>
      { f with run := fun a g p => ((f.run a g p).filter fun ch => !(["withholding tax on payments abroad", "Taxa pe valoarea adăugată"].any fun t => ch.tax.startsWith t)).map fun ch => { ch with statute := ch.statute ++ "; 2026: Codul fiscal consolidated text of 20.11.2026 (MF link) screened article by article for amendment notes in force 2025-2027 (Laws 214/2024, 187/2025, 139/2025, 140/2025, 228/2025, 318/2025, 12/2026, 41/2026, 54/2026, 111/2026, 112/2026, 235/2026, 247/2026)." } })
  | "4100 impozitul pe bunurile imobiliare (Codul fiscal art. 280)" => .same "Codul fiscal, consolidated text of 20.11.2026: art. 280 alin. (1) lit. b) 0,3 % unchanged; the 2026 amendments change only procedure (kernel maintainer K2b)"
  | "1200 withholding on payments abroad (6)" =>
    .same "Codul fiscal consolidated text of 20.11.2026 (MF link) screened article by article for amendment notes in force 2025-2027: art. 91 (1) 12 % on non-resident income of art. 71, 6 % on dividends, no note in force 2025-27. The family's charge booked under 1100 (payments to individuals abroad) is the same art. 91 withholding (entry 4); entry 0 (gains of individuals, 2025 incomplete) is unchanged too (A: arts. 39-42 carry no 2026 note)"
  | "5111 Taxa pe valoarea adăugată" =>
    .replace MdGlobal.Y2026.Consumption.families
  | "5121 Accize (Codul fiscal Titlul IV) (F1)" => .replace [MdGlobal.F1Excise2.family26]
  | "5200 Taxa pentru folosirea drumurilor (F2)" => .replace [MdGlobal.F2Vehicles6.family26]
  | "2200 Contribuții de asigurări sociale de stat (angajator) (F3)" => .replace [MdGlobal.F3Wages10.family26]
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .same "Codul fiscal, consolidated text of 20.11.2026 (Ministry of Finance link, https://demo.weblex.md/item/view/iddbtype/1/id/LPLP199704241163/specialview/1/ref/mf), screened article by article for amendment notes in force 2025-2027: art. 15 lit. a) 12 %, art. 33 (1) personal exemption 29 700 lei below 360 000 lei and art. 35 9 900 lei per dependant carry no 2026 note (pit). Ordinary employee health premium: Legea 321/2025 art. 4(1), contribuție procentuală la salariu și la alte recompense ... în mărime de 9,0%; deduction under Codul fiscal art. 35^2(1). Not applied (no input): art. 33 (1^1) as amended by Legea 187/2025 (income of cap. 10^2 and 10^3 counts in the 360 000 lei test from 1.1.2026) and the art. 35^2 (6) education deduction of Legea 318/2025. The 6 % final withholding on dividends and interest: carried forward, 2026 unverified (Y26, 2026-11-26)",
    families := familyYear,
    absent := [] ++ [{ oecd := .transactions, why := "4400: no real-estate transfer or stamp tax in 2026: Codul fiscal consolidated 20.11.2026 (Laws 12/2026 ... 247/2026 screened) levies none" }] ++ [{ oecd := .estate, why := "4300: not levied in 2025 and 2026: Not levied in 2025 and 2026: Deloitte Moldova Highlights 2025 (updated January 2025) and 2026 (updated May 2026), Other taxes, same wording; PwC 2025 and 2026: inheritance received by Moldovan citizens is not taxable and there is no separate gift tax (gifts follow the income tax rules)." }] ++ [{ oecd := .other, why := "6000: not levied in 2025 and 2026: OECD Global Revenue Statistics (dataflow DSD_REV_COMP_GLOBAL@DF_RSGLOBAL, MDA, general government S13, heading 6000, % of GDP): 2022 0.000, 2023 0.000, 2024 0.000; nil (under 0.001 % of GDP) in every year published, so no tax is booked under this heading around the 2025-26 model years.  (dataset, no tax guide reviewed in 2026 contradicts)." }],
    notes := ["MD 2026: kernel 2.10.0 dated model; family statuses in MdGlobal/Y2026/Model.lean"],
    keepUnsupported := false,
    unsupported := fun args g => MdGlobal.F3Wages10.notes26 g ++ MdGlobal.F2Vehicles6.notes26 g ++ MdGlobal.F1Excise2.notes26 g ++ MdGlobal.RealProperty.notes g ++ [] ++ droppedNotes args g }

def model : GlobalModel := MdGlobal.model.forYear plan

#guard (MdGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == "2026"

end MdGlobal.Y2026

namespace MdGlobal
open TaxKernel TaxKernel.Global

/-- MD with its tax years: 2025 (the released model, unchanged) and 2026. -/
def dated : DatedModel := { base := model, years := [Y2026.model] }

theorem dated_base : dated.base = model := rfl

/-- For every 2025 line the dated exe prints the 2025 model's line, byte for byte. -/
theorem dated_line_2025 (args : List String) (line : String) (h : Line2025 line) :
    yearsLine dated.base dated.forYear args none line = globalLineV29 model args line :=
  DatedModel.line_2025 dated args line h

#guard modelledYears dated.forYear == [2025, 2026]

end MdGlobal
