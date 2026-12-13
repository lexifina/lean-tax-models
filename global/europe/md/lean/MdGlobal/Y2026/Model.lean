import TaxKernel.Global2
import MdGlobal.Model
import MdGlobal.Y2026.Consumption
import MdGlobal.Y2026.Texts
import MdGlobal.FamilyIds

/-!
# MD: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: `y2026/research/md.json` (rows of build/bB13/gap_snapshot.json) by builder B13. Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/md_cfg.json`.

| 2025 family | 2026 |
|---|---|
| 1200 Impozitul pe venit (persoane juridice) | same (B): Codul fiscal consolidated text of 20.11.2026 (MF link) screened article by article for amendment notes in force 2025-202 |
| 1200 Impozit reținut la sursă (servicii) (pass 9) | same (B): Codul fiscal consolidated text of 20.11.2026 (MF link) screened article by article for amendment notes in force 2025-202 |

New for 2026 from the official texts (`MdGlobal/Y2026/Texts.lean`, read by Anikor in global-law#35 and #28): gains of
individuals (1100), the wealth tax (4200), the state duty on real-estate transfers (4400, replacing the record that none is
levied), the farm, 4 % and IT-park regimes (1200), employer contributions on a company's payroll (2200), road tax on
lorries, buses and road tractors (5200); medicines and gas at 8 % and books exempt from VAT (`Y2026/Consumption.lean`).
Taxes still not computed are listed on the line, never charged 0.

L057 (reviewer D12 2026-12-12): converted in place by `the build tools`: an arm that rewrites its own 2025 family is `.rework` (the kernel hands it the family), not a second look-up by name. This file carries hand edits made after `y2026/build/b1/mkmodel.py` wrote it, and that generator reads `results/`: it is maintained by hand from now (mkmodel.py writes the same `.rework` form).

L057 (reviewer D14 2026-12-12): in 1 arm(s) every tax-prefix drop was vacuous and is gone: each dropped tax is made only in defs the arm's family does not reach (agentD14/vac6.py: agentD12/vac3.py / vac4.py R1-R7, with an inline family taken as its own struct literal, structure fields and local binders not counted as references, and no use of the earlier charges by the family), so the filter kept every charge.

L057 (reviewer D15 2026-12-12): the tax-prefix drop of the arm "1200 Impozitul pe venit (persoane juridice)" is removed: theorem dropVacuous2 (section L057D15) proves it kept every charge for all inputs.
-/

namespace MdGlobal.Y2026
open TaxKernel TaxKernel.Global

set_option linter.unusedVariables false in
/-- Charges the 2025 code of a filtered family books for taxes not read for 2026: listed grade C. -/
def droppedNotes (args : List String) (g : CanonGlobal) : List String :=
  (((MdGlobal.model.families.filter fun f => ["1200 Impozitul pe venit (persoane juridice)", "1200 Impozit reținut la sursă (servicii) (pass 9)"].contains f.name).flatMap fun f => f.run args g []).filter
    fun ch => ["withholding tax on payments abroad", "Taxa pe valoarea adăugată"].any fun t => ch.tax.startsWith t).map (fun ch => ch.tax) |>.eraseDups.map
    fun t => s!"{t}: 2026 not modelled (grade C)"

set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "1200 Impozitul pe venit (persoane juridice)" => .replace (List.map MdGlobal.Y2026.Texts.regimes <| (MdGlobal.model.families.filter ((·.id == some MdGlobal.FamilyIds.fam1200ImpozitulPeVenitPersoaneJuridice))).map fun f =>
      { f with run := fun a g p => (f.run a g p).map fun ch => { ch with statute := ch.statute ++ "; 2026: Codul fiscal consolidated text of 20.11.2026 (MF link) screened article by article for amendment notes in force 2025-2027 (Laws 214/2024, 187/2025, 139/2025, 140/2025, 228/2025, 318/2025, 12/2026, 41/2026, 54/2026, 111/2026, 112/2026, 235/2026, 247/2026). (Reviewer R15; builder B13, B)" } })
  | "1200 Impozit reținut la sursă (servicii) (pass 9)" => .rework (fun f =>
      { f with run := fun a g p => (f.run a g p).map fun ch => { ch with statute := ch.statute ++ "; 2026: Codul fiscal consolidated text of 20.11.2026 (MF link) screened article by article for amendment notes in force 2025-2027 (Laws 214/2024, 187/2025, 139/2025, 140/2025, 228/2025, 318/2025, 12/2026, 41/2026, 54/2026, 111/2026, 112/2026, 235/2026, 247/2026). (Reviewer R15; builder B13, B)" } })
  | "4100 impozitul pe bunurile imobiliare (Codul fiscal art. 280)" => .same "Codul fiscal, consolidated text of 20.11.2026: art. 280 alin. (1) lit. b) 0,3 % unchanged; the 2026 amendments change only procedure (reviewer R15, A) (kernel maintainer K2b)"
  | "1200 withholding on payments abroad (pass 6)" =>
    .same "Codul fiscal consolidated text of 20.11.2026 (MF link) screened article by article for amendment notes in force 2025-2027: art. 91 (1) 12 % on non-resident income of art. 71, 6 % on dividends, no note in force 2025-27 (research md 4, reviewer R15, A). The family's charge booked under 1100 (payments to individuals abroad) is the same art. 91 withholding (entry 4); entry 0 (gains of individuals, 2025 grade C) is unchanged too (research md 0, reviewer R15, A: arts. 39-42 carry no 2026 note) (builder B16)"
  | "5111 Taxa pe valoarea adăugată" =>
    .replace MdGlobal.Y2026.Consumption.families
  | "5121 Accize (Codul fiscal Titlul IV) (reviewer F1)" => .replace [MdGlobal.F1Excise2.family26]
  | "5200 Taxa pentru folosirea drumurilor (reviewer F2)" => .replace [MdGlobal.Y2026.Texts.roadFamily26]
  | "2200 Contribuții de asigurări sociale de stat (angajator) (reviewer F3)" => .replace [MdGlobal.F3Wages10.family26]
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .same "Codul fiscal, consolidated text of 20.11.2026 (Ministry of Finance link, https://demo.weblex.md/item/view/iddbtype/1/id/LPLP199704241163/specialview/1/ref/mf), screened article by article for amendment notes in force 2025-2027: art. 15 lit. a) 12 %, art. 33 (1) personal exemption 29 700 lei below 360 000 lei and art. 35 9 900 lei per dependant carry no 2026 note (y2026/research/md.json pit, reviewer R15, A). Ordinary employee health premium: Legea 321/2025 art. 4(1), contribuție procentuală la salariu și la alte recompense ... în mărime de 9,0%; deduction under Codul fiscal art. 35^2(1). Not applied (no input): art. 33 (1^1) as amended by Legea 187/2025 (income of cap. 10^2 and 10^3 counts in the 360 000 lei test from 1.1.2026) and the art. 35^2 (6) education deduction of Legea 318/2025. The 6 % final withholding on dividends and interest: carried forward, 2026 unverified (Y26, 2026-11-26)",
    families := familyYear,
    extra := MdGlobal.Y2026.Texts.extra,
    absent := [] ++ [{ oecd := .estate, why := "4300: not levied in 2026: Codul fiscal art. 20 lit. i) (consolidated text of 20.11.2026): non-taxable income includes \"patrimoniul primit de către persoanele fizice cetăţeni ai Republicii Moldova cu titlu de donaţie sau de moştenire\", except money donated under art. 90¹ alin. (3¹), which bears a 6 % income tax withheld by the payer (read by Anikor, global-law#35); Deloitte Moldova Highlights 2026: no inheritance or estate tax" }] ++ [{ oecd := .other, why := "6000: not levied in 2025 and 2026: reviewer RF 2026-11-23: OECD Global Revenue Statistics (dataflow DSD_REV_COMP_GLOBAL@DF_RSGLOBAL, MDA, general government S13, heading 6000, % of GDP): 2022 0.000, 2023 0.000, 2024 0.000; nil (under 0.001 % of GDP) in every year published, so no tax is booked under this heading around the 2025-26 model years.  Grade B (dataset, no tax guide reviewed in 2026 contradicts). (reviewer X1)" }],
    notes := ["MD 2026: kernel 2.10.0 dated model; family statuses in MdGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => MdGlobal.F3Wages10.notes26 g ++ MdGlobal.Y2026.Texts.roadNotes26 g ++ MdGlobal.Y2026.Texts.notes g ++ MdGlobal.F1Excise2.notes26 g ++ MdGlobal.RealProperty.notes g ++ [] ++ droppedNotes args g }

def model : GlobalModel := MdGlobal.model.forYear plan

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (MdGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == 2026

-- provenance: property (each reworked arm is keyed to exactly one 2025 family: `.rework` = the generated by-name `.replace`, FamilyYear.rework_eq_replace)
#guard ["1200 Impozit reținut la sursă (servicii) (pass 9)"].all fun n => (MdGlobal.model.families.filter (·.name == n)).length == 1
-- provenance: property (L057 reviewer D13: on the base and year models, picking a family by its typed id selects exactly the families its printed name did)
#guard MdGlobal.model.families.all fun f => (f.name == "1200 Impozitul pe venit (persoane juridice)") == (f.id == some MdGlobal.FamilyIds.fam1200ImpozitulPeVenitPersoaneJuridice)
#guard model.families.all fun f => (f.name == "1200 Impozitul pe venit (persoane juridice)") == (f.id == some MdGlobal.FamilyIds.fam1200ImpozitulPeVenitPersoaneJuridice)
section L057D15
open TaxKernel TaxKernel.Global

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- L057 (reviewer D15 2026-12-12): the tax-prefix drop that reviewer D14 removed from the arm "1200 Impozit reținut la sursă (servicii) (pass 9)" on a static analysis (agentD14/vac6.py) is vacuous for all inputs: every family the arm rewrites keeps all its charges under that drop, so the plan with and without it is the same. -/
theorem dropVacuous1 : ∀ f ∈ MdGlobal.model.families, f.name = "1200 Impozit reținut la sursă (servicii) (pass 9)" →
    ∀ a g p, ((f.run a g p).filter fun ch => !(["withholding tax on payments abroad", "Taxa pe valoarea adăugată"].any fun t => ch.tax.startsWith t)) = f.run a g p := by
  simp only [MdGlobal.Capital.families, MdGlobal.Consumption.families, MdGlobal.Corporate.families, MdGlobal.Other.families, MdGlobal.Property.families, MdGlobal.Social.families, MdGlobal.Wealth.families, MdGlobal.base, MdGlobal.model, GlobalModel.ofCountry, List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, true_and]
  repeat' apply And.intro
  all_goals intro hn
  all_goals (try (exfalso; revert hn; decide))
  all_goals (intro a g p; apply List.filter_taxPrefix_vacuous)
  all_goals (try simp only [List.forall_mem_map, List.not_mem_nil, false_implies, implies_true, and_true, List.forall_mem_ite, Wht.charges])
  all_goals (try simp [Wht.chargeOf_tax, MdGlobal.Corporate.p9wht2])
  all_goals (try (intros; simp_all [Wht.chargeOf_tax, ExciseRule.toCharge_tax, VehicleTax.toChargeIn_tax, charge_tax, flatCharge_tax, Charge.withIdOpt_tax, CorpRegime.citCharge_tax, Vat.basketCharge_oecd_tax, Vat.businessCharge_oecd_tax, MdGlobal.Corporate.p9wht2]))
  all_goals (try (intros; split <;> simp_all [Wht.chargeOf_tax, ExciseRule.toCharge_tax, VehicleTax.toChargeIn_tax, charge_tax, flatCharge_tax, Charge.withIdOpt_tax, CorpRegime.citCharge_tax, Vat.basketCharge_oecd_tax, Vat.businessCharge_oecd_tax, MdGlobal.Corporate.p9wht2]))
  all_goals (try (intros; split <;> split <;> simp_all [Wht.chargeOf_tax, ExciseRule.toCharge_tax, VehicleTax.toChargeIn_tax, charge_tax, flatCharge_tax, Charge.withIdOpt_tax, CorpRegime.citCharge_tax, Vat.basketCharge_oecd_tax, Vat.businessCharge_oecd_tax, MdGlobal.Corporate.p9wht2]))

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- L057 (reviewer D15 2026-12-12): the tax-prefix drop of the arm "1200 Impozitul pe venit (persoane juridice)" (left by reviewer D14) is vacuous for all inputs: every family the arm rewrites keeps all its charges under it, so the drop is removed and the plan is the same. -/
theorem dropVacuous2 : ∀ f ∈ MdGlobal.model.families, f.id = some MdGlobal.FamilyIds.fam1200ImpozitulPeVenitPersoaneJuridice →
    ∀ a g p, ((f.run a g p).filter fun ch => !(["withholding tax on payments abroad", "Taxa pe valoarea adăugată"].any fun t => ch.tax.startsWith t)) = f.run a g p := by
  simp only [MdGlobal.Capital.families, MdGlobal.Consumption.families, MdGlobal.Corporate.families, MdGlobal.Other.families, MdGlobal.Property.families, MdGlobal.Social.families, MdGlobal.Wealth.families, MdGlobal.base, MdGlobal.model, GlobalModel.ofCountry, List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, true_and]
  repeat' apply And.intro
  all_goals intro hn
  all_goals (try (exfalso; revert hn; decide))
  all_goals (intro a g p; apply List.filter_taxPrefix_vacuous)
  all_goals (try simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, List.forall_mem_ite])
  all_goals (try simp [CorpRegime.citCharge_tax, MdGlobal.Corporate.cit])
  all_goals (try (intros; simp_all [Wht.chargeOf_tax, ExciseRule.toCharge_tax, VehicleTax.toChargeIn_tax, charge_tax, flatCharge_tax, Charge.withIdOpt_tax, CorpRegime.citCharge_tax, Vat.basketCharge_oecd_tax, Vat.businessCharge_oecd_tax, MdGlobal.Corporate.cit]))
  all_goals (try (intros; split <;> simp_all [Wht.chargeOf_tax, ExciseRule.toCharge_tax, VehicleTax.toChargeIn_tax, charge_tax, flatCharge_tax, Charge.withIdOpt_tax, CorpRegime.citCharge_tax, Vat.basketCharge_oecd_tax, Vat.businessCharge_oecd_tax, MdGlobal.Corporate.cit]))
  all_goals (try (intros; split <;> split <;> simp_all [Wht.chargeOf_tax, ExciseRule.toCharge_tax, VehicleTax.toChargeIn_tax, charge_tax, flatCharge_tax, Charge.withIdOpt_tax, CorpRegime.citCharge_tax, Vat.basketCharge_oecd_tax, Vat.businessCharge_oecd_tax, MdGlobal.Corporate.cit]))

end L057D15

end MdGlobal.Y2026

namespace MdGlobal
open TaxKernel TaxKernel.Global

/-- MD with its tax years: 2025 (the released model, unchanged) and 2026. -/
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

end MdGlobal
