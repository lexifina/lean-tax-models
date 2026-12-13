import SeGlobal.Model
import SeGlobal.Y2026.Property
import SeGlobal.Y2026.Consumption
import SeGlobal.Y2026.Social
import SeGlobal.Y2026.PitLine
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Sweden: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: `y2026/research/se.json` (sweden-law HEAD) and RESEARCH_ERRATA 2026-11-22. Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/se_cfg.json`.

| 2025 family | 2026 |
|---|---|
| PIT | changed (B) | skiktgräns 643 000, pbb 59 200, ibb 83 400; JSA steps, 66+, kommunalskatt at 2025 values |
| 5111 mervärdesskatt | changed (Y2026/Consumption.lean): food 6 % from 2026-04-01; excises dropped C | ML 9 kap. 19 § (Lag 2026:118) |
| 1200 CIT | unchanged | IL 65 kap. 10 § |
| 2200/3000 employer | changed (Y2026/Social.lean): 18,80 % + 12,62 % | SAL 2 kap. 26 §, LAL 3 § |
| others | unknown | |

L057 (reviewer D12 2026-12-12): converted in place by `the build tools`: an arm that rewrites its own 2025 family is `.rework` (the kernel hands it the family), not a second look-up by name. This file carries hand edits made after `y2026/build/b1/mkmodel.py` wrote it, and that generator reads `results/`: it is maintained by hand from now (mkmodel.py writes the same `.rework` form).

L057 (reviewer D12 2026-12-12): 1 arm(s) whose every tax-prefix drop was vacuous are `.same` again: each dropped tax is made at one site, in a def the arm's 2025 family does not reach (agentD12/vac3.py R1-R6), so the filter kept every charge and `Family.reuse` cites the evidence exactly as the arm did.

L057 (reviewer D12 2026-12-12): in 1 reworked arm(s) the tax-prefix drop was vacuous and is gone: each dropped tax is made only in defs the arm's 2025 family does not reach (agentD12/vac3.py R1-R7), so the filter kept every charge.

L057 (reviewer D12 2026-12-12): in 2 `.replace` arm(s) of year families the tax-prefix drop was vacuous and is gone (2 generated wrapper(s) now `.replace (LIST)`): each dropped tax is made only in defs those families do not reach (agentD12/vac4.py), so the filter kept every charge.

L057 (reviewer D14 2026-12-12): in 3 arm(s) every tax-prefix drop was vacuous and is gone: each dropped tax is made only in defs the arm's family does not reach (agentD14/vac6.py: agentD12/vac3.py / vac4.py R1-R7, with an inline family taken as its own struct literal, structure fields and local binders not counted as references, and no use of the earlier charges by the family), so the filter kept every charge.
-/

namespace SeGlobal.Y2026
open TaxKernel TaxKernel.Global

set_option linter.unusedVariables false in
/-- Charges the 2025 code of a filtered family books for taxes not read for 2026: listed grade C. -/
def droppedNotes (args : List String) (g : CanonGlobal) : List String :=
  (((SeGlobal.model.families.filter fun f => ["1200 Statlig inkomstskatt för juridiska personer", "1100 Kapitalvinstskatt (inkomst av kapital)", "1200 Kupongskatt (pass 8)", "5200 Fordonsskatt (pass 10; 9 a § window, pass 17)", "4400 Stämpelskatt (lagfart)", "5111 mervärdesskatt", "2200/3000 employer contributions"].contains f.name).flatMap fun f => f.run args g []).filter
    fun ch => ["Withholding on interest, royalties, services", "Kommunal fastighetsavgift (småhus)"].any fun t => ch.tax.startsWith t).map (fun ch => ch.tax) |>.eraseDups.map
    fun t => s!"{t}: 2026 not modelled (grade C)"

set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "5111 mervärdesskatt" => .replace (SeGlobal.Y2026.Consumption.families)
  | "2200/3000 employer contributions" => .replace (SeGlobal.Y2026.Social.families)
  | "1200 Statlig inkomstskatt för juridiska personer" => .rework (fun f =>
      { f with run := fun a g p => (f.run a g p).map fun ch => { ch with statute := ch.statute ++ "; 2026: IL (1999:1229) 65 kap. 10 § at sweden-law HEAD: 20,6 procent, Lag (2018:1206), no later amendment (A; RESEARCH_ERRATA 2026-11-22)" } })
  | "1100 Kapitalvinstskatt (inkomst av kapital)" => .rework (fun f =>
      { f with run := fun a g p =>
          let baseCh := (f.run a g p).map fun ch => { ch with statute := ch.statute ++ "; 2026: IL 65 kap. 7 § (30 %) and 45 kap. 33 § in the sweden-law consolidated texts dated 2026 (research reviewer H errata, A; builder 4)" }
          let penCap := max (TaxKernel.K.«sePensionCapitalBase».int g.raw) ((g.household.int? "sePensionCapitalBase").getD 0)
          -- Lag (1990:661) om avkastningsskatt på pensionsmedel 3 d § and 9 § (2026):
          -- 2025 average SLR = 2.36 % (Riksgälden, >= 0.50 % floor); tax = 15 % of base.
          let penCh := if g.entity != .company && penCap > 0 then
              let yieldBase := penCap * 236 / 10000
              [charge .pit "Avkastningsskatt på pensionsmedel" penCap (fun _ => yieldBase) (fun b => b * 15 / 100)
                (event := "pension capital base 2026")
                (statute := "Lag (1990:661) 3 d § (2025 avg SLR 2.36 %, floor 0.50 %), 9 § (15 %)")]
            else []
          baseCh ++ penCh })
  | "1200 Kupongskatt (pass 8)" => .rework (fun f =>
      { f with run := fun a g p => (f.run a g p).map fun ch => { ch with statute := ch.statute ++ "; 2026: kupongskattelag 5 § (30 %) in the 2026 text; Lag 2026:840 only adds a 4 § exemption for foreign states (research reviewer H errata, A; builder 4)" } })
  | "5200 Fordonsskatt (pass 10; 9 a § window, pass 17)" => .same "vägtrafikskattelag 2 kap. 7-10 §§ in the 2026 text (research reviewer H errata, A; builder 4)"
  | "4400 Stämpelskatt (lagfart)" => .rework (fun f =>
      { f with run := fun a g p => (f.run a g p).map fun ch => { ch with statute := ch.statute ++ "; 2026: stämpelskattelag 8 § in the 2026 text (research reviewer H errata, A; builder 4)" } })
  | "1200 Withholding on interest, royalties, services (pass 8)" =>
    .same "IL 6 kap. 11 § and 65 kap. 10 § 20,6 % (consolidation 1.10.2026); 6:11 amended by Lag (2026:114), its scope not compared with the earlier version (errata reviewer H6 se 6, B)"
  | "4100 Kommunal fastighetsavgift" =>
    .replace SeGlobal.Y2026.Property.families
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun args c => pitLine26 args c.raw) "Skatteverket Belopp och procent 2026 (RESEARCH_ERRATA se pit, A): skiktgräns 643 000 (IL 65 kap. 5 §), prisbasbelopp 59 200, inkomstbasbelopp 83 400 (1.x copy SeGlobal/Y2026/Pit, yearParams 2026); jobbskatteavdrag steps, 66+ formulas and Stockholm kommunalskatt kept at 2025 values (builder query), so B",
    families := familyYear,
    absent := [{ oecd := .wealth, why := "\"The Swedish wealth tax was abolished as of 1 January 2007\" (PwC individual other taxes 11.8.2026). (builder B13)" }, { oecd := .estate, why := "\"There are no inheritance, estate, or gift taxes in Sweden\" (PwC 11.8.2026). (builder B13)" }],
    notes := ["Sweden 2026: kernel 2.10.0 dated model; family statuses in SeGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => SeGlobal.Property.stampUnsupported g ++ SeGlobal.Y2026.Consumption.unsupported args g ++ SeGlobal.Y2026.Social.unsupported args g ++ SeGlobal.Corporate.unsupported args g ++ droppedNotes args g }

def model : GlobalModel := SeGlobal.model.forYear plan

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (SeGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == 2026

-- provenance: property (each reworked arm is keyed to exactly one 2025 family: `.rework` = the generated by-name `.replace`, FamilyYear.rework_eq_replace)
#guard ["1200 Statlig inkomstskatt för juridiska personer", "1100 Kapitalvinstskatt (inkomst av kapital)", "1200 Kupongskatt (pass 8)", "4400 Stämpelskatt (lagfart)"].all fun n => (SeGlobal.model.families.filter (·.name == n)).length == 1
section L057D15
open TaxKernel TaxKernel.Global

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- L057 (reviewer D15 2026-12-12): the tax-prefix drop that reviewer D14 removed from the arm "1200 Statlig inkomstskatt för juridiska personer" on a static analysis (agentD14/vac6.py) is vacuous for all inputs: every family the arm rewrites keeps all its charges under that drop, so the plan with and without it is the same. -/
theorem dropVacuous1 : ∀ f ∈ SeGlobal.model.families, f.name = "1200 Statlig inkomstskatt för juridiska personer" →
    ∀ a g p, ((f.run a g p).filter fun ch => !(["Withholding on interest, royalties, services", "Kommunal fastighetsavgift (småhus)"].any fun t => ch.tax.startsWith t)) = f.run a g p := by
  simp only [SeGlobal.Capital.families, SeGlobal.Consumption.families, SeGlobal.Corporate.families, SeGlobal.Other.families, SeGlobal.Property.families, SeGlobal.Social.families, SeGlobal.Wealth.families, SeGlobal.base, SeGlobal.model, GlobalModel.ofLine, List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, true_and]
  repeat' apply And.intro
  all_goals intro hn
  all_goals (try (exfalso; revert hn; decide))
  all_goals (intro a g p; apply List.filter_taxPrefix_vacuous)
  all_goals (try simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, List.forall_mem_ite])
  all_goals (try simp [CorpRegime.citCharge_tax, SeGlobal.Corporate.cit])
  all_goals (try (intros; simp_all [Wht.chargeOf_tax, ExciseRule.toCharge_tax, VehicleTax.toChargeIn_tax, charge_tax, flatCharge_tax, Charge.withIdOpt_tax, CorpRegime.citCharge_tax, Vat.basketCharge_oecd_tax, Vat.businessCharge_oecd_tax, SeGlobal.Corporate.cit, SeGlobal.Corporate.p8wht, SeGlobal.Property.p6stamp, SeGlobal.Property.stampCharges, SeGlobal.Property.stampComparisonValue, SeGlobal.Property.stampProfileAmount, SeGlobal.Property.stampYear]))
  all_goals (try (intros; split <;> simp_all [Wht.chargeOf_tax, ExciseRule.toCharge_tax, VehicleTax.toChargeIn_tax, charge_tax, flatCharge_tax, Charge.withIdOpt_tax, CorpRegime.citCharge_tax, Vat.basketCharge_oecd_tax, Vat.businessCharge_oecd_tax, SeGlobal.Corporate.cit, SeGlobal.Corporate.p8wht, SeGlobal.Property.p6stamp, SeGlobal.Property.stampCharges, SeGlobal.Property.stampComparisonValue, SeGlobal.Property.stampProfileAmount, SeGlobal.Property.stampYear]))
  all_goals (try (intros; split <;> split <;> simp_all [Wht.chargeOf_tax, ExciseRule.toCharge_tax, VehicleTax.toChargeIn_tax, charge_tax, flatCharge_tax, Charge.withIdOpt_tax, CorpRegime.citCharge_tax, Vat.basketCharge_oecd_tax, Vat.businessCharge_oecd_tax, SeGlobal.Corporate.cit, SeGlobal.Corporate.p8wht, SeGlobal.Property.p6stamp, SeGlobal.Property.stampCharges, SeGlobal.Property.stampComparisonValue, SeGlobal.Property.stampProfileAmount, SeGlobal.Property.stampYear]))

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- L057 (reviewer D15 2026-12-12): the tax-prefix drop that reviewer D14 removed from the arm "1200 Kupongskatt (pass 8)" on a static analysis (agentD14/vac6.py) is vacuous for all inputs: every family the arm rewrites keeps all its charges under that drop, so the plan with and without it is the same. -/
theorem dropVacuous2 : ∀ f ∈ SeGlobal.model.families, f.name = "1200 Kupongskatt (pass 8)" →
    ∀ a g p, ((f.run a g p).filter fun ch => !(["Withholding on interest, royalties, services", "Kommunal fastighetsavgift (småhus)"].any fun t => ch.tax.startsWith t)) = f.run a g p := by
  simp only [SeGlobal.Capital.families, SeGlobal.Consumption.families, SeGlobal.Corporate.families, SeGlobal.Other.families, SeGlobal.Property.families, SeGlobal.Social.families, SeGlobal.Wealth.families, SeGlobal.base, SeGlobal.model, GlobalModel.ofLine, List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, true_and]
  repeat' apply And.intro
  all_goals intro hn
  all_goals (try (exfalso; revert hn; decide))
  all_goals (intro a g p; apply List.filter_taxPrefix_vacuous)
  all_goals (try simp only [List.forall_mem_map, List.not_mem_nil, false_implies, implies_true, and_true, List.forall_mem_ite, Wht.charges])
  all_goals (try simp [Wht.chargeOf_tax, SeGlobal.Corporate.p8wht])
  all_goals (try (intros; simp_all [Wht.chargeOf_tax, ExciseRule.toCharge_tax, VehicleTax.toChargeIn_tax, charge_tax, flatCharge_tax, Charge.withIdOpt_tax, CorpRegime.citCharge_tax, Vat.basketCharge_oecd_tax, Vat.businessCharge_oecd_tax, SeGlobal.Corporate.cit, SeGlobal.Corporate.p8wht, SeGlobal.Property.p6stamp, SeGlobal.Property.stampCharges, SeGlobal.Property.stampComparisonValue, SeGlobal.Property.stampProfileAmount, SeGlobal.Property.stampYear]))
  all_goals (try (intros; split <;> simp_all [Wht.chargeOf_tax, ExciseRule.toCharge_tax, VehicleTax.toChargeIn_tax, charge_tax, flatCharge_tax, Charge.withIdOpt_tax, CorpRegime.citCharge_tax, Vat.basketCharge_oecd_tax, Vat.businessCharge_oecd_tax, SeGlobal.Corporate.cit, SeGlobal.Corporate.p8wht, SeGlobal.Property.p6stamp, SeGlobal.Property.stampCharges, SeGlobal.Property.stampComparisonValue, SeGlobal.Property.stampProfileAmount, SeGlobal.Property.stampYear]))
  all_goals (try (intros; split <;> split <;> simp_all [Wht.chargeOf_tax, ExciseRule.toCharge_tax, VehicleTax.toChargeIn_tax, charge_tax, flatCharge_tax, Charge.withIdOpt_tax, CorpRegime.citCharge_tax, Vat.basketCharge_oecd_tax, Vat.businessCharge_oecd_tax, SeGlobal.Corporate.cit, SeGlobal.Corporate.p8wht, SeGlobal.Property.p6stamp, SeGlobal.Property.stampCharges, SeGlobal.Property.stampComparisonValue, SeGlobal.Property.stampProfileAmount, SeGlobal.Property.stampYear]))

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- L057 (reviewer D15 2026-12-12): the tax-prefix drop that reviewer D14 removed from the arm "4400 Stämpelskatt (lagfart)" on a static analysis (agentD14/vac6.py) is vacuous for all inputs: every family the arm rewrites keeps all its charges under that drop, so the plan with and without it is the same. -/
theorem dropVacuous3 : ∀ f ∈ SeGlobal.model.families, f.name = "4400 Stämpelskatt (lagfart)" →
    ∀ a g p, ((f.run a g p).filter fun ch => !(["Withholding on interest, royalties, services", "Kommunal fastighetsavgift (småhus)"].any fun t => ch.tax.startsWith t)) = f.run a g p := by
  simp only [SeGlobal.Capital.families, SeGlobal.Consumption.families, SeGlobal.Corporate.families, SeGlobal.Other.families, SeGlobal.Property.families, SeGlobal.Social.families, SeGlobal.Wealth.families, SeGlobal.base, SeGlobal.model, GlobalModel.ofLine, List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, true_and]
  repeat' apply And.intro
  all_goals intro hn
  all_goals (try (exfalso; revert hn; decide))
  all_goals (intro a g p; apply List.filter_taxPrefix_vacuous)
  all_goals (try simp only [List.forall_mem_map, List.forall_mem_filter, List.forall_mem_ite, SeGlobal.Property.stampCharges, TransferDuty.charges])
  all_goals (try simp [charge_tax, SeGlobal.Property.p6stamp, SeGlobal.Property.p6stamp, SeGlobal.Property.stampComparisonValue, SeGlobal.Property.stampProfileAmount, SeGlobal.Property.stampYear])
  all_goals (try (intros; simp_all))
  all_goals (try (intros; split <;> simp_all [charge_tax]))
  all_goals (try (intros; split <;> split <;> simp_all [Wht.chargeOf_tax, ExciseRule.toCharge_tax, VehicleTax.toChargeIn_tax, charge_tax, flatCharge_tax, Charge.withIdOpt_tax, CorpRegime.citCharge_tax, Vat.basketCharge_oecd_tax, Vat.businessCharge_oecd_tax, SeGlobal.Property.p6stamp, SeGlobal.Corporate.cit, SeGlobal.Corporate.p8wht, SeGlobal.Property.p6stamp, SeGlobal.Property.stampCharges, SeGlobal.Property.stampComparisonValue, SeGlobal.Property.stampProfileAmount, SeGlobal.Property.stampYear]))

end L057D15

end SeGlobal.Y2026

namespace SeGlobal
open TaxKernel TaxKernel.Global

/-- Sweden with its tax years: 2025 (the released model, unchanged) and 2026. -/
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

end SeGlobal
