import TrGlobal.Model
import TrGlobal.Y2026.Pit
import TrGlobal.Y2026.Social
import TrGlobal.Y2026.Wealth
import TrGlobal.Y2026.Vehicles
import TrGlobal.Y2026.Payroll
import TrGlobal.Y2026.Consumption
import TrGlobal.FamilyIds

/-!
# Türkiye: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: `y2026/research/tr.json` (GVGT 332, AÜTK 2025/1, Kanun 7566) and RESEARCH_ERRATA 2026-11-22 (tr 3, pit). Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/tr_cfg.json`.

| 2025 family | 2026 |
|---|---|
| PIT (1.x) | changed (builder 3): hand-written 2026 PIT (Y2026/Pit.lean: GVGT 332 tariffs, minimum wage 33 030, ceiling 9 x, rent exemption 58 000) | `Y2026.Pit` |
| 2200 SGK işveren | changed: MYÖ employer 12 %, ceiling 9 x (Kanun 7566) | `Y2026.Social` |
| every other family | unknown (research unknown, or tables not read: VİV tariff, MTV tariff) |
| 4300 VİV + 4100 değerli konut | changed (A): VİVGT 57 exemptions 2.907.136 / 5.817.845 / 66.935, bands 3 / 10 / 25 / 55 M; EVGT 88 threshold 17.711.000, bands 26.567.000 / 35.425.000 | `Y2026.Wealth` |
| 5200 MTV | changed (A): 2025 tables x 1,1895, fractions dropped (CK 10783, MTVGT 58) | `Y2026.Vehicles` |
| 3000 çalışma izni harcı | changed (builder 6): TL 12.574,90 (HKGT 98) | `Y2026.Payroll` |
| 5111 KDV, 5121 ÖTV | KDV same (builder 6, H4); ÖTV changed B (builder 6, research H5 tr 10, 11): alcohol CK 10799 and the 3/7/2026 revaluation, cigarettes CK 11489, fuels CK 10799 / 11606 / 11822 (sliding scale 4/3-30/9/2026 C) | `Y2026.Consumption` |
| 4400 tapu harcı | unchanged A (builder 6, H4): kept by the grade filter |

L057 (reviewer D12 2026-12-12): converted in place by `the build tools`: an arm that rewrites its own 2025 family is `.rework` (the kernel hands it the family), not a second look-up by name. This file carries hand edits made after `y2026/build/b1/mkmodel.py` wrote it, and that generator reads `results/`: it is maintained by hand from now (mkmodel.py writes the same `.rework` form).

L057 (reviewer D12 2026-12-12): 1 arm(s) whose every tax-prefix drop was vacuous are `.same` again: each dropped tax is made at one site, in a def the arm's 2025 family does not reach (agentD12/vac3.py R1-R6), so the filter kept every charge and `Family.reuse` cites the evidence exactly as the arm did.

L057 (reviewer D12 2026-12-12): in 1 `.replace` arm(s) of year families the tax-prefix drop was vacuous and is gone (1 generated wrapper(s) now `.replace (LIST)`): each dropped tax is made only in defs those families do not reach (agentD12/vac4.py), so the filter kept every charge.

L057 (reviewer D14 2026-12-12): in 2 arm(s) every tax-prefix drop was vacuous and is gone (1 `.replace` wrapper(s) now `.replace (LIST)`): each dropped tax is made only in defs the arm's family does not reach (agentD14/vac6.py: agentD12/vac3.py / vac4.py R1-R7, with an inline family taken as its own struct literal, structure fields and local binders not counted as references, and no use of the earlier charges by the family), so the filter kept every charge.

L057 (reviewer D14 2026-12-12): in 1 arm(s) every tax-prefix drop was vacuous and is gone (1 `.replace` wrapper(s) now `.replace (LIST)`): each dropped tax is made only in defs the arm's family does not reach (agentD14/vac6.py: agentD12/vac3.py / vac4.py R1-R7, with an inline family taken as its own struct literal, structure fields and local binders not counted as references, and no use of the earlier charges by the family), so the filter kept every charge.

L057 (reviewer D15 2026-12-12): the tax-prefix drop of the arm "5200 motorlu taşıtlar vergisi" is removed: theorem dropVacuous4 (section L057D15) proves it kept every charge for all inputs.
-/

namespace TrGlobal.Y2026
open TaxKernel TaxKernel.Global

set_option linter.unusedVariables false in
/-- Charges the 2025 code of a filtered family books for taxes not read for 2026: listed grade C. -/
def droppedNotes (args : List String) (g : CanonGlobal) : List String :=
  (((TrGlobal.model.families.filter fun f => ["4400 tapu harcı, 4100 emlak vergisi", "1200 kurumlar vergisi", "2200 SGK işveren primleri", "4300 veraset ve intikal vergisi, 4100 değerli konut vergisi", "5200 motorlu taşıtlar vergisi", "3000 çalışma izni harcı"].contains f.name).flatMap fun f => f.run args g []).filter
    fun ch => ["Customs import duty (applied tariff, WTO IDB 2025)", "Özel Tüketim Vergisi (I) sayılı liste", "Özel Tüketim Vergisi (III) sayılı liste", "Özel Tüketim Vergisi (III) sayılı liste (A) cetveli", "Özel Tüketim Vergisi (III) sayılı liste (B) cetveli"].any fun t => ch.tax.startsWith t).map (fun ch => ch.tax) |>.eraseDups.map
    fun t => s!"{t}: 2026 not modelled (grade C)"

set_option linter.unusedVariables false in
def y26StaticRaw (j : Lean.Json) : Lean.Json :=
  match Lean.Json.parse ((j.compress.replace "\"year\":2026" "\"year\":2025").replace "\"date\":\"2026-" "\"date\":\"2025-") with
  | .ok r => r
  | .error _ => j

def y26StaticInput (g : CanonGlobal) : CanonGlobal :=
  { g with year := 2025, raw := y26StaticRaw g.raw, household := { g.household with year := 2025, raw := y26StaticRaw g.household.raw } }

def familyYear (n : String) : FamilyYear :=
  match n with
  | "2200 SGK işveren primleri" => .replace (TrGlobal.Y2026.socialFamilies26)
  | "4300 veraset ve intikal vergisi, 4100 değerli konut vergisi" => .replace (TrGlobal.Y2026.wealthFamilies26)
  | "5200 motorlu taşıtlar vergisi" => .replace (TrGlobal.Y2026.vehicleFamilies26)
  | "3000 çalışma izni harcı" => .replace ([TrGlobal.Y2026.payroll26])
  | "4400 tapu harcı, 4100 emlak vergisi" => .rework (fun f =>
      { f with run := fun a g p => (f.run a g p).map fun ch => { ch with statute := ch.statute ++ if ch.tax.startsWith "Tapu harcı" then "; 2026: Harçlar Kanunu tariff (4) 20 a) binde 20 for each of transferor and transferee kept by the 2026 tariff (HKGT Seri No 98 annex, in force 1.1.2026; errata reviewer H4, A)" else "; 2026: EVK 8 binde 1 / 2 (x 2 büyükşehir) unchanged in the turkey-law text of 2026-10-28 (research reviewer H errata, A); Law 7566 (4.12.2025) changes the revaluation of the tax values (an input)" } })
  | "1200 kurumlar vergisi" => .same "KVK 32 (1) %25, 32/C (1) %10 (non-resident withholding), md. 30 without a 2025-26 note in the turkey-law texts of 2026-10-28 (research reviewer H errata, A; builder 4)"
  | "5111 KDV, 5121 ÖTV" => .replace [TrGlobal.Y2026.consumption26]
  | "5123 customs import duty (WTO IDB 2025)" => .rework (fun f =>
      { f with run := fun a g p => (f.run a (y26StaticInput g) p).map fun ch =>
          { ch with statute := ch.statute ++ "; carried forward, 2026 unverified; excluded2025 family retained with2025 calendar input" } })
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun args c => (Pit.k26.computeWith args c).toJson) Pit.evidence,
    families := familyYear,
    absent := [],
    notes := ["Türkiye 2026: kernel 2.10.0 dated model; family statuses in TrGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => (if g.entity == .company then ["1200 KVK 32 (8) (Law 7582, 21.5.2026): %12,5 on production income applies to earnings of 2027 and later (Law 7582 md. 14 (c)); 2026 keeps the 1-point reduction (24 %), not modelled"] else []) ++ TrGlobal.Y2026.payrollUnsupported26 g ++ TrGlobal.Y2026.wealthNotes26 g ++ TrGlobal.Y2026.vehiclesNotes26 g ++ (if g.entity == .company || g.household.adults.any (·.wages > 0) then ["SGK employer: Treasury incentives, special-sector premiums and eligibility exceptions uncomputed; sgkFullYear declares360insured days; company payroll assumes equal insured earnings"] else []) ++ TrGlobal.Y2026.consumptionUnsupported26 g ++ droppedNotes args g }

def model : GlobalModel := TrGlobal.model.forYear plan

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (TrGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == 2026

-- provenance: property (each reworked arm is keyed to exactly one 2025 family: `.rework` = the generated by-name `.replace`, FamilyYear.rework_eq_replace)
#guard ["4400 tapu harcı, 4100 emlak vergisi", "5123 customs import duty (WTO IDB 2025)"].all fun n => (TrGlobal.model.families.filter (·.name == n)).length == 1
-- provenance: property (L057 reviewer D13: on the base and year models, picking a family by its typed id selects exactly the families its printed name did)
#guard TrGlobal.model.families.all fun f => (f.name == "4400 tapu harcı, 4100 emlak vergisi") == (f.id == some TrGlobal.FamilyIds.fam4400TapuHarc4100EmlakVergisi)
#guard model.families.all fun f => (f.name == "4400 tapu harcı, 4100 emlak vergisi") == (f.id == some TrGlobal.FamilyIds.fam4400TapuHarc4100EmlakVergisi)
section L057D15
open TaxKernel TaxKernel.Global

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- L057 (reviewer D15 2026-12-12): the tax-prefix drop that reviewer D14 removed from the arm "4300 veraset ve intikal vergisi, 4100 değerli konut vergisi" on a static analysis (agentD14/vac6.py) is vacuous for all inputs: every family the arm rewrites keeps all its charges under that drop, so the plan with and without it is the same. -/
theorem dropVacuous1 : ∀ f ∈ (TrGlobal.Y2026.wealthFamilies26),
    ∀ a g p, ((f.run a g p).filter fun ch => !(["Customs import duty (applied tariff, WTO IDB 2025)", "Özel Tüketim Vergisi (I) sayılı liste", "Özel Tüketim Vergisi (III) sayılı liste", "Özel Tüketim Vergisi (III) sayılı liste (A) cetveli", "Özel Tüketim Vergisi (III) sayılı liste (B) cetveli"].any fun t => ch.tax.startsWith t)) = f.run a g p := by
  simp only [TrGlobal.Y2026.wealthFamilies26, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' apply And.intro
  all_goals (intro a g p; apply List.filter_taxPrefix_vacuous)
  all_goals (try simp only [List.forall_mem_append, List.forall_mem_map, List.forall_mem_flatMap, TrGlobal.Y2026.wealth26, InheritanceTax.charges])
  all_goals (try simp [charge_tax, TrGlobal.Y2026.veraset26, TrGlobal.Y2026.ivazsiz26, TrGlobal.Y2026.dkSched26, TrGlobal.Y2026.dkTaxed26, TrGlobal.Y2026.dkThreshold26, TrGlobal.Y2026.ivazsiz26, TrGlobal.Y2026.veraset26, TrGlobal.Y2026.vivkSched26, TrGlobal.assetPersons, TrGlobal.ivazsiz, TrGlobal.noDescendants, TrGlobal.veraset])
  all_goals (try (intros; simp_all [Wht.chargeOf_tax, ExciseRule.toCharge_tax, VehicleTax.toChargeIn_tax, charge_tax, flatCharge_tax, Charge.withIdOpt_tax, CorpRegime.citCharge_tax, Vat.basketCharge_oecd_tax, Vat.businessCharge_oecd_tax, TrGlobal.Y2026.veraset26, TrGlobal.Y2026.ivazsiz26, TrGlobal.Y2026.dkSched26, TrGlobal.Y2026.dkTaxed26, TrGlobal.Y2026.dkThreshold26, TrGlobal.Y2026.ivazsiz26, TrGlobal.Y2026.payroll26, TrGlobal.Y2026.veraset26, TrGlobal.Y2026.vivkSched26, TrGlobal.Y2026.wealth26, TrGlobal.assetPersons, TrGlobal.emlak, TrGlobal.ivazsiz, TrGlobal.metropolitan, TrGlobal.noDescendants, TrGlobal.tapuHarci, TrGlobal.transfers, TrGlobal.veraset]))
  all_goals (try (intros; split <;> simp_all [Wht.chargeOf_tax, ExciseRule.toCharge_tax, VehicleTax.toChargeIn_tax, charge_tax, flatCharge_tax, Charge.withIdOpt_tax, CorpRegime.citCharge_tax, Vat.basketCharge_oecd_tax, Vat.businessCharge_oecd_tax, TrGlobal.Y2026.veraset26, TrGlobal.Y2026.ivazsiz26, TrGlobal.Y2026.dkSched26, TrGlobal.Y2026.dkTaxed26, TrGlobal.Y2026.dkThreshold26, TrGlobal.Y2026.ivazsiz26, TrGlobal.Y2026.payroll26, TrGlobal.Y2026.veraset26, TrGlobal.Y2026.vivkSched26, TrGlobal.Y2026.wealth26, TrGlobal.assetPersons, TrGlobal.emlak, TrGlobal.ivazsiz, TrGlobal.metropolitan, TrGlobal.noDescendants, TrGlobal.tapuHarci, TrGlobal.transfers, TrGlobal.veraset]))
  all_goals (try (intros; split <;> split <;> simp_all [Wht.chargeOf_tax, ExciseRule.toCharge_tax, VehicleTax.toChargeIn_tax, charge_tax, flatCharge_tax, Charge.withIdOpt_tax, CorpRegime.citCharge_tax, Vat.basketCharge_oecd_tax, Vat.businessCharge_oecd_tax, TrGlobal.Y2026.veraset26, TrGlobal.Y2026.ivazsiz26, TrGlobal.Y2026.dkSched26, TrGlobal.Y2026.dkTaxed26, TrGlobal.Y2026.dkThreshold26, TrGlobal.Y2026.ivazsiz26, TrGlobal.Y2026.payroll26, TrGlobal.Y2026.veraset26, TrGlobal.Y2026.vivkSched26, TrGlobal.Y2026.wealth26, TrGlobal.assetPersons, TrGlobal.emlak, TrGlobal.ivazsiz, TrGlobal.metropolitan, TrGlobal.noDescendants, TrGlobal.tapuHarci, TrGlobal.transfers, TrGlobal.veraset]))

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- L057 (reviewer D15 2026-12-12): the tax-prefix drop that reviewer D14 removed from the arm "3000 çalışma izni harcı" on a static analysis (agentD14/vac6.py) is vacuous for all inputs: every family the arm rewrites keeps all its charges under that drop, so the plan with and without it is the same. -/
theorem dropVacuous2 : ∀ f ∈ ([TrGlobal.Y2026.payroll26]),
    ∀ a g p, ((f.run a g p).filter fun ch => !(["Customs import duty (applied tariff, WTO IDB 2025)", "Özel Tüketim Vergisi (I) sayılı liste", "Özel Tüketim Vergisi (III) sayılı liste", "Özel Tüketim Vergisi (III) sayılı liste (A) cetveli", "Özel Tüketim Vergisi (III) sayılı liste (B) cetveli"].any fun t => ch.tax.startsWith t)) = f.run a g p := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' apply And.intro
  all_goals (intro a g p; apply List.filter_taxPrefix_vacuous)
  all_goals (try simp only [List.forall_mem_append, List.forall_mem_cons, List.forall_mem_map, List.forall_mem_filter, List.forall_mem_flatMap, List.forall_mem_filterMap, List.not_mem_nil, false_implies, implies_true, and_true, List.forall_mem_ite, Wht.charges, exciseRuleCharges, vehicleTaxCharges, exciseRuleFamily, customsFamily])
  all_goals (try simp [TrGlobal.Y2026.payroll26])
  all_goals (try (intros; simp_all [charge_tax]))
  all_goals (try (intros; split <;> simp_all [Wht.chargeOf_tax, ExciseRule.toCharge_tax, VehicleTax.toChargeIn_tax, charge_tax, flatCharge_tax, Charge.withIdOpt_tax, CorpRegime.citCharge_tax, Vat.basketCharge_oecd_tax, Vat.businessCharge_oecd_tax, TrGlobal.Y2026.dkSched26, TrGlobal.Y2026.dkTaxed26, TrGlobal.Y2026.dkThreshold26, TrGlobal.Y2026.ivazsiz26, TrGlobal.Y2026.payroll26, TrGlobal.Y2026.veraset26, TrGlobal.Y2026.vivkSched26, TrGlobal.Y2026.wealth26, TrGlobal.assetPersons, TrGlobal.emlak, TrGlobal.ivazsiz, TrGlobal.metropolitan, TrGlobal.noDescendants, TrGlobal.tapuHarci, TrGlobal.transfers, TrGlobal.veraset]))
  all_goals (try (intros; split <;> split <;> simp_all [Wht.chargeOf_tax, ExciseRule.toCharge_tax, VehicleTax.toChargeIn_tax, charge_tax, flatCharge_tax, Charge.withIdOpt_tax, CorpRegime.citCharge_tax, Vat.basketCharge_oecd_tax, Vat.businessCharge_oecd_tax, TrGlobal.Y2026.dkSched26, TrGlobal.Y2026.dkTaxed26, TrGlobal.Y2026.dkThreshold26, TrGlobal.Y2026.ivazsiz26, TrGlobal.Y2026.payroll26, TrGlobal.Y2026.veraset26, TrGlobal.Y2026.vivkSched26, TrGlobal.Y2026.wealth26, TrGlobal.assetPersons, TrGlobal.emlak, TrGlobal.ivazsiz, TrGlobal.metropolitan, TrGlobal.noDescendants, TrGlobal.tapuHarci, TrGlobal.transfers, TrGlobal.veraset]))

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- L057 (reviewer D15 2026-12-12): the tax-prefix drop that reviewer D14 removed from the arm "4400 tapu harcı, 4100 emlak vergisi" on a static analysis (agentD14/vac6.py) is vacuous for all inputs: every family the arm rewrites keeps all its charges under that drop, so the plan with and without it is the same. -/
theorem dropVacuous3 : ∀ f ∈ TrGlobal.model.families, f.name = "4400 tapu harcı, 4100 emlak vergisi" →
    ∀ a g p, ((f.run a g p).filter fun ch => !(["Customs import duty (applied tariff, WTO IDB 2025)", "Özel Tüketim Vergisi (I) sayılı liste", "Özel Tüketim Vergisi (III) sayılı liste", "Özel Tüketim Vergisi (III) sayılı liste (A) cetveli", "Özel Tüketim Vergisi (III) sayılı liste (B) cetveli"].any fun t => ch.tax.startsWith t)) = f.run a g p := by
  simp only [TrGlobal.model, GlobalModel.ofCountry, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' apply And.intro
  all_goals intro hn
  all_goals (try (exfalso; revert hn; decide))
  all_goals (intro a g p; apply List.filter_taxPrefix_vacuous)
  all_goals (try simp only [List.forall_mem_append, List.forall_mem_map, List.forall_mem_filter, TrGlobal.transfers, TransferDuty.charges, PropertyTax.charges])
  all_goals (try simp [charge_tax, TrGlobal.tapuHarci, TrGlobal.emlak, TrGlobal.emlak, TrGlobal.metropolitan, TrGlobal.tapuHarci])
  all_goals (try (intros; simp_all [Wht.chargeOf_tax, ExciseRule.toCharge_tax, VehicleTax.toChargeIn_tax, charge_tax, flatCharge_tax, Charge.withIdOpt_tax, CorpRegime.citCharge_tax, Vat.basketCharge_oecd_tax, Vat.businessCharge_oecd_tax, TrGlobal.tapuHarci, TrGlobal.emlak, TrGlobal.Y2026.dkSched26, TrGlobal.Y2026.dkTaxed26, TrGlobal.Y2026.dkThreshold26, TrGlobal.Y2026.ivazsiz26, TrGlobal.Y2026.payroll26, TrGlobal.Y2026.veraset26, TrGlobal.Y2026.vivkSched26, TrGlobal.Y2026.wealth26, TrGlobal.assetPersons, TrGlobal.emlak, TrGlobal.ivazsiz, TrGlobal.metropolitan, TrGlobal.noDescendants, TrGlobal.tapuHarci, TrGlobal.transfers, TrGlobal.veraset]))
  all_goals (try (intros; split <;> simp_all [Wht.chargeOf_tax, ExciseRule.toCharge_tax, VehicleTax.toChargeIn_tax, charge_tax, flatCharge_tax, Charge.withIdOpt_tax, CorpRegime.citCharge_tax, Vat.basketCharge_oecd_tax, Vat.businessCharge_oecd_tax, TrGlobal.tapuHarci, TrGlobal.emlak, TrGlobal.Y2026.dkSched26, TrGlobal.Y2026.dkTaxed26, TrGlobal.Y2026.dkThreshold26, TrGlobal.Y2026.ivazsiz26, TrGlobal.Y2026.payroll26, TrGlobal.Y2026.veraset26, TrGlobal.Y2026.vivkSched26, TrGlobal.Y2026.wealth26, TrGlobal.assetPersons, TrGlobal.emlak, TrGlobal.ivazsiz, TrGlobal.metropolitan, TrGlobal.noDescendants, TrGlobal.tapuHarci, TrGlobal.transfers, TrGlobal.veraset]))
  all_goals (try (intros; split <;> split <;> simp_all [Wht.chargeOf_tax, ExciseRule.toCharge_tax, VehicleTax.toChargeIn_tax, charge_tax, flatCharge_tax, Charge.withIdOpt_tax, CorpRegime.citCharge_tax, Vat.basketCharge_oecd_tax, Vat.businessCharge_oecd_tax, TrGlobal.tapuHarci, TrGlobal.emlak, TrGlobal.Y2026.dkSched26, TrGlobal.Y2026.dkTaxed26, TrGlobal.Y2026.dkThreshold26, TrGlobal.Y2026.ivazsiz26, TrGlobal.Y2026.payroll26, TrGlobal.Y2026.veraset26, TrGlobal.Y2026.vivkSched26, TrGlobal.Y2026.wealth26, TrGlobal.assetPersons, TrGlobal.emlak, TrGlobal.ivazsiz, TrGlobal.metropolitan, TrGlobal.noDescendants, TrGlobal.tapuHarci, TrGlobal.transfers, TrGlobal.veraset]))

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- L057 (reviewer D15 2026-12-12): the tax-prefix drop of the arm "5200 motorlu taşıtlar vergisi" (left by reviewer D14) is vacuous for all inputs: every family the arm rewrites keeps all its charges under it, so the drop is removed and the plan is the same. -/
theorem dropVacuous4 : ∀ f ∈ (TrGlobal.Y2026.vehicleFamilies26),
    ∀ a g p, ((f.run a g p).filter fun ch => !(["Customs import duty (applied tariff, WTO IDB 2025)", "Özel Tüketim Vergisi (I) sayılı liste", "Özel Tüketim Vergisi (III) sayılı liste", "Özel Tüketim Vergisi (III) sayılı liste (A) cetveli", "Özel Tüketim Vergisi (III) sayılı liste (B) cetveli"].any fun t => ch.tax.startsWith t)) = f.run a g p := by
  simp only [TrGlobal.Y2026.vehicleFamilies26, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' apply And.intro
  all_goals (intro a g p; apply List.filter_taxPrefix_vacuous; intro c hc)
  all_goals (try simp only [TrGlobal.Y2026.vehicles26, TrGlobal.mtvConfirmedFamily, vehicleTaxFamily] at hc)
  all_goals (split at hc)
  all_goals (try simp at hc)
  all_goals (obtain ⟨r, hr, e⟩ := vehicleTaxCharges_tax _ _ _ c hc; rw [e]; clear hc e; revert r)
  all_goals (simp [TrGlobal.Y2026.mtv26, TrGlobal.Y2026.reval26, TrGlobal.mtvI1, TrGlobal.mtvI2, TrGlobal.mtvI3, TrGlobal.mtvI4, TrGlobal.mtvI5, TrGlobal.mtvI6, TrGlobal.mtvI7, TrGlobal.mtvI8, TrGlobal.mtvI9, TrGlobal.mtvI10, TrGlobal.mtvI11, TrGlobal.mtvI12, TrGlobal.mtvI13, TrGlobal.mtvI14, TrGlobal.mtvI15, TrGlobal.mtvI16, TrGlobal.mtvI17, TrGlobal.mtvI18, TrGlobal.mtvI19, TrGlobal.mtvI20, TrGlobal.mtvIA1, TrGlobal.mtvIA2, TrGlobal.mtvIA3, TrGlobal.mtvIA4, TrGlobal.mtvIA5, TrGlobal.mtvIA6, TrGlobal.mtvIA7, TrGlobal.mtvIA8, TrGlobal.mtvIA9, TrGlobal.mtvM1, TrGlobal.mtvM2, TrGlobal.mtvM3, TrGlobal.mtvM4, TrGlobal.mtvM0, TrGlobal.evOf, TrGlobal.evMoto, TrGlobal.mtvEV, TrGlobal.mtvMEV, TrGlobal.mtvIINonElectricFuels, TrGlobal.mtvIIRow, TrGlobal.mtvIIordinary, TrGlobal.mtvIIelectric, TrGlobal.mtv])

end L057D15

end TrGlobal.Y2026

namespace TrGlobal
open TaxKernel TaxKernel.Global

/-- Türkiye with its tax years: 2025 (the released model, unchanged) and 2026. -/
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

end TrGlobal
