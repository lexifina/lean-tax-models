import NzGlobal.Place
import NzGlobal.Model
import NzGlobal.Y2024.Model
import NzGlobal.ChargeIds

/-!
# New Zealand: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: `y2026/research/nz.json` (IRD pages Nov 2026) and the ITA 2007 versions of 2026 read for the 2025 build. Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/nz_cfg.json`.
Alcohol citation overlay: `cover/Y26D/tools/nz_alcohol_annotation_generator.py`,
from `cover/Y26D/generator_inputs/nz_alcohol_annotation2026.json`.

| 2025 family | 2026 |
|---|---|
| PIT (1.x) | unchanged (B): income year 2026-27 keeps the 2025-26 table (IRD) |
| 1200 company tax + NRWT | unchanged (ITA 2007 versions as at 1.1.2026 and 10.7.2026) |
| 5111 GST | kept (B); alcohol July 2026 indexation read; other excise C |
| stacked bright-line, customs | unknown |

L057 (reviewer D12 2026-12-12): converted in place by `the build tools`: an arm that rewrites its own 2025 family is `.rework` (the kernel hands it the family), not a second look-up by name. This file carries hand edits made after `y2026/build/b1/mkmodel.py` wrote it, and that generator reads `results/`: it is maintained by hand from now (mkmodel.py writes the same `.rework` form).

L057 (reviewer D14 2026-12-12): in 1 arm(s) every tax-prefix drop was vacuous and is gone: each dropped tax is made only in defs the arm's family does not reach (agentD14/vac6.py: agentD12/vac3.py / vac4.py R1-R7, with an inline family taken as its own struct literal, structure fields and local binders not counted as references, and no use of the earlier charges by the family), so the filter kept every charge.

L057 (reviewer D16 2026-12-12): the arm "5111 GST; 5121 excise duty" drops the smoking-tobacco excise charge by its typed id
(`NzGlobal.ChargeIds.ExciseDutySmokingTobacco`, set by its one maker in this family, the `nzOther` excise record), no
longer by the tax-text prefixes "Bright-line test: ...", "Customs import duty ..." and "Excise duty (smoking tobacco)":
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
theorem `dropVacuousD16` (section L057D16) proves the first two kept every charge of the family for all inputs, and the
`#guard`s there check on a probe that the typed drop selects the same charges as the third prefix and that it occurs.
-/

namespace NzGlobal.Y2026
open TaxKernel TaxKernel.Global

set_option linter.unusedVariables false in
/-- Charges the 2025 code of a filtered family books for taxes not read for 2026: listed grade C. -/
def droppedNotes (args : List String) (g : CanonGlobal) : List String :=
  (((NzGlobal.model.families.filter fun f => ["5111 GST; 5121 excise duty", "1200 corporate income tax and withholding"].contains f.name).flatMap fun f => f.run args g []).filter
    fun ch => ["Bright-line test: residential land sold within 2 years (income)", "Customs import duty (applied tariff, WTO IDB 2025)", "Excise duty (smoking tobacco)"].any fun t => ch.tax.startsWith t).map (fun ch => ch.tax) |>.eraseDups.map
    fun t => s!"{t}: 2026 not modelled (grade C)"

set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "5111 GST; 5121 excise duty" => .rework (fun f =>
      { f with run := fun a g p => ((f.run a g p).filter fun ch => !ch.isId NzGlobal.ChargeIds.ExciseDutySmokingTobacco).map fun ch => { ch with statute := ch.statute ++ (if ch.isId NzGlobal.ChargeIds.ExciseDutyAlcohol then "; July 2026 alcohol rate indexation read: Excise and Excise-equivalent Duties Table (Alcoholic Beverages Indexation) Amendment Order 2026 cls. 2 and 4(1), effective 2026-07-01; https://www.customs.govt.nz/media/hghdwtzg/ccs260403-oic-alcoholic-beverage-excise-2026-fa.pdf; earlier-period rates, product eligibility and rounding unchanged" else if (["Excise", "Excise duty (alcohol)", "Excise duty (cigarettes)", "Excise duty (motor spirit)"].any fun t => ch.tax.startsWith t) then "; 2026: carried forward, 2026 unverified (Y26, 2026-11-26)" else "; 2026: IRD GST page (Nov 2026): 15 % (GST Act s. 8 (1) not read in a 2026 version): B") } })
  | "1200 corporate income tax and withholding" => .rework (fun f =>
      { f with run := fun a g p => (f.run a g p).map fun ch => { ch with statute := ch.statute ++ (if (["Excise", "Excise duty (alcohol)", "Excise duty (cigarettes)", "Excise duty (motor spirit)"].any fun t => ch.tax.startsWith t) then "; 2026: carried forward, 2026 unverified (Y26, 2026-11-26)" else "; 2026: Income Tax Act 2007 Sch. 1 Part A cl. 2 (28 %) read in the version as at 10 July 2026 (unchanged since 2011, A); ss. RF 7, RF 8 (NRWT 15 % / 30 %) read in the official version as at 1 January 2026 (B) (both read for the 2025 build, NzGlobal/Corporate.lean)") } })
  | "5123 customs import duty (WTO IDB 2025)" =>
    .same "WTO IDB 2026 notification identical to 2025 on the 22 HS6 subheadings (2716 electricity: no rate either year; reviewer M5, B)"
  | "1100 income stacked on the 1.x income tax" =>
    -- withStack family (PATTERN 2): rebuilt on this key's PIT (.same: the 1.x NzTax as in 2025-26), never reused
    .replace (((NzGlobal.model0.withStack NzGlobal.Stack.rules).families.filter (·.id == some TaxKernel.Global.stackFamilyId)).map fun f =>
      { f with run := fun a g p => (f.run a g p).map fun ch => { ch with statute := ch.statute ++ (if (["Excise", "Excise duty (alcohol)", "Excise duty (cigarettes)", "Excise duty (motor spirit)"].any fun t => ch.tax.startsWith t) then "; 2026: carried forward, 2026 unverified (Y26, 2026-11-26)" else "; 2026: Inland Revenue bright-line page (sitemap lastmod 31.3.2026, read 23.11.2026): the 2-year period for sales on or after 1.7.2024, no later change announced; ITA 2007 not re-read (legislation.govt.nz refuses the build server) (reviewer R6; builder B8, B); stacked on this key's PIT (.same)") } })
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .same "income year 2026-27: IRD tax-rates page (Nov 2026, citing April 2026 guides) keeps the 'From 1 April 2025' table (10.5 / 17.5 / 30 / 33 / 39 % at 15 600 / 53 500 / 78 100 / 180 000) and IETC as modelled (official secondary, ITA 2007 Sch. 1 not read: B); ACC earners' levy, FTC and Best Start 2026-27 not read (2025-26 values kept)",
    families := familyYear,
    absent := [{ oecd := .estate, why := "2026-11-23: OECD Global Revenue Statistics (dataflow DSD_REV_COMP_GLOBAL@DF_RSGLOBAL, NZL, general government S13, heading 4300, % of GDP): 2022 0.000, 2023 0.000, 2024 0.000; nil (under 0.001 % o ... (builder X2)" }, { oecd := .wealth, why := "2026-11-23: OECD Global Revenue Statistics (dataflow DSD_REV_COMP_GLOBAL@DF_RSGLOBAL, NZL, general government S13, heading 4200, % of GDP): 2022 0.000, 2023 0.000, 2024 0.000; nil (under 0.001 % o ... (builder X2)" }, { oecd := .transactions, why := "PwC WWTS New Zealand reviewed 6.7.2026: \"Stamp duty has been abolished in respect of instruments executed after 20 May 1999.\" No land transfer duty in 2026 (the bright-line test is income tax, ent ... (builder B15)" }, { oecd := .sscEmployer, why := "No social security contributions; ACC levies are non-tax compulsory payments in OECD Revenue Statistics. 2026: every version of the Accident Compensation Act 2001 in the window read in new-zealand-law (Statutes Amendment Act 2025 ss 43, 286, 331; SL 2025/238; Taxation (Annual Rates for 2025-26 ...) Act 2026 s 245; editorial) is administrative (reviewer R1, B; builder B1)" }],
    notes := ["New Zealand 2026: kernel 2.10.0 dated model; family statuses in NzGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => [] ++ droppedNotes args g }

/-- Council rates on a home (2 Dec 2026). Rates are set by each council under the Local Government (Rating) Act
2002 (its sections were not readable on legislation.govt.nz on 2 Dec 2026). Booked here: Auckland Council, the
largest council, «Rates setting 2026/2027», resolution of the Governing Body of 30 June 2026 (the council's meeting
portal, read 2 Dec 2026), all amounts including GST: «a Uniform Annual General Charge be set, for all rateable land,
at $663 (including GST) per separately used or inhabited part of a rating unit»; general rate on capital value,
Urban residential 0.00245841 in the dollar; Water Quality Targeted Rate 0.00001116, Natural Environment Targeted
Rate 0.00003567 and Climate Action Transport Targeted Rate (Urban residential) 0.00005640 in the dollar of capital
value; waste management targeted rates: minimum base charge 42.72, standard recycling 111.61, standard refuse
203.41 and food scraps 71.81 a part. One part (one dwelling) for each `home` asset; the capital value is the
asset's assessed value (the rating valuation), else its market value. The 2026/2027 rates (from 1 July 2026) are
booked for twelve months. An asset whose `region` names another council is not rated (its rates are not held) and
is listed. Local board, wastewater and other targeted rates of particular areas are not applied. -/
def nzAuckland (a : Asset) : Bool := [NzGlobal.NzPlace.unstated, NzGlobal.NzPlace.auckland].contains (NzGlobal.NzPlace.ofText a.region)

def councilRates26 : Family :=
  { name := "4100 Council rates (Auckland, urban residential)", covers := [.propertyRecurrent],
    run := fun _ g _ =>
      if g.entity == .company then [] else
      g.assets.zipIdx.filterMap fun (a, i) =>
        if a.kind != .home || !nzAuckland a then none else
        let cv := pos a.statutoryValue
        -- 0.00245841 + 0.00001116 + 0.00003567 + 0.00005640 = 0.00256164 in the dollar; fixed 663 + 42.72 + 111.61 + 203.41 + 71.81 = 1,092.55
        let due := divR .halfUp (cv * 256164 + 109255 * 1000000) 100000000
        some (flatCharge .propertyRecurrent "Council rates (general rate, UAGC and targeted rates)" due (event := s!"asset {i + 1}") (level := .local) (base := cv)
          (statute := "Auckland Council, Rates setting 2026/2027 (30 June 2026): UAGC $663; urban residential general rate 0.00245841 and targeted rates 0.00010323 in the dollar of capital value; waste charges $429.55")) }

def councilRatesNotes26 (g : CanonGlobal) : List String :=
  if g.entity == .company then [] else
  (if g.assets.any (fun a => a.kind == .home && !nzAuckland a) then
    ["4100 Council rates: a home outside Auckland is not rated (the rates of its council are not held)"] else []) ++
  (if g.assets.any (fun a => a.kind == .home && nzAuckland a) then
    ["4100 Council rates: Auckland Council 2026/2027 urban residential rates for twelve months, one dwelling, standard waste services; wastewater and local targeted rates not applied"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((councilRates26.run [] { id := "h", household := { id := "h" }, assets := [{ kind := .home, value := 1280000 }] } []).map (·.due)) == [4371]

def model : GlobalModel :=
  { NzGlobal.model.forYear plan with
    families := (NzGlobal.model.forYear plan).families ++ [councilRates26],
    unsupported := fun args g => (NzGlobal.model.forYear plan).unsupported args g ++ councilRatesNotes26 g }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (NzGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard ((NzGlobal.model0.withStack NzGlobal.Stack.rules).families.filter (·.name == "1100 income stacked on the 1.x income tax")).length == 1
#guard model.year == 2026

-- provenance: property (each reworked arm is keyed to exactly one 2025 family: `.rework` = the generated by-name `.replace`, FamilyYear.rework_eq_replace)
#guard ["5111 GST; 5121 excise duty", "1200 corporate income tax and withholding"].all fun n => (NzGlobal.model.families.filter (·.name == n)).length == 1
-- provenance: property (L057 reviewer D13: on these family lists, picking the kernel stacking family by its typed id (stackFamilyId) selects exactly the families its printed name did)
#guard NzGlobal.model.families.all fun f => (f.name == "1100 income stacked on the 1.x income tax") == (f.id == some TaxKernel.Global.stackFamilyId)
#guard model.families.all fun f => (f.name == "1100 income stacked on the 1.x income tax") == (f.id == some TaxKernel.Global.stackFamilyId)
#guard (NzGlobal.model0.withStack NzGlobal.Stack.rules).families.all fun f => (f.name == "1100 income stacked on the 1.x income tax") == (f.id == some TaxKernel.Global.stackFamilyId)
section L057D15
open TaxKernel TaxKernel.Global

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- L057 (reviewer D15 2026-12-12): the tax-prefix drop that reviewer D14 removed from the arm "1200 corporate income tax and withholding" on a static analysis (agentD14/vac6.py) is vacuous for all inputs: every family the arm rewrites keeps all its charges under that drop, so the plan with and without it is the same. -/
theorem dropVacuous1 : ∀ f ∈ NzGlobal.model.families, f.name = "1200 corporate income tax and withholding" →
    ∀ a g p, ((f.run a g p).filter fun ch => !(["Bright-line test: residential land sold within 2 years (income)", "Customs import duty (applied tariff, WTO IDB 2025)", "Excise duty (alcohol)", "Excise duty (cigarettes)", "Excise duty (motor spirit)", "Excise duty (smoking tobacco)"].any fun t => ch.tax.startsWith t)) = f.run a g p := by
  simp only [NzGlobal.Consumption.families, NzGlobal.Corporate.families, NzGlobal.Customs.families, NzGlobal.Other.families, NzGlobal.Transfers.families, NzGlobal.base, NzGlobal.model, NzGlobal.model0, GlobalModel.ofCountry, GlobalModel.withStack, List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' apply And.intro
  all_goals intro hn
  all_goals (try (exfalso; revert hn; decide))
  all_goals (intro a g p; apply List.filter_taxPrefix_vacuous)
  all_goals (try simp only [List.forall_mem_append, List.forall_mem_cons, List.forall_mem_map, List.not_mem_nil, false_implies, implies_true, and_true, List.forall_mem_ite, Wht.charges])
  all_goals (try simp [Wht.chargeOf_tax, CorpRegime.citCharge_tax, NzGlobal.Corporate.cit, NzGlobal.Corporate.citStatute, NzGlobal.Corporate.investmentBoost, NzGlobal.Corporate.wht])
  all_goals (try (intros; simp_all [Wht.chargeOf_tax, ExciseRule.toCharge_tax, VehicleTax.toChargeIn_tax, charge_tax, flatCharge_tax, Charge.withIdOpt_tax, CorpRegime.citCharge_tax, Vat.basketCharge_oecd_tax, Vat.businessCharge_oecd_tax, NzGlobal.Consumption.absent, NzGlobal.Consumption.notes, NzGlobal.Consumption.nzExciseCharges, NzGlobal.Consumption.nzLeaseAdjusted, NzGlobal.Consumption.nzStatusBusiness, NzGlobal.Consumption.unsupported, NzGlobal.Consumption.vat, NzGlobal.Consumption.vatStatute, NzGlobal.Corporate.absent, NzGlobal.Corporate.cit, NzGlobal.Corporate.citStatute, NzGlobal.Corporate.investmentBoost, NzGlobal.Corporate.notes, NzGlobal.Corporate.unsupported, NzGlobal.Corporate.wht, NzGlobal.Customs.absent, NzGlobal.Customs.notes, NzGlobal.Customs.tariff, NzGlobal.Customs.unsupported, NzGlobal.Other.absent, NzGlobal.Other.notes, NzGlobal.Other.unsupported, NzGlobal.Stack.rules, NzGlobal.Transfers.absent, NzGlobal.Transfers.notes, NzGlobal.Transfers.unsupported, NzGlobal.placeNotes, NzGlobal.subNotes]))
  all_goals (try (intros; split <;> simp_all [Wht.chargeOf_tax, ExciseRule.toCharge_tax, VehicleTax.toChargeIn_tax, charge_tax, flatCharge_tax, Charge.withIdOpt_tax, CorpRegime.citCharge_tax, Vat.basketCharge_oecd_tax, Vat.businessCharge_oecd_tax, NzGlobal.Consumption.absent, NzGlobal.Consumption.notes, NzGlobal.Consumption.nzExciseCharges, NzGlobal.Consumption.nzLeaseAdjusted, NzGlobal.Consumption.nzStatusBusiness, NzGlobal.Consumption.unsupported, NzGlobal.Consumption.vat, NzGlobal.Consumption.vatStatute, NzGlobal.Corporate.absent, NzGlobal.Corporate.cit, NzGlobal.Corporate.citStatute, NzGlobal.Corporate.investmentBoost, NzGlobal.Corporate.notes, NzGlobal.Corporate.unsupported, NzGlobal.Corporate.wht, NzGlobal.Customs.absent, NzGlobal.Customs.notes, NzGlobal.Customs.tariff, NzGlobal.Customs.unsupported, NzGlobal.Other.absent, NzGlobal.Other.notes, NzGlobal.Other.unsupported, NzGlobal.Stack.rules, NzGlobal.Transfers.absent, NzGlobal.Transfers.notes, NzGlobal.Transfers.unsupported, NzGlobal.placeNotes, NzGlobal.subNotes]))
  all_goals (try (intros; split <;> split <;> simp_all [Wht.chargeOf_tax, ExciseRule.toCharge_tax, VehicleTax.toChargeIn_tax, charge_tax, flatCharge_tax, Charge.withIdOpt_tax, CorpRegime.citCharge_tax, Vat.basketCharge_oecd_tax, Vat.businessCharge_oecd_tax, NzGlobal.Consumption.absent, NzGlobal.Consumption.notes, NzGlobal.Consumption.nzExciseCharges, NzGlobal.Consumption.nzLeaseAdjusted, NzGlobal.Consumption.nzStatusBusiness, NzGlobal.Consumption.unsupported, NzGlobal.Consumption.vat, NzGlobal.Consumption.vatStatute, NzGlobal.Corporate.absent, NzGlobal.Corporate.cit, NzGlobal.Corporate.citStatute, NzGlobal.Corporate.investmentBoost, NzGlobal.Corporate.notes, NzGlobal.Corporate.unsupported, NzGlobal.Corporate.wht, NzGlobal.Customs.absent, NzGlobal.Customs.notes, NzGlobal.Customs.tariff, NzGlobal.Customs.unsupported, NzGlobal.Other.absent, NzGlobal.Other.notes, NzGlobal.Other.unsupported, NzGlobal.Stack.rules, NzGlobal.Transfers.absent, NzGlobal.Transfers.notes, NzGlobal.Transfers.unsupported, NzGlobal.placeNotes, NzGlobal.subNotes]))

end L057D15

section L057D16
open TaxKernel TaxKernel.Global

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- L057 (reviewer D16 2026-12-12): of the three tax-prefix drops the arm "5111 GST; 5121 excise duty" made, the bright-line
and customs prefixes are vacuous for all inputs: every family the arm rewrites keeps all its charges under them (its
charges are the GST charges and the excise charges of `nzPeriods`, whose taxes are the records' names). The third, the
smoking-tobacco excise, is a real drop and is now made by typed id. -/
theorem dropVacuousD16 : ∀ f ∈ NzGlobal.model.families, f.name = "5111 GST; 5121 excise duty" →
    ∀ a g p, ((f.run a g p).filter fun ch => !(["Bright-line test: residential land sold within 2 years (income)", "Customs import duty (applied tariff, WTO IDB 2025)"].any fun t => ch.tax.startsWith t)) = f.run a g p := by
  simp only [NzGlobal.Consumption.families, NzGlobal.Corporate.families, NzGlobal.Customs.families, NzGlobal.Other.families, NzGlobal.Transfers.families, NzGlobal.Y2024.stacked24, NzGlobal.Y2024.model, NzGlobal.base, NzGlobal.model, NzGlobal.model0, GlobalModel.ofCountry, GlobalModel.ofLine, GlobalModel.withCustoms, GlobalModel.withGoodsValueTaxes, GlobalModel.withLocalTaxes, GlobalModel.withRentLevies, GlobalModel.withStack, GlobalModel.withZakat, List.forall_mem_append, List.forall_mem_cons, List.forall_mem_map, List.not_mem_nil, false_implies, implies_true, and_true, true_and]
  repeat' apply And.intro
  all_goals intro hn
  all_goals (try (exfalso; revert hn; decide))
  all_goals (intro a g p; apply List.filter_taxPrefix_vacuous)
  all_goals (try simp only [List.forall_mem_append, List.forall_mem_cons, List.forall_mem_map, List.forall_mem_filter, List.forall_mem_flatMap, List.forall_mem_filterMap, List.not_mem_nil, false_implies, implies_true, and_true, List.forall_mem_ite, Wht.charges, exciseRuleCharges, vehicleTaxCharges, exciseRuleFamily, customsFamily])
  all_goals (try simp [Wht.chargeOf_tax, ExciseRule.toCharge_tax, VehicleTax.toChargeIn_tax, charge_tax, flatCharge_tax, Charge.withIdOpt_tax, CorpRegime.citCharge_tax, Vat.basketCharge_oecd_tax, Vat.businessCharge_oecd_tax, NzGlobal.Consumption.nzExciseCharges, NzGlobal.Consumption.nzLeaseAdjusted, NzGlobal.Consumption.nzStatusBusiness, NzGlobal.Consumption.vat])
  all_goals (try (intros; simp_all [Wht.chargeOf_tax, ExciseRule.toCharge_tax, VehicleTax.toChargeIn_tax, charge_tax, flatCharge_tax, Charge.withIdOpt_tax, CorpRegime.citCharge_tax, Vat.basketCharge_oecd_tax, Vat.businessCharge_oecd_tax, NzGlobal.Consumption.nzExciseCharges, NzGlobal.Consumption.nzLeaseAdjusted, NzGlobal.Consumption.nzStatusBusiness, NzGlobal.Consumption.vat]))
  all_goals (try (intros; split <;> simp_all [Wht.chargeOf_tax, ExciseRule.toCharge_tax, VehicleTax.toChargeIn_tax, charge_tax, flatCharge_tax, Charge.withIdOpt_tax, CorpRegime.citCharge_tax, Vat.basketCharge_oecd_tax, Vat.businessCharge_oecd_tax, NzGlobal.Consumption.nzExciseCharges, NzGlobal.Consumption.nzLeaseAdjusted, NzGlobal.Consumption.nzStatusBusiness, NzGlobal.Consumption.vat]))
  all_goals (try (intros; split <;> split <;> simp_all [Wht.chargeOf_tax, ExciseRule.toCharge_tax, VehicleTax.toChargeIn_tax, charge_tax, flatCharge_tax, Charge.withIdOpt_tax, CorpRegime.citCharge_tax, Vat.basketCharge_oecd_tax, Vat.businessCharge_oecd_tax, NzGlobal.Consumption.nzExciseCharges, NzGlobal.Consumption.nzLeaseAdjusted, NzGlobal.Consumption.nzStatusBusiness, NzGlobal.Consumption.vat]))



  all_goals (intro x rs hrs hx; obtain ⟨r, hr, e⟩ := exciseRuleCharges_tax rs _ _ x hx; rw [e]; clear hx e; revert r
             simp only [NzGlobal.Consumption.nzPeriods, List.mem_cons, List.not_mem_nil, or_false] at hrs
             rcases hrs with rfl | rfl | rfl | rfl <;> simp [NzGlobal.Consumption.nzAlcohol, NzGlobal.Consumption.nzOther])

/-- L057 (reviewer D16): household lines of 2025 and 2026 buying smoking tobacco (with its tobacco-content mass),
cigarettes, beer and petrol, and a company line. -/
private def d16Probe : List CanonGlobal :=
  ([2025, 2026].flatMap fun y => ["\"massG\":50", "\"massG\":50,\"sub\":\"smoking\""].map fun m =>
    s!"\{\"schema\":\"global/2.0\",\"entity\":\"household\",\"year\":{y},\"id\":\"p\",\"household\":\{\"id\":\"h\",\"adults\":[\{\"age\":40,\"wages\":60000}],\"children\":[]},\"consumption\":[\{\"good\":\"tobaccoOther\",\"amount\":900,\"quantity\":50,{m}},\{\"good\":\"cigarettes\",\"amount\":1500,\"quantity\":20000,\"massG\":14},\{\"good\":\"beer\",\"amount\":500,\"quantity\":10000,\"abvBp\":500},\{\"good\":\"petrol\",\"amount\":800,\"quantity\":100000}]}") ++
  [s!"\{\"schema\":\"global/2.0\",\"entity\":\"company\",\"year\":2026,\"id\":\"c\",\"household\":\{\"id\":\"h\",\"adults\":[\{\"age\":40}],\"children\":[]},\"company\":\{\"turnover\":1300000,\"profit\":200000,\"sales\":[\{\"good\":\"other\",\"net\":100000}]}}"]
  |>.filterMap fun l =>
    match (Lean.Json.parse l).bind parseGlobal with
    | .ok g => some g
    | .error _ => none

/-- the tax-prefix drop the typed drop replaced, kept for the `#guard`s only -/
private def d16DropPrefix (ch : Charge) : Bool :=
  ["Bright-line test: residential land sold within 2 years (income)", "Customs import duty (applied tariff, WTO IDB 2025)", "Excise duty (smoking tobacco)"].any fun t => ch.tax.startsWith t

-- provenance: property (L057 reviewer D16: on d16Probe the typed drop selects the same charges as the tax-prefix drop it replaced, on every charge of the family the arm rewrites, and the probe makes the smoking-tobacco charge)
#guard d16Probe.length == 5 && d16Probe.all fun g =>
  ((NzGlobal.model.families.filter (·.name == "5111 GST; 5121 excise duty")).flatMap fun f => f.run [] g []).all fun ch =>
    ch.isId NzGlobal.ChargeIds.ExciseDutySmokingTobacco == d16DropPrefix ch
#guard (d16Probe.flatMap fun g => (NzGlobal.model.families.filter (·.name == "5111 GST; 5121 excise duty")).flatMap fun f => f.run [] g []).any
  (·.isId NzGlobal.ChargeIds.ExciseDutySmokingTobacco)

end L057D16

end NzGlobal.Y2026

namespace NzGlobal
open TaxKernel TaxKernel.Global

/-- New Zealand with its tax years: 2025 (the released model, unchanged) and 2026. -/
def dated : DatedModel := { base := model, years := [Y2024.model, Y2026.model] }
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)

theorem dated_base : dated.base = model := rfl

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- For every 2025 line the dated exe prints the 2025 model's line, byte for byte. -/
theorem dated_line_2025 (args : List String) (line : String) (h : Line2025 line) :
    yearsLine dated.base dated.forYear args none line = globalLineV29 model args line :=
  DatedModel.line_2025 dated args line h

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard modelledYears dated.forYear == [2024, 2025, 2026]

end NzGlobal
