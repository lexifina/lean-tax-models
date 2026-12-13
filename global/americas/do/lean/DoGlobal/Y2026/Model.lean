import DoGlobal.Model
import DoGlobal.Y2026.RealProperty
import TaxKernel.Global2
import DoGlobal.Y2026.Social
import DoGlobal.Y2026.Capital
import DoGlobal.Y2026.Corporate

/-!
# Dominican Republic: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: `y2026/research/do.json`. Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/do_cfg.json`; builder B4 (reviewer R3 do pit, 0, 1, 6, 7 and the Ley 30-26 correction): PIT
unchanged (A), capital income and gains (Y2026/Capital.lean), ISR personas jurídicas and withholding on payments
abroad (Y2026/Corporate.lean).

| 2025 family | 2026 |
|---|---|
| VAT | unchanged (B, CIAT) | same |
| CIT + withholding abroad | changed (A, Ley 30-26 arts. 15, 20, 21) | Y2026/Corporate.lean |
| PIT | unchanged (A, DGII escala 2026) | same |
| capital income, gains | changed (A, Ley 30-26 arts. 14, 16, 17) | Y2026/Capital.lean |
| SDSS | changed | Y2026/Social.lean |
| others | unknown | |

L057 (reviewer D12 2026-12-12): converted in place by `the build tools`: an arm that rewrites its own 2025 family is `.rework` (the kernel hands it the family), not a second look-up by name. This file carries hand edits made after `y2026/build/b1/mkmodel.py` wrote it, and that generator reads `results/`: it is maintained by hand from now (mkmodel.py writes the same `.rework` form).

L057 (reviewer D14 2026-12-12): in 1 arm(s) every tax-prefix drop was vacuous and is gone: each dropped tax is made only in defs the arm's family does not reach (agentD14/vac6.py: agentD12/vac3.py / vac4.py R1-R7, with an inline family taken as its own struct literal, structure fields and local binders not counted as references, and no use of the earlier charges by the family), so the filter kept every charge.
-/

namespace DoGlobal.Y2026
open TaxKernel TaxKernel.Global

set_option linter.unusedVariables false in
/-- Charges the 2025 code of a filtered family books for taxes not read for 2026: listed grade C. -/
def droppedNotes (args : List String) (g : CanonGlobal) : List String :=
  (((DoGlobal.model.families.filter fun f => ["Impuesto sobre Transferencias de Bienes Industrializados y Servicios"].contains f.name).flatMap fun f => f.run args g []).filter
    fun ch => ["ISR: ganancia de capital en la renta neta gravable (CT arts. 283, 289, 296)", "Withholding tax (non-residents)", "Seguro Familiar de Salud (empleador)", "Seguro de Riesgo Laboral (empleador, lowest class)", "Seguro de Vejez, Discapacidad y Sobrevivencia (empleador)", "INFOTEP (empleador, 1 %)", "Impuesto Selectivo al Consumo (alcohol)", "Impuesto Selectivo al Consumo (cigarrillos)"].any fun t => ch.tax.startsWith t).map (fun ch => ch.tax) |>.eraseDups.map
    fun t => s!"{t}: 2026 not modelled (grade C)"

set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "Impuesto sobre Transferencias de Bienes Industrializados y Servicios" => .rework (fun f =>
      { f with run := fun a g p => (f.run a g p).map fun ch => { ch with statute := ch.statute ++ "; 2026: Impuesto sobre Transferencias de Bienes Industrializados y Servicios: rate unchanged for 2026 (research do.json, CIAT tax-rate database, no 2025-26 measure on the rate: secondary, B)" } })
  | "1200 Impuesto sobre la renta (personas jurídicas)" => .replace [DoGlobal.Y2026.Corporate.corp26]
  | "1100 capital income and gains stacked on the 1.x model" => .replace [DoGlobal.Y2026.Capital.capF26]
  | "1100 ganancias de capital (CT arts. 289, 296)" => .replace [DoGlobal.Y2026.Capital.cgF26]
  | "5126 ISC (telecomunicaciones, seguros)" => .same "Código Tributario arts. 381, 383 as in the DGII Titulo IV PDF identical in captures 2024-04-25 to 2026-08-13 (IA digest = sha1 of the 2025 copy); Ley 30-26 (promulgated 18.6.2026) arts. 40-51 read (reviewer R6 do 4, A): art. 381 (telecommunications 10 %) and art. 383 (insurance 16 %) untouched for 2026 (art. 48 adds Párr. IV: life insurance 11 % in 2027, 6 % in 2028, exempt from 2029); art. 40 rewrites art. 382 (0,2 % on cheques and electronic transfers, not modelled: no means-of-payment input) (builder B7, B)"
  | "2200 SDSS employer contributions" => .replace DoGlobal.Y2026.Social.families
  | "5121 excises" => .same "Ley 30-26 (promulgated 18.6.2026, in force on promulgation and publication, art. 62) arts. 40-51 read (reviewer R6 do 3, A): art. 42 re-enacts CT art. 375 Párr. III, VIII, IX (tobacco 20 % ad valorem kept; the specific amounts indexed each year from 2027), art. 43 adds Párr. XI (55 % on vaping products, no basket line: listed); Párr. I, II and VII untouched. The model charges the statutory 2017 / 2015 amounts and the 10 % / 20 % ad valorem rates as in 2025 (a lower bound: the indexed DGII amounts not held) (builder B7, B)"
  | "4400 impuesto sobre cheques y transferencias electrónicas (CT art. 382)" => .same "CT art. 382 as substituted by Ley 30-26 art. 40 (0.002, 2 por mil, from 18.6.2026; promulgated 18.6.2026, art. 62): dated inside the family (kernel maintainer K1)"
  | "3000 INFOTEP" =>
    .same "PwC WWTS Dominican Republic (all pages last reviewed 25.8.2026, after Ley 30-26 of June 2026; its significant developments list CIT 30 % for large taxpayers 2026-28, WHT 27 %/15 %, PIT scale from 2027, foreign-source income, real estate gains 10 %; nothing on the taxes below). Grade B. (builder B13, B)"
  | "4400 impuesto sobre transferencias inmobiliarias (Ley 288-04)" =>
    .replace [DoGlobal.Y2026.realProperty26]
  | "4300 Impuesto sobre sucesiones y donaciones (reviewer F2)" => .replace [DoGlobal.F2Gifts14.family26] -- Ley 30-26 arts. 55-56: new exemptions from 18 June 2026
  | _ => .unknown

/-- Reviewer R3 do pit (A): the art. 296 scale for fiscal 2026 is the 2025 one. -/
def pitEvidence : String := "Código Tributario art. 296 scale for fiscal 2026 = the 2025 amounts (DGII ISR page, Escala retención asalariados 2026, IA capture 16.11.2026: exempt to RD$416,220.00, 15 % to 624,329.00, 20 % to 867,123.00, 25 % above); Ley 30-26 (18.6.2026) art. 10 replaces the scale from fiscal 2027 only (reviewer R3 do pit, A); employee SDSS 3.04 % + 2.87 % as in the 1.x model: TSS FAQ no. 13 read 20.11.2026 (B, as in 2025), caps 10 and 20 SMN at TSS Res. 01-2025 (annual 2026 sums RD$2,771,278 and RD$5,542,556; input doSmn overrides)"

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .same pitEvidence,
    families := familyYear,
    absent := [{ oecd := .salesTax, why := "2026-11-23: OECD Global Revenue Statistics (dataflow DSD_REV_COMP_GLOBAL@DF_RSGLOBAL, DOM, general government S13, heading 5112, % of GDP): 2022 0.000, 2023 0.000, 2024 0.000; nil (under 0.001 % o ... (builder X3)" }, { oecd := .wealth, why := "PwC WWTS Dominican Republic (all pages last reviewed 25.8.2026, after Ley 30-26 of June 2026; its significant developments list CIT 30 % for large taxpayers 2026-28, WHT 27 %/15 %, PIT scale from ... (builder B13)" }],
    notes := ["Dominican Republic 2026: kernel 2.10.0 dated model; family statuses in DoGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => DoGlobal.F2Gifts14.notes26 g ++ DoGlobal.RealProperty.notes g ++ DoGlobal.Flows.notes g ++ DoGlobal.Y2026.Social.notes26 g ++ droppedNotes args g ++ DoGlobal.Y2026.Capital.unsupported26 args g ++ DoGlobal.Y2026.Corporate.unsupported26 args g ++
      (if g.consumption.isEmpty then [] else ["ISC 55 % on vaping devices and liquids (CT art. 375 Párr. XI, Ley 30-26 art. 43, from 18.6.2026): no basket line for vaping products, not modelled"]) ++ (if g.entity == .company then ["Tax of 0,2 % on each cheque paid and electronic transfer to a third party (CT art. 382 as substituted by Ley 30-26 art. 40, from 18.6.2026): no means-of-payment input, not modelled"] else []) }

def model : GlobalModel := DoGlobal.model.forYear plan

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (DoGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == 2026

-- provenance: property (each reworked arm is keyed to exactly one 2025 family: `.rework` = the generated by-name `.replace`, FamilyYear.rework_eq_replace)
#guard ["Impuesto sobre Transferencias de Bienes Industrializados y Servicios"].all fun n => (DoGlobal.model.families.filter (·.name == n)).length == 1
section L057D15
open TaxKernel TaxKernel.Global

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- L057 (reviewer D15 2026-12-12): the tax-prefix drop that reviewer D14 removed from the arm "Impuesto sobre Transferencias de Bienes Industrializados y Servicios" on a static analysis (agentD14/vac6.py) is vacuous for all inputs: every family the arm rewrites keeps all its charges under that drop, so the plan with and without it is the same. -/
theorem dropVacuous1 : ∀ f ∈ DoGlobal.model.families, f.name = "Impuesto sobre Transferencias de Bienes Industrializados y Servicios" →
    ∀ a g p, ((f.run a g p).filter fun ch => !(["ISR: ganancia de capital en la renta neta gravable (CT arts. 283, 289, 296)", "Withholding tax (non-residents)", "Seguro Familiar de Salud (empleador)", "Seguro de Riesgo Laboral (empleador, lowest class)", "Seguro de Vejez, Discapacidad y Sobrevivencia (empleador)", "INFOTEP (empleador, 1 %)", "Impuesto Selectivo al Consumo (alcohol)", "Impuesto Selectivo al Consumo (cigarrillos)"].any fun t => ch.tax.startsWith t)) = f.run a g p := by
  simp only [DoGlobal.Capital.families, DoGlobal.Consumption.families, DoGlobal.Corporate.families, DoGlobal.Property.families, DoGlobal.Social.families, DoGlobal.Transfers.families, DoGlobal.base, DoGlobal.model, GlobalModel.ofCountry, List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' apply And.intro
  all_goals intro hn
  all_goals (try (exfalso; revert hn; decide))
  all_goals (intro a g p; apply List.filter_taxPrefix_vacuous)
  all_goals (try simp only [List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, List.forall_mem_ite, AmerCommon.vatFamily, DoGlobal.Consumption.vatF, AmerCommon.vatFamily])
  all_goals (try simp [Vat.basketCharge_oecd_tax, Vat.businessCharge_oecd_tax, DoGlobal.Consumption.vat, DoGlobal.Consumption.vat])
  all_goals (try (intros; simp_all [Wht.chargeOf_tax, ExciseRule.toCharge_tax, VehicleTax.toChargeIn_tax, charge_tax, flatCharge_tax, Charge.withIdOpt_tax, CorpRegime.citCharge_tax, Vat.basketCharge_oecd_tax, Vat.businessCharge_oecd_tax, DoGlobal.Consumption.vat, DoGlobal.Consumption.vat, DoGlobal.Consumption.vatF]))
  all_goals (try (intros; split <;> simp_all [Wht.chargeOf_tax, ExciseRule.toCharge_tax, VehicleTax.toChargeIn_tax, charge_tax, flatCharge_tax, Charge.withIdOpt_tax, CorpRegime.citCharge_tax, Vat.basketCharge_oecd_tax, Vat.businessCharge_oecd_tax, DoGlobal.Consumption.vat, DoGlobal.Consumption.vat, DoGlobal.Consumption.vatF]))
  all_goals (try (intros; split <;> split <;> simp_all [Wht.chargeOf_tax, ExciseRule.toCharge_tax, VehicleTax.toChargeIn_tax, charge_tax, flatCharge_tax, Charge.withIdOpt_tax, CorpRegime.citCharge_tax, Vat.basketCharge_oecd_tax, Vat.businessCharge_oecd_tax, DoGlobal.Consumption.vat, DoGlobal.Consumption.vat, DoGlobal.Consumption.vatF]))

end L057D15

end DoGlobal.Y2026

namespace DoGlobal
open TaxKernel TaxKernel.Global

/-- Dominican Republic with its tax years: 2025 (the released model, unchanged) and 2026. -/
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

end DoGlobal
