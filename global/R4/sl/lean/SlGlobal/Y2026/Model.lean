import SlGlobal.Model
import SlGlobal.Y2026.Consumption
import SlGlobal.Y2026.Corporate
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# SL: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: `y2026/research/sl.json` (unchanged rows) by the bulk builder. Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/sl_cfg.json`.

| 2025 family | 2026 |
|---|---|
| 5123 customs import duties | same (B): WTO IDB applied tariff notified for 2026 (HS 2022, member C694) read with research_m/idb5.py --year 2026 (cache customs/ |

L057 (reviewer D12 2026-12-12): converted in place by `the build tools`: an arm that rewrites its own 2025 family is `.rework` (the kernel hands it the family), not a second look-up by name. This file carries hand edits made after `y2026/build/b1/mkmodel.py` wrote it, and that generator reads `results/`: it is maintained by hand from now (mkmodel.py writes the same `.rework` form).

L057 (reviewer D12 2026-12-12): the customs arm's tax-prefix drop is gone: every customs charge carries its rule's name (kernel TariffRule.charges_tax) and no rule name starts with a dropped prefix (#guard below), so it kept every charge (customsFamily_filter_vacuous).
-/

namespace SlGlobal.Y2026
open TaxKernel TaxKernel.Global

set_option linter.unusedVariables false in
/-- Charges the 2025 code of a filtered family books for taxes not read for 2026: listed grade C. -/
def droppedNotes (args : List String) (g : CanonGlobal) : List String :=
  (((SlGlobal.model.families.filter fun f => ["5123 customs import duties"].contains f.name).flatMap fun f => f.run args g []).filter
    fun ch => ["Final withholding tax on dividends paid to residents (15 %)", "Final withholding tax on interest paid to residents (15 %)", "Withholding on payments to non-residents", "Corporate income tax", "NASSIT employer contribution (10 %)", "Stamp duty on conveyances and other assignments of property other than financial instruments (1 % of the consideration)", "Goods and Services Tax", "Excise cigarettes", "Excise diesel", "Excise petrol", "Excise wine 10-20 % (local)"].any fun t => ch.tax.startsWith t).map (fun ch => ch.tax) |>.eraseDups.map
    fun t => s!"{t}: 2026 not modelled (grade C)"

set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "5123 customs import duties" => .rework (fun f =>
      { f with run := fun a g p => (f.run a g p).map fun ch => { ch with statute := ch.statute ++ "; 2026: WTO IDB applied tariff notified for 2026 (HS 2022, member C694) read with research_m/idb5.py --year 2026 (cache customs/cache/idb/C694_2026, 73 requests) for the 22 HS6 of customs/packs/sl.json and compared row by row with the 2025 notification the model uses (research_r/cmp_all_r6.py C694): 50 ... (Reviewer R6; builder B7, B)" } })
  | "4400 Stamp duty on conveyances and other assignments of property other than financial instruments (1 % of the consideration)" =>
    .same "Finance Act 2026 (Act No. 1 of 2026, in operation 1.1.2026) read in full (ss. 1-38 and the fees Schedule), and the NRA Tax Laws page lists only the Finance Acts 2025 and 2026 for 2025-26 (the FA 2025 is in the 2025 model). (Reviewer R17; builder B15, B)"
  | "1100 Final withholding tax on dividends paid to residents (15 %)" =>
    .same "FA 2026 s. 13 (b) amends First Schedule Part IV only for rent (10 -> 15 %); the dividend rate (15 %) and ss. 118, 124 are untouched. (Reviewer R17; builder B15, A)"
  | "1100 Final withholding tax on interest paid to residents (15 %)" =>
    .same "FA 2026 s. 13 (b) amends First Schedule Part IV only for rent (10 -> 15 %); the interest rate (15 %) and ss. 119, 124 are untouched. (Reviewer R17; builder B15, B)"
  | "2200 NASSIT employer contribution (10 %)" =>
    .same "NASSIT Contributions page, fetched 21.11.2026 (R4/fetch/sl11/contrib.html): employer adds 10 % of earnings, employee 5 %, no ceiling stated; the FA 2026 does not touch the NASSIT Act 2001. (Reviewer R17; builder B15, B)"
  | "5111 Goods and Services Tax" =>
    .replace [SlGlobal.Y2026.vat26]
  | "5121 Excise duty" =>
    .replace [SlGlobal.Y2026.excise26]
  | "1200 Corporate income tax" =>
    .replace [SlGlobal.Y2026.corporate26]
  | _ => .unknown

/-- Non-resident individual (in force throughout 2026). Income Tax Act 2000 s. 7: "The chargeable income of a
non-resident taxpayer shall be subject to tax at the rate prescribed in the Second Schedule."; Second Schedule Part I
(NRA compilation as amended to Finance Act 2017): "Rates of tax on chargeable income of non-resident other than income
to which Part II applies: 25%"; Part II "Employment income (section 116) 25%" (Finance Act 2026 s. 14 changes other
Part II items only). A single adult with `resident = false` pays 25 % of the chargeable income the model computes
(First Schedule Part I bands, 0 % band included, are for residents, s. 4 (1)); a couple is left as computed and
flagged. The non-resident rates on dividends and interest (20 % from 2026, Finance Act 2026 s. 14 (b), (c)) are not
applied here. -/
def nrRate : Int := 2500

def adultNonResident (j : Lean.Json) : Bool :=
  match j.getObjVal? TaxKernel.K.«resident».name with | .ok (.bool false) => true | _ => false

def pit26 (c : HouseholdLine) : Out :=
  let o := SlTax.out c
  let js := TaxKernel.K.«adults».arr c.raw
  let nr (i : Nat) : Bool := match js[i]? with | some j => adultNonResident j | none => false
  if !((List.range c.adults.length).any nr) then o else
  match c.adults with
  | [_] =>
    let ci : Int := match o.detail.lookup "chargeableIncome" with
      | some (.num n) => numToInt n
      | _ => 0
    let u := o.unsupported ++ ["non-resident individual: 25 % of chargeable income (ITA 2000 s. 7, Second Schedule Part I); dividends and interest at the resident treatment"]
    { o with incomeTax := divR .down (nrRate * pos ci) BP, unsupported := u }
  | _ => { o with unsupported := o.unsupported ++ ["non-resident adult in a couple: Second Schedule 25 % rate not applied"] }

def rawNR : Lean.Json := Lean.Json.mkObj [("adults", Lean.Json.arr #[Lean.Json.mkObj [("resident", Lean.Json.bool false)]])]
def hNR : HouseholdLine := { id := "n", adults := [{ age := 40, wages := 100000 }], raw := rawNR }
-- 100,000 less the 5 % NASSIT deduction = 95,000 chargeable: 25 % = 23,750
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (pit26 hNR).incomeTax = 23750

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun args c => (pit26 c).toJson) "Part I (individual scale 0/15/20/25/30 % with NLe 7,200 / 14,400 / 21,600 / 28,800 bands) is untouched; s. 38 (retirement contributions) untouched. (research A; builder B15)",
    families := familyYear,
    absent := [],
    notes := ["SL 2026: kernel 2.10.0 dated model; family statuses in SlGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => [] ++ droppedNotes args g ++ (SlGlobal.Y2026.consumptionNotes26 g ++ SlGlobal.Y2026.corporateNotes26 g) }

def model : GlobalModel := SlGlobal.model.forYear plan

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (SlGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == 2026

-- provenance: property (each reworked arm is keyed to exactly one 2025 family: `.rework` = the generated by-name `.replace`, FamilyYear.rework_eq_replace)
#guard ["5123 customs import duties"].all fun n => (SlGlobal.model.families.filter (·.name == n)).length == 1
-- provenance: property (L057 reviewer D12: no customs rule's name starts with a prefix the plan dropped, so the drop kept every customs charge: kernel customsFamily_filter_vacuous)
#guard [SlGlobal.tariff].all fun t => !(["Final withholding tax on dividends paid to residents (15 %)", "Final withholding tax on interest paid to residents (15 %)", "Withholding on payments to non-residents", "Corporate income tax", "NASSIT employer contribution (10 %)", "Stamp duty on conveyances and other assignments of property other than financial instruments (1 % of the consideration)", "Goods and Services Tax", "Excise cigarettes", "Excise diesel", "Excise petrol", "Excise wine 10-20 % (local)"].any fun d => t.name.startsWith d)
end SlGlobal.Y2026

namespace SlGlobal
open TaxKernel TaxKernel.Global

/-- SL with its tax years: 2025 (the released model, unchanged) and 2026. -/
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

end SlGlobal
