import VnGlobal.Model
import VnGlobal.Y2026.PitLine
import VnGlobal.Y2026.Social
import VnGlobal.Y2026.Corporate
import VnGlobal.Y2026.Capital
import VnGlobal.Y2026.Consumption
import VnGlobal.FamilyIds

/-!
# Viet Nam: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: `y2026/research/vn.json` (reviewer D2 pass 5: Công báo texts of Luật 109/2025, 66/2025, NQ 19/2026/QH16, 43/2026/QH16, NQ 34/43/45/2026/NQ-CP, ND 161/2026, 293/2025, 398/2026). Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/vn_cfg.json`.

| 2025 family | 2026 |
|---|---|
| PIT (1.x copy) | changed: Law 109/2025 tariff and deductions (A), SI cap dated 1.7.2026 | `Y2026.PitLine` |
| 1200 CIT | changed: -30 % up to VND 10 bn revenue (2026-27); WHT not read (C) | `Y2026.Corporate` |
| 1100 gifts | changed: threshold 20 m from 1.7.2026 (dated) | `Y2026.Capital` |
| 2200 employer | changed: caps 50.6 m from 1.7.2026, BHTN 106.2 m | `Y2026.Social` |
| 5111 VAT | changed: fuels not subject from 16.4.2026 | `Y2026.Consumption` |
| 5121 SCT, EPT | changed: petrol 0 % windows, EPT 0 from 16.4.2026 | `Y2026.Consumption` |
| capital income, gains, securities, real estate, 4100, 4400 | unchanged |
-/

namespace VnGlobal.Y2026
open TaxKernel TaxKernel.Global


set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "1100 capital income (final/schedular)" =>
    .same "5 % in Law 04/2007 art. 23 to 30.6.2026 and Luật 109/2025/QH15 art. 12 (1) from 1.7.2026 (art. 29 (1)); Công báo lists 2025-26 read 2026-11-22 (reviewer D2) (A)"
  | "1100 capital gains" =>
    .same "20 % of the gain in Law 04/2007 to 30.6.2026 and Luật 109/2025 art. 13 (1) from 1.7.2026; the new 2 %-of-price rule where the cost cannot be determined is not modelled (the line gives the cost); Công báo lists 2025-26 read 2026-11-22 (reviewer D2) (B)"
  | "1100 Thuế TNCN chuyển nhượng chứng khoán (0.1 %)" =>
    .same "0.1 % of the price: Luật 109/2025 art. 13 (2) from 1.7.2026, as Law 04/2007 before; Công báo lists 2025-26 read 2026-11-22 (reviewer D2) (A)"
  | "1100 Thuế TNCN chuyển nhượng bất động sản (2 %)" =>
    .same "2 % of the price: Luật 109/2025 art. 14 (1) from 1.7.2026, as Law 04/2007 before; Công báo lists 2025-26 read 2026-11-22 (reviewer D2) (A)"
  | "4100 recurrent taxes on immovable property" =>
    .same "Law 48/2010 art. 7 not amended by any 2025-26 law or decree in the lists; text not re-read; Công báo lists 2025-26 read 2026-11-22 (reviewer D2) (B)"
  | "4400 transfer duties on property" =>
    .same "Nghị định 10/2022 art. 8 (1) 0.5 % untouched; Nghị định 175/2025 (from 1.7.2025) changes only the base (higher-of rule, as the 2025 model) and vehicle items; Công báo lists 2025-26 read 2026-11-22 (reviewer D2) (A)"
  | "1200 corporate income tax and withholding" => .replace VnGlobal.Y2026.corporateFamilies26
  | "1100 PIT on inheritances and gifts" => .replace VnGlobal.Y2026.giftFamilies26
  | "2200 employer social contributions" => .replace VnGlobal.Y2026.socialFamilies26
  | "5111 Thuế giá trị gia tăng (two periods)" => .replace [VnGlobal.Y2026.vatFamily26]
  | "5121 Thuế tiêu thụ đặc biệt; thuế bảo vệ môi trường" => .replace [VnGlobal.Y2026.exciseFamily26]
  | "5121 statutory special consumption events" =>
    .same "111/VBHN-VPQH2026 arts2-8,11: year-specific scope and rates in CoverageSct; original held text quoted beside each figure"
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun args c => (VnGlobal.Y2026.k26.computeWith args c).toJson) VnGlobal.Y2026.evidence,
    families := familyYear,
    absent := [{ oecd := .wealth, why := "Net wealth tax not levied: no 2025-26 law creates one; Công báo lists 2025-26 read 2026-11-22 (reviewer D2) (B)" },
               { oecd := .payroll, why := "No payroll tax: no 2025-26 law creates one; trade union fee (Law 50/2024) unchanged and not a tax; Công báo lists 2025-26 read 2026-11-22 (reviewer D2) (B)" },
               { oecd := .estate, why := "No separate inheritance, estate or gift tax: Luật 109/2025 art. 3 (9), art. 18 keep inheritances and gifts in the PIT (reviewer D2, A)" }],
    notes := ["Viet Nam 2026: kernel 2.10.0 dated model; family statuses in VnGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => VnGlobal.Y2026.whtUnread g ++ VnGlobal.CoverageSct.unsupported args g ++
      (if socialHousingActive26 g && !socialHousingReady26 g then
        ["5111 grade C: 2026 social-housing basket needs year-valid dates for changing fuel rates, domestic lines and declared product classes; amount not computed"]
       else []) }

def model : GlobalModel := VnGlobal.model.forYear plan

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (VnGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == 2026

-- provenance: property (L057 reviewer D13: on the base and year models, picking a family by its typed id selects exactly the families its printed name did)
#guard VnGlobal.model.families.all fun f => (f.name == "1200 corporate income tax and withholding") == (f.id == some VnGlobal.FamilyIds.fam1200CorporateIncomeTaxAndWithholding)
#guard model.families.all fun f => (f.name == "1200 corporate income tax and withholding") == (f.id == some VnGlobal.FamilyIds.fam1200CorporateIncomeTaxAndWithholding)
#guard VnGlobal.model.families.all fun f => (f.name == "statutory corrections (household heads)") == (f.id == some VnGlobal.FamilyIds.statutoryCorrectionsHouseholdHeads)
#guard model.families.all fun f => (f.name == "statutory corrections (household heads)") == (f.id == some VnGlobal.FamilyIds.statutoryCorrectionsHouseholdHeads)
end VnGlobal.Y2026

namespace VnGlobal
open TaxKernel TaxKernel.Global

/-- Viet Nam with its tax years: 2025 (the released model, unchanged) and 2026. -/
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

end VnGlobal
