import KeGlobal.Model
import KeGlobal.Y2026.Pit
import KeGlobal.Y2026.Social
import KeGlobal.Y2026.Consumption

/-!
# Kenya: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: `y2026/research/ke.json` (KRA Finance Act 2026 summary, official secondary). Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/ke_cfg.json`.

| 2025 family | 2026 |
|---|---|
| PIT (1.x) | changed: NSSF year 4 from February 2026 (LEL 9,000, UEL 108,000); bands, relief, SHIF, AHL unchanged (B) | `Y2026.Pit` |
| 2200 NSSF employer | changed: annual cap 1,260,000 | `Y2026.Social` |
| 5111 VAT | dated (monitor MB2): 16 % to 14.4.2026; 8 % on petrol, diesel and kerosene from 15.4.2026 (VAT Act s. 5 (2A), Act No. 10 of 2026; L.N. 128/2026; Tax Laws (Amendment) Act 2026) | `Y2026.Consumption` |
| 1200 corporation tax (incl. non-resident WHT), 1100 WHT / rental / CGT, 3000 AHL, 4400 stamp duty | unchanged (B, KRA FA 2026 summary) |
| 5121 excise | dated: 2025 rates kept (FA 2026 s. 36 read, no inflation notice: B); soft drinks from 1.7.2026 C (water/juice split not an input) | `Y2026.Consumption` |
| NITA, customs | unknown |
-/

namespace KeGlobal.Y2026
open TaxKernel TaxKernel.Global


set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "5111 Value Added Tax" => .replace KeGlobal.Y2026.vatFamilies26
  | "1200 corporation tax" =>
    .same "Income Tax Act corporation rate: the KRA Finance Act 2026 summary lists no rate change (gratuity, non-resident rent, card fees, trusts, bad debts, REIT CGT, petroleum storage allowance only) (official secondary: B)"
  | "1100 Withholding tax on dividends (resident)" =>
    .same "KRA's official Finance Act 2026 summary (Act text not read: Kenya Law bot-gated) lists the amended laws and every rate change and names none for this item (reviewer D, B)"
  | "1100 Withholding tax on interest (resident)" =>
    .same "KRA's official Finance Act 2026 summary (Act text not read: Kenya Law bot-gated) lists the amended laws and every rate change and names none for this item (reviewer D, B)"
  | "1100 Residential rental income tax" =>
    .same "KRA's official Finance Act 2026 summary (Act text not read: Kenya Law bot-gated) lists the amended laws and every rate change and names none for this item (reviewer D, B)"
  | "1100 Capital gains tax" =>
    .same "KRA's official Finance Act 2026 summary (Act text not read: Kenya Law bot-gated) lists the amended laws and every rate change and names none for this item (reviewer D, B)"
  | "3000 Affordable Housing Levy (employer)" =>
    .same "KRA's official Finance Act 2026 summary (Act text not read: Kenya Law bot-gated) lists the amended laws and every rate change and names none for this item (reviewer D, B)"
  | "4400 Stamp duty on conveyances of immovable property (municipality)" =>
    .same "Stamp Duty Act conveyance rates (4 % municipalities): the KRA Finance Act 2026 summary names only a REIT-transfer exemption (reviewer D, B)"
  | "2200 NSSF Tier I + Tier II employer contribution (6 % of pensionable earnings up to the Upper Earnings Limit)" => .replace KeGlobal.Y2026.socialFamilies26
  | "5121 excise duty (Excise Duty Act 2015, First Schedule)" => .replace KeGlobal.Y2026.exciseFamilies26
  | "5123 customs import duties" =>
    .same "URA FY 2026/27 booklet lists the EAC FY 2026/27 customs decisions; none touches the 19 modelled CET lines; EAC Gazette Nos. 14, 16 of June 2026 not on the Internet Archive (reviewer M5, B)"
  | "3000 Industrial training levy (NITA), KES 600 per employee per year" =>
    .same "PwC Kenya corporate other taxes (Last reviewed 17.7.2026): all employers pay the Directorate of Industrial Training a monthly levy of KES 50 per employee (KES 600 a year, as modelled); exemption for new employers registered after 23.12.2019 with fewer than 100 employees for 12 months (para. 3A, ... (Reviewer R13; builder B13, B)"
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun args c => (Pit.k26.computeWith args c).toJson) Pit.evidence,
    families := familyYear,
    absent := [],
    notes := ["Kenya 2026: kernel 2.10.0 dated model; family statuses in KeGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => KeGlobal.Y2026.keOrdinaryNotes26 g ++ [] ++ KeGlobal.Y2026.exciseNotes26 g }

def model : GlobalModel := KeGlobal.model.forYear plan

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (KeGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == "2026"

end KeGlobal.Y2026

namespace KeGlobal
open TaxKernel TaxKernel.Global

/-- Kenya with its tax years: 2025 (the released model, unchanged) and 2026. -/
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

end KeGlobal
