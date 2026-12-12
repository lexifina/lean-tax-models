import GeGlobal.Model
import GeGlobal.Y2026.Consumption
import GeGlobal.Y2026.Property

/-!
# Georgia: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: `y2026/research/ge.json` (georgia-law, Tax Code matsne 1043717, 2025-07-01 vs 2026-11-22 versions). Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/ge_cfg.json`.

| 2025 family | 2026 |
|---|---|
| PIT (1.x), 2200 employer pension | same (builder 3): arts. 81, 130, 131; Funded Pensions Law art. 3 (errata) |
| 5111 დღგ, 5121 აქციზი | changed family: VAT kept, excise C |
| 1200 profit tax, 4300 income tax on gifts | unchanged |
| capital income, pension (employer), property tax | unknown (property tax changed: not encoded) |
| 4100 property tax, 5200 car property tax | changed (builder 2): art. 202 (5) one band 0.8-1 %, art. 206 (1) exempt to GEL 100 000 | `Y2026.Property` |
-/

namespace GeGlobal.Y2026
open TaxKernel TaxKernel.Global


set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "1200 მოგების გადასახადი" =>
    .same "Tax Code arts. 97, 98, 98¹ identical in the 2025-07-01 and 2026-11-22 versions (georgia-law git diff empty; y2026/research/ge.json)"
  | "4300 საშემოსავლო გადასახადი (ჩუქება, მემკვიდრეობა)" =>
    .same "Tax Code art. 82 (1) ზ), თ) (gifts, inheritances) and art. 81 (20 %) unchanged; other art. 82 edits do not touch them (georgia-law; y2026/research/ge.json)"
  | "2200 საპენსიო შენატანი (დამსაქმებელი)" =>
    .same "Law on Funded Pensions art. 3 (employer 2 %) untouched by its only 2025-26 version of 2026-09-17 (research errata 2026-11-22, A)"
  | "5111 დღგ, 5121 აქციზი" => .replace consumptionFamilies
  | "Income tax on capital income and gains (routed)" =>
    .same "Tax Code art. 81 (20 %; 5 % letting) and 131 (interest) identical between the 2025-07-01 version (adffe019) and georgia-law HEAD 04466700; art. 130 differs only in the cooperative-dividend exemption (to 2028); the 2026 PIT is .same, so the routing prices on the same PIT (reviewer M2, A)"
  | "4100 ქონების გადასახადი (property tax)" => .replace [Property.property]
  | "5200 ქონების გადასახადი ავტომობილზე (property tax on motor cars)" => .replace [Property.vehicles]
  | "5123 customs import duty (WTO IDB 2025)" =>
    .same "WTO IDB 2026 notification identical to 2025 on all 22 HS6 subheadings of the customs pack (MFN rows; reviewer M5, B)"
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun args c => (GeTax.country.computeWith args { c with year := 2026 }).toJson) "Tax Code arts. 81 (20 %), 82, 130, 131 unchanged in substance between 2025-07-01 and 2026-11-22 (georgia-law); Law on Funded Pensions art. 3 unchanged, age cohort advances by 1 year (age <= 67 in 2026)",
    families := familyYear,
    absent := GeGlobal.otherAbsent.map fun a => { a with why := a.why ++ "; 2026: unchanged (georgia-law.git confirms zero 2025-2026 amendments to Tax Code arts. 2 and 6)" },
    notes := ["Georgia 2026: kernel 2.10.0 dated model; family statuses in GeGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => exciseNote g ++ GeGlobal.corporateUnsupported g ++ GeGlobal.capitalUnsupported g ++ Property.unsupported g ++ GeGlobal.wealthUnsupported g ++ GeGlobal.customsUnsupported g }

def model : GlobalModel := GeGlobal.model.forYear plan

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (GeGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == "2026"

end GeGlobal.Y2026

namespace GeGlobal
open TaxKernel TaxKernel.Global

/-- Georgia with its tax years: 2025 (the released model, unchanged) and 2026. -/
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

end GeGlobal
