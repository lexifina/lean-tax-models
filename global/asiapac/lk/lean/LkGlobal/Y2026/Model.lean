import LkGlobal.Model
import LkGlobal.Y2026.Pit
import LkGlobal.Y2026.Customs
import LkGlobal.Y2026.Req18VatFinServ
import LkGlobal.Y2026.TrustGains
import LkGlobal.Y2026.Req53TrustCgt

/-!
# Sri Lanka: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: `y2026/research/lk.json` (IRA (Amendment) Act No. 11 of 2026; VAT (Amendment) Act No. 14 of 2026; SSCL Amendment Acts). Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/lk_cfg.json`.

| 2025 family | 2026 |
|---|---|
| PIT (1.x) | changed: YA 2026/27, investment-asset gains 15 % from 2026-06-03 | `Y2026.Pit` |
| 1100 capital gains | changed: 10 % / 15 % by event date | `Y2026.Pit.gains26` |
| 5111 VAT (+ SSCL) | unchanged |
| corporate, dividends, customs | unknown |
-/

namespace LkGlobal.Y2026
open TaxKernel TaxKernel.Global


set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "5111 Value added tax" =>
    .same "VAT (Amendment) Act No. 14 of 2026 read: general 18 % rate (s. 2 (1) (ix)), Rs 60 million domestic registration threshold (s. 10 (1) (viii)) and modelled First Schedule Part III domestic items untouched; SSCL (Amendment) Act No. 10 of 2026 ss. 2 (2), 3 (3) read: 2.5 % rate untouched and registration threshold lowered from Rs 60 million to Rs 36 million on or after 2026-07-01 (ss. 4 (1) (d), 5 (1) (d), modelled in Consumption.ssclThreshold)"
  | "1100 capital gains" => .replace LkGlobal.Y2026.Req53TrustCgt.capitalFamilies
  | "1200 corporate income tax and withholding" =>
    .same "First Schedule para. 4 (1) (company rate 30 %) not amended (A); s. 84A (1A), s. 85 (1B), s. 73 (1) (c) and First Schedule para. 10 (1) (d) (non-resident withholding rates: dividends 15 %, interest 10 %, royalties 14 %, technical/service fees 14 %) not amended (A): Inland Revenue (Amendment) Act No. 11 of 2026 (text workB/fetch/lk/ira11_2026.pdf.txt) amends s. 84 (2), 84 (3) (f), 85 (1C) (c), 86, 87 and First Schedule paras 1, 2, 3, 5, 7, 4 (2B) (b)"
  | "1100 capital income (final/schedular)" =>
    .same "s. 84A and First Schedule para. 10 (dividend withholding 15 %) not amended: Inland Revenue (Amendment) Act No. 11 of 2026, the only IRA amendment after Act No. 2 of 2025 (IRD Acts page, 22.11.2026; text workB/fetch/lk/ira11_2026.pdf.txt), amends s. 84 (2), 84 (3) (f), 85 (1C) (c), 86, 87 and First Schedule paras 1, 2, 3, 5, 7, 4 (2B) (b) (reviewer M, B)"
  | "5121 Excise duty" => .same "ESPA Order 2418/43 (cigarettes, petrol, diesel) unchanged: Order 2478/06 of 3.3.2026 recites 2418/43 as last amended by 2434/04 of 28.4.2025 (2421/42 and 2434/04 amend HS 87.03 vehicles only; 2478/06 adds washing machines from 1.4.2026), and the Customs tariff guide of 3.11.2026 shows the same rates (A); Excise Notification 01/2025 (liquor) not superseded in the MoF fiscal-policy gazette lists 2025-2026 (B) (research K c2025/lk.json idx 4)"
  | "4400 Stamp duty on transfer of immovable property (Western Province)" =>
    .same "Financial Statute of the Western Province No. 06 of 1990 ss. 37 (a), 48 (1), 51 (a), 77 (1) (a) and Gazette Extraordinary No. 637/8 of 20.11.1990 Schedule Item 3 (a) (3 % up to Rs. 100,000, 4 % above, per Rs. 100 or part thereof) unamended in 2025 and 2026; IRD Stamp Duty page updated 15.07.2026 confirms devolution of immovable property transfer stamp duty to Provincial Councils"
  | "5123 customs import duty (WTO IDB 2025)" => .replace [LkGlobal.Y2026.customs26]
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun args c => (Pit.k26.computeWith args c).toJson) Pit.evidence,
    families := familyYear,
    absent := [{ oecd := .payroll, why := "Not levied in 2026: not levied in 2026: sri-lanka-law catalogue (625 acts, in force to 2026-10-06; 135 tax acts): the 2025-26 tax acts are IRA (Amendment) No. 2 of 2025 and No. 11 of 2026, VAT (Amendment) No. 4 of 2025 and No. 14 of 2026, SSCL (Amendment) No. 24 of 2025 and No. 1 (reviewer D2, B)" },
               { oecd := .wealth, why := "Not levied in 2026: not levied in 2026: sri-lanka-law catalogue (625 acts, in force to 2026-10-06; 135 tax acts): the 2025-26 tax acts are IRA (Amendment) No. 2 of 2025 and No. 11 of 2026, VAT (Amendment) No. 4 of 2025 and No. 14 of 2026, SSCL (Amendment) No. 24 of 2025 and No. 1 (reviewer D2, B)" },
               { oecd := .estate, why := "Not levied in 2026: not levied in 2026: sri-lanka-law catalogue (625 acts, in force to 2026-10-06; 135 tax acts): the 2025-26 tax acts are IRA (Amendment) No. 2 of 2025 and No. 11 of 2026, VAT (Amendment) No. 4 of 2025 and No. 14 of 2026, SSCL (Amendment) No. 24 of 2025 and No. 1 (reviewer D2, B)" }],
    notes := ["Sri Lanka 2026: kernel 2.10.0 dated model; family statuses in LkGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => LkGlobal.Excise.unsupported g ++ LkGlobal.Corporate.unsupported args g ++ LkGlobal.Property.unsupported args g ++ LkGlobal.Consumption.unsupported args g ++ LkGlobal.Y2026.Req18VatFinServ.unsupported g ++ LkGlobal.Y2026.Req53TrustCgt.unsupported g }

def model : GlobalModel :=
  let m := LkGlobal.model.forYear plan
  { m with families := m.families ++ LkGlobal.Y2026.Req18VatFinServ.families }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (LkGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == "2026"

end LkGlobal.Y2026

namespace LkGlobal
open TaxKernel TaxKernel.Global

/-- Sri Lanka with its tax years: 2025 (the released model, unchanged) and 2026. -/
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

end LkGlobal
