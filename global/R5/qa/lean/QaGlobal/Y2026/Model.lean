import QaGlobal.Model
import TaxKernel.Global2.MultiYear
import QaGlobal.Y2026.Consumption

/-!
# Qatar: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: `y2026/research/qa.json` (MoJ API list of 2025-26 records; Law 2/2026). Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/qa_cfg.json`.

| 2025 family | 2026 |
|---|---|
| PIT (1.x) | unchanged (GRSIA) |
| 5121 excise | changed from 2026-07-07: Law 2/2026 schedules | `Y2026.Consumption` |
| 1200 income tax + WHT, 2200 GRSIA, 3000 work permits | unchanged |
| customs | unknown |

L057 (reviewer D12 2026-12-12): converted in place by `the build tools`: an arm that rewrites its own 2025 family is `.rework` (the kernel hands it the family), not a second look-up by name. This file carries hand edits made after `y2026/build/b1/mkmodel.py` wrote it, and that generator reads `results/`: it is maintained by hand from now (mkmodel.py writes the same `.rework` form).
-/

namespace QaGlobal.Y2026
open TaxKernel TaxKernel.Global


set_option linter.unusedVariables false in
def y26StaticRaw (j : Lean.Json) : Lean.Json :=
  match Lean.Json.parse ((j.compress.replace "\"year\":2026" "\"year\":2025").replace "\"date\":\"2026-" "\"date\":\"2025-") with
  | .ok r => r
  | .error _ => j

def y26StaticInput (g : CanonGlobal) : CanonGlobal :=
  { g with year := 2025, raw := y26StaticRaw g.raw, household := { g.household with year := 2025, raw := y26StaticRaw g.household.raw } }

def familyYear (n : String) : FamilyYear :=
  match n with
  | "1200 الضريبة على الدخل" =>
    .same "Income Tax Law 24/2018 art. 8 (10 %) and art. 21 (WHT 5 %): no amending law in 2025-26 (MoJ API list of all 2025-26 records); CoM 4/2026 amends the executive regulations only (not read)"
  | "2200 GRSIA employer contribution" =>
    .same "Social Insurance Law 1/2022 art. 11 (employer 14 %, ceiling QAR 100 000 a month): no amending law in 2025-26 (MoJ API list of all 2025-26 records)"
  | "3000 work-permit fee" =>
    .same "MoL Decision 32/2025 (in force since 2025-09) is the current work-permit fee decision; no later decision in the 2026 records"
  | "5121 الضريبة الانتقائية" => .replace QaGlobal.Y2026.consumptionFamilies26
  | "5123 customs import duty (WTO IDB 2025)" => .rework (fun f =>
      { f with run := fun a g p => (f.run a (y26StaticInput g) p).map fun ch =>
          { ch with statute := ch.statute ++ "; carried forward, 2026 unverified; excluded2025 family retained with2025 calendar input" } })
  | _ => .unknown

set_option linter.unusedVariables false in
-- L033 (reviewer D3 2026-12-12): 4400 is not cited absent for 2026: registrationFee26 below computes the 0.25 % real
-- estate registration fee of Decision No. (5) of 2026 under 4400 (the 2025 model keeps its absence).
def plan : YearPlan :=
  { year := 2026,
    pit := .same "No PIT; GRSIA Law 1/2022 art. 11 (7 % insured share, QAR 100 000 ceiling): no amending law in 2025-26 (MoJ API list)",
    families := familyYear,
    absent := [],
    notes := ["Qatar 2026: kernel 2.10.0 dated model; family statuses in QaGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => QaGlobal.article4Value2026Notes g }

/-- Income tax on a non-Qatari natural person's business (2 Dec 2026). Income Tax Law (Law 24/2018, held text)
art. 9: «يكون سعر الضريبة (10%) عشرة بالمائة من الدخل الخاضع للضريبة للمكلف خلال السنة الضريبية»; art. 4(12) exempts
only «الدخل الإجمالي للأشخاص الطبيعيين القطريين المقيمين في الدولة»; wages are outside the law (issuing art. 2(3)).
`selfEmployment` of an adult who is not Qatari is the taxable income of the activity. -/
def businessTax (profit : Int) : Int := divR .down (1000 * pos profit) BP

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard businessTax 200000 == 20000 ∧ businessTax (-1) == 0

def businessFamily26 : Family :=
  { name := "1100 Income tax on a non-Qatari natural person's business", covers := [.pit],
    run := fun _ g _ =>
      if g.entity == .company then [] else
      let nat := QaTax.nationality g.household
      g.household.adults.zipIdx.filterMap fun (a, i) =>
        if a.selfEmployment ≤ 0 || QaTax.adultNationality g.household i nat == "national" then none else
        some (charge .pit "Income tax on a non-Qatari natural person's business" a.selfEmployment pos businessTax
          (event := s!"adult {i + 1}") (level := .central)
          (statute := "Income Tax Law (Law 24/2018) arts. 4(12), 9: 10 % of the taxable income of the year; the exemption of art. 4(12) covers resident Qatari natural persons only")) }

/-- Real estate registration fee on a sale (2 Dec 2026; the instruments read 3 Dec 2026 on the State's legal
portal, almeezan.qa). Law No. (5) of 2024 regulating real estate registration art. 52: the fees for the services
of the registration department and the exemptions are fixed by a decision of the Minister. Minister of Justice
Decision No. (5) of 2026 (Official Gazette issue 1 of 2026, in force 16 January 2026), Schedule 2 item 1, sale of
real estate: «(0.25%) ربع في المائة من قيمة العقار»; Schedule 2 item 25, issuing a title deed: «(100) مائة ريال».
Art. 18 of the Law lets the department value the property where the contract value differs from the market value:
the base here is the price. Neither instrument says which party bears the fee on a sale; it is booked on the
buyer, in whose name the registration and the title deed are made. The exemptions of art. 4 of the Decision
(housing allocated by the State to citizens, government bodies, inheritance and others) and the fixed fee of item
10 are not applied. Qatar has no yearly tax on an owner-occupied home. -/
def registrationFee26 : Family :=
  { name := "4400 Real estate registration fee", covers := [.transactions],
    run := fun _ g _ =>
      g.purchases.zipIdx.filterMap fun (p, i) =>
        if !p.kind.isRealEstate then none else
        if p.price ≤ 0 then none else
        let fee := divR .down (25 * p.price) 10000 + 100
        some (flatCharge .transactions "Real estate registration fee (0.25 %) and title deed fee" fee (event := s!"purchase {i + 1}") (base := p.price)
          (statute := "Minister of Justice Decision No. (5) of 2026 (fees of the Ministry's services), Law No. (5) of 2024 regulating real estate registration: Schedule 2 item 1: 0.25 % of the value of the property on a sale; Schedule 2 item 25: QAR 100 for the title deed")) }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((registrationFee26.run [] { id := "h", household := { id := "h" }, purchases := [{ kind := .home, price := 2000000 }] } []).map (·.due)) == [5100]

def model : GlobalModel :=
  { QaGlobal.model.forYear plan with
    families := (QaGlobal.model.forYear plan).families ++ [businessFamily26, registrationFee26] }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (QaGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == 2026

-- provenance: property (each reworked arm is keyed to exactly one 2025 family: `.rework` = the generated by-name `.replace`, FamilyYear.rework_eq_replace)
#guard ["5123 customs import duty (WTO IDB 2025)"].all fun n => (QaGlobal.model.families.filter (·.name == n)).length == 1
end QaGlobal.Y2026

namespace QaGlobal
open TaxKernel TaxKernel.Global

/-- Qatar with its tax years: 2025 (the released model, unchanged) and 2026. -/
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

end QaGlobal
