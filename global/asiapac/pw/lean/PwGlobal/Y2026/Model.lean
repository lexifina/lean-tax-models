import PwGlobal.Model
import TaxKernel.Global2

/-! # PW: 2026 year key
The 2025 rules are carried forward, 2026 unverified. Existing unsupported notes remain visible.
-/
namespace PwGlobal.Y2026
open TaxKernel TaxKernel.Global
def baseline : GlobalModel := PwGlobal.model
/-- Taxes on an individual's business (2 Dec 2026). RPPL 11-11 (40 PNC):
* § 1421: «Every PGST-registered person ... will be assessed and levied, and must pay, business profits tax on the net
  income of the person for each tax year at the same rate as the highest rate of tax on wages and salary established
  in Section 1101» (12 %); § 1221 (b): «The registration threshold is three hundred thousand dollars ($300,000)».
* § 1298: «every non-PGST-registered person engaging in any business with an annual gross income exceeding fifty
  thousand dollars ($50,000) shall be assessed and levied and shall pay a tax of four percent (4%) of the gross
  revenues of the business» (salaries paid to resident citizens are subtracted first; not stated on a household).
`selfEmployment` is the net income, `adults[].businessRevenue` the gross revenue; where the revenue is not stated the
profit stands for it (the revenue is at least the profit). Above $300,000 the person is read as PGST-registered. -/
def businessProfitsTax (profit : Int) : Int := divR .down (1200 * pos profit) BP
def grossRevenueTax (revenue : Int) : Int := if revenue > 50000 then divR .down (400 * revenue) BP else 0

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard businessProfitsTax 100000 == 12000 ∧ grossRevenueTax 50000 == 0 ∧ grossRevenueTax 60000 == 2400

def businessFamily26 : Family :=
  { name := "1100 Taxes on an individual's business", covers := [.pit],
    run := fun _ g _ =>
      if g.entity == .company then [] else
      let adultsJ := ((g.household.raw.getObjValAs? (Array Lean.Json) "adults").toOption.getD #[]).toList
      g.household.adults.zipIdx.filterMap fun (a, i) =>
        let stated := ((adultsJ.getD i Lean.Json.null).getObjValAs? Int "businessRevenue").toOption.getD 0
        let revenue := if stated > 0 then stated else a.selfEmployment
        if a.selfEmployment ≤ 0 && revenue ≤ 0 then none
        else if revenue > 300000 then
          some (charge .pit "Business profits tax (12 %)" a.selfEmployment pos businessProfitsTax
            (event := s!"adult {i + 1}: gross revenue above the $300,000 registration threshold") (level := .central)
            (statute := "40 PNC § 1421 (RPPL 11-11): business profits tax on the net income of a PGST-registered person at the highest wages rate of § 1101 (12 %); § 1221 (b) registration threshold $300,000"))
        else if revenue > 50000 then
          some (charge .pit "Gross revenue tax (4 %)" revenue pos grossRevenueTax
            (event := s!"adult {i + 1}: non-PGST-registered business") (level := .central)
            (statute := "40 PNC § 1298 (RPPL 11-11): 4 % of the gross revenues of a non-PGST-registered person engaging in business with annual gross income above $50,000"))
        else none }

-- provenance: statute (40 PNC § 1298 4 % above $50,000; § 1421 12 % of net income: grossRevenueTax 50,000 -> 0; 50,001 x 4 % = 2,000.04 -> 2,000; 123,457 x 4 % = 4,938.28 -> 4,938; businessProfitsTax 123,457 x 12 % = 14,814.84 -> 14,814)
#guard [grossRevenueTax 50000, grossRevenueTax 50001, grossRevenueTax 123457, businessProfitsTax 123457] == [0, 2000, 4938, 14814]
-- provenance: statute (40 PNC § 1298 4 %, § 1421 12 %, § 1221 (b) threshold $300,000; the household parser takes at most 2 adults, so two households: (a) revenue 300,000 (not above) -> 4 % x 300,000 = 12,000; revenue 300,001 -> 12 % x profit 123,457 = 14,814.84 -> 14,814; (b) revenue 50,000 (not above $50,000) -> none; 50,001 -> 4 % x 50,001 = 2,000.04 -> 2,000)
#guard ((match Lean.Json.parse "{\"id\": \"h\", \"schema\": \"global/2.0\", \"year\": 2026, \"entity\": \"household\", \"household\": {\"adults\": [{\"wages\": 0, \"selfEmployment\": 123457, \"businessRevenue\": 300000}, {\"wages\": 0, \"selfEmployment\": 123457, \"businessRevenue\": 300001}]}}" with | .ok j => (match TaxKernel.Global.parseGlobal j with | .ok g => (businessFamily26.run [] g []).map (fun c => c.due) | .error _ => []) | .error _ => []) : List Int) == [12000, 14814]
#guard ((match Lean.Json.parse "{\"id\": \"h\", \"schema\": \"global/2.0\", \"year\": 2026, \"entity\": \"household\", \"household\": {\"adults\": [{\"wages\": 0, \"selfEmployment\": 1000, \"businessRevenue\": 50000}, {\"wages\": 0, \"selfEmployment\": 1000, \"businessRevenue\": 50001}]}}" with | .ok j => (match TaxKernel.Global.parseGlobal j with | .ok g => (businessFamily26.run [] g []).map (fun c => c.due) | .error _ => []) | .error _ => []) : List Int) == [2000]

def plan : YearPlan :=
  { year := 2026,
    pit := .same "carried forward, 2026 unverified (Y26 y26b): the 2025 rule is applied on the 2026 key; no 2026 official rule was read",
    families := fun _ => .same "carried forward, 2026 unverified (Y26 y26b): the 2025 rule is applied on the 2026 key; no 2026 official rule was read",
    notes := ["PW: carried forward, 2026 unverified (Y26 y26b)"],
    extra := [businessFamily26],
    keepUnsupported := true }
def model : GlobalModel := baseline.forYear plan
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard model.year == 2026
#guard (baseline.families.filter plan.isUnknown).isEmpty
end PwGlobal.Y2026

namespace PwGlobal
open TaxKernel TaxKernel.Global
def dated : DatedModel := { base := Y2026.baseline, years := [Y2026.model] }
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)
theorem dated_base : dated.base = Y2026.baseline := rfl
theorem dated_line_2025 (args : List String) (line : String) (h : Line2025 line) :
    yearsLine dated.base dated.forYear args none line = globalLineV29 Y2026.baseline args line :=
  DatedModel.line_2025 dated args line h
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard modelledYears dated.forYear == [2025, 2026]
end PwGlobal
