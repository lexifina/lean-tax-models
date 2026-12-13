import AeGlobal.Model
import AeGlobal.Y2026.Consumption
import AeGlobal.Y2026.Benefits

/-!
# United Arab Emirates: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: `y2026/research/ae.json` (Cabinet Decision 197/2025). Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/ae_cfg_ownae_20261126.json`.

| 2025 family | 2026 |
|---|---|
| 5111 VAT, 5121 excise | changed: CD 197/2025 sugar tiers, carbonated drinks out; VAT kept (B) | `Y2026.Consumption` |
| 1200 Corporate Tax | same: FTA consolidated FDL 47/2022 and amendments, file served 23.11.2026 (B) |
| 2200 GPSSA employer contribution | same: official GPSSA FAQ captures in 2026 repeat the held 2025 terms; implementing regulation limits remain open (B) |
| 3000 MoHRE work-permit fee | carried forward, 2026 unverified (C) |
| 3000 Dubai labour-housing fee | same: Dubai Municipality Local Order 102/1996, official page listing captured 26.11.2026 (B) |
| 4100 Dubai housing fee | same: secondary-only rate and incidence evidence (B) |
| 4400 Dubai Land Department fee | same: current DLD page plus secondary rate evidence (B) |
| PIT | same: no personal income tax; FTA guidance, 2026 review (B) |

L057 (reviewer D12 2026-12-12): converted in place by `the build tools`: an arm that rewrites its own 2025 family is `.rework` (the kernel hands it the family), not a second look-up by name. This file carries hand edits made after `y2026/build/b1/mkmodel.py` wrote it, and that generator reads `results/`: it is maintained by hand from now (mkmodel.py writes the same `.rework` form).
-/

namespace AeGlobal.Y2026
open TaxKernel TaxKernel.Global

set_option linter.unusedVariables false in
def y26StaticRaw (j : Lean.Json) : Lean.Json :=
  match Lean.Json.parse ((j.compress.replace "\"year\":2026" "\"year\":2025").replace "\"date\":\"2026-" "\"date\":\"2025-") with
  | .ok r => r
  | .error _ => j

def y26StaticInput (g : CanonGlobal) : CanonGlobal :=
  { g with year := 2025, raw := y26StaticRaw g.raw, household := { g.household with year := 2025, raw := y26StaticRaw g.household.raw } }
set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "1200 Corporate Tax" =>
    .same "the FTA consolidation of FDL 47/2022 \"and its amendments\" (amendments to FDL 40/2024; file dated 24.10.2025) is still the one the FTA serves on 2026-11-23 (same SHA-256 as a an archived copy of 7.5.2026); (Reviewer R1; builder B1, B)"
  | "2200 GPSSA employer contribution" =>
    .same "GPSSA FAQ pages captured 18.4.2026 and 10.8.2026 (gpssa.gov.ae refuses the build server: \"Request Rejected\", not bypassed) carry the same text as the 2025 copies the model read: insured 5 %, government employers 15 %, private employers 12.5 %, government share 2.5 %, total 20 %; contribution salary AED 1,0 ... (Reviewer R1; builder B1, B)"
  | "4400 Dubai Land Department fee" =>
    .same "DLD sale-registration page (dubailand.gov.ae, updated 19.11.2026) now renders its fees by script (no fee text in the HTML; no an archived copy after 14.9.2025). Secondary (flagged): PwC WWTS UAE, last reviewed 9.9.2026: Dubai land registration fee 4 % of the value on a third-party sale. (builder B12, B)"
  | "4100 Dubai housing fee" =>
    .same "secondary only (flagged): PwC WWTS UAE Individual - Other taxes, last reviewed 9.9.2026, still gives the Dubai housing fee at 5 % of the annual rent for residential property (tenants, or owners if no tenant), as in the 2025 source. No Dubai Local Order read. (Reviewer R1; builder B13, B)"
  | "3000 Dubai labour-housing fee" =>
    .same "Dubai Municipality Local Order 102/1996 (Dubai Emirate local rule): official Arabic text remains listed on the Municipality document page dated 12.12.2024 and captured 26.11.2026; the page lists no amendment or repeal; operative order effective 1.6.1996. Original Arabic PDF SHA-256 5a0603b17a55f3c3b279ae7d12d087d70b27694afd739b69e174918b34e00638 (B; no consolidated amendment history located)"
  | "5111 VAT, 5121 excise tax" => .replace AeGlobal.Y2026.consumptionFamilies26
  | "3000 MoHRE work-permit fee" => .rework (fun f =>
      { f with run := fun a g p => (f.run a (y26StaticInput g) p).map fun ch =>
          { ch with statute := ch.statute ++ "; carried forward, 2026 unverified; excluded2025 family retained with2025 calendar input" } })
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .same "PwC UAE (Last reviewed 9.9.2026): there is currently no personal income tax in the United Arab Emirates (no PIT in 2026, as in 2025). (research B; builder B13)",
    families := familyYear,
    absent := [],
    notes := ["United Arab Emirates 2026: kernel 2.10.0 dated model; family statuses in AeGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => AeGlobal.Y2026.unsupported26 g ++ AeGlobal.corporatePensionUnsupported g ++ AeGlobal.otherUnsupported g }

/-- Corporate Tax on a natural person's Business (2 Dec 2026). Federal Decree-Law 47/2022 art. 11(3)(c): «A natural
person who conducts a Business or Business Activity in the State» is a Resident Person; art. 12(2): taxable on income
«insofar as it relates to the Business or Business Activity»; art. 3(1): 0 % on the Taxable Income up to the Cabinet
threshold (AED 375,000) and 9 % above. Federal Tax Authority, «Basis of Taxation - Natural Person» (tax.gov.ae, page
of 6 May 2024, held): «A Natural Person is subject to Corporate Tax only if: They Conduct Business or Business Activity
in the UAE; and Total Turnover derived from Business or Business Activities exceeds AED 1 million within the calendar
year»; wages, personal investment income and real estate investment income are not Business. `selfEmployment` is the
taxable business profit of the year; the turnover is `adults[].businessRevenue`, and where it is not stated the profit
stands for it (a profit above AED 1,000,000 implies such a turnover). The small business relief election is not
applied. -/
def naturalPersonCt (profit : Int) : Int := divR .down (900 * pos (profit - 375000)) BP

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard naturalPersonCt 375000 == 0 ∧ naturalPersonCt 1375000 == 90000 ∧ naturalPersonCt (-5) == 0

def naturalPersonFamily26 : Family :=
  { name := "1100 Corporate Tax on a natural person's Business", covers := [.pit],
    run := fun _ g _ =>
      if g.entity == .company then [] else
      let adultsJ := ((g.household.raw.getObjValAs? (Array Lean.Json) "adults").toOption.getD #[]).toList
      g.household.adults.zipIdx.filterMap fun (a, i) =>
        let stated := ((adultsJ.getD i Lean.Json.null).getObjValAs? Int "businessRevenue").toOption.getD 0
        let turnover := if stated > 0 then stated else a.selfEmployment
        if a.selfEmployment ≤ 0 || turnover ≤ 1000000 then none else
        some (charge .pit "Corporate Tax on a natural person's Business" a.selfEmployment pos naturalPersonCt
          (event := s!"adult {i + 1}: business turnover above AED 1,000,000") (level := .central)
          (statute := "FDL 47/2022 arts. 3(1), 11(3)(c), 11(6), 12(2): 0 % to AED 375,000 of the business profit, 9 % above, for a natural person whose business turnover of the calendar year exceeds AED 1,000,000 (Federal Tax Authority, Basis of Taxation - Natural Person)")) }

def model : GlobalModel :=
  ({ AeGlobal.model.forYear plan with
    families := (AeGlobal.model.forYear plan).families ++ [naturalPersonFamily26] }).withBenefits benefitRules26

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (AeGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == 2026

-- provenance: property (each reworked arm is keyed to exactly one 2025 family: `.rework` = the generated by-name `.replace`, FamilyYear.rework_eq_replace)
#guard ["3000 MoHRE work-permit fee"].all fun n => (AeGlobal.model.families.filter (·.name == n)).length == 1
end AeGlobal.Y2026

namespace AeGlobal
open TaxKernel TaxKernel.Global

/-- United Arab Emirates with its tax years: 2025 (the released model, unchanged) and 2026. -/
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

end AeGlobal
