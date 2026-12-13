import LrGlobal.Model
import LrGlobal.Y2026.Consumption

/-!
# Liberia: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: `y2026/research/lr.json` (Liberia Tax Amendment Act of December 2025) and the LRA GST notice (implementation from 1 May 2026). Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/lr_cfg.json`.

| 2025 family | 2026 |
|---|---|
| PIT (1.x) | unknown |
| 5111 GST | changed: 13 % from 2026-04-01 (dated; Act Part 3, A26) | `Y2026.Consumption` |
| 5121 excise | changed: Schedule 1 of the Dec 2025 Act from 2026-04-01 (dated; Act Part 3, A26) | `Y2026.Consumption` |
| CIT + WHT, NASSCORP, customs | unknown |
| PIT (1.x) | unchanged (reviewer D) |
| 1200 income tax incl. non-resident WHT | unchanged (reviewer D) |
-/

namespace LrGlobal.Y2026
open TaxKernel TaxKernel.Global


set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "1200 Income tax (legal persons)" =>
    .same "Revenue Code corporate rate and s. 806 (b) non-resident WHT 15 %: the Tax Amendment Act of December 2025 amends only ss. 63, 74, 76, 79, 90-92, 803, 805 ... and restates s. 806 (b) at 15 % (reviewer D, A)"
  | "5111 Goods and services tax (goods tax and services tax)" => .replace LrGlobal.Y2026.vatFamilies26
  | "5121 Excise tax (US$ duties)" => .replace LrGlobal.Y2026.exciseFamilies26
  | "5123 customs import duties" =>
    .same "WTO IDB applied tariff notified for 2026 (HS 2022, member C430) read with research_m/idb5.py --year 2026 (cache customs/cache/idb/C430_2026, 73 requests) for the 22 HS6 of customs/packs/lr.json and compared row by row with the 2025 notification the model uses (research_r/cmp_all_r6.py C430): 50 ... (Reviewer R6; builder B7, B)"
  | "2200 NASSCORP employer contributions (pension 4 % + employment injury 2 %)" =>
    .same "PwC Liberia (Last reviewed 24.9.2026) individual other taxes: contribution 10 % of gross income; employer 6 % (2 % injury scheme, 4 % pension), employee 4 % pension (as modelled). (Reviewer R13; builder B13, B)"
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .same "Revenue Code s. 200 (a) (3) (A) table and s. 205 (a) standard deduction: not among the sections the Tax Amendment Act of December 2025 (approved 24.3.2026) amends, no other 2025-26 amending act on the LRA page (reviewer D, A)",
    families := familyYear,
    absent := [{ oecd := .transactions, why := "PwC Liberia (Last reviewed 24.9.2026) corporate other taxes: Transfer taxes = only a filing of the acquired property schedule for real property tax assessment; (builder B13)" }, { oecd := .wealth, why := "PwC Liberia (Last reviewed 24.9.2026) individual other taxes: There is no net wealth taxes in Liberia. (builder B13)" }],
    notes := ["Liberia 2026: kernel 2.10.0 dated model; family statuses in LrGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => LrGlobal.exciseUsdNotes g }

/-- Real property tax rates in basis points (O3: lifted from `realProperty26`, values unchanged). -/
def realPropertyCommercialBp : Int := 150
def realPropertyResidentialBp : Int := 25

/-- Real property tax (2 Dec 2026). Liberia Revenue Authority, «Guideline for Valuation and Payment of Real Property
Taxes» and the residential property page (revenue.lra.gov.lr, read 2 Dec 2026), applying the Revenue Code's real
property tax: «apply appropriate tax rate (0.25% for residential property or 1.5% for income producing property) on
the total estimated market value of land and building»; residential property «may be owner-occupied, but not rented
for income». A `home` asset is residential (0.25 %); a `realEstate` asset with a rent (annualValue above 0) is income
producing (1.5 %), otherwise residential. Vacant land, farmland and buildings on public land have their own rates
(not applied; `land` assets are listed). -/
def realProperty26 : Family :=
  { name := "4100 Real property tax", covers := [.propertyRecurrent],
    run := fun _ g _ =>
      if g.entity == .company then [] else
      g.assets.zipIdx.filterMap fun (a, i) =>
        if a.kind == .home || a.kind == .realEstate then
          let rented := a.kind == .realEstate && decide (a.annualValue > 0)
          some (charge .propertyRecurrent (if rented then "Real property tax (income-producing property, 1.5 %)" else "Real property tax (residential property, 0.25 %)")
            a.statutoryValue pos (fun x => divR .down ((if rented then realPropertyCommercialBp else realPropertyResidentialBp) * x) BP) (event := s!"asset {i + 1}") (level := .central)
            (statute := "Revenue Code real property tax as applied by the Liberia Revenue Authority guideline for valuation and payment of real property taxes: 0.25 % residential, 1.5 % income-producing, of the market value of land and building"))
        else none }

def realPropertyNotes (g : CanonGlobal) : List String :=
  if g.entity != .company && g.assets.any (fun a => a.kind == .land) then
    ["Real property tax on vacant land and farmland (rates by location and size) is not computed"] else []

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((realProperty26.run [] { id := "h", household := { id := "h" }, assets := [{ kind := .home, value := 50000 }] } []).map (·.due)) == [125]

def model : GlobalModel :=
  { LrGlobal.model.forYear plan with
    families := (LrGlobal.model.forYear plan).families ++ [realProperty26],
    unsupported := fun args g => (LrGlobal.model.forYear plan).unsupported args g ++ realPropertyNotes g }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (LrGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == 2026

-- provenance: property (L057 reviewer D12: on the base and year models, picking a family by its typed id (`isFamily`) selects exactly the families its name did)
#guard LrGlobal.model.families.all fun f => (f.name == LrGlobal.exciseUsd.name) == f.isFamily LrGlobal.exciseUsd
#guard model.families.all fun f => (f.name == LrGlobal.exciseUsd.name) == f.isFamily LrGlobal.exciseUsd
#guard LrGlobal.model.families.all fun f => (f.name == LrGlobal.vat.name) == f.isFamily LrGlobal.vat
#guard model.families.all fun f => (f.name == LrGlobal.vat.name) == f.isFamily LrGlobal.vat
#guard LrGlobal.exciseUsd.id.isSome
#guard LrGlobal.vat.id.isSome
end LrGlobal.Y2026

namespace LrGlobal
open TaxKernel TaxKernel.Global

/-- Liberia with its tax years: 2025 (the released model, unchanged) and 2026. -/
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

end LrGlobal
