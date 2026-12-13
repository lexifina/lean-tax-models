import RwGlobal.Model
import TaxKernel.Keys
import TaxKernel.KeyRead
import RwGlobal.FamilyIds
import RwGlobal.ChargeIds

/-!
# Rwanda: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: `y2026/research/rw.json` (a reviewer: Official Gazette titles Feb-Nov 2026 and Jun-Dec 2025 scanned, tax instruments read). Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/rw_cfg.json`.

| 2025 family | 2026 |
|---|---|
| PIT (1.x) | same (B): art. 56 schedule not amended (gazette title scan, reviewer M) |
| 5111 VAT, 1200 CIT + art. 60 WHT, 1100 WHT, 2200 maternity and hazards | same (B): gazette title scan (reviewer M) |
| 2200 pension | same (A): P.O. 086/01 12 % to end 2026 |
| 5121 excise, 5123 customs | unknown (grade C) |

L057 (reviewer D12 2026-12-12): converted in place by `the build tools`: an arm that rewrites its own 2025 family is `.rework` (the kernel hands it the family), not a second look-up by name. This file carries hand edits made after `y2026/build/b1/mkmodel.py` wrote it, and that generator reads `results/`: it is maintained by hand from now (mkmodel.py writes the same `.rework` form).

L057 (reviewer D12 2026-12-12): 4 arm(s) whose every tax-prefix drop was vacuous are `.same` again: each dropped tax is made at one site, in a def the arm's 2025 family does not reach (agentD12/vac3.py R1-R6), so the filter kept every charge and `Family.reuse` cites the evidence exactly as the arm did.

L057 (reviewer D12 2026-12-12): 2 arm(s) whose every tax-prefix drop was vacuous are `.same` again: each dropped tax is made at one site, in a def the arm's 2025 family does not reach (agentD12/vac3.py R1-R6), so the filter kept every charge and `Family.reuse` cites the evidence exactly as the arm did.

L057 (reviewer D12 2026-12-12): in 1 reworked arm(s) the tax-prefix drop was vacuous and is gone: each dropped tax is made only in defs the arm's 2025 family does not reach (agentD12/vac3.py R1-R7), so the filter kept every charge.

L057 (reviewer D14 2026-12-12): in 1 arm(s) every tax-prefix drop was vacuous and is gone: each dropped tax is made only in defs the arm's family does not reach (agentD14/vac6.py: agentD12/vac3.py / vac4.py R1-R7, with an inline family taken as its own struct literal, structure fields and local binders not counted as references, and no use of the earlier charges by the family), so the filter kept every charge.
-/

namespace RwGlobal.Y2026
open TaxKernel TaxKernel.Global

set_option linter.unusedVariables false in
/-- Charges the 2025 code of a filtered family books for taxes not read for 2026: listed grade C. -/
def droppedFamilyNotes (args : List String) (g : CanonGlobal) : List String :=
  (((RwGlobal.model.families.filter fun f => ["5111 Value Added Tax", "1200 Corporate income tax", "1100 Withholding tax on dividends (15 %)", "1100 Withholding tax on interest (15 %)", "2200 Mandatory pension scheme, employer share (6 % = half of 12 %)", "2200 Maternity leave benefits scheme, employer share (0,3 % of gross salary)", "2200 Occupational hazards scheme, employer contribution (2 % of salary)", "5121 Excise duty"].contains f.name).flatMap fun f => f.run args g []).filter
    fun ch => ["Customs import duty (EAC Common External Tariff)"].any fun t => ch.tax.startsWith t).map (fun ch => ch.tax) |>.eraseDups.map
    fun t => s!"{t}: 2026 not modelled (grade C)"

def droppedNotes (args : List String) (g : CanonGlobal) : List String :=
  RwGlobal.capitalNotes g ++ droppedFamilyNotes args g

set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "5111 Value Added Tax" => .same "VAT 18 % (Law 049/2023 art. 4 (b)) not amended: Official Gazette titles Feb-Nov 2026 and Jun-Dec 2025 scanned (January 2026 has no folder), MO 004/26/10/TC of 29/04/2026 only regulates online services, adjustment and an industrial-materials exemption (reviewer M, B)"
  | "1200 Corporate income tax" => .same "Law 027/2022 art. 48 (1) (CIT 28 %) and art. 60 (withholding 15 %) not amended after Law 014/2025: Official Gazette titles Feb-Nov 2026 and Jun-Dec 2025 scanned, tax instruments read (reviewer M, B)"
  | "1100 Withholding tax on dividends (15 %)" => .rework (fun f =>
      { f with run := fun a g p => (f.run a g p).map fun ch =>
          { ch with statute := ch.statute ++
              if ch.isId RwGlobal.ChargeIds.WithholdingTaxOnListedDividends5 then
                "; 2026: Law 027/2022 art. 60 reduced-rate para. 1° (listed dividends 5 %) not amended: Official Gazette titles Feb-Nov 2026 and Jun-Dec 2025 scanned, tax instruments read (reviewer M, B)"
              else
                "; 2026: Law 027/2022 art. 60 1° (dividends 15 %) not amended: Official Gazette titles Feb-Nov 2026 and Jun-Dec 2025 scanned, tax instruments read (reviewer M, B)" } })
  | "1100 Withholding tax on interest (15 %)" => .same "Law 027/2022 art. 60 2° (interest 15 %) not amended: Official Gazette titles Feb-Nov 2026 and Jun-Dec 2025 scanned, tax instruments read (reviewer M, B)"
  | "2200 Mandatory pension scheme, employer share (6 % = half of 12 %)" => .same "Presidential Order n° 086/01 of 12/12/2024 art. 1 (O.G. Special of 13/12/2024, read): 12 % from 1 January 2025, 14 % only from 1 January 2027, so 12 % (employer 6 %) all 2026; no 2026 instrument on the rate in the gazette titles (reviewer M, A)"
  | "2200 Maternity leave benefits scheme, employer share (0,3 % of gross salary)" => .same "Law 003/2016 art. 7 (0,3 %) not amended: Official Gazette titles Feb-Nov 2026 and Jun-Dec 2025 scanned (reviewer M, B)"
  | "2200 Occupational hazards scheme, employer contribution (2 % of salary)" => .same "no instrument on the occupational hazards rate (2 %) in the Official Gazette titles Feb-Nov 2026 and Jun-Dec 2025 (reviewer M, B as 2025)"
  | "5121 Excise duty" => .rework (fun f =>
      { f with run := fun a g p => (f.run a g p).map fun ch => { ch with statute := ch.statute ++ "; 2026: Law 011/2025 (excise) annex has no dated steps for the modelled lines; the 2026 Official Gazettes held carry no excise act (January 2026 folder missing) (reviewer M3, B)" } })
  | "5123 customs import duties" =>
    .same "URA FY 2026/27 booklet lists the EAC FY 2026/27 customs decisions: none touches the 19 modelled CET lines; EAC Gazette Nos. 14, 16 of 2026 not on IA (reviewer M5, B)"
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .same "Law 027/2022 art. 56 schedule (as amended by Law 014/2025) not amended: Official Gazette titles Feb-Nov 2026 and Jun-Dec 2025 scanned, tax instruments read (January 2026 has no folder); employee pension 6 % (P.O. 086/01: 12 % in 2026), maternity 0,3 %, CBHI 0,5 % of net salary: Prime Minister’s Order 105/03 of 30/09/2020 art. 5 until 22/02/2026; Prime Minister’s Order 001/03 of 16/02/2026 arts. 5(1), 17 and 19 from publication on 23/02/2026 (reviewer M, B)",
    families := familyYear,
    absent := [],
    notes := ["Rwanda 2026: kernel 2.10.0 dated model; family statuses in RwGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => RwGlobal.DeclaredExcise.notes g ++ droppedNotes args g }

/-- Immovable property tax (2 Dec 2026). Law n° 048/2023 of 05/09/2023 determining the sources of revenue and
property of decentralized entities, as set out in the Rwanda Revenue Authority Tax Handbook 2025, pp. 303-309:
«0.5% of the market value of both the building and related plot of land for residential use»; «zero to FRW 80 per
square meter of the surface of land» (set by the District Council); exempt: «One building intended by the owner to
be occupied as his or her dwelling and its annex buildings located in a residential plot for one family», so that
the owner pays «tax for the plot of land» only. A `home` asset is that dwelling: land tax on `areaM2` at the
council's `landTaxPerM2` (capped at 80) when both are given. A `realEstate` asset is another residential building:
0.5 % of its value (building and plot). A `land` asset bears the land tax alone. Not applied: 0.25 % for a
residential building of three floors and 0.1 % above three, the commercial (0.3 %) and industrial (0.1 %) rates,
the two-hectare farm exemption, vulnerable persons. -/
def rwAssetJson (g : CanonGlobal) (i : Nat) : Lean.Json := (TaxKernel.K.«assets».arr g.raw).toList.getD i Lean.Json.null

-- Law n° 048/2023 art. 16(1)(a): « zero to FRW 80 per square meter of the surface of land » (upper limit of the District rate).
def iptLandCapPerM2 : Int := 80
-- Law n° 048/2023 art. 16(1)(b): « 0.5% of the market value of both the building and related plot of land for residential use » (basis points).
def iptResidentialBp : Int := 50

def ipt26 : Family :=
  { name := "4100 Immovable property tax", covers := [.propertyRecurrent],
    run := fun _ g _ =>
      if g.entity == .company then [] else
      g.assets.zipIdx.flatMap fun (a, i) =>
        let j := rwAssetJson g i
        let area := TaxKernel.K.«areaM2».int j
        let rate := min iptLandCapPerM2 (pos (TaxKernel.K.«landTaxPerM2».int j))
        if a.kind == .realEstate then
          [charge .propertyRecurrent "Immovable property tax (residential building and plot, 0.5 %)" a.statutoryValue pos
            (fun x => divR .down (iptResidentialBp * x) BP) (event := s!"asset {i + 1}") (level := .local)
            (statute := "Law n° 048/2023 of 05/09/2023 (RRA Tax Handbook 2025 p. 307): 0.5 % of the market value of the building and its plot, residential use")]
        else if (a.kind == .home || a.kind == .land) && area > 0 && rate > 0 then
          [charge .propertyRecurrent "Immovable property tax (land, per square metre)" area pos
            (fun x => x * rate) (event := s!"asset {i + 1}") (level := .local)
            (statute := "Law n° 048/2023 of 05/09/2023 (RRA Tax Handbook 2025 pp. 306-308): FRW 0 to 80 per square metre set by the District Council; the owner's dwelling itself is exempt")]
        else [] }

def iptNotes (g : CanonGlobal) : List String :=
  if g.entity == .company || g.assets.isEmpty then [] else
  ["Immovable property tax: the owner's dwelling (home) is exempt and bears the land tax only, computed when the asset gives areaM2 and landTaxPerM2 (the District Council's rate, FRW 0 to 80 per square metre); other residential buildings 0.5 % of the value; the three-floor (0.25 %) and taller (0.1 %) rates, commercial and industrial rates and the farm and vulnerable-person exemptions are not applied"]

def model : GlobalModel :=
  { RwGlobal.model.forYear plan with
    families := (RwGlobal.model.forYear plan).families ++ [ipt26],
    unsupported := fun args g => (RwGlobal.model.forYear plan).unsupported args g ++ iptNotes g }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((ipt26.run [] { id := "h", household := { id := "h" }, assets := [{ kind := .realEstate, value := 13000000 }] } []).map (·.due)) == [65000]
-- provenance: statute (Law n° 048/2023 art. 16(1)(b) 0.5 %: 0.005 x 37,654,321 = 188,271.605 -> 188,271 rounded down)
#guard ((ipt26.run [] { id := "h", household := { id := "h" }, assets := [{ kind := .realEstate, value := 37654321 }] } []).map (·.due)) == [188271]

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (RwGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == 2026

-- provenance: property (each reworked arm is keyed to exactly one 2025 family: `.rework` = the generated by-name `.replace`, FamilyYear.rework_eq_replace)
#guard ["1100 Withholding tax on dividends (15 %)", "5121 Excise duty"].all fun n => (RwGlobal.model.families.filter (·.name == n)).length == 1
-- provenance: property (L057 reviewer D13: on the base and year models, picking a family by its typed id selects exactly the families its printed name did)
#guard RwGlobal.model.families.all fun f => (f.name == "1200 Corporate income tax") == (f.id == some RwGlobal.FamilyIds.fam1200CorporateIncomeTax)
#guard model.families.all fun f => (f.name == "1200 Corporate income tax") == (f.id == some RwGlobal.FamilyIds.fam1200CorporateIncomeTax)
#guard RwGlobal.model.families.all fun f => (f.name == "statutory corrections (household heads)") == (f.id == some RwGlobal.FamilyIds.statutoryCorrectionsHouseholdHeads)
#guard model.families.all fun f => (f.name == "statutory corrections (household heads)") == (f.id == some RwGlobal.FamilyIds.statutoryCorrectionsHouseholdHeads)
-- provenance: property (L057 reviewer D13: on the base and year models, picking a family by its typed id selects exactly the families its printed name did)
#guard RwGlobal.model.families.all fun f => (f.name == "5111 Value Added Tax") == (f.id == some RwGlobal.FamilyIds.fam5111ValueAddedTax)
#guard model.families.all fun f => (f.name == "5111 Value Added Tax") == (f.id == some RwGlobal.FamilyIds.fam5111ValueAddedTax)
section L057D15
open TaxKernel TaxKernel.Global

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- L057 (reviewer D15 2026-12-12): the tax-prefix drop that reviewer D14 removed from the arm "5121 Excise duty" on a static analysis (agentD14/vac6.py) is vacuous for all inputs: every family the arm rewrites keeps all its charges under that drop, so the plan with and without it is the same. -/
theorem dropVacuous1 : ∀ f ∈ RwGlobal.model.families, f.name = "5121 Excise duty" →
    ∀ a g p, ((f.run a g p).filter fun ch => !(["Customs import duty (EAC Common External Tariff)"].any fun t => ch.tax.startsWith t)) = f.run a g p := by
  simp only [RwGlobal.model, GlobalModel.ofCountry, GlobalModel.withCustoms, List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' apply And.intro
  all_goals intro hn
  all_goals (try (exfalso; revert hn; decide))
  all_goals (intro a g p; apply List.filter_taxPrefix_vacuous; intro c hc)
  rcases RwGlobal.DeclaredExcise.charges_tax _ _ c hc with h | ⟨e, he, h⟩ <;> rw [h]
  · simp
  · clear h hc; revert e; simp [RwGlobal.accises]

end L057D15

end RwGlobal.Y2026

namespace RwGlobal
open TaxKernel TaxKernel.Global

/-- Rwanda with its tax years: 2025 (the released model, unchanged) and 2026. -/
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

end RwGlobal
