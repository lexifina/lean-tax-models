import MmGlobal.Model
import MmGlobal.Y2026.Consumption
import MmGlobal.FamilyIds

/-!
# Myanmar: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: `y2026/research/mm.json` (every entry unknown) and `y2026/c2025/mm.json` entry 3 (research K: withholding on non-residents). Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/mm_cfg.json`.

| 2025 family | 2026 |
|---|---|
| PIT (1.x) | same (A): UTL 2026 ss. 19-28 equal to UTL 2025 (reviewer R4 mm pit; builder B5) |
| 5112 Commercial tax; 5121 specific goods tax | replace (A): commercial tax same (UTL 2026 ss. 14-15); specific goods tax: UTL 2025 table to 31.3.2026, UTL 2026 s. 11 from 1.4.2026 (`Y2026/Consumption.lean`; reviewer R4 mm 0, 1; builder B5) |
| Withholding on non-residents | same (B): IRD pamphlet served unchanged 22.11.2026 (research K) |
| all other families | unknown (grade C): research/mm.json read nothing for 2026 (CIT: PwC only for 2025-26, the 2026-27 Union Tax Law not read) |

L057 (reviewer D12 2026-12-12): converted in place by `the build tools`: an arm that rewrites its own 2025 family is `.rework` (the kernel hands it the family), not a second look-up by name. This file carries hand edits made after `y2026/build/b1/mkmodel.py` wrote it, and that generator reads `results/`: it is maintained by hand from now (mkmodel.py writes the same `.rework` form).

L057 (reviewer D15 2026-12-12): the tax-prefix drop of the arm "Withholding on non-residents" is removed: theorem dropVacuous1 (section L057D15) proves it kept every charge for all inputs.
-/

namespace MmGlobal.Y2026
open TaxKernel TaxKernel.Global

set_option linter.unusedVariables false in
/-- Charges the 2025 code of a filtered family books for taxes not read for 2026: listed grade C. -/
def droppedNotes (args : List String) (g : CanonGlobal) : List String :=
  (((MmGlobal.model.families.filter fun f => ["Withholding on non-residents"].contains f.name).flatMap fun f => f.run args g []).filter
    fun ch => ["Income tax on companies", "Social security contribution (employer 3 %, wage base capped at MMK 300,000 a month)", "Stamp duty on conveyances of immovable property (2 %)", "Commercial tax", "Customs import duty (applied tariff, WTO IDB 2025)", "Specific goods tax (beer)", "Specific goods tax (cigarettes)", "Specific goods tax (liquor)", "Specific goods tax (wine)"].any fun t => ch.tax.startsWith t).map (fun ch => ch.tax) |>.eraseDups.map
    fun t => s!"{t}: 2026 not modelled (grade C)"

set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "Withholding on non-residents" => .rework (fun f =>
      { f with run := fun a g p => (f.run a g p).map fun ch => { ch with statute := ch.statute ++ "; 2026: IRD pamphlet 'Withholding Tax - WHT' (20.6.2024) still served by ird.gov.mm on 22.11.2026, same sha256 as the Internet Archive copies of 19.5.2025, 19.12.2025 and 9.1.2026; ird.gov.mm search lists no later WHT notification (research K, c2025/mm.json entry 3, grade B)" } })
  | "5112 Commercial tax; 5121 specific goods tax" => .replace MmGlobal.Y2026.Consumption.families
  | "4400 transfer duties on property" =>
    .same "UTL 2026 s. 34 (e) leaves court fees and stamp duty to the existing law (as UTL 2025); the IRD stamp-duty laws page (23.11.2026) lists the Myanmar Stamp Act consolidated update (uploaded 11.2024) and amending laws to 22.11.2019 only; the 2026 notifications touch stamp duty only for fertiliser pu ... (Reviewer R5; bulk builder, B)"
  | "1200 corporate income tax and withholding" => .same "Union Taxation Law 2026 (NDSC Law No. 18/2026, in force 1.4.2026) s. 23 (a) 22 % on companies, non-resident aliens (non-salary), MIC businesses and SEEs, (b) 22 % cooperatives, (c) 17 % YSX-listed companies, s. 24 (a) 25 % oil and gas: same as UTL 2025 (research/src/mm/r4/utl2026.txt; reviewer R5 mm 2, A; builder B5); the family books only the company income tax"
  | "5123 customs import duty (WTO IDB 2025)" =>
    .same "WTO IDB applied tariff notified for 2026 (HS 2022, member C104) read with research_m/idb5.py --year 2026 (cache customs/cache/idb/C104_2026, 186 requests) for the 22 HS6 of customs/packs/mm.json and compared row by row with the 2025 notification the model uses (research_r/cmp_all_r6.py C104): 16 ... (Reviewer R6; builder B7, B)"
  | "2200 employer social contributions" => .replace [MmGlobal.Social.fam26]
  | "1100 Capital gains tax of individuals (Union Taxation Law s. 27 (b)) (reviewer Y3)" => .replace [MmGlobal.Y3Income5.family26]
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    -- UTL 2026 s. 19(a): “လစာမှ နှစ်တစ်နှစ်အတွင်း ဝင်ငွေကျပ်ငွေ ၄၈ သိန်းအထိ”.
    -- Official original: y2026/research/src/mm/r4/utl2026.pdf, PDF p. 24, effective 2026-04-01,
    -- SHA256 7633e46e26dc6d59147ccbe3264d6a8ff40908b524ee0160f4d6df2af35c29d3; URL in owners/MM/SOURCES.md.
    -- The 2025 s. 19(a) citation is already recorded in the shared MmTax/Basic.lean source.
    pit := .line (fun args c => (MmTax.country26.computeWith args c).toJson) "Union Taxation Law 2026 (NDSC Law No. 18/2026 of 15.3.2026, in force 1.4.2026; IRD PDF) ss. 19 (a)-(c), 21-22, 24, 27 (b), 28 (PIT equal to UTL 2025); Social Security Law 2012 (Law 15/2012) ss. 11(a), 15(a), 17, 18 and Social Security Rules (Notification 41/2014) Rules 54(a), 55(a)(i), 56(a): 2 % employee social security contribution capped at MMK 300,000/month (MMK 6,000/month max; MOL mol.gov.mm/?p=38850 and FY 2026-27 MOL aggregate receipts)",
    families := familyYear,
    absent := [{ oecd := .payroll, why := "V-IX hold every Union tax and rate for FY 2026-27 and s. 34 (a)-(u) lists the other Union taxes left to existing law; the s. 34 list is the same 21 items as UTL 2025 s. 34 (excise, licence fees, l ... (builder B5, apply_same)" }, { oecd := .wealth, why := "V-IX hold every Union tax and rate for FY 2026-27 and s. 34 (a)-(u) lists the other Union taxes left to existing law; the s. 34 list is the same 21 items as UTL 2025 s. 34 (excise, licence fees, l ... (builder B5, apply_same)" }, { oecd := .estate, why := "V-IX hold every Union tax and rate for FY 2026-27 and s. 34 (a)-(u) lists the other Union taxes left to existing law; the s. 34 list is the same 21 items as UTL 2025 s. 34 (excise, licence fees, l ... (builder B5, apply_same)" }],
    notes := ["Myanmar 2026: kernel 2.10.0 dated model; family statuses in MmGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => MmGlobal.Y3Income5.notes26 g ++ [] ++ droppedNotes args g ++ MmGlobal.Y2026.Consumption.unsupported26 args g }

/-- Additional stamp duty on a conveyance of immovable property (3 Dec 2026). The Myanmar Stamp Act (India Act II,
1899) as modified up to date (Internal Revenue Department, ird.gov.mm, read 3 Dec 2026): Schedule I art. 23,
conveyance: «Two per centum on the amount or value» (the duty the model already books; the Act confirms the rate);
s. 3-A (1) (amending Law 19/2017): for a conveyance of immovable property «situated wheresoever in the whole of the
Republic of the Union of Myanmar», the duty of art. 23 «shall be increased by an additional stamp duty of 2 per
centum for a consideration equal to the market-value of the property»; s. 29 (c): in the absence of agreement the
stamp is borne, for a conveyance, «by the grantee». The Union Taxation Law 2026 s. 34 (e) keeps stamp duty under
the existing law. This family books the additional 2 % on the purchaser, so that a purchase bears 4 % in all. The
carve-out for the Nay Pyi Taw Development Law was not read: a purchase with `region` nay pyi taw is not given the
addition and is listed. -/
def mmNayPyiTaw (region : String) : Bool :=
  let r := region.toLower
  r == "nay pyi taw" || r == "naypyitaw" || r == "naypyidaw"

def additionalStampDuty26 : Family :=
  { name := "4400 Additional stamp duty on a conveyance of immovable property (Stamp Act s. 3-A)", covers := [.transactions],
    run := fun _ g _ =>
      g.purchases.zipIdx.filterMap fun (p, i) =>
        if !p.kind.isRealEstate || mmNayPyiTaw p.region then none else
        let v := max p.price p.assessed
        let due := divR .down (2 * v) 100
        if due ≤ 0 then none else
        some (flatCharge .transactions "Additional stamp duty, conveyance of immovable property" due (event := s!"purchase {i + 1}") (base := v)
          (statute := "Myanmar Stamp Act s. 3-A (1) (Law 19/2017): 2 % of the market value added to the 2 % of Schedule I art. 23; s. 29 (c): borne by the grantee")) }

def additionalStampNotes26 (g : CanonGlobal) : List String :=
  if g.purchases.any (fun p => p.kind.isRealEstate && mmNayPyiTaw p.region) then
    ["4400 Additional stamp duty (Stamp Act s. 3-A): not applied to property in Nay Pyi Taw (the Nay Pyi Taw Development Law was not read)"] else []

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((additionalStampDuty26.run [] { id := "h", household := { id := "h" }, purchases := [{ kind := .home, price := 500000 }] } []).map (·.due)) == [10000]

def model : GlobalModel :=
  { MmGlobal.model.forYear plan with
    families := (MmGlobal.model.forYear plan).families ++ [additionalStampDuty26],
    unsupported := fun args g => (MmGlobal.model.forYear plan).unsupported args g ++ additionalStampNotes26 g }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (MmGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == 2026

-- provenance: property (each reworked arm is keyed to exactly one 2025 family: `.rework` = the generated by-name `.replace`, FamilyYear.rework_eq_replace)
#guard ["Withholding on non-residents"].all fun n => (MmGlobal.model.families.filter (·.name == n)).length == 1
-- provenance: property (L057 reviewer D13: on the base and year models, picking a family by its typed id selects exactly the families its printed name did)
#guard MmGlobal.model.families.all fun f => (f.name == "2200 employer social contributions") == (f.id == some MmGlobal.FamilyIds.fam2200EmployerSocialContributions)
#guard model.families.all fun f => (f.name == "2200 employer social contributions") == (f.id == some MmGlobal.FamilyIds.fam2200EmployerSocialContributions)
#guard MmGlobal.model.families.all fun f => (f.name == "5112 Commercial tax; 5121 specific goods tax") == (f.id == some MmGlobal.FamilyIds.fam5112CommercialTax5121SpecificGoodsTax)
#guard model.families.all fun f => (f.name == "5112 Commercial tax; 5121 specific goods tax") == (f.id == some MmGlobal.FamilyIds.fam5112CommercialTax5121SpecificGoodsTax)
section L057D15
open TaxKernel TaxKernel.Global

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- L057 (reviewer D15 2026-12-12): the tax-prefix drop of the arm "Withholding on non-residents" (left by reviewer D14) is vacuous for all inputs: every family the arm rewrites keeps all its charges under it, so the drop is removed and the plan is the same. -/
theorem dropVacuous1 : ∀ f ∈ MmGlobal.model.families, f.name = "Withholding on non-residents" →
    ∀ a g p, ((f.run a g p).filter fun ch => !(["Income tax on companies", "Social security contribution (employer 3 %, wage base capped at MMK 300,000 a month)", "Stamp duty on conveyances of immovable property (2 %)", "Commercial tax", "Customs import duty (applied tariff, WTO IDB 2025)", "Specific goods tax (beer)", "Specific goods tax (cigarettes)", "Specific goods tax (liquor)", "Specific goods tax (wine)"].any fun t => ch.tax.startsWith t)) = f.run a g p := by
  simp only [MmGlobal.Consumption.families, MmGlobal.Consumption.familiesLegacy, MmGlobal.Corporate.families, MmGlobal.Customs.families, MmGlobal.Other.families, MmGlobal.Property.families, MmGlobal.Social.families, MmGlobal.base, MmGlobal.model, GlobalModel.ofCountry, List.forall_mem_append, List.forall_mem_cons, List.forall_mem_map, List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' apply And.intro
  all_goals intro hn
  all_goals (try (exfalso; revert hn; decide))
  all_goals (intro a g p; apply List.filter_taxPrefix_vacuous; intro c hc)
  simp only [Wht.family] at hc
  split at hc
  · rw [Wht.charges_tax _ _ c hc]; simp [MmGlobal.Corporate.wht]
  · simp at hc

end L057D15

end MmGlobal.Y2026

namespace MmGlobal
open TaxKernel TaxKernel.Global

/-- Myanmar with its tax years: 2025 (the released model, unchanged) and 2026. -/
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

end MmGlobal
