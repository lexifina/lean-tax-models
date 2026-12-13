import SzGlobal.Model
import SzGlobal.Y2026.PitLine
import SzGlobal.Y2026.Social
import SzGlobal.Y2026.Consumption
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# SZ: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: `y2026/research/sz.json` (unchanged rows) by the bulk builder; reviewer R7 row sz 1 (SACU excise 2026) by builder B8. Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/sz_cfg.json`.

| 2025 family | 2026 |
|---|---|
| 5123 customs import duties | same (B): WTO IDB applied tariff notified for 2026 (HS 2022, member C748) read with research_m/idb5.py --year 2026 (cache customs/ |
| 5121 Excise duties (SACU common excise tariff, Schedule No. 1 Part 2A) | changed (B): SACU common amounts from 25.2.2026 (Y2026/Consumption.lean) |

L057 (reviewer D12 2026-12-12): converted in place by `the build tools`: an arm that rewrites its own 2025 family is `.rework` (the kernel hands it the family), not a second look-up by name. This file carries hand edits made after `y2026/build/b1/mkmodel.py` wrote it, and that generator reads `results/`: it is maintained by hand from now (mkmodel.py writes the same `.rework` form).

L057 (reviewer D14 2026-12-12, as D12 for BJ GN GW SL TG): the customs arm's tax-prefix drop is gone: every customs charge carries its rule's name (kernel TariffRule.charges_tax) and no rule name starts with a dropped prefix (#guard below), so it kept every charge (customsFamily_filter_vacuous).

L057 (reviewer D14 2026-12-12): in 1 arm(s) every tax-prefix drop was vacuous and is gone (1 `.replace` wrapper(s) now `.replace (LIST)`): each dropped tax is made only in defs the arm's family does not reach (agentD14/vac6.py: agentD12/vac3.py / vac4.py R1-R7, with an inline family taken as its own struct literal, structure fields and local binders not counted as references, and no use of the earlier charges by the family), so the filter kept every charge.
-/

namespace SzGlobal.Y2026
open TaxKernel TaxKernel.Global

set_option linter.unusedVariables false in
/-- Charges the 2025 code of a filtered family books for taxes not read for 2026: listed grade C. -/
def droppedNotes (args : List String) (g : CanonGlobal) : List String :=
  (((SzGlobal.model.families.filter fun f => ["5123 customs import duties", "5121 Excise duties (SACU common excise tariff, Schedule No. 1 Part 2A)"].contains f.name).flatMap fun f => f.run args g []).filter
    fun ch => ["Withholding on payments to non-residents", "Corporate income tax", "Eswatini National Provident Fund, employer contribution (5 % of wages up to E4 000 a month)", "Value Added Tax"].any fun t => ch.tax.startsWith t).map (fun ch => ch.tax) |>.eraseDups.map
    fun t => s!"{t}: 2026 not modelled (grade C)"

set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "5121 Excise duties (SACU common excise tariff, Schedule No. 1 Part 2A)" => .replace ([SzGlobal.Y2026.excise26])
  | "5123 customs import duties" => .rework (fun f =>
      { f with run := fun a g p => (f.run a g p).map fun ch => { ch with statute := ch.statute ++ (if (["Stamp duty on transfer deeds of immovable property (0,35 % up to E7 000, 0,85 % of the whole value above)", "Transfer duty on acquisitions of fixed property (2 % to E40 000, 4 % to E60 000, 6 % above)"].any fun t => ch.tax.startsWith t) then "; 2026: carried forward, 2026 unverified (Y26, 2026-11-26)" else "; 2026: WTO IDB applied tariff notified for 2026 (HS 2022, member C748) read with research_m/idb5.py --year 2026 (cache customs/cache/idb/C748_2026, 112 requests) for the 22 HS6 of customs/packs/sz.json and compared row by row with the 2025 notification the model uses (research_r/cmp_all_r6.py C748): 89 ... (Reviewer R6; builder B7, B)") } })
  | "5111 Value Added Tax" =>
    .same "PwC Eswatini (Last reviewed 17.11.2026) corporate and individual other taxes: VAT standard rate 15 %. (Reviewer R13; builder B13, B)"
  | "1200 Corporate income tax" =>
    .same "PwC Eswatini (Last reviewed 17.11.2026) corporate significant developments: new income tax legislation effective 1.7.2024 decreased the corporate rate from 27.5 % to 25 % (and ...; PwC Eswatini (Last reviewed 17.11.2026) withholding taxes: dividends 15 %, interest 10 %, royalties and management fees 15 %, entertainers 15 %, contractors/professionals 15 % ... (Reviewer R13; builder B13, B)"
  | "2200 Eswatini National Provident Fund, employer contribution (5 % of wages up to E4 000 a month)" =>
    .replace SzGlobal.Y2026.Social.families
  | "4400 Stamp duty on transfer deeds of immovable property (0,35 % up to E7 000, 0,85 % of the whole value above)" => .same "carried forward, 2026 unverified (Y26, 2026-11-26): the 2025 rule is applied on the 2026 key; no 2026 source was read"
  | "4400 Transfer duty on acquisitions of fixed property (2 % to E40 000, 4 % to E60 000, 6 % above)" => .same "carried forward, 2026 unverified (Y26, 2026-11-26): the 2025 rule is applied on the 2026 key; no 2026 source was read"
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun args c => pitLine26 args c.raw) "Year of assessment 2026/27: ENPF (Statutory Contributions) Regulations 2025 (LN 5 of 2025) reg. 2 (1) (b)-(c): employee 5 % on wages up to E4,300 a month in 2026 and E4,600 in 2027 (six months each, annual cap E53,400); Third Schedule rates 20-33 %, rebate E8,200 (E10,900 over 60), dividends and interest 10 %: unchanged (PwC Eswatini, last reviewed 17.11.2026); 2026-only copy SzGlobal/Y2026/Pit (build/bB16/sz_patch26.py) (research sz pit, reviewer R13, B; builder B16)",
    families := familyYear,
    absent := [{ oecd := .payroll, why := "PwC Eswatini (Last reviewed 17.11.2026) corporate other taxes, Payroll taxes: only PAYE withholding is described; no training or payroll levy (not levied in 2026, as in 2025; the 1982 Act needs an ... (builder B13)" }],
    notes := ["SZ 2026: kernel 2.10.0 dated model; family statuses in SzGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => (if g.consumption.any (fun s => s.good == .beer || s.good == .wine || s.good == .spirits || s.good == .cigarettes) then ["5121 Eswatini 2026 excise: the SACU common amounts from 25.2.2026 (Namibia GN 111 of 2026); Eswatini's own adopting notice for 2026 not read"] else []) ++ droppedNotes args g }

/-- Municipal rates on a home (2 Dec 2026; the Act read 3 Dec 2026 in the copy of the Municipal Council of Manzini,
manzinicity.co.sz). Rating Act, 1995 (Act No. 4 of 1995) s. 4: «the local authority shall make, assess and levy a
general rate each financial year upon all immovable property within the area of such local authority»; s. 6 (1):
«Each rate shall be made, levied and assessed on immovable property on the basis of the valuation of the land and
improvements thereon ... If the combination option is used, separate rates may be applied to the land and
improvements components of the valuation»; s. 13: the valuation is the market value; s. 29: paid by the owner.
The rate is an input: `localRates.propertyTax` (percent of the valuation; on the line, in the household or on the
asset), applied to the asset's assessed value (the valuation roll), else its market value. Exemptions of s. 7
(worship, schools, charities and others) are not applied. -/
def municipalRates : LocalTax :=
  { key := "propertyTax", name := "Municipal rates", base := .assets [.home, .realEstate, .land],
    unit := .percent,
    statute := "Rating Act, 1995 (Act No. 4 of 1995): rates on the valuation of land and improvements at the council's yearly percentage" }

def municipalRates26 : Family := municipalRates.family

/-- The capital's rates where no rate is given (3 Dec 2026). Municipal Council of Mbabane, Approved Annual Operating
Plan 2026-2027 (mbabane.org.sz, read through OCR), rates for the 2026/2027 financial year: «1. Developed Private
Residential: a. Land 1.16; b. Improvements 0.25» (percent; 1.11 and 0.24 the year before). The land part is the
asset's `landValue`; the improvements are the rest of the valuation. Applied to a `home` only where the line gives
no `localRates.propertyTax` and gives `landValue`; without `landValue` the split cannot be made and the line stays
listed. Leased, vacant and commercial categories carry other percentages and need the rate as an input. -/
def szAssetJson (g : CanonGlobal) (i : Nat) : Lean.Json := (TaxKernel.K.«assets».arr g.raw).toList.getD i Lean.Json.null

def szNoRate (g : CanonGlobal) (i : Nat) : Bool :=
  (localEntry? (localRatesJson g) "propertyTax").isNone && (localEntry? (localRatesOf (szAssetJson g i)) "propertyTax").isNone

def mbabaneRates26 : Family :=
  { name := "4100 Municipal rates (Mbabane 2026/27: land and improvements)", covers := [.propertyRecurrent],
    run := fun _ g _ =>
      g.assets.zipIdx.filterMap fun (a, i) =>
        if a.kind != .home then none else
        let land := TaxKernel.K.«landValue».int (szAssetJson g i)
        if !(szNoRate g i) || land ≤ 0 then none else
        let impr := max 0 (a.statutoryValue - land)
        some (flatCharge .propertyRecurrent "Municipal rates, Mbabane developed private residential" (divR .down (116 * land + 25 * impr) 10000)
          (event := s!"asset {i + 1}") (level := .local) (base := a.statutoryValue)
          (statute := "Rating Act, 1995 ss. 4, 6; Municipal Council of Mbabane rates 2026/27: developed private residential, land 1.16 %, improvements 0.25 %")) }

def szRatesNotes (g : CanonGlobal) : List String :=
  if (mbabaneRates26.run [] g []).length == (g.assets.filter fun a => a.kind.isRealEstate).length then [] else municipalRates.unknown g

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((mbabaneRates26.run [] { id := "h", household := { id := "h" }, assets := [{ kind := .home, value := 1000000 }] } []).map (·.due)) == []

def model : GlobalModel :=
  { SzGlobal.model.forYear plan with
    families := (SzGlobal.model.forYear plan).families ++ [municipalRates26, mbabaneRates26],
    unsupported := fun args g => (SzGlobal.model.forYear plan).unsupported args g ++ szRatesNotes g }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (SzGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == 2026

-- provenance: property (each reworked arm is keyed to exactly one 2025 family: `.rework` = the generated by-name `.replace`, FamilyYear.rework_eq_replace)
#guard ["5123 customs import duties"].all fun n => (SzGlobal.model.families.filter (·.name == n)).length == 1
-- provenance: property (L057 reviewer D12: on the base and year models, picking a family by its typed id (`isFamily`) selects exactly the families its name did)
#guard SzGlobal.model.families.all fun f => (f.name == SzGlobal.Y2026.Social.enpf26.name) == f.isFamily SzGlobal.Y2026.Social.enpf26
#guard model.families.all fun f => (f.name == SzGlobal.Y2026.Social.enpf26.name) == f.isFamily SzGlobal.Y2026.Social.enpf26
#guard SzGlobal.model.families.all fun f => (f.name == SzGlobal.enpf.name) == f.isFamily SzGlobal.enpf
#guard model.families.all fun f => (f.name == SzGlobal.enpf.name) == f.isFamily SzGlobal.enpf
#guard SzGlobal.model.families.all fun f => (f.name == SzGlobal.excise.name) == f.isFamily SzGlobal.excise
#guard model.families.all fun f => (f.name == SzGlobal.excise.name) == f.isFamily SzGlobal.excise
#guard SzGlobal.model.families.all fun f => (f.name == SzGlobal.vat.name) == f.isFamily SzGlobal.vat
#guard model.families.all fun f => (f.name == SzGlobal.vat.name) == f.isFamily SzGlobal.vat
#guard SzGlobal.Y2026.Social.enpf26.id.isSome
#guard SzGlobal.enpf.id.isSome
#guard SzGlobal.excise.id.isSome
#guard SzGlobal.vat.id.isSome
-- provenance: property (L057 reviewer D14 (as D12): no customs rule's name starts with a prefix the plan dropped, so the drop kept every customs charge: kernel customsFamily_filter_vacuous)
#guard [SzGlobal.tariff].all fun t => !(["Withholding on payments to non-residents", "Corporate income tax", "Eswatini National Provident Fund, employer contribution (5 % of wages up to E4 000 a month)", "Value Added Tax"].any fun d => t.name.startsWith d)
section L057D15
open TaxKernel TaxKernel.Global

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- L057 (reviewer D15 2026-12-12): the tax-prefix drop that reviewer D14 removed from the arm "5121 Excise duties (SACU common excise tariff, Schedule No. 1 Part 2A)" on a static analysis (agentD14/vac6.py) is vacuous for all inputs: every family the arm rewrites keeps all its charges under that drop, so the plan with and without it is the same. -/
theorem dropVacuous1 : ∀ f ∈ ([SzGlobal.Y2026.excise26]),
    ∀ a g p, ((f.run a g p).filter fun ch => !(["Withholding on payments to non-residents", "Corporate income tax", "Eswatini National Provident Fund, employer contribution (5 % of wages up to E4 000 a month)", "Value Added Tax"].any fun t => ch.tax.startsWith t)) = f.run a g p := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' apply And.intro
  all_goals (intro a g p; apply List.filter_taxPrefix_vacuous; intro c hc)
  simp only [SzGlobal.Y2026.excise26, Family.withFamilyId] at hc
  obtain ⟨r, hr, e⟩ := exciseRuleCharges_tax _ _ _ c hc
  rw [e]; clear hc e; revert r
  simp [SzGlobal.Y2026.accisesD26, SzGlobal.Y2026.upTo26, SzGlobal.Y2026.from26Rule, SzGlobal.Y2026.accises25, SzGlobal.Y2026.accises26, SzGlobal.accises, R4.Exc.toRule, SzGlobal.Y2026.amount26]

end L057D15

end SzGlobal.Y2026

namespace SzGlobal
open TaxKernel TaxKernel.Global

/-- SZ with its tax years: 2025 (the released model, unchanged) and 2026. -/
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

end SzGlobal
