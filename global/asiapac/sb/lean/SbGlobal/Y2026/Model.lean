import TaxKernel.Global2
import SbGlobal.Model
import SbGlobal.FamilyIds

/-!
# SB: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: `y2026/research/sb.json` (rows of build/bB12/gap_snapshot.json) by builder B12. Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/sb_cfg.json`.

| 2025 family | 2026 |
|---|---|
| 4400 stamp duty on transfers | same (B): IRD's tax legislation page holds no instrument after 2019 besides the Tax Administration Act 2022, and IRD's 2025-26 not |
| 5112 Sales tax (Cap. 125) | same (B): IRD's tax legislation page holds no instrument after 2019 besides the Tax Administration Act 2022, and IRD's 2025-26 not |

L057 (reviewer D12 2026-12-12): converted in place by `the build tools`: an arm that rewrites its own 2025 family is `.rework` (the kernel hands it the family), not a second look-up by name. This file carries hand edits made after `y2026/build/b1/mkmodel.py` wrote it, and that generator reads `results/`: it is maintained by hand from now (mkmodel.py writes the same `.rework` form).

L057 (reviewer D12 2026-12-12): 1 arm(s) whose every tax-prefix drop was vacuous are `.same` again: each dropped tax is made at one site, in a def the arm's 2025 family does not reach (agentD12/vac3.py R1-R6), so the filter kept every charge and `Family.reuse` cites the evidence exactly as the arm did.

L057 (reviewer D14 2026-12-12): in 1 arm(s) every tax-prefix drop was vacuous and is gone: each dropped tax is made only in defs the arm's family does not reach (agentD14/vac6.py: agentD12/vac3.py / vac4.py R1-R7, with an inline family taken as its own struct literal, structure fields and local binders not counted as references, and no use of the earlier charges by the family), so the filter kept every charge.
-/

namespace SbGlobal.Y2026
open TaxKernel TaxKernel.Global

set_option linter.unusedVariables false in
/-- Charges the 2025 code of a filtered family books for taxes not read for 2026: listed grade C. -/
def droppedNotes (args : List String) (g : CanonGlobal) : List String :=
  (((SbGlobal.model.families.filter fun f => ["4400 stamp duty on transfers", "5112 Sales tax (Cap. 125)"].contains f.name).flatMap fun f => f.run args g []).filter
    fun ch => ["Non-resident withholding tax (Cap. 123 s. 34, s. 36)", "Income tax on companies"].any fun t => ch.tax.startsWith t).map (fun ch => ch.tax) |>.eraseDups.map
    fun t => s!"{t}: 2026 not modelled (grade C)"

/-- L057 (reviewer D15 2026-12-12): the drop of the company income tax and of the non-resident withholding from the
stamp-duty family, restored by typed id (reviewer D14 removed the tax-prefix drop on agentD14/vac6.py's static analysis
only; no Lean proof of its vacuity was found): `SbGlobal.Corporate.citId` on every CIT charge (`cit` and its
higher-rate copy), `whtId` on every rule of the three withholding records, the kernel's `noWhtRuleId` on a payment
no rule matches (only these three records make withholding charges in this model). The `#guard`s below check that
it selects the same charges as the tax-prefix test on a probe that makes both taxes. -/
def d15DropTyped (ch : Charge) : Bool :=
  ch.isId SbGlobal.Corporate.citId || ch.isId SbGlobal.Corporate.whtId || ch.isId noWhtRuleId

set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "4400 stamp duty on transfers" => .rework (fun f =>
      { f with run := fun a g p => ((f.run a g p).filter fun ch => !d15DropTyped ch).map fun ch => { ch with statute := ch.statute ++ "; 2026: IRD's tax legislation page holds no instrument after 2019 besides the Tax Administration Act 2022, and IRD's 2025-26 notices announce only a draft Tax Policy Work Programme 2026-2028 (proposals, none enacted). Stamp Duty Act Cap. 126 not amended. (builder B12, B)" } })
  | "5112 Sales tax (Cap. 125)" => .same "IRD's tax legislation page holds no instrument after 2019 besides the Tax Administration Act 2022, and IRD's 2025-26 notices announce only a draft Tax Policy Work Programme 2026-2028 (proposals, none enacted). Sales Tax Act Cap. 125 not amended. (builder B12, B)"
  | "1200 corporate income tax and withholding" =>
    .same "List screen (reviewer R9): Parliament's Acts-by-year data lists for 2025 and 2026 only appropriation Acts and the National Building Standards, Public Service and Special Economic Zones Acts 2025 (zone incentives, not modelled); IRD's tax legislation page holds no instrument after 2019 besides the Tax Administration Act 2022, and IRD's 2025-26 notices announce only a draft Tax Policy Work Programme 2026-2028 (proposals, none enacted). Customs and excise orders not screened. Grade B. Company income tax (30 %) not amended. (research sb 3, 4, 5, reviewer R9, B; builder B14)"
  | "1100 Withholding on resident dividends and interest (Income Tax Act Cap. 123 ss. 36, 36B) (reviewer Y3)" => .replace [SbGlobal.Y3Income5.family26]
  | "5112 Goods tax (reviewer K4)" => .replace [SbGlobal.K4Attr1.family26]  -- rc 1 Dec 2026: 2026 levies (other and recreation goods taxed, medicines exempt: First Schedule item 1); 2025 evidence: "NEEDS25 (reviewer R23): Goods Tax Act Cap. 122 s. 69 (rate in the Second Schedule, amendable by Ministerial order) with the Goods Tax (Second Schedule) (Amendment) Order 2019 (L.N. 73 of 28.8.2019): imported goods 15 %, prescribed locally manufactured goods 10 %, rice 5 %; the sale value of imported goods is 130 % of the customs value plus customs duty (s. 30 of the reprint as in force 5.2.2024). Both years: IRD's tax legislation page lists no goods tax order after 2019 and Parliament's Acts lists for 2025 and 2026 hold no tax Act (reviewer R9 screen), so the 2019 table applies in 2025 and 2026. Grade A (texts read). (reviewer K4)"
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .same "IRD's tax legislation page holds no instrument after 2019 besides the Tax Administration Act 2022, and IRD's 2025-26 notices announce only a draft Tax Policy Work Programme 2026-2028 (proposals, none enacted). Income Tax Act Cap. 123 rates not amended; (research B; builder B12)",
    families := familyYear,
    extra := [SbGlobal.Social.family26],
    absent := [{ oecd := .payroll, why := "IRD's tax legislation page holds no instrument after 2019 besides the Tax Administration Act 2022, and IRD's 2025-26 notices announce only a draft Tax Policy Work Programme 2026-2028 (proposals, n ... (builder B12)" },
               { oecd := .wealth, why := "IRD's tax legislation page holds no instrument after 2019 besides the Tax Administration Act 2022, and IRD's 2025-26 notices announce only a draft Tax Policy Work Programme 2026-2028 (proposals, n ... (builder B12)" },
               { oecd := .estate, why := "IRD's tax legislation page holds no instrument after 2019 besides the Tax Administration Act 2022, and IRD's 2025-26 notices announce only a draft Tax Policy Work Programme 2026-2028 (proposals, n ... (builder B12)" }] ++ [{ oecd := .propertyRecurrent, why := "4100: not levied in 2025 and 2026: NEEDS25 (reviewer RW2): RW2: no national recurrent property tax: the national tax statutes are the Income Tax, Goods Tax, Sales Tax, Stamp Duties, Customs and Excise Acts, with no property or land-value tax Act in the IRD legislation list or in the 2025-26 Acts lists (R9 screen). Honiara City Council levies a rates charge under its own Act; its rates were not found and are not modelled. Same in 2025 and 2026. (reviewer Y3)" }],
    notes := ["SB 2026: kernel 2.10.0 dated model; family statuses in SbGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => SbGlobal.K4Attr1.notes26 g ++ SbGlobal.Y3Income5.notes26 g ++ [] ++ droppedNotes args g }

def model : GlobalModel := SbGlobal.model.forYear plan

/-- L057 (reviewer D15): company lines with two payments abroad of each kind (to a company and to an individual),
ordinary, approved-mining and foreign-incorporated, 2025 and 2026. -/
private def d15Probe : List TaxKernel.Global.CanonGlobal :=
  (["dividend", "interest", "royalty", "services", "rent", "other"].flatMap fun k =>
    [2025, 2026].flatMap fun y => ["[]", "[\"sbApprovedMiningCompany\"]", "[\"sbIncorporatedAbroad\"]"].map fun fl =>
      s!"\{\"schema\":\"global/2.0\",\"entity\":\"company\",\"year\":{y},\"id\":\"p\",\"household\":\{\"id\":\"h\",\"adults\":[\{\"age\":40}],\"children\":[]},\"company\":\{\"turnover\":1300000,\"profit\":200000,\"flags\":{fl},\"paymentsAbroad\":[\{\"kind\":\"{k}\",\"amount\":10000,\"toCompany\":true},\{\"kind\":\"{k}\",\"amount\":10000,\"toCompany\":false}]}}").filterMap fun l =>
    match (Lean.Json.parse l).bind TaxKernel.Global.parseGlobal with
    | .ok g => some g
    | .error _ => none

private def d15DropPrefix (ch : Charge) : Bool :=
  ["Non-resident withholding tax (Cap. 123 s. 34, s. 36)", "Income tax on companies"].any fun t => ch.tax.startsWith t

-- provenance: property (L057 reviewer D15: on d15Probe the typed drop and the tax-prefix drop it replaced select the same charges of every family of the 2025 and 2026 models, and the probe makes charges of both taxes, the no-rule withholding placeholder included)
#guard d15Probe.length == 36 && [SbGlobal.model, model].all fun m => d15Probe.all fun g =>
  (m.families.flatMap fun f => f.run [] g []).all fun ch => d15DropTyped ch == d15DropPrefix ch
#guard [SbGlobal.model, model].all fun m => let cs := d15Probe.flatMap fun g => m.families.flatMap fun f => f.run [] g []
  cs.any (fun ch => ch.isId SbGlobal.Corporate.citId) && cs.any (fun ch => ch.isId SbGlobal.Corporate.whtId) && cs.any (fun ch => ch.isId noWhtRuleId)

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (SbGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == 2026

-- provenance: property (each reworked arm is keyed to exactly one 2025 family: `.rework` = the generated by-name `.replace`, FamilyYear.rework_eq_replace)
#guard ["4400 stamp duty on transfers"].all fun n => (SbGlobal.model.families.filter (·.name == n)).length == 1
-- provenance: property (L057 reviewer D13: on the base and year models, picking a family by its typed id selects exactly the families its printed name did)
#guard SbGlobal.model.families.all fun f => (f.name == "1100 Withholding on resident dividends and interest (Income Tax Act Cap. 123 ss. 36, 36B) (reviewer Y3)") == (f.id == some SbGlobal.FamilyIds.fam1100WithholdingOnResidentDividendsAnd)
#guard model.families.all fun f => (f.name == "1100 Withholding on resident dividends and interest (Income Tax Act Cap. 123 ss. 36, 36B) (reviewer Y3)") == (f.id == some SbGlobal.FamilyIds.fam1100WithholdingOnResidentDividendsAnd)
end SbGlobal.Y2026

namespace SbGlobal
open TaxKernel TaxKernel.Global

/-- SB with its tax years: 2025 (the released model, unchanged) and 2026. -/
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

end SbGlobal
