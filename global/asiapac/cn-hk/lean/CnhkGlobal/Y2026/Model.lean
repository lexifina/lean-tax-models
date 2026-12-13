import CnhkGlobal.Model
import TaxKernel.Global2.MultiYear
import CnhkGlobal.Y2026.Property
import CnhkGlobal.Y2026.PitLine
import CnhkGlobal.Y2026.Qdi
import CnhkGlobal.Y2026.Req47Qdi14A
import CnhkGlobal.FamilyIds

/-!
# Hong Kong, China: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: `y2026/research/cn-hk.json` (IRD page Nov 2026); errata reviewer M cn-hk 0, 1, 3, 5, 6, 7 (builder 6). Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/cnhk_cfg.json`.

| 2025 family | 2026 |
|---|---|
| PIT | changed (A): salaries tax 2026/27, Sch. 4 allowances and s. 31 (1B) (Ord. 2 of 2026), no Sch. 43 reduction | `Y2026.PitLine` |
| 1200 profits tax and WHT | same (B; WHT A); QDI ss. 14A, 26A on `qdiIncome` 30 Nov) | `Y2026.Qdi` |
| 1100 property tax, 4400 stock stamp duty, 4100 rates | same (B) |
| 5121 dutiable commodities | same (A) |
| 4400 AVD | changed (A): Scale 2 6.5 % above $100m from 26.2.2026 | `Y2026.Property` |
-/

namespace CnhkGlobal.Y2026
open TaxKernel TaxKernel.Global


set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "1100 capital income (final/schedular)" =>
    .same "a reviewer (HKLII Cap. 112 version 2026-05-22 = latest, vs 2025-07-25): only s. 31, Sch. 3C, Sch. 4, Sch. 43 changed (Ord. 2 of 2026); s. 5 (property tax at the standard rate, 20 % allowance) and Sch. 1 unchanged (B as 2025)"
  | "4400 securities transaction tax" =>
    .same "a reviewer (HKLII Cap. 117): Sch. 1 head 2 (stock, 0.1 % per contract note) identical in versions 2025-02-26 and 2026-02-26; Ord. 3 of 2026 changed head 1 only (B as 2025)"
  | "5121 duties on dutiable commodities (Cap. 109)" =>
    .same "a reviewer (HKLII Cap. 109): Sch. 1 rate text identical in the versions of 2024-10-16, 2025-09-19 and 2026-07-17 (latest)"
  | "4100 recurrent taxes on immovable property" =>
    .same "Official RVD pages (2026-11-26): Cap. 116 s. 19 domestic rates use the 5/8/12 % progressive scale from 1 January 2025; this family applies year-specific RVD quarterly concessions for 2025/26 and 2026/27; Cap. 515 s. 8 Government Rent remains 3 % (B as 2025; exact Rating (Amendment) Ordinance 2024 text was not reachable through the official e-Legislation client check)"
  | "1200 corporate income tax and withholding" =>
    .replace [Req47Qdi14A.family.reuse 2026 "IRD page (Nov 2026): corporations 8.25 % on the first HK$2 m and 16.5 % above (two-tiered from 2018/19 onwards); official secondary, IRO Sch. 8 not read (B); withholding on non-residents: a reviewer (HKLII Cap. 112 version 2026-05-22 vs 2025-07-25): ss. 14, 15, 20B, 21A, 26, Sch. 8A, 8B identical (A)"]
  | "4400 ad valorem stamp duty" => .replace CnhkGlobal.Y2026.avdFamilies26
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .line pitLine26 pitEvidence,
    families := familyYear,
    absent := [{ oecd := .sscEmployee, why := "MPF employee contributions (Cap. 485 s. 7A, 5 % of relevant income) go to private trustees: non-tax under OECD rules; Hong Kong SAR levies no other employee social security contribution (L033, reviewer D3); grade B" }, { oecd := .estate, why := "PwC Worldwide Tax Summaries hong-kong-sar, last reviewed 22 July 2026 (research/src/cn-hk/r14/pwc_*.html), individual other taxes: \"Hong Kong SAR does not have an estate duty or a gift tax.\" Grade B. (builder B13)" }, { oecd := .wealth, why := "PwC Worldwide Tax Summaries hong-kong-sar, last reviewed 22 July 2026 (research/src/cn-hk/r14/pwc_*.html), individual other taxes: \"There are no net wealth/worth taxes in Hong Kong SAR.\" Grade B. (builder B13)" }, { oecd := .sscEmployer, why := "PwC Worldwide Tax Summaries hong-kong-sar, last reviewed 22 July 2026 (research/src/cn-hk/r14/pwc_*.html), corporate other taxes: the only employer contribution is the Mandatory Provident Fund (5 ... (builder B13)" }, { oecd := .payroll, why := "PwC Worldwide Tax Summaries hong-kong-sar, last reviewed 22 July 2026 (research/src/cn-hk/r14/pwc_*.html), corporate other taxes: \"In Hong Kong SAR, there are no payroll taxes other than the Manda ... (builder B13)" }, { oecd := .vat, why := "PwC Worldwide Tax Summaries hong-kong-sar, last reviewed 22 July 2026 (research/src/cn-hk/r14/pwc_*.html), corporate other taxes: \"Hong Kong SAR does not have a VAT, goods and services tax, or sal ... (builder B13)" }],
    notes := ["Hong Kong, China 2026: kernel 2.10.0 dated model; family statuses in CnhkGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    -- Retain the current shared corporate/excise families' own scope diagnostics below.
    -- The older salary and AVD diagnostics are replaced by this year's versions.
    keepUnsupported := false,
    unsupported := fun args g => Corporate.unsupported args g ++ Capital.unsupported args g ++ Consumption.unsupported args g
      ++ CnhkGlobal.Y2026.avdNotes26 g ++ Salaries.notes p26 g }

def model : GlobalModel := CnhkGlobal.model.forYear plan

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (CnhkGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == 2026
-- the salaries tax through each key's model (2025/26 with the Sch. 43 reduction; 2026/27 the new allowances)
#guard (CnhkGlobal.model.computeGlobal [] (CanonGlobal.ofCanon Salaries.hEx1)).charges.map (·.due) == [21160]
#guard (model.computeGlobal [] (CanonGlobal.ofCanon Salaries.hEx1)).charges.map (·.due) == [21950]
#guard (model.computeGlobal [] (CanonGlobal.ofCanon Salaries.hEx1)).charges.all (fun c => c.statute.endsWith pitEvidence)

-- provenance: property (L057 reviewer D13: on the base and year models, picking a family by its typed id selects exactly the families its printed name did)
#guard CnhkGlobal.model.families.all fun f => (f.name == "1200 corporate income tax and withholding") == (f.id == some CnhkGlobal.FamilyIds.fam1200CorporateIncomeTaxAndWithholding)
#guard model.families.all fun f => (f.name == "1200 corporate income tax and withholding") == (f.id == some CnhkGlobal.FamilyIds.fam1200CorporateIncomeTaxAndWithholding)
end CnhkGlobal.Y2026

namespace CnhkGlobal
open TaxKernel TaxKernel.Global

/-- Hong Kong, China with its tax years: 2025 (the released model, unchanged) and 2026. -/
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

end CnhkGlobal
