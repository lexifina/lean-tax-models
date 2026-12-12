import AmGlobal.Model
import AmGlobal.Y2026.Consumption
import AmGlobal.Y2026.Pit
import AmGlobal.Y2026.Capital

/-!
# Armenia: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: `y2026/research/am.json` (armenia-law, Tax Code ՀՕ-165-Ն, 2025-07-01 vs 2026-11-22 versions). Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/am_cfg.json`.

| 2025 family | 2026 |
|---|---|
| PIT (1.x) | changed: art. 5 (1) (1) age 52 in 2026; stamp duty HO-245-N art. 12 amended by HO-477-N (A); art. 150, art. 6 unchanged | `Y2026.Pit` |
| 5111/5121 | changed: art. 88 2026 column (spirits 4 600, tobacco 19 500, coefficient 1.24) |
| 1200 profit tax (+ withholding), 4100 property tax, 5200 vehicle tax | unchanged |
| capital income, 4400 and 4300 state duties | unknown |
-/

namespace AmGlobal.Y2026
open TaxKernel TaxKernel.Global


set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "1200 շահութահարկ" =>
    .same "Tax Code art. 114 identical; art. 125 (4) withholding unchanged for 2026 (its additions take effect 2027-02-01, ՀՕ-385-Ն) (armenia-law; y2026/research/am.json)"
  | "4100 Immovable property tax" =>
    .same "Tax Code arts. 224, 228, 229 identical; the art. 225 change takes effect 2027-01-01 (ՀՕ-407-Ն); transitional coefficients outside the Code not re-read (armenia-law; y2026/research/am.json)"
  | "5200 vehicle property tax" =>
    .same "vehicle property tax articles unchanged in the 2026-11-22 version (armenia-law; y2026/research/am.json)"
  | "5111 ԱԱՀ, 5121 ակցիզային հարկ" => .replace consumptionFamilies
  | "4400 Պետական տուրք (անշարժ գույքի իրավունքի գրանցում)" =>
    .same "Art. 16 point 36 2) a)-դ) (alienation of immovable property: 20-fold base duty for other immovables) identical; Art. 8 changes only the list of objects not charged on the base duty (7 ժզ, ժէ; ՀՕ-441-Ն from 1.1.2026, ՀՕ-386-Ն); base duty unchanged. (Reviewer M3; bulk builder, A)"
  | "Income tax on capital income and gains (routed)" => .replace AmGlobal.Y2026.Capital.families
  | "4300 Պետական տուրք (ժառանգության վկայագիր, նվիրատվության պայմանագիր)" =>
    .same "armenia-law HEAD (arlis.am texts to 16.11.2026): Tax Code art. 147(1)(13) wording identical to the version in force from 30.10.2025 (inheritances and gifts from natural persons non-taxable; developer gifts excepted); (builder B15, A)"
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun args c => (Pit.k26.computeWith args c).toJson) Pit.evidence,
    families := familyYear,
    absent := [{ oecd := .sscEmployer, why := "PwC Armenia corporate other taxes (Last reviewed 30.6.2026): the mandatory funded pension contribution is withheld by employers from the monthly employment income (10 % up to AMD 1,125,000 less AM ... (builder B13)" }],
    notes := ["Armenia 2026: kernel 2.10.0 dated model; family statuses in AmGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => (AmGlobal.model.unsupported args g).filter (fun s => (s.splitOn "1.16").length == 1) }

def model : GlobalModel := AmGlobal.model.forYear plan

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (AmGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == "2026"

end AmGlobal.Y2026

namespace AmGlobal
open TaxKernel TaxKernel.Global

/-- Armenia with its tax years: 2025 (the released model, unchanged) and 2026. -/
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

end AmGlobal
