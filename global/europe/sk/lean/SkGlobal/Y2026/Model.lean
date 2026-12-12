import SkGlobal.Model
import SkGlobal.Y2026.PitLine
import SkGlobal.Y2026.Consumption
import SkGlobal.Y2026.Social
import SkGlobal.Y2026.Capital
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Slovakia: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: `y2026/research/sk.json`. Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/sk_cfg.json`.

| 2025 family | 2026 |
|---|---|
| PIT | changed (B): 4 bands, health 5 %; NCZD/bonus/caps C | Y2026/Pit (sk_patch26.py) |
| DPH | unchanged rates (A) | Y2026/Consumption.lean |
| cigarettes | changed 1.2.2026 (B, TEDB) | Y2026/Consumption.lean |
| mineral oil | unchanged (B, TEDB 2026) | |
| employer health | unchanged 10 % (A); social insurance C | Y2026/Social.lean |
| CIT | unchanged (A) | |
| others | unknown | |
-/

namespace SkGlobal.Y2026
open TaxKernel TaxKernel.Global


set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "1200 Daň z príjmov právnickej osoby" =>
    .same "ZDP 595/2003 § 15 písm. b) at slovakia-law HEAD (version in force 1. 1. 2026): 10 % (to 100 000 EUR) / 21 % / 24 % (above 5 000 000 EUR), as in 2025 (research sk.json, A)"
  | "5111 DPH, 5121 SDMO" => .replace SkGlobal.Y2026.Consumption.families
  | "2200/3000 employer contributions" => .replace SkGlobal.Y2026.Social.families
  | "5200 Daň z motorových vozidiel (N1, M2, N2)" => .same "zákon 361/2014 Z. z. § 4-7 and prílohy 1a-1e: slovakia-law blobs identical at 7629531d5 (znenie od 1. 1. 2025, the only version in the record) and 83cfb1de7 (repo through 2026-11-16): no later znenie"
  | "1200 Daň vyberaná zrážkou (úroky, licenčné poplatky) (pass 8)" => .same "ZDP 595/2003 § 43 (7 / 19 / 35 %) unchanged in the slovakia-law diffs 2025-26 (errata reviewer L sk 6, 7, A)"
  | "1200 Daň vyberaná zrážkou (služby, dividendy právnickým osobám) (pass 9)" => .same "ZDP 595/2003 § 43 (7 / 19 / 35 %) unchanged in the slovakia-law diffs 2025-26 (errata reviewer L sk 6, 7, A)"
  | "4100 Daň zo stavieb a daň z bytov (local rate input, framework pass)" =>
    .same "zákon 582/2004 §§ 10-19 (base 0,033 EUR/m2; municipal rates an input) unchanged in the slovakia-law diffs 2025-26 (errata reviewer L sk 12, A)"
  | "1100 gains stacked on the 1.x income tax (pass 10)" => .replace SkGlobal.Y2026.Capital.families
  | "5200 Daň z motorových vozidiel (pass 10)" =>
    .same "TEDB motor vehicle tax (taxId 553): new 2026 version (27.1.2026) with no content difference from the 2025 version in the rate sections (tedb26 diff empty). (Reviewer R15; builder B13, B)"
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun args c => pitLine26 args c.raw) "ZDP 595/2003 § 15 písm. a) body 1a-1d at slovakia-law HEAD (version 1. 1. 2026): 19/25/30/35 % at 154,8/212,4/264 x ŽM (EUR amounts TEDB 2026, B); ZZP 580/2004 § 12 ods. 1 písm. a) employee 5 % (A); 1.x copy SkGlobal/Y2026/Pit (build/b2/sk_patch26.py); § 11 NCZD, § 33 bonus, prídavok, social ceiling and SZČO rates at 2025 values: C (builder_query)",
    families := familyYear,
    absent := [{ oecd := .other, why := "TEDB lists the same other direct and other indirect taxes on 2026-07-01 as on 2025-07-01 (taxIds 553, 559, 816, 817 and the rest of the 2025 list; none added or removed), so the 2025 heading-6000 ... (builder B13)" }, { oecd := .transactions, why := "\"There are no transfer taxes in the Slovak Republic\" (PwC corporate other taxes 9.9.2026). (builder B13)" }, { oecd := .estate, why := "\"There are no inheritance, estate, or gift taxes in Slovakia\" (PwC individual other taxes 9.9.2026). (builder B13)" }, { oecd := .wealth, why := "\"There are no net wealth/worth taxes in Slovakia\" (PwC 9.9.2026). (builder B13)" }],
    notes := ["Slovakia 2026: kernel 2.10.0 dated model; family statuses in SkGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => SkGlobal.Y2026.Consumption.unsupported args g ++ SkGlobal.Corporate.unsupported args g ++ SkGlobal.Y2026.Social.unsupported args g ++ SkGlobal.Capital.unsupported args g ++ SkGlobal.Property.unsupported args g }

-- ZDP 595/2003 Z. z. (znenie od 1. 1. 2026) § 7 ods. 1 písm. d), ods. 3, § 43 ods. 1 písm. b), ods. 3 písm. e), ods. 5 písm. a), ods. 6:
-- 19 % final withholding tax on DDS/PEPP payouts (base = payout minus paid contributions attributable to the payout).
set_option linter.unusedVariables false in
def ddsPayout26 : Family :=
  { name := "1100 daň vyberaná zrážkou z dávky z DDS (19 %, § 43 ods. 3 písm. e))", covers := [],
    run := fun args g prev =>
      if g.entity == .company then [] else
      let pH := TaxKernel.K.«skDdsPayout».int g.household.raw
      let payout := pos (if pH != 0 then pH else TaxKernel.K.«skDdsPayout».int g.raw)
      if payout == 0 then [] else
      let cH := TaxKernel.K.«skDdsPaidContributions».int g.household.raw
      let paid := pos (if cH != 0 then cH else TaxKernel.K.«skDdsPaidContributions».int g.raw)
      let base := pos (payout - paid)
      if base == 0 then [] else
      [flatCharge .pit "Daň vyberaná zrážkou z dávky z DDS (19 %, § 43 ods. 3 písm. e))"
        (divR .halfUp (19 * base) 100)
        (statute := "zákon č. 595/2003 Z. z. (znenie od 1. 1. 2026) § 7 ods. 1 písm. d), § 43 ods. 1 písm. b), ods. 3 písm. e), ods. 5 písm. a)")
        (base := base)] }

def model : GlobalModel :=
  let m0 := SkGlobal.model.forYear plan
  { m0 with families := m0.families ++ [ddsPayout26] }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (SkGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == "2026"

end SkGlobal.Y2026

namespace SkGlobal
open TaxKernel TaxKernel.Global

/-- Slovakia with its tax years: 2025 (the released model, unchanged) and 2026. -/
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

end SkGlobal
