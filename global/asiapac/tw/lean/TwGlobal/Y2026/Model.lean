import TwGlobal.Model
import TwGlobal.Y2026.Social
import TwGlobal.Y2026.PitLine
import TwGlobal.FamilyIds
import TwGlobal.ChargeIds

/-!
# Taiwan: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: `y2026/research/tw.json` (taiwan-law repository versions 2025-07-01 .. 2026-11-22). Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/tw_cfg.json`.

| 2025 family | 2026 |
|---|---|
| PIT (1.x) | changed: 115 amounts (copy TwTax26, build/b3/tw_patch26.py) |
| 1200 corporate | changed family: 營利事業所得稅 kept, withholding C |
| capital income, STT, 房地合一, 契稅, 營業稅/菸酒稅/貨物稅 | unchanged |
| employer social, 房屋稅, 遺產稅・贈與稅, customs | unknown |
| 1200 CIT and non-resident WHT | unchanged (fifth session, reviewer D) |
-/

namespace TwGlobal.Y2026
open TaxKernel TaxKernel.Global


set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "1100 capital income (final/schedular)" =>
    .same "所得稅法 art. 15 (dividends separately at 28 %) untouched: the versions in the window change only arts. 17 and 126 (taiwan-law; y2026/research/tw.json)"
  | "5200 使用牌照稅 (private passenger cars)" =>
    .same "使用牌照稅法 art. 6 annex 1 ordinary private-car table unchanged across 2025-2026; MOJ LawHistory (fetched 2026-11-26) lists 2025-01 change to arts. 29-31, 2025-12 change to art. 5 and 2026-01 change to art. 7 only"
  | "4400 securities transaction tax" =>
    .same "證券交易稅條例: latest version in the repository 2025-01-04, none dated 2025-07-01 .. 2026-11-22 (taiwan-law; y2026/research/tw.json)"
  | "1100 房地合一 property gains" =>
    .same "所得稅法 art. 14-4 untouched by the 2025-12-28 and 2026-01-01 versions (taiwan-law; y2026/research/tw.json)"
  | "4400 契稅" =>
    .same "契稅條例: latest version 2010-05-07 (taiwan-law; y2026/research/tw.json)"
  | "5111 營業稅, 5121 菸酒稅・貨物稅 (油氣類)" =>
    .replace (TwGlobal.Consumption.families.map fun f =>
      { f with
        run := fun args g prev =>
          f.run args g prev ++
          ((TwGlobal.Consumption.additional2025.charges (g.consumption.filter (fun x => x.good != .wine || x.abvBp > 50))).map fun ch =>
            { ch with
              statute := ch.statute ++ (if ch.isId TwGlobal.ChargeIds.tax then "; current official 菸害防制法4(1),6 read2026-11-26:1000NTD/1000cigarettes" else "; 2026: currentofficial 菸酒稅法 第2條三、第8條一（二）, MOJ copy21November2026, lastamended24January2025:「其他釀造酒：每公升按酒精成分每度徵收新臺幣七元」; wineinput denotes otherfermentedwine, alcoholstrictlyabove0.5%; rate7NTD/L/degree confirmed") }) })
  | "1200 corporate income tax and withholding" =>
    .same "所得稅法 art. 5 (20 %) untouched by the 2025-12-28 and 2026-01-01 versions (taiwan-law); non-resident withholding: 各類所得扣繳率標準 latest version in force 2021-07-02 (taiwan-law), arts. 73/88 untouched in 2025-26 (reviewer D, A)"
  | "4300 遺產稅・贈與稅" =>
    .same "遺產及贈與稅法 13, 18, 19, 22 amounts for 2026 kept by MOF notice 台財稅字第11404671540號 (Gazette 2025-11-28): estate 免稅額 1,333萬, brackets 5,621萬 / 1億1,242萬; gift 244萬, 2,811萬 / 5,621萬; deductions unchanged (research reviewer H errata, A; builder 4)"
  | "5123 customs import duty (WTO IDB 2025)" =>
    .same "WTO IDB 2026 MFN applied rates equal to IDB 2025 on every pack line (59) (research errata 2026-11-22, reviewer H2, B; the 2025 tariff rules reused for 2026 events)"
  | "4100 房屋稅" =>
    .same "房屋稅條例 served by law.moj.gov.tw on 22.11.2026, last amended 3.1.2024: art. 5 rates as modelled (reviewer H6, A)"
  | "4100 地價稅 (land value tax)" => .same "土地稅法 (taiwan-law fe86aeb): latest version 24.1.2025, no amendment after it: art. 17 (2 per mil) in force all 2026 (reviewer R14, A) (kernel maintainer K2b)"
  | "2200 employer social contributions" =>
    .replace TwGlobal.Y2026.Social.families
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun args c => (TwGlobal.Y2026.k26.computeWith args c).toJson) TwGlobal.Y2026.evidence,
    families := familyYear,
    absent := [{ oecd := .payroll, why := "PwC corporate other taxes (20.8.2026): \"There are no payroll taxes other than those for social security contributions.\" (builder B13)" }, { oecd := .wealth, why := "PwC individual other taxes (20.8.2026): \"There are no net wealth/worth taxes in Taiwan.\" (builder B13)" }],
    notes := ["Taiwan 2026: kernel 2.10.0 dated model; family statuses in TwGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => TwGlobal.Social.companyNhiScheduleNotes g ++ TwGlobal.Social.companyEmployeeScheduleNotes g ++ TwGlobal.Other.unsupported args g ++ TwGlobal.Consumption.vatUnsupported g ++ TwGlobal.RealProperty.notes g ++ (if g.consumption.any (fun x => x.good == .wine) then ["2026 wine input denotes other fermented wine under TobaccoAlcoholTaxAct2/8, with supplied alcohol strength above0.5%. Ordinary taxed consumption and existing whole-NTD rounding convention are used; processed/cooking alcohol, exempt producer releases, exports and settlement relief require further facts."] else []) }

def model : GlobalModel := TwGlobal.model.forYear plan

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (TwGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == 2026

-- provenance: property (L057 reviewer D12: on the base and year models, picking a family by its typed id (`isFamily`) selects exactly the families its name did)
#guard TwGlobal.model.families.all fun f => (f.name == TwGlobal.Transfers.inhF.name) == f.isFamily TwGlobal.Transfers.inhF
#guard model.families.all fun f => (f.name == TwGlobal.Transfers.inhF.name) == f.isFamily TwGlobal.Transfers.inhF
-- provenance: property (L057 reviewer D13: on the base and year models, picking a family by its typed id selects exactly the families its printed name did)
#guard TwGlobal.model.families.all fun f => (f.name == "4100 房屋稅") == (f.id == some TwGlobal.FamilyIds.fam4100)
#guard model.families.all fun f => (f.name == "4100 房屋稅") == (f.id == some TwGlobal.FamilyIds.fam4100)
end TwGlobal.Y2026

namespace TwGlobal
open TaxKernel TaxKernel.Global

/-- Taiwan with its tax years: 2025 (the released model, unchanged) and 2026. -/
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

end TwGlobal
