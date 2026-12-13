import JpGlobal.Model
import JpGlobal.Y2026.Consumption
import JpGlobal.Y2026.Corporate
import JpGlobal.Y2026.PitLine
import JpGlobal.Y2026.WageWithholding
import JpGlobal.Y2026.Social
import JpGlobal.Y2026.TokyoProperty
import JpGlobal.FamilyIds

/-!
# Japan: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: `y2026/research/jp.json` (e-Gov law API v2, texts as of 2025-07-01 vs 2026-07-01; MHLW and 協会けんぽ pages). Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/jp_cfg.json`.

| 2025 family | 2026 |
|---|---|
| PIT (1.x) | unknown (grade C): builder query (介護保険料率 FY2026, 別表第五 2026 not in the research) |
| 1200 corporate income tax and withholding | changed: 防衛特別法人税 4 %; withholding unchanged A (builder 4) |
| 1100 capital income, capital gains | unchanged |
| 2200 employer social contributions | unknown (介護 rate not read) |
| 3000 事業所税 | unchanged |
| 4100 固定資産税・都市計画税 | unknown (都市計画税 not compared) |
| 4400 transfer duties, 印紙税 | unchanged |
| 4300 相続税・贈与税 | unchanged |
| 5111/5121 | changed: 揮発油税 24 300, 地方揮発油税 4 400; 軽油引取税, local tobacco, vehicle taxes C |
| PIT (1.x) | changed (builder 3): 1.x copy JpTax26 + b3/jp_patch26.py (基礎控除, 給与所得控除 / 別表第五 2026, 2026 premiums) | `Y2026.PitLine` |
| 2200 employer social contributions | changed (builder 3): health 9.85 %, 介護 1.62 %, 支援金 0.23 %, 雇用 8.5/1000 (B); 厚生年金, 拠出金 C | `Y2026.Social` |
| 4100 固定資産税・都市計画税 | unchanged (fifth session) |
| 5200 自動車税・軽自動車税 | unchanged amounts, renumbered 154 / 448 (in the replaced consumption family) |
-/

namespace JpGlobal.Y2026
open TaxKernel TaxKernel.Global


set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "1100 capital income (final/schedular)" =>
    .same "租税特別措置法 3, 8の4 compared as of 2025-07-01 and 2026-07-01 (e-Gov): only scope edits, 15.315 % / 5 % untouched (y2026/research/jp.json)"
  | "1100 capital gains" =>
    .same "租税特別措置法 37の10, 37の11 compared as of 2025-07-01 and 2026-07-01 (e-Gov): only scope edits, 15 % untouched (y2026/research/jp.json)"
  | "3000 事業所税 従業者割" =>
    .same "地方税法 701の42 (従業者割 0.25 %) identical as of 2025-07-01 and 2026-07-01 (e-Gov; y2026/research/jp.json)"
  /- Property.fam1 now reads dated acquisition facts on both keys, including the2026-04-01 exemption changes (LAW_ACQUISITION.md). The following inherited citation concerns the unchanged rates and registration lines; retain their output metadata. -/
  | "4400 transfer duties on property" =>
    .same "地方税法 73の15 (4 %) and 租税特別措置法 73 identical; 措置法 72 reduced registration rate extended to 2029-03-31 with the same text (e-Gov; y2026/research/jp.json)"
  | "4400 印紙税 (不動産譲渡契約書)" =>
    .same "租税特別措置法 91 (reduced 印紙税, to 2027-03-31) identical as of 2025-07-01 and 2026-07-01 (e-Gov; y2026/research/jp.json)"
  | "4300 相続税・贈与税" =>
    .same "相続税法 15, 16, 21の5, 21の7 and 租税特別措置法 70の2の4, 70の2の5 identical as of 2025-07-01 and 2026-07-01 (e-Gov; y2026/research/jp.json)"
  | "4100 recurrent taxes on immovable property" => .replace [TokyoProperty.fam0]
  | "1200 corporate income tax and withholding" => .replace Corporate.families
  | "5111 消費税・地方消費税, 5121 揮発油税・地方揮発油税・軽油引取税・たばこ税・酒税" => .replace Consumption.families
  | "2300 National pension CategoryI self-employed" => .replace [JpGlobal.Social.nationalFamily2025]
  | "2200 employer social contributions" => .replace [Social.fam0]
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun args c => JpGlobal.Y2026.pitLine26 args c.raw) JpGlobal.Y2026.evidence,
    families := familyYear,
    extra := [JpGlobal.Y2026.WageWithholding.family],
    absent := [{ oecd := .wealth, why := "PwC Worldwide Tax Summaries japan, last reviewed 7 August 2026 (research/src/jp/r14/pwc_*.html), individual other taxes: \"There are currently no net wealth/worth taxes in Japan.\" Grade B. (builder B13)" }],
    notes := ["Japan 2026: kernel 2.10.0 dated model; family statuses in JpGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => JpGlobal.Y2026.WageWithholding.unsupported g ++ JpGlobal.TokyoLandClass.unknown g ++ JpGlobal.Property.acquisitionUnsupported g ++ Consumption.unsupported args g ++ Corporate.unsupported args g ++ JpGlobal.Capital.unsupported args g ++ JpGlobal.Transfers.unsupported args g ++ Social.unsupported g ++ JpGlobal.Social.ordinaryEmploymentNotes args g ++ JpGlobal.Social.nationalUnsupported g }

def model : GlobalModel := JpGlobal.model.forYear plan

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (JpGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == 2026

-- provenance: property (L057 reviewer D12: on the base and year models, picking a family by its typed id (`isFamily`) selects exactly the families its name did)
#guard JpGlobal.model.families.all fun f => (f.name == JpGlobal.Property.fam0.name) == f.isFamily JpGlobal.Property.fam0
#guard model.families.all fun f => (f.name == JpGlobal.Property.fam0.name) == f.isFamily JpGlobal.Property.fam0
-- provenance: property (L057 reviewer D13: on the base and year models, picking a family by its typed id selects exactly the families its printed name did)
#guard JpGlobal.model.families.all fun f => (f.name == "1100 capital gains") == (f.id == some JpGlobal.FamilyIds.fam1100CapitalGains)
#guard model.families.all fun f => (f.name == "1100 capital gains") == (f.id == some JpGlobal.FamilyIds.fam1100CapitalGains)
#guard JpGlobal.model.families.all fun f => (f.name == "1200 corporate income tax and withholding") == (f.id == some JpGlobal.FamilyIds.fam1200CorporateIncomeTaxAndWithholding)
#guard model.families.all fun f => (f.name == "1200 corporate income tax and withholding") == (f.id == some JpGlobal.FamilyIds.fam1200CorporateIncomeTaxAndWithholding)
#guard JpGlobal.model.families.all fun f => (f.name == "4300 相続税・贈与税") == (f.id == some JpGlobal.FamilyIds.fam4300)
#guard model.families.all fun f => (f.name == "4300 相続税・贈与税") == (f.id == some JpGlobal.FamilyIds.fam4300)
#guard JpGlobal.model.families.all fun f => (f.name == "cross-border and time concepts (CXX)") == (f.id == some JpGlobal.FamilyIds.crossBorderAndTimeConceptsCxx)
#guard model.families.all fun f => (f.name == "cross-border and time concepts (CXX)") == (f.id == some JpGlobal.FamilyIds.crossBorderAndTimeConceptsCxx)
end JpGlobal.Y2026

namespace JpGlobal
open TaxKernel TaxKernel.Global

/-- Japan with its tax years: 2025 (the released model, unchanged) and 2026. -/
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

end JpGlobal
