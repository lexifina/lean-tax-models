import CnGlobal.Model
import CnGlobal.Y2026.Social
import CnGlobal.Y2026.Customs
import CnGlobal.FamilyIds

/-!
# China: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: `y2026/research/cn.json`; citation correction CN-CITE-1: `owners/CN/CITATION_CORRECTIONS.md`.
Generated from `owners/CN/yearplan/Model.template.lean` and `inputs.json` by `render.py`.
The owner template preserves the current year plan; older builder configurations omit later family changes.

| 2025 family | 2026 |
|---|---|
| PIT (1.x) | unchanged (B) |
| CIT/WHT, capital income, gains, 房产税, VAT + 城建税 + 消费税 | unchanged (A; 消费税 B) |
| 印花税, 契税 | unchanged (B) |
| 2200 employer SI | changed (A): Beijing base cap 35,811 / 36,348 split at 2026-07-01 (京人社发〔2026〕7号), Y2026/Social.lean (builder 4) |
| 5123 customs | unknown |
| 3000, 4200, 4300 | not levied (B) |
| 5123 customs | changed: whisky provisional 5 % from 2.2.2026, other lines equal (reviewer H2, A; builder 6) |
-/

namespace CnGlobal.Y2026
open TaxKernel TaxKernel.Global


set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "1200 corporate income tax and withholding" =>
    -- 企业所得税法 art. 27(4), 实施条例 art. 90 govern resident technology transfer;
    -- art. 27(5) and art. 91 separately govern qualifying nonresident income.
    .same "企业所得税法 arts. 3-4 (25 %), 28 and 实施条例 (2024-12-06 version) art. 7 unchanged; resident technology transfer: 企业所得税法 art. 27 (4), 实施条例 art. 90; nonresident income: 企业所得税法 art. 27 (5), 实施条例 art. 91; 公告2023年第12号 runs to 2027-12-31 by its own terms; flk.npc.gov.cn current versions searched 2026-11-22 (reviewer D2), technology-transfer provisions checked 2026-11-27 (A)"
  | "1100 capital income (final/schedular)" =>
    .same "个人所得税法 (2018) art3(3) ordinary20%; 财税〔2008〕24号 II(1) individual dwelling rent10% remains in force in2026; 公告2021年第24号 VII repeals II(4), not II(1). Held official originals read2026-11-28, sources/conditions HOUSING_RENT_IIT_REVIEW.md; no indexed amount changed."
  | "1100 capital gains" =>
    .same "个人所得税法 (2018) art. 3 (3) 20 % still in force; flk.npc.gov.cn current versions searched 2026-11-22 (reviewer D2) (A)"
  | "4100 Shanghai personal housing property tax pilot" =>
    .same "Shanghai 2011 measure (沪府发〔2011〕3号, numbered clauses II and IV-VI), continued by 2024 notice (沪府〔2024〕72号); applies in 2025 and 2026; annual-price classification and taxpayer eligibility remain explicit inputs."
  | "4100 Chongqing personal housing property tax pilot" =>
    .same "Chongqing consolidated pilot measures (渝府令〔2024〕367号), arts. 1-8; current 0.5% / 70% / 180 m2 rules apply in 2025 and 2026; category and relief facts remain explicit inputs."
  | "5200 Shanghai vehicle and vessel tax" => .same "Vehicle and Vessel Tax Law arts. 1-5, 8; Implementing Regulations arts. 3-6, 10, 19, 21, 23-26; Shanghai 2019 local schedule and clauses I-III. Amount schedule is unchanged in 2025-2026; municipal location, technical eligibility, and relief categories remain input facts."
  | "4400 securities transaction tax" =>
    .same "印花税法 2021 unchanged; the 50 % cut of 公告2023年第39号 (no end date) not re-read for 2026; flk.npc.gov.cn current versions searched 2026-11-22 (reviewer D2) (B)"
  | "4100 recurrent taxes on immovable property" =>
    .same "Beijing branch unchanged. Shanghai 2011 measure (沪府发〔2011〕3号, numbered clauses II and IV-VI), continued by 2024 notice (沪府〔2024〕72号); Chongqing consolidated pilot measures (渝府令〔2024〕367号), arts. 1-8. City formulas/rates/area rules apply unchanged in 2026; Shanghai annual-price and eligibility classifications and Chongqing category/district/relief facts remain explicit inputs."
  | "4400 transfer duties on property" =>
    .same "契税法 2020 art. 3 unchanged; housing reliefs of 公告2024年第16号 (no end date) not re-read for 2026; flk.npc.gov.cn current versions searched 2026-11-22 (reviewer D2) (B)"
  | "5111 增值税, 5120 城市维护建设税; 5121 消费税 (成品油)" =>
    .same "增值税法 第十条 (13 % / 9 % / 6 %), 第十一条 (3 %), in force 2026-01-01, re-enact the rates of the repealed Interim Regulations (A); 城市维护建设税法 2020 arts. 2, 4 unchanged (A); 消费税暂行条例 2008 unchanged, per-litre amounts of 财税〔2015〕11号 not re-read (B); flk.npc.gov.cn current versions searched 2026-11-22 (reviewer D2)"
  | "2200 employer social contributions" => .replace Social.families
  | "5123 customs import duty (WTO IDB 2025)" => .replace CnGlobal.Y2026.Customs.families
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .same "no 2026 change (research C2): tax tables 1 and 2, 60,000 basic deduction, 20 % rates, rent and donation rules as in the 1.x (B: IIT law last amended 2018, flk not re-read in 2026; press on the 2026 special additional deductions reports no change, secondary flagged); child education and infant care 2,000 a month per child (A: the 1.x W5 review of the gov.cn texts, 2026-11-20); explicit Beijing ordinary employee salaries default to deductible pension8% under decree183 art12 with2026 half-year limits; other components remain optional inputs",
    families := familyYear,
    absent := [{ oecd := .estate, why := "No inheritance or gift tax: flk lists no 遗产税 / 赠与税 law (2026-11-22, reviewer D2; B)" },
               { oecd := .wealth, why := "No net wealth tax: flk lists no 房地产税 / 财产税 law; the 2021 NPCSC pilot authorisation never implemented (2026-11-22, reviewer D2; B)" },
               { oecd := .payroll, why := "No payroll tax: flk lists no payroll-tax law or regulation (2026-11-22, reviewer D2; B)" }],
    notes := ["China 2026: kernel 2.10.0 dated model; family statuses in CnGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => CnGlobal.Social.unsupported args g ++ CnGlobal.Vehicle.unsupported args g }

def model : GlobalModel := CnGlobal.model.forYear plan

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (CnGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == 2026

-- provenance: property (L057 reviewer D13: on the base and year models, picking a family by its typed id selects exactly the families its printed name did)
#guard CnGlobal.model.families.all fun f => (f.name == "1100 capital gains") == (f.id == some CnGlobal.FamilyIds.fam1100CapitalGains)
#guard model.families.all fun f => (f.name == "1100 capital gains") == (f.id == some CnGlobal.FamilyIds.fam1100CapitalGains)
end CnGlobal.Y2026

namespace CnGlobal
open TaxKernel TaxKernel.Global

/-- China with its tax years: 2025 (the released model, unchanged) and 2026. -/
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

end CnGlobal
