import KrGlobal.Model
import KrGlobal.Y2026.Corporate
import KrGlobal.Y2026.Other
import KrGlobal.Y2026.PitLine
import KrGlobal.Y2026.Social
import KrGlobal.Y2026.Capital
import KrGlobal.Y2026.WageWithholding
import KrGlobal.Y2026.AssetExchange

/-!
# Korea: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: (law.go.kr versions in force 2026; amendment tags per article).

| 2025 family | 2026 |
|---|---|
| PIT (1.x) | unknown (incomplete): (pension 상한 from July 2026, 고용보험) |
| 1200 corporate | changed: 10/20/22/25 %, local 1.0-2.5 %; withholding C |
| 1100 capital income | unknown |
| 4400 증권거래세 | unknown |
| 2200 employer social | changed: 건강 3.595 %, 장기요양 0.4724 %; 고용보험 C |
| 2200 국민연금 | unknown (상한 July 2026) |
| 3000, 4100 (2), 4400 취득세, 4300 | unchanged |
| 5111/5121 | changed family: VAT and 자동차세 kept, 담배 C |
| 5123 customs | unknown |
| PIT (1.x) | changed: copy KrTax26 + b3/kr_patch26.py (2026 premiums, 국민연금 limits) | `Y2026.PitLine` |
| 2200 국민연금 (employer) | changed: 4.75 %, caps 6.37 m / 6.59 m | `Y2026.Social` |
| 4400 securities transaction tax | changed: listed 0.20 %; unlisted C | `Y2026.Capital` |
| 2200 employer social contributions | changed (health/LTC + 실업급여 0.9 %; 고용안정 C) | `Y2026.Social` |
| 1200 법인세법 제50조 asset exchange | new (opusA2, 30 Nov): 교환 양도차익 손금산입 on `assetExchanges` (시행령 제86조 ①-④) | `Y2026.AssetExchange` |
| 2100 건강보험·장기요양보험 (employee) | new family: 직장가입자 employee health/LTC using krMonthlyPay + min 280,500 (§76①, §69⑤) | `Y2026.Other` |
-/

namespace KrGlobal.Y2026
open TaxKernel TaxKernel.Global


set_option linter.unusedVariables false in
set_option linter.unusedVariables false in
def carriedLiquorInput (g : CanonGlobal) : CanonGlobal :=
  let jr := match Lean.Json.parse ((g.raw.compress.replace "\"year\":2026" "\"year\":2025").replace "\"date\":\"2026-" "\"date\":\"2025-") with
    | .ok j => j
    | .error _ => g.raw
  { g with year := 2025, raw := jr }

def carriedLiquor : Family :=
  { name := "5121 carried liquor entries", covers := [.excise],
    run := fun _ g _ => (KrGlobal.Consumption.liquorCharges (carriedLiquorInput g)).map fun ch =>
      { ch with statute := ch.statute ++ "; carried forward, 2026 unverified; ordinarybeer andexplicitdomesticreleasevaluesretained" } }

def familyYear (n : String) : FamilyYear :=
  match n with
  | "3000 주민세 종업원분" =>
    .same "지방세법 제84조의3 (종업원분 0.5 %): no amendment tag in the 2026-07-01 version (law.go.kr)"
  | "4100 recurrent taxes on immovable property" =>
    .same "지방세법 제111조·제111조의2 (lsiSeq 282559, 2026-07-01) and 지방세법시행령 제109조 (lsiSeq 290815, 2026-05-29: 토지·건축물 70 %, 1세대 1주택 43/44/45 % continued for 2026)"
  | "4400 취득세" =>
    .same "지방세법 제11조 (취득세 세율): last amendment 2023-03-14 in the 2026-07-01 version (law.go.kr)"
  | "4100 지방교육세 (재산세분)" =>
    .same "지방세법 제151조 제1항 제6호 (재산세분 20 %, 도시지역분 제외) unchanged in the 2026-07-01 version (lsiSeq 282559)"
  | "4100 재산세 도시지역분" =>
    .same "지방세법 제112조 제1항 제2호 (과세표준의 1천분의 1.4) unchanged in the 2026-07-01 version (lsiSeq 282559; 시행령 제109조 lsiSeq 290815)"
  | "4100 지역자원시설세 (소방분)" =>
    .same "지방세법 제146조 제3항 제1호·제4항 (건축물 0.04~0.12 % 표준세율) unchanged in the 2026-07-01 version (lsiSeq 282559; 시행령 제109조 lsiSeq 290815)"
  | "4300 상속세·증여세" =>
    .same "상속세및증여세법 제26조, 제56조 in the version in force 2026-01-02: no amendment tag (law.go.kr)"
  | "1200 corporate income tax and withholding" => .replace AssetExchange.families
  | "2200 employer social contributions" => .replace [Social.employer]
  | "5111 부가가치세, 5121 담배소비세·지방교육세" => .replace (Other.families ++ [carriedLiquor])
  | "2200 국민연금 (employer)" => .replace [Social.npF]
  | "4400 securities transaction tax" => .replace [Capital.stt]
  | "1100 capital income (final/schedular)" =>
    .same "소득세법 제129조 ① (14 % on interest and dividends; the 2025-12-23 amendment adds ⑥-⑩ only) in the version in force 2026-11-22 (law.go.kr; A)"
  | "5123 customs import duty (WTO IDB 2025)" =>
    .same "WTO IDB 2026 MFN applied rates equal to IDB 2025 on every pack line (91) (research errata 2026-11-22, B; the 2025 tariff rules reused for 2026 events)"
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun args c => KrGlobal.Y2026.pitLine26 args c) KrGlobal.Y2026.evidence,
    families := familyYear,
    absent := [],
    extra := [Other.nhisEmployee, KrGlobal.Y2026.WageWithholding.family],
    notes := ["Korea 2026: kernel 2.10.0 dated model; family statuses in KrGlobal/Y2026/Model.lean"],
    keepUnsupported := false,
    unsupported := fun args g => KrGlobal.Y2026.WageWithholding.unsupported g ++ Corporate.unsupported args g ++ AssetExchange.unsupported g ++ ((Other.unsupported args g).filter fun s => !s.startsWith "2200 고용보험 (employer) and 국민연금") ++ KrGlobal.Transfers.unsupported args g ++ Capital.unsupported g ++ Social.unsupported g ++ CompanyPension.unsupported g }

def model : GlobalModel := KrGlobal.model.forYear plan

#guard (KrGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == "2026"

end KrGlobal.Y2026

namespace KrGlobal
open TaxKernel TaxKernel.Global

/-- Korea with its tax years: 2025 (the released model, unchanged) and 2026. -/
def dated : DatedModel := { base := model, years := [Y2026.model] }

theorem dated_base : dated.base = model := rfl

/-- For every 2025 line the dated exe prints the 2025 model's line, byte for byte. -/
theorem dated_line_2025 (args : List String) (line : String) (h : Line2025 line) :
    yearsLine dated.base dated.forYear args none line = globalLineV29 model args line :=
  DatedModel.line_2025 dated args line h

#guard modelledYears dated.forYear == [2025, 2026]

end KrGlobal
