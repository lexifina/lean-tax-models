import KrGlobal.Model
import KrGlobal.Y2026.Corporate
import KrGlobal.Y2026.Other
import KrGlobal.Y2026.PitLine
import KrGlobal.Y2026.Social
import KrGlobal.Y2026.Capital
import KrGlobal.Y2026.WageWithholding
import KrGlobal.Y2026.AssetExchange
import TaxKernel.Keys
import TaxKernel.KeyRead
import KrGlobal.FamilyIds

/-!
# Korea: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: `y2026/research/kr.json` (law.go.kr versions in force 2026; amendment tags per article). Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/kr_cfg.json`.

| 2025 family | 2026 |
|---|---|
| PIT (1.x) | unknown (grade C): builder query (pension 상한 from July 2026, 고용보험) |
| 1200 corporate | changed: 10/20/22/25 %, local 1.0-2.5 %; withholding C |
| 1100 capital income | unknown |
| 4400 증권거래세 | unknown (builder query) |
| 2200 employer social | changed: 건강 3.595 %, 장기요양 0.4724 %; 고용보험 C |
| 2200 국민연금 | unknown (상한 July 2026) |
| 3000, 4100 (2), 4400 취득세, 4300 | unchanged |
| 5111/5121 | changed family: VAT and 자동차세 kept, 담배 C |
| 5123 customs | unknown |
| PIT (1.x) | changed (builder 3): copy KrTax26 + b3/kr_patch26.py (2026 premiums, 국민연금 limits) | `Y2026.PitLine` |
| 2200 국민연금 (employer) | changed (builder 3): 4.75 %, caps 6.37 m / 6.59 m | `Y2026.Social` |
| 4400 securities transaction tax | changed (builder 3): listed 0.20 %; unlisted C | `Y2026.Capital` |
| 2200 employer social contributions | changed (builder 1 health/LTC + builder 3 실업급여 0.9 %; 고용안정 C) | `Y2026.Social` |
| 1200 법인세법 제50조 asset exchange | new (30 Nov): 교환 양도차익 손금산입 on `assetExchanges` (시행령 제86조 ①-④) | `Y2026.AssetExchange` |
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
    .same "지방세법 제84조의3 (종업원분 0.5 %): no amendment tag in the 2026-07-01 version (law.go.kr; y2026/research/kr.json)"
  | "4100 recurrent taxes on immovable property" =>
    .same "지방세법 제111조·제111조의2 (lsiSeq 282559, 2026-07-01) and 지방세법시행령 제109조 (lsiSeq 290815, 2026-05-29: 토지·건축물 70 %, 1세대 1주택 43/44/45 % continued for 2026)"
  | "4400 취득세" =>
    .same "지방세법 제11조 (취득세 세율): last amendment 2023-03-14 in the 2026-07-01 version (law.go.kr; y2026/research/kr.json)"
  | "4100 지방교육세 (재산세분)" =>
    .same "지방세법 제151조 제1항 제6호 (재산세분 20 %, 도시지역분 제외) unchanged in the 2026-07-01 version (lsiSeq 282559)"
  | "4100 재산세 도시지역분" =>
    .same "지방세법 제112조 제1항 제2호 (과세표준의 1천분의 1.4) unchanged in the 2026-07-01 version (lsiSeq 282559; 시행령 제109조 lsiSeq 290815)"
  | "4100 지역자원시설세 (소방분)" =>
    .same "지방세법 제146조 제3항 제1호·제4항 (건축물 0.04~0.12 % 표준세율) unchanged in the 2026-07-01 version (lsiSeq 282559; 시행령 제109조 lsiSeq 290815)"
  | "4300 상속세·증여세" =>
    .same "상속세및증여세법 제26조, 제56조 in the version in force 2026-01-02: no amendment tag (law.go.kr; y2026/research/kr.json)"
  | "1200 corporate income tax and withholding" => .replace AssetExchange.families
  | "2200 employer social contributions" => .replace [Social.employer]
  | "5111 부가가치세, 5121 담배소비세·지방교육세" => .replace (Other.families ++ [carriedLiquor])
  | "2200 국민연금 (employer)" => .replace [Social.npF]
  | "4400 securities transaction tax" => .replace [Capital.stt]
  | "1100 capital income (final/schedular)" =>
    .same "소득세법 제129조 ① (14 % on interest and dividends; the 2025-12-23 amendment adds ⑥-⑩ only) in the version in force 2026-11-22 (law.go.kr; research reviewer H errata, A; builder 4)"
  | "5123 customs import duty (WTO IDB 2025)" =>
    .same "WTO IDB 2026 MFN applied rates equal to IDB 2025 on every pack line (91) (research errata 2026-11-22, reviewer H2, B; the 2025 tariff rules reused for 2026 events)"
  | _ => .unknown

/-! ## 고배당기업 주식 배당소득 과세특례 (model review, 2 Dec 2026; X-2a581290)
조세특례제한법 제104조의27 (본조신설 2025. 12. 23., law.go.kr lsiSeq 284389, in force 2026-09-18 version): ① the 특례배당소득 a
resident receives from a 고배당기업 "「소득세법」 제14조 제2항에 따른 종합소득과세표준에 합산하지 아니한다"; ② its tax:
2천만원 이하 14 %; 2천만원 초과 3억원 이하 280만원 + 20 %; 3억원 초과 50억원 이하 5,880만원 + 25 %; 50억원 초과 123,380만원 + 30 %;
③ on the resident's 합산배제 신청. Inputs: household `highDividendCompanyDividends` (the part of `dividends` that is
특례배당소득) with `highDividendSeparateTaxApplied` true (the application of ③). Without both keys nothing changes. The
qualifying tests of the company (①1-3) are the reporter's statement, not checked. A married couple's amount is read half
each, as the 1.x line reads household dividends. -/
def hdAmount (raw : Lean.Json) (div : Int) : Int :=
  if TaxKernel.K.«highDividendSeparateTaxApplied».bool raw then max 0 (min div (TaxKernel.K.«highDividendCompanyDividends».int raw)) else 0

def hdTax (x : Int) : Int :=
  if x ≤ 20000000 then x * 14 / 100
  else if x ≤ 300000000 then 2800000 + (x - 20000000) * 20 / 100
  else if x ≤ 5000000000 then 58800000 + (x - 300000000) * 25 / 100
  else 1233800000 + (x - 5000000000) * 30 / 100

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard hdTax 20000000 == 2800000 ∧ hdTax 300000000 == 58800000 ∧ hdTax 5000000000 == 1233800000 ∧ hdTax 6000000000 == 1533800000

def hdFamily : Family :=
  { name := "1100 고배당기업 배당소득 분리과세 (조세특례제한법 제104조의27)", covers := [],
    run := fun _ g _ =>
      let c := g.household
      let hd := hdAmount c.raw c.dividends
      if g.entity == .company || hd ≤ 0 then [] else
      let t := if c.married && c.adults.length ≥ 2 then hdTax ((hd + 1) / 2) + hdTax (hd / 2) else hdTax hd
      [flatCharge .pit "배당소득 분리과세 (고배당기업 특례배당소득)" t (base := hd)
         (statute := "조세특례제한법 제104조의27 ①-③ (2025. 12. 23. 신설): 종합소득과세표준에 합산하지 아니하고 14 / 20 / 25 / 30 % (2천만원, 3억원, 50억원)"),
       flatCharge .pit "개인지방소득세 (분리과세 배당소득)" (t / 10) (level := .local) (base := t)
         (statute := "지방세법 제103조의13 ① (특별징수: 소득세의 10 %)")] }

/-! ## 연금계좌 연금수령 and 개인종합자산관리계좌 (2 Dec 2026)
소득세법 (시행 2026. 7. 1., 법률 제21221호, law.go.kr lsiSeq 280405) 제129조 ① 5의2: 연금계좌 납입액이나 운용실적에 따라 증가된
금액을 연금수령한 연금소득의 원천징수세율: 가. 나이(연금수령일 현재) 70세 미만 100분의 5, 70세 이상 80세 미만 100분의 4, 80세 이상
100분의 3; 다. 종신계약에 따라 받는 연금소득 100분의 3; "각 목의 요건을 동시에 충족하는 때에는 낮은 세율". 제14조 ③ 9호 다목: 그
연금소득의 합계액이 연 1천500만원 이하이면 분리과세연금소득 (the withholding is final). 제64조의4: above that the resident
chooses between the aggregated tax and 100분의 15 of that pension income apart; the model charges the 15 % of 2호 (the
aggregated tax of 1호 is not compared). 조세특례제한법 제91조의18 ①, ②: interest and dividends of an ISA are exempt up to
200만원 (400만원 for the persons of ② 1호: 총급여액 5천만원 이하, 종합소득금액 3천8백만원 이하, 농어민), the excess bears 100분의 9
and is not aggregated. 개인지방소득세: 10 % of the income tax (지방세법 제103조의13).
Inputs, top-level `incomes` records: `{kind: "pensionAccountPayout", amount, person, age (absent: the adult's age),
lifeAnnuity}` and `{kind: "isaClosing", gain (or amount), person, isaClass: "lowIncome" | "farmer" | "general"}`.
No such record: nothing changes. -/
def paRate (age : Int) (life : Bool) : Int :=
  let a : Int := if age ≥ 80 then 3 else if age ≥ 70 then 4 else 5
  if life then min a 3 else a

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard paRate 66 false == 5 ∧ paRate 72 false == 4 ∧ paRate 85 false == 3 ∧ paRate 66 true == 3

def savingsFamily : Family :=
  { name := "1100 연금계좌 연금수령 및 개인종합자산관리계좌 (소득세법 제129조 ① 5의2, 조세특례제한법 제91조의18)", covers := [],
    run := fun _ g _ =>
      if g.entity == .company then [] else
      let recs := (TaxKernel.K.«incomes».arr g.raw).toList
      let adults := TaxKernel.K.«adults».arr g.household.raw
      let persons := List.range (max adults.size 1)
      let ofKind := fun (k : String) (p : Nat) => recs.filter (fun r => TaxKernel.K.«kind».str r == k && (TaxKernel.K.«person».nat r) == p)
      let amt := fun (r : Lean.Json) => max (max (TaxKernel.K.«amount».int r) (TaxKernel.K.«gain».int r)) 0
      let pa := persons.flatMap fun p =>
        let mine := ofKind "pensionAccountPayout" p
        let tot := isum (mine.map amt)
        if tot ≤ 0 then [] else
        let ageOf := fun (r : Lean.Json) => if TaxKernel.K.«age».int r > 0 then TaxKernel.K.«age».int r else TaxKernel.K.«age».int (adults.getD p Lean.Json.null)
        let t := if tot ≤ 15000000 then isum (mine.map fun r => amt r * paRate (ageOf r) (TaxKernel.K.«lifeAnnuity».bool r) / 100)
                 else tot * 15 / 100
        [flatCharge .pit "연금소득 분리과세 (연금계좌 연금수령)" t (event := s!"adult {p + 1}") (base := tot)
           (statute := if tot ≤ 15000000 then "소득세법 제129조 ① 5의2 (70세 미만 5 %, 70세 이상 80세 미만 4 %, 80세 이상 3 %, 종신계약 3 %), 제14조 ③ 9호 다목 (연 1천500만원 이하: 분리과세)"
                       else "소득세법 제64조의4 2호 가목: 연 1천500만원 초과, 100분의 15 (the aggregated tax of 1호 is not compared)"),
         flatCharge .pit "개인지방소득세 (연금계좌 연금수령)" (t / 10) (event := s!"adult {p + 1}") (level := .local) (base := t)
           (statute := "지방세법 제103조의13 ① (소득세의 10 %)")]
      let isa := persons.flatMap fun p =>
        let mine := ofKind "isaClosing" p
        let tot := isum (mine.map amt)
        if tot ≤ 0 then [] else
        let low := mine.any fun r => let c := (TaxKernel.K.«isaClass».str r).toLower; c == "lowincome" || c == "low-income" || c == "farmer"
        let lim : Int := if low then 4000000 else 2000000
        let t := max (tot - lim) 0 * 9 / 100
        if t ≤ 0 then [] else
        [flatCharge .pit "이자·배당소득 분리과세 (개인종합자산관리계좌)" t (event := s!"adult {p + 1}") (base := max (tot - lim) 0)
           (statute := s!"조세특례제한법 제91조의18 ①, ②: 비과세 한도금액 {lim} 초과분 100분의 9, 종합소득과세표준에 합산하지 아니한다"),
         flatCharge .pit "개인지방소득세 (개인종합자산관리계좌)" (t / 10) (event := s!"adult {p + 1}") (level := .local) (base := t)
           (statute := "지방세법 제103조의13 ① (소득세의 10 %)")]
      pa ++ isa }

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun args c => KrGlobal.Y2026.pitLine26 args { c with dividends := c.dividends - hdAmount c.raw c.dividends }) KrGlobal.Y2026.evidence,
    families := familyYear,
    absent := [],
    extra := [Other.nhisEmployee, hdFamily, savingsFamily, KrGlobal.Y2026.WageWithholding.family],
    notes := ["Korea 2026: kernel 2.10.0 dated model; family statuses in KrGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => KrGlobal.Y2026.WageWithholding.unsupported g ++ Corporate.unsupported args g ++ AssetExchange.unsupported g ++ ((Other.unsupported args g).filter fun s => !s.startsWith "2200 고용보험 (employer) and 국민연금") ++ KrGlobal.Transfers.unsupported args g ++ Capital.unsupported g ++ Social.unsupported g ++ CompanyPension.unsupported g }

/-- 주민세 개인분 (2026): 지방세법 arts. 75, 77, 78: every head of household with an address in a municipality on 1 July,
at the amount the municipality sets by ordinance within KRW 10,000; Seoul (Seoul Metropolitan Government, «서울시 관내에
주소를 둔 개인: 4,800원», updated 12 March 2026) KRW 4,800, plus 지방교육세 of 25 % of it (지방세법 art. 151 (1) 4, cities
of 500,000 or more): KRW 6,000 a household. Recipients of basic livelihood benefits are exempt (art. 77): household key
`krBasicLivelihood`. The address is taken to be in Seoul (`krRegion` other than Seoul: not computed). -/
def juminIndividual : Family :=
  { name := "6000 주민세 개인분", covers := [.other],
    run := fun _ g _ =>
      if g.entity == .company || g.year != 2026 || g.household.adults.isEmpty then [] else
      let r := TaxKernel.K.«krRegion».str g.household.raw
      if TaxKernel.K.«krBasicLivelihood».bool g.household.raw || !(r == "" || r == "Seoul" || r == "서울") then [] else
      [flatCharge .other "주민세 개인분 (서울)" 4800 (level := .local) (statute := "지방세법 arts. 75, 78; 서울특별시 조례: 4,800원"),
       flatCharge .other "지방교육세 (주민세 개인분의 25 %)" 1200 (level := .local) (statute := "지방세법 art. 151 (1) 4: 25 % of 주민세 개인분")] }

def model : GlobalModel := { (KrGlobal.model.forYear plan) with families := (KrGlobal.model.forYear plan).families ++ [juminIndividual] }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (KrGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == 2026

-- provenance: property (L057 reviewer D13: on the base and year models, picking a family by its typed id selects exactly the families its printed name did)
#guard KrGlobal.model.families.all fun f => (f.name == "1200 corporate income tax and withholding") == (f.id == some KrGlobal.FamilyIds.fam1200CorporateIncomeTaxAndWithholding)
#guard model.families.all fun f => (f.name == "1200 corporate income tax and withholding") == (f.id == some KrGlobal.FamilyIds.fam1200CorporateIncomeTaxAndWithholding)
#guard KrGlobal.model.families.all fun f => (f.name == "4300 상속세·증여세") == (f.id == some KrGlobal.FamilyIds.fam4300)
#guard model.families.all fun f => (f.name == "4300 상속세·증여세") == (f.id == some KrGlobal.FamilyIds.fam4300)
#guard KrGlobal.model.families.all fun f => (f.name == "4400 취득세") == (f.id == some KrGlobal.FamilyIds.fam4400)
#guard model.families.all fun f => (f.name == "4400 취득세") == (f.id == some KrGlobal.FamilyIds.fam4400)
end KrGlobal.Y2026

namespace KrGlobal
open TaxKernel TaxKernel.Global

/-- Korea with its tax years: 2025 (the released model, unchanged) and 2026. -/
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

end KrGlobal
