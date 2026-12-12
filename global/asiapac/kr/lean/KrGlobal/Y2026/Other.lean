import KrGlobal.Consumption
import KrGlobal.Capital
import KrGlobal.Social
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Korea 2026: 5111 부가가치세 and 5200 자동차세; 2100/2200 건강보험 and 장기요양보험 (employee and employer)

Sources: `y2026/research/kr.json` (law.go.kr versions in force 2026-01-02 / 2026-07-01).
* **부가가치세법 제30조** (10 %): no amendment after 2025. **지방세법 제127조** (자동차세): last amended 2011. Unchanged.
  담배소비세 (제52조 ① 1,007원 / 20 cigarettes) and its 지방교육세 (제151조): unchanged in the version in force 2026-11-22
  (research reviewer H errata, A; the 2025-12-31 change taxes nicotine from non-leaf sources, not modelled): charged as in
  2025 (builder 4).
* **국민건강보험법 시행령 제44조 ①** (amended 2025-12-23): 7.19 %, half each (3.595 %); **노인장기요양보험법 시행령 제4조**:
  0.9448 % of pay, half each (0.4724 %), from 2026-01-01.
* **최저 보수월액 (2026)**: 280,500 won/month. Source: official NHIS 4insure.or.kr calculator
  (https://www.4insure.or.kr/pbiz/ntcn/selectInscSmlCalcAjax.do, fetched 2026-11-26, sha256 per grid source).
  Statute: 국민건강보험법 §69⑤, 시행령 §33 (최저 보수월액 보험료). Confirmed by back-calculation from all 323
  official-calculator rows in `kr_ft_ssc_nhis_calc_2026_v2_grid`.
* Not read for 2026 (grade C, noted): 고용보험 (not in the research entry), 국민연금 (4.75 % from 2026-01-01 read, but the
  기준소득월액 상한 from July 2026 was not), 증권거래세 (KOSPI 0.05 % and KOSDAQ 0.20 % read, but the model has no market
  input and the 농어촌특별세 rate was not re-read).
-/

namespace KrGlobal.Y2026.Other
open TaxKernel TaxKernel.Global KrGlobal.Consumption

def vatStatute26 : String := vatStatute ++ "; 2026: no amendment (version in force 2026-01-02)"

def tobaccoEvidence26 : String :=
  "; 2026: unchanged (지방세법 제52조 ①, 제151조 in the version in force 2026-11-22; research reviewer H, A)"

def consumption : Family :=
  { name := "5111 부가가치세, 5121 담배소비세·지방교육세", covers := [.vat, .excise, .useOfGoods],
    run := fun _ g _ =>
      (if g.consumption.isEmpty then [] else [vat.basketCharge g.consumption vatStatute26])
      ++ (if g.entity == .company && !g.company.sales.isEmpty then [vat.businessCharge g.company vatStatute26] else [])
      ++ krSimplified g  -- 부가가치세법 제61조·제63조·제69조, 시행령 제109조·제111조 (2026 unchanged)
      ++ (tobacco g.consumption).map (fun ch => { ch with statute := ch.statute ++ tobaccoEvidence26 })
      ++ vehicleTaxCharges krVehicleTaxes g }

-- Y2026: 건강보험 3.595 % (국민건강보험법 §69⑥·§76①, 시행령 §32·§44①, 보건복지부고시 제2025-222호 제2조 제1호:
-- 보수월액보험료 상한 9,183,480원/월, 사용자 부담 4,591,740원/월 = 연 55,100,880원; held `nhis_health_limit_body2026_26.response.gz`,
-- sha256 `ef5bec4478001d41fb25dbed3948d398a194f7e01fe7c4f4bf8acff0be679a5c`),
-- 장기요양 (노인장기요양보험법 §9①, 시행령 §4: 건강보험료 × 0.9448 % / 7.19 %).
-- Annual formula on wages (used when krMonthlyPay is not supplied):
def healthCapAnnual2026 : Int := 12 * 4591740
def health (w : Int) : Int := min (divR .down (3595 * pos w) 100000) healthCapAnnual2026
def ltc (w : Int) : Int := divR .down (9448 * health w) 71900

/-- 2026 최저 보수월액 (최저보수월액, 국민건강보험법 §69⑥, 시행령 §32·§33, 보건복지부고시 제2025-222호 제3조 제1호
    "1. 직장가입자의 보수월액보험료 : 20,160원", 시행 2026-01-01; held `sources/nhis_health_limit_body2026_26.response.gz`,
    raw_sha256 `ef5bec4478001d41fb25dbed3948d398a194f7e01fe7c4f4bf8acff0be679a5c`): 280,500 won/month. -/
def nhisMinMonthly : Int := 280500

/-- 2026 최고 보수월액 (국민건강보험법 §69⑥, 시행령 §32, 보건복지부고시 제2025-222호 제2조 제1호
    "1. 직장가입자의 보수월액보험료 : 9,183,480원", 시행 2026-01-01; `9,183,480 / 0.0719 = 127,725,730.18`;
    held `sources/nhis_health_limit_body2026_26.response.gz`,
    raw_sha256 `ef5bec4478001d41fb25dbed3948d398a194f7e01fe7c4f4bf8acff0be679a5c`): 127,725,730 won/month. -/
def nhisMaxMonthly : Int := 127725730

/-- Monthly 보수월액 basis: supplied `krMonthlyPay` clamped to [nhisMinMonthly, nhisMaxMonthly], or wages/12 (annual calculation). -/
def nhisBasis (g : CanonGlobal) (wages : Int) : Int :=
  let mp := TaxKernel.K.«krMonthlyPay».int g.raw
  if mp > 0 then min (max mp nhisMinMonthly) nhisMaxMonthly else pos wages / 12

/-- Monthly health premium (전액, 7.19 %, 국민건강보험법 시행령 §44①) half share truncated to 10 won. -/
def nhisMonthlyHealth (basis : Int) : Int := basis * 719 / 10000 / 2 / 10 * 10

/-- Monthly LTC premium (노인장기요양보험법 §9①, 시행령 §4: health premium × 0.9448 % / 7.19 %) truncated to 10 won. -/
def nhisMonthlyLtc (basis : Int) : Int := nhisMonthlyHealth basis * 9448 / 71900 / 10 * 10

/-- Annual employee (2100) or employer (2200) health premium from monthly basis × 12. -/
def nhisAnnualHealth (basis : Int) : Int := nhisMonthlyHealth basis * 12

/-- Annual employee (2100) or employer (2200) LTC premium from monthly basis × 12. -/
def nhisAnnualLtc (basis : Int) : Int := nhisMonthlyLtc basis * 12

/-- 2026 직장가입자 건강보험 and 장기요양보험 employee (2100) charges, using `krMonthlyPay` when supplied.
    국민건강보험법 §76①: employee half of the 직장가입자 보수월액 보험료.
    §69⑥, 시행령 §32·§33, 보건복지부고시 제2025-222호 제2조·제3조 (시행 2026-01-01): 하한 20,160원 (보수월액 280,500원),
    상한 9,183,480원 (보수월액 127,725,730원).
    시행령 §44①: 7.19 %; 노인장기요양보험법 §9①, 시행령 §4: 0.9448 % of pay (0.9448 / 7.19 of health premium), from 2026-01-01.
    Truncation: monthly premium truncated to nearest 10 won (국민건강보험법 §84).
    Emit named 2100 직장가입자 monthly-basis charges ONLY when `krMonthlyPay > 0` is supplied;
    on ordinary household inputs without `krMonthlyPay`, `pitLine26` (`KrTax26.social`) already computes and
    books employee 건강보험 + 장기요양보험 under OECD 2100 (국민건강보험법 §76①, 노인장기요양보험법 §9①),
    so omitting them here avoids double-counting 2100 on ordinary 2026 households. -/
def nhisEmployee : Family :=
  { name := "2100 건강보험·장기요양보험 (직장가입자 employee)", covers := [.sscEmployee],
    run := fun _ g _ => if g.entity == .company || TaxKernel.K.«krMonthlyPay».int g.raw <= 0 then [] else
      ((g.household.adults.zipIdx.filter fun (a, _) => a.wages > 0).map fun (a, k) =>
        let basis := nhisBasis g a.wages
        flatCharge .sscEmployee "건강보험 직장가입자 (employee 3.595 %)" (nhisAnnualHealth basis)
          (event := s!"adult {k + 1}") (level := .social) (bearer := .entity)
          (statute := "국민건강보험법 §76①, 시행령 §44① (7.19 % 2026, half each); §69⑥, 시행령 §32, 보건복지부고시 제2025-222호 제2·3조 (하한 20,160원 / 상한 9,183,480원, 보수월액 280,500–127,725,730원)"))
      ++ ((g.household.adults.zipIdx.filter fun (a, _) => a.wages > 0).map fun (a, k) =>
        let basis := nhisBasis g a.wages
        flatCharge .sscEmployee "장기요양보험 직장가입자 (employee 0.4724 %)" (nhisAnnualLtc basis)
          (event := s!"adult {k + 1}") (level := .social) (bearer := .entity)
          (statute := "노인장기요양보험법 §9①, 시행령 §4 (건강보험료 × 0.9448 % / 7.19 %, 2026, half each); 국민건강보험법 §69⑥, 보건복지부고시 제2025-222호 보수월액 280,500–127,725,730원")) }

/-- 2026 employer (2200) health and LTC charges. When `krMonthlyPay` is supplied, uses the monthly-basis
    formula clamped to [nhisMinMonthly, nhisMaxMonthly] (§69⑥, 시행령 §32, 보건복지부고시 제2025-222호).
    Falls back to annual-wages calculation otherwise. -/
def isWorkplaceHealth26 (g : CanonGlobal) (a : Adult) (k : Nat) : Bool :=
  let mp := TaxKernel.K.«krMonthlyPay».int g.raw
  if mp > 0 then a.wages > 0
  else
    let isOecd := g.household.str? "krConvention" == some "oecd"
    let optInt (j : Lean.Json) (key : String) : Option Int :=
      match j.getObjVal? key with | .ok (.num n) => some (numToInt n) | _ => none
    let rawA := (TaxKernel.K.«adults».arr g.household.raw).getD k Lean.Json.null
    let mh := match optInt rawA TaxKernel.K.«monthlyHours».name with
      | some h => some h
      | none => match optInt g.household.raw TaxKernel.K.«monthlyHours».name with | some h => some h | none => optInt g.raw TaxKernel.K.«monthlyHours».name
    a.wages > 0 && (isOecd || !KrTax.isPartTimeUnder60 2026 a.wages mh false)

def social : Family :=
  { name := "2200 employer social contributions", covers := [.sscEmployer],
    run := fun _ g _ => if g.entity == .company then [] else
      ((g.household.adults.zipIdx.filter fun (a, k) => isWorkplaceHealth26 g a k).map fun (a, k) =>
        let mp := TaxKernel.K.«krMonthlyPay».int g.raw
        let due := if mp > 0 then nhisAnnualHealth (nhisBasis g a.wages) else health a.wages
        flatCharge .sscEmployer "건강보험 (employer 3.595 %)" due
          (event := s!"adult {k + 1}") (level := .social) (bearer := .employer)
          (statute := "국민건강보험법 art. 76①; 시행령 제9조①·제44조① as amended 2025-12-23 (7.19 %, half each, 60시간 미만 제외); §69⑥, 시행령 §32, 보건복지부고시 제2025-222호 제2·3조 (보수월액 280,500–127,725,730원)"))
      ++ ((g.household.adults.zipIdx.filter fun (a, k) => isWorkplaceHealth26 g a k).map fun (a, k) =>
        let mp := TaxKernel.K.«krMonthlyPay».int g.raw
        let due := if mp > 0 then nhisAnnualLtc (nhisBasis g a.wages) else ltc a.wages
        flatCharge .sscEmployer "장기요양보험 (employer 0.4724 %)" due
          (event := s!"adult {k + 1}") (level := .social) (bearer := .employer)
          (statute := "노인장기요양보험법 art. 9①; 시행령 제4조 (건강보험료 × 0.9448 % / 7.19 %, 2026, half each); 국민건강보험법 §69⑥·시행령 §9①, 보건복지부고시 제2025-222호 보수월액 280,500–127,725,730원")) }

def families : List Family := [consumption]
def socialFamilies : List Family := [social]
def nhisEmployeeFamilies : List Family := [nhisEmployee]

def unsupported (args : List String) (g : CanonGlobal) : List String :=
  ((KrGlobal.Consumption.unsupported args g).filter fun s => !s.startsWith "담배")
  ++ (if g.entity != .company && g.household.adults.any (·.wages > 0) then
        ["2200 고용보험 (employer) and 국민연금 (employer): 2026 not modelled (grade C): the 2026 employment-insurance rates and the pension 기준소득월액 상한 from July 2026 were not read"] else [])

-- 50 m won: 건강보험 1 797 500 (2025 3.545 %: 1 772 500); 장기요양 236 200 (2025 0.4591 %: 229 550)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard health 50000000 == 1797500
#guard ltc 50000000 == 236200
#guard health 3000000000 == 55100880
#guard ltc 3000000000 == 7240516
#guard divR .down (3545 * 50000000) 100000 == 1772500

-- Monthly basis checks (2026 직장가입자):
-- 100,000 won/month → min=280500; health employee=10080/month=120960/year; ltc=1320/month=15840/year
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard nhisMonthlyHealth nhisMinMonthly == 10080
#guard nhisMonthlyLtc nhisMinMonthly == 1320
#guard nhisAnnualHealth nhisMinMonthly == 120960
#guard nhisAnnualLtc nhisMinMonthly == 15840
-- 400,000 won/month: health=14380/month=172560/year; ltc=1880/month=22560/year
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard nhisMonthlyHealth 400000 == 14380
#guard nhisMonthlyLtc 400000 == 1880
#guard nhisAnnualHealth 400000 == 172560
#guard nhisAnnualLtc 400000 == 22560
-- Upper limit check (2026 보건복지부고시 제2025-222호 제2조 제1호: 보수월액 상한 127,725,730원):
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard nhisMonthlyHealth nhisMaxMonthly == 4591730
#guard nhisMonthlyLtc nhisMaxMonthly == 603370
#guard nhisAnnualHealth nhisMaxMonthly == 55100760
#guard nhisAnnualLtc nhisMaxMonthly == 7240440

-- tobacco as in 2025: 1,007 won per 20 cigarettes + 43.99 % of it
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (tobacco [{ good := .cigarettes, amount := 4500, quantity := 20000 }]).map (·.due) == [1007, 442]
end KrGlobal.Y2026.Other
