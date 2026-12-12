import JpTax.Social
import TaxKernel.Global
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
Ordinarily insured employees: constant monthly R7 premiums from March2025, no bonuses.
Health Insurance Act arts.40,160,161,167; Employees Pension Act arts.20,81,82;
Cabinet Order2020No246 art.1; Long-term Care Insurance Act art.9.
https://laws.e-gov.go.jp/law/211AC0000000070
https://laws.e-gov.go.jp/law/329AC0000000115
https://laws.e-gov.go.jp/law/502CO0000000246
https://laws.e-gov.go.jp/law/409AC0000000123
General rates read from official R7 table17, separately from premium answer rows:
https://www.kyoukaikenpo.or.jp/about/business/insurance_rate/001/
Care rate1.59% (ages40 through64), official effective March2025 publication:
https://www.kyoukaikenpo.or.jp/about/business/insurance_rate/002
Payroll withholding uses the official premium-table note:50sen orless down.
https://www.kyoukaikenpo.or.jp/assets/01hokkaido_7.pdf
The employer charge reports the annualised statutory share to whole-yen precision,
not an insurer invoice. The coverage note preserves any fractional assessment. No inferred rate
from authority premium amounts is used. PIT retains its calendar-year computation;
its legacy health/pension summary is replaced by these explicit charges only
when the monthly-period input contract is supplied. Employment remains legacy.
-/
namespace JpGlobal.R7Social
open TaxKernel TaxKernel.Global Lean

def enabled (j : Json) : Bool :=
  TaxKernel.K.«jpContributionBasis».str j == "monthly2025March" &&
  TaxKernel.K.«year».int j == 2025 && ((j.getObjValAs? Nat "jpPrefectureIndex").toOption.any (· < 47))

def generalRates : List Int := [1031, 985, 962, 1011, 1001, 975, 962, 967, 982, 977, 976, 979, 991, 992, 955, 965, 988, 994, 989, 969, 993, 980, 1003, 999, 997, 1003, 1024, 1016, 1002, 1019, 993, 994, 1017, 997, 1036, 1047, 1021, 1018, 1013, 1031, 1078, 1041, 1012, 1025, 1009, 1031, 944]

def rate (g : CanonGlobal) (age : Int) : Int :=
  generalRates.getD (TaxKernel.K.«jpPrefectureIndex».nat g.raw) 0 +
    (if age >= 40 && age < 65 then 159 else 0)

def monthlyWithheld (standard bp : Int) : Int :=
  divR .down (standard * bp + 9999) 20000

private def coveredAdults (g : CanonGlobal) :=
  g.household.adults.zipIdx.filter fun (adult, _) => adult.wages > 0 && adult.age < 70

def charges (g : CanonGlobal) : List Charge :=
  (coveredAdults g).flatMap fun (a, k) =>
    let hb := 12 * JpTax.kenpoStd a.wages
    let pb := 12 * JpTax.kouseiStd a.wages
    let bp := rate g a.age
    [charge .sscEmployee "健康保険料 (R7 prefecture, employee; care ages40-64)" a.wages
       (fun _ => hb) (fun b => 12 * monthlyWithheld (b / 12) bp)
       (event := s!"adult {k+1}") (level := .social) (bearer := .entity)
       (statute := "健康保険法 arts.40,160,161,167; 協会けんぽR7 table17; care法art.9; payroll rounding table note1"),
     charge .sscEmployee "厚生年金保険料 (R7 employee, half18.3%)" a.wages
       (fun _ => pb) (fun b => 12 * monthlyWithheld (b / 12) 1830)
       (event := s!"adult {k+1}") (level := .social) (bearer := .entity)
       (statute := "厚生年金保険法 arts.20,81,82; 令和2年政令246号art.1"),
     charge .sscEmployer "厚生年金保険料 (R7 employer, half18.3%)" a.wages
       (fun _ => pb) (fun b => divR .down (b * 1830) 20000)
       (event := s!"adult {k+1}") (level := .social) (bearer := .employer)
       (statute := "厚生年金保険法 arts.20,81,82; 令和2年政令246号art.1"),
     -- 健康保険法161条1項「それぞれ保険料額の二分の一」; whole-yen reporting, not monthly invoice rounding.
     charge .sscEmployer "健康保険料 (R7 prefecture, employer; annualised assessment, not invoice; care ages40-64)" a.wages
       (fun _ => hb) (fun b => divR .halfUp (b * bp) 20000)
       (event := s!"adult {k+1}") (level := .social) (bearer := .employer)
       (statute := "健康保険法 arts.40,160,161(1); 協会けんぽR7 table17; care法art.9")]

def unsupported (g : CanonGlobal) : List String :=
  ((coveredAdults g).filterMap fun (adult, index) =>
    let numerator := 12 * JpTax.kenpoStd adult.wages * rate g adult.age
    if numerator % 20000 == 0 then none else
      -- 健康保険法161条1項「それぞれ保険料額の二分の一」: n / 20000 = (5n) / 10^5 exactly.
      let assessedYen : JsonNumber := ⟨numerator * 5, 5⟩
      some s!"2200 健康保険料: adult {index + 1}; exact annualised employer half {assessedYen} JPY; reported to whole yen, not an invoice amount")
  ++ ["R7 monthly-period assessment: ordinary insured status and constant pay, no bonuses; annualised12. PIT and employment retain calendar-year treatment. Employer invoice aggregate rounding and special payroll agreements require separate facts."]
end JpGlobal.R7Social
