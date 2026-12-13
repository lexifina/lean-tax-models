import CnGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead
import CnGlobal.ChargeIds

/-!
# China 2025 (Beijing): employer social insurance (2200)

The employer rates are supported by the official Beijing HRSS historical table: 养老缴费比例；2019.05-2019.06（单位缴纳）16%；失业缴费比例；2021.05-2021.06（单位缴纳）0.5%。 The merged rate cells extend through the 2026.07-2027.06 row, so these retained rates are in force in tax years 2025 and 2026. https://rsj.beijing.gov.cn/bm/ywml/202611/t20261106_4935571.html (published 2026-11-06; SHA-256 a68520f93208a11f6c7a432d1b8b66153a0761336f32890a2cecb389cb279c01). Beijing HRSS notices set the monthly base: 京人社发〔2024〕12号 一 says “自2024年7月起，本市2024年度企业职工基本养老保险、失业保险、工伤保险、职工基本医疗保险（含生育）月缴费基数上限确定为35283元，月缴费基数下限为6821元。” 京人社发〔2025〕11号 一 says “自2025年7月起，本市2025年度职工基本养老保险、失业保险、工伤保险、职工基本医疗保险（含生育）月缴费基数上限确定为35811元，月缴费基数下限为7162元。” Thus the 2024 limits apply January-June 2025 and the 2025 limits July-December 2025. The 2025 notice also applies retroactively from July, with differences settled by December.

Employer pension uses a positive declared prior-year monthly assessment when supplied (Beijing decree183 arts.12–13). Otherwise annual adult wages plus separately supplied annual employment bonuses remain the steady annual assessment-pay proxy, paid evenly across twelve months; the base is calculated separately for each six-month period. The base floor/cap is modelled for employer pension and unemployment. Medical and work-injury contributions, the employee relationship, and injury-industry classification are not modelled here; housing provident fund is not a tax. The amount source dates, URLs, fetched-page hashes, operative text, and condition mapping are recorded in `othertax/wo7/FIXES.md`.
-/

namespace CnGlobal.Social
open TaxKernel TaxKernel.Global

def inBeijing (g : CanonGlobal) : Bool :=
  -- 京人社发〔2024〕12号/〔2025〕11号/〔2026〕7号 item1: “本市”.
  -- Both year families require the stated municipality; missing locality is unresolved.
  TaxKernel.K.«region».str g.raw == "CN-BJ"

/-- 2025 annual base: six months at each cited floor and cap. -/
def base25 (w : Int) : Int :=
  if w ≤ 0 then 0 else
    let first := pos w / 2
    let second := pos w - first
    max (6 * 6821) (min first (6 * 35283)) + max (6 * 7162) (min second (6 * 35811))


/-- NBS Order 1 (1990), arts. 3, 4(3), 7: "工资总额" includes "奖金".
Beijing pension decree 183 arts. 12-13 uses assessed wages; this existing
annual current-remuneration proxy represents steady continuing employment.
The annualBonus field is additional employment remuneration, as in Cover.bonusCharges.
Official text and conditions: owners/CN/EMPLOYER_BONUS_REVIEW.md, both 2025/2026. -/
def employmentRemuneration (c : HouseholdLine) (w : Int) (k : Nat) : Int :=
  pos w + pos (intField ((TaxKernel.K.«adults».arr c.raw).getD k Lean.Json.null) "annualBonus")

/-- Beijing decree183 arts.12–13: "上一年度月平均工资" and
"企业以全部城镇职工缴费工资基数之和作为企业缴费工资基数".
Use the existing positive per-adult monthly assessment before municipal bounds;
otherwise preserve the current-pay proxy. Continuing full-year covered employment.
Both2025/2026 sources and conditions: owners/CN/EMPLOYER_ASSESSMENT_REVIEW.md. -/
def pensionRemuneration (c : HouseholdLine) (w : Int) (k : Nat) : Int :=
  let assessed := intField ((TaxKernel.K.«adults».arr c.raw).getD k Lean.Json.null) "cnSocialAssessmentMonthly"
  if assessed > 0 then 12 * assessed else employmentRemuneration c w k

def legacyFam0 : Family :=
  { name := "2200 employer social contributions", covers := [.sscEmployer],
    run := fun _ g _ => if g.entity == .company || !inBeijing g then [] else
      ((g.household.adults.zipIdx.filter fun (a, k) => pensionRemuneration g.household a.wages k > 0).map fun (a, k) =>
        charge .sscEmployer "基本养老保险 (employer 16 %)" (pensionRemuneration g.household a.wages k) base25 (fun b => divR .down (1600 * b) BP) (event := s!"adult {k + 1}") (level := .social) (bearer := .employer) (statute := "Beijing decree183 arts.12–13 (prior-year assessment); Social Insurance Law art.12; Beijing HRSS historical rates and bounds table 2026-11-06"))
      ++ ((g.household.adults.zipIdx.filter fun (a, k) => employmentRemuneration g.household a.wages k > 0).map fun (a, k) =>
        charge .sscEmployer "失业保险 (employer 0.5 %, Beijing)" (chargeId := some CnGlobal.ChargeIds.employer05Beijing) (employmentRemuneration g.household a.wages k) base25 (fun b => divR .down (50 * b) BP) (event := s!"adult {k + 1}") (level := .social) (bearer := .employer) (statute := "Social Insurance Law art. 44; Beijing HRSS historical rates table 2026-11-06")) }

/-- Guangdong2025 declared social-insurance profiles. Unemployment uses a final
aggregate assessment base under clause1 of 粤人社规〔2024〕16号 (0.8% employer).
https://hrss.gd.gov.cn/zwgk/xxgkml/bmwj/gfxwj/content/post_4484564.html
Voluntary own-account pension:2021Measures arts2-7,9,15 (20%; chosenlocalbase;
registeredqualifiedperson without simultaneous employee insurance).
https://hrss.gd.gov.cn/zwgk/xxgkml/bmwj/gfxwj/content/post_3278737.html
2024notice33 governsJan-Jun2025;2025notice32 governsJul-Dec2025.
https://hrss.gd.gov.cn/zwgk/xxgkml/bmwj/qtwj/shbz/content/post_4615604.html
https://hrss.gd.gov.cn/zwgk/xxgkml/bmwj/qtwj/shbz/content/post_4789618.html
Monthlysettlement rounding is not established; output is wholeannualCNY. -/
def gdUnemployment (g : CanonGlobal) : Bool :=
  g.year == 2025 &&
    ((g.raw.getObjValAs? Int "cnGdUnemploymentAnnualAssessmentBase").toOption.isSome)

def gdSelfPension (g : CanonGlobal) : List Charge := Id.run do
  if g.year != 2025 || g.entity == .company || g.household.adults.length != 1 then return []
  if !(g.raw.getObjValAs? Bool "cnGdSelfPensionEnrolled").toOption.getD false then return []
  let region := (g.raw.getObjValAs? String "cnGdSelfPensionRegion").toOption.getD ""
  if !(["guangzhou", "zhuhaiFoshanDongguanZhongshan", "otherGuangdong"].contains region) then return []
  let months1 := (g.raw.getObjValAs? Nat "cnGdSelfPensionMonthsFirstHalf").toOption.getD 6
  let months2 := (g.raw.getObjValAs? Nat "cnGdSelfPensionMonthsSecondHalf").toOption.getD 6
  if months1 > 6 || months2 > 6 then return []
  let low1 : Int := if region == "guangzhou" then 5500 else if region == "zhuhaiFoshanDongguanZhongshan" then 4767 else 4492
  let low2 : Int := if region == "guangzhou" then 5510 else 4775
  let choice := (g.raw.getObjValAs? String "cnGdSelfPensionBaseChoice").toOption.getD "minimum"
  -- "fixed<N>" selects any whole-CNY monthly base within the applicable bounds.
  let fixed : Int := if choice.startsWith "fixed" then
    (String.ofList (choice.toList.drop 5)).toInt?.getD 0 else 0
  if choice != "minimum" && choice != "maximum" && fixed == 0 then return []
  let b1 := if choice == "minimum" then low1 else if choice == "maximum" then 27501 else fixed
  let b2 := if choice == "minimum" then low2 else if choice == "maximum" then 27549 else fixed
  if (months1 > 0 && (b1 < low1 || b1 > 27501)) ||
     (months2 > 0 && (b2 < low2 || b2 > 27549)) then return []
  let base := b1 * Int.ofNat months1 + b2 * Int.ofNat months2
  return [charge .sscSelf "Guangdong voluntary pension (own-account)" base id
    (fun b => divR .down b 5) (event := "adult 1") (level := .social) (bearer := .entity)
    (statute := "Guangdong2021Measuresarts2-7,9,15;2024notice33and2025notice32:20%,chosenregionalmonthlybaseanddeclaredinsuredmonths;no simultaneousemployeeinsurance")]

def fam0 : Family :=
  { legacyFam0 with covers := [.sscEmployer, .sscSelf], run := fun args g ts =>
      let oldCharges := legacyFam0.run args g ts
      let employer := if gdUnemployment g then
        oldCharges.filter (fun c => !([CnGlobal.ChargeIds.GuangdongEmployer08, CnGlobal.ChargeIds.employer05Beijing].any c.isId)) ++
          [charge .sscEmployer "失业保险 (Guangdong employer 0.8%)" (chargeId := some CnGlobal.ChargeIds.GuangdongEmployer08)
            (pos ((g.raw.getObjValAs? Int "cnGdUnemploymentAnnualAssessmentBase").toOption.getD 0)) id
            (fun b => divR .down (80 * b) BP)
            (event := "declared insured workforce") (level := .social)
            (bearer := if g.entity == .company then .entity else .employer)
            (statute := "粤人社规〔2024〕16号clause1:0.8%employerthrough2025-12-31;finalaggregateassessmentbase supplied")]
        else oldCharges
      employer ++ gdSelfPension g }

def families : List Family := [fam0]

def absent : List Absent :=
  [{ oecd := .payroll, why := "No payroll tax in China (registry: not levied; 社会保险 contributions are 2200); grade B" }]

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  (if inBeijing g && g.household.adults.zipIdx.any (fun (a, k) => pensionRemuneration g.household a.wages k > 0) then
    ["Beijing employer pension uses a positive declared prior-year monthly assessment; absent that, regular wages plus annual bonus remain the steady assessment proxy. Continuing full-year covered employment is assumed; new hires, interrupted coverage and special assessments are not reconstructed. Employer unemployment retains its current-remuneration proxy (decree183 arts12–13; NBS Order1 arts3,4,7)."] else []) ++
  (if g.household.adults.zipIdx.any (fun (a, k) => employmentRemuneration g.household a.wages k > 0) then ["medical and work-injury contributions, including injury-industry classification, are not modelled; housing provident fund is not a tax"] else [])
  ++ (if gdUnemployment g then ["Guangdong unemployment2025: finalaggregatebase, eligibility, wagecomponents,localfloors/caps andperiods supplied. Beijing employer components require region CN-BJ; company pension/medical/injury remain unrepresented by this profile."] else [])
  ++ (if g.year == 2025 && (g.raw.getObjValAs? Bool "cnGdSelfPensionEnrolled").toOption.getD false then
    ["Guangdong voluntary own-account pension: one caller-qualified registeredperson under2021Measuresarts2-5, no simultaneousemployeeinsurance. Region groups and1..6months perhalfyear, chosenminimum/maximum/fixedbase; eligibility not inferred from age or income. Invalidprofile produces no selfcharge. Monthlypaymentrounding anddeductioncoordination unresolved; legacyPITcontributioninputs unchanged."] else [])
  ++ (if g.entity != .company && g.household.adults.zipIdx.any (fun (a, k) => employmentRemuneration g.household a.wages k > 0) && TaxKernel.K.«region».str g.raw == ""
      then ["2200 grade C: region is absent or invalid; Beijing employer pension and unemployment amounts are not computed"] else [])
  ++ (if g.household.adults.zipIdx.any (fun (a, k) => employmentRemuneration g.household a.wages k > 0) && TaxKernel.K.«region».str g.raw != "" && TaxKernel.K.«region».str g.raw != "CN-BJ"
      then ["2200 Beijing employer contribution parameters are not modelled for the supplied municipality (grade C)"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard base25 60000 == 83898
#guard base25 1000000 == 426564
#guard (fam0.run [] { id := "t", raw := Lean.Json.mkObj [("region", Lean.Json.str "CN-BJ")], household := { id := "t", adults := [{ wages := 100000 }] } } []).map (·.due) == [16000, 500]

end CnGlobal.Social
