import VnGlobal.Model
import TaxKernel.Keys
import TaxKernel.KeyRead

/-! # Viet Nam 2026: employer social, health and unemployment insurance (2200). Builder 3, sixth session.
Research D2 (`y2026/research/vn.json` entry 10, B): BHXH + BHYT (employer 17.5 % + 3 %) on wages capped at 20 x lương cơ
sở: 2,340,000 to 30.6.2026 and 2,530,000 from 1.7.2026 (Nghị định 161/2026 art. 3 (2)), i.e. 46.8 m then 50.6 m a month;
BHTN (employer 1 %) uses a declared applicable monthly ceiling, defaulting to 20 x the region I minimum wage, 5,310,000 from 1.1.2026 (106.2 m a month; the 2025 model
took the BHXH cap for BHTN). Annual wages are spread evenly: six months under each BHXH cap. -/

namespace VnGlobal.Y2026
open TaxKernel TaxKernel.Global

def siBase26 (w : Int) : Int :=
  perPeriod 6 (fun m => min (pos m) 46800000) (half1 w) + perPeriod 6 (fun m => min (pos m) 50600000) (half2 w)
def uiBase26 (w : Int) : Int := perPeriod 12 (fun m => min (pos m) 106200000) w

/-- EmploymentLaw74/2025 art34(2): highest “20 lần mức lương tối thiểu tháng theo vùng”.
Decree374/2025 art4(2): “Người sử dụng lao động đóng bằng 1% quỹ tiền lương tháng”;
art45(1): effective1January2026. Signed31December2025, held official PDF:
https://congbaocdn.chinhphu.vn/180507251028987904/2026/1/27/374signed-1769487531624346303243.pdf
SHA256fed2ca11e854adff27fead115b1889d8d7168032f7fbe665731b4f03d0d73c64.
A household's supplied final ceiling takes priority over the global default. -/
def uiBaseWith26 (g : CanonGlobal) (w : Int) : Int :=
  match explicitUiCapMonthly g with
  | some cap => perPeriod 12 (fun m => min (pos m) cap) w
  | none => uiBase26 w

/-- A confirmed 2026 disability cohort outside the exact full-year uniform-pay
profile cannot be assigned an annual employer amount from this aggregate input.
The statutory reduction can span only the first twelve months after hire. -/
def confirmedDisabledCohortOutsideProfile26 (g : CanonGlobal) : Bool :=
  let n := g.company.employees
  let count := (g.raw.getObjValAs? Nat "vnUiDisabledNewHireCount").toOption.getD 0
  g.year == 2026 && g.entity == .company && g.company.payroll > 0 && n > 0 &&
    count > 0 &&
    TaxKernel.K.«vnUiDisabledStatutoryStatusConfirmed».bool g.raw &&
    TaxKernel.K.«vnUiDisabledRegistered».bool g.raw &&
    TaxKernel.K.«vnUiDisabledCertificatesSubmitted».bool g.raw &&
    (count > n || g.company.payroll % (n : Int) != 0 ||
      TaxKernel.K.«vnUiDisabledHireDate».str g.raw != "2026-01-01")

/-- The regional profile declares ordinary Vietnamese employees under employer-set
salaries, insured for all twelve months, with assessable pay spread evenly. A company
declares a uniform workforce (integer remainder salaries differ by at most one dong).
The region is the final workplace classification under Decree 293/2025 art.3(2)-(3).
Transitional wage protection under art.5(5) is part of supplied assessable pay. Partial months,
salary floors and special personnel are outside this profile. Decree374/2025
art.5 is represented for declared full-year uniform-pay company cohorts hired
1January2026; partial-year/unequal-pay cohorts remain outside this profile. An injury-rate approval must
remain valid for the full year. -/
def ordinaryAssessment26 (g : CanonGlobal) : Bool :=
  let region := (g.raw.getObjValAs? Nat "vnEmployerRegion").toOption.getD 0
  g.year == 2026 && region >= 1 && region <= 4 &&
    !confirmedDisabledCohortOutsideProfile26 g &&
    (g.entity != .company || (g.raw.getObjValAs? Bool "vnEmployerOrdinaryInsured").toOption.getD true)

/-- Decree 293/2025 art.3(1): "Mức lương tối thiểu tháng ... Vùng I 5.310.000;
Vùng II 4.730.000; Vùng III 4.140.000; Vùng IV 3.700.000" (dong/month).
Art.5(1): "có hiệu lực thi hành từ ngày 01 tháng 01 năm 2026".
https://congbao.chinhphu.vn/van-ban/nghi-dinh-so-293-2025-nd-cp-46568.htm -/
def regionalMinimum26 (g : CanonGlobal) : Int :=
  match (g.raw.getObjValAs? Nat "vnEmployerRegion").toOption.getD 0 with
  | 1 => 5310000
  | 2 => 4730000
  | 3 => 4140000
  | _ => 3700000

/-- Decree374/2025 art.5(1)-(2), effective1January2026 under art.45(1):
employer UI is reduced from1% to0% for newly hired certified disabled workers,
registered with the social-insurance authority with disability certificates,
for at most their first12months. This full-year uniform-pay company profile
accepts only a cohort hired1January2026; count identifies only eligible workers.
Partial-year or unequal-pay cohorts require a separate payroll assessment. -/
def disabledUiBase26 (g : CanonGlobal) (w : Int) (n : Nat) : Int :=
  let count := (g.raw.getObjValAs? Nat "vnUiDisabledNewHireCount").toOption.getD 0
  if g.year != 2026 || g.entity != .company || n == 0 || count == 0 || count > n ||
      w % (n : Int) != 0 ||
      TaxKernel.K.«vnUiDisabledHireDate».str g.raw != "2026-01-01" ||
      !TaxKernel.K.«vnUiDisabledStatutoryStatusConfirmed».bool g.raw ||
      !TaxKernel.K.«vnUiDisabledRegistered».bool g.raw ||
      !TaxKernel.K.«vnUiDisabledCertificatesSubmitted».bool g.raw then 0 else
    (count : Int) * min (pos w / (n : Int)) (240 * regionalMinimum26 g)

/-- Law 74/2025 art.34(2): "cao nhất bằng 20 lần mức lương tối thiểu tháng
theo vùng"; Decree 374/2025 art.4(2): employer "đóng bằng 1% quỹ tiền lương tháng".
SI/HI uses the two reference levels already in siBase26, verified in Decree
73/2024 art.3(2) and Decree 161/2026 arts.3(2),6(1)-(2). -/
def ordinaryCharges26 (g : CanonGlobal) (w : Int) (n : Nat)
    (event : String) (bearer : Bearer) (pensionAllYear : Bool := false) : List Charge :=
  if n == 0 || w <= 0 then [] else
  let accident : Int := if (g.raw.getObjValAs? Bool "vnInjuryReducedApproved").toOption.getD false then 30 else 50
  let q := pos w / (n : Int)
  let r := pos w % (n : Int)
  let assessed := fun (base : Int → Int) => ((n : Int) - r) * base q + r * base (q + 1)
  let si := assessed siBase26
  -- Law41/2024 arts2(7)(a),139(1)(b); Law84/2015 art43(1).
  let insuredSi := if pensionAllYear then 0 else si
  -- Law51/2024 art1(11), HealthLaw13(5)(d): SIF pension coverage has priority.
  let insuredHi := if pensionAllYear then 0 else si
  -- Law74/2025 art34(2): "20 lần mức lương tối thiểu tháng theo vùng";
  -- use the household's supplied final ceiling consistently with employee UI.
  let uiCap := if g.entity == .company then 240 * regionalMinimum26 g
    else 12 * ((explicitUiCapMonthly g).getD (20 * regionalMinimum26 g))
  let ui := assessed (fun salary => min (pos salary) uiCap)
  let disabilityBase := disabledUiBase26 g w n
  let payableUi := if pensionAllYear then 0 else pos (ui - disabilityBase)
  let parts : List (String × Int × Int × String) :=
    [("BHXH sickness and maternity (employer)", 300, insuredSi,
      "Law41/2024 arts31(1)(dd),34(1)(a),141(13); Decree73/2024 art3(2); Decree161/2026 arts3(2),6"),
     ("BHXH retirement and survivorship (employer)", 1400, insuredSi,
      "Law41/2024 arts31(1)(dd),34(1)(b),141(13); Decree73/2024 art3(2); Decree161/2026 arts3(2),6"),
     ("BHXH occupational injury and disease (employer)", accident, insuredSi,
      "Law84/2015 art44; Decree58/2020 arts4,5,8,9; 2026 reference levels under Decrees73/2024 and161/2026"),
     ("BHYT health insurance (employer)", 300, insuredHi,
      "Decree188/2025 art6(1)(a): 4.5percent, employer two-thirds, compulsory social-insurance salary"),
     ("BHTN unemployment insurance (employer)", 100, payableUi,
      "EmploymentLaw74/2025 arts31,33,34(2),54; Decree374/2025 art4(2); Decree293/2025 arts3,5; ordinary full-year profile" ++
        (if disabilityBase > 0 then "; Decree374/2025 arts5(1)-(2),45(1): certified registered disabled new-hire cohort1January2026, first12months employerUI0%; ordinaryUI1% retained on other workers" else ""))]
  parts.map fun (nm, rate, base, citation) =>
    let citation := citation ++ (if pensionAllYear then
      if nm == "BHYT health insurance (employer)" then
        "; Law51/2024 art1(11), HealthLaw13(5)(d), effective1July2025: declared SIF old-age pension gives Fund coverage priority throughout2026; payroll HI excluded"
      else "; declared SIF old-age pension all year: Law41/2024 arts2(7)(a),139(1)(b), Law84/2015 art43(1), EmploymentLaw74/2025 art31(2); participation excluded"
      else "")
    charge .sscEmployer nm w (fun _ => base) (fun b => divR .down (rate * b) BP)
      (event := event) (level := .social) (bearer := bearer) (statute := citation)

def socialF26 : Family :=
  { name := "2200 employer social contributions", covers := [.sscEmployer],
     run := fun _ g _ =>
       if ordinaryAssessment26 g then
         if g.entity == .company then
           ordinaryCharges26 g g.company.payroll g.company.employees "company workforce" .entity
         else
           (g.household.adults.zipIdx.filter fun (a, _) => a.wages > 0).flatMap fun (a, k) =>
             ordinaryCharges26 g a.wages 1 s!"adult {k + 1}" .employer (VnTax.statutoryOldAgePensionAllYear g.household k)
       else if g.entity == .company then [] else
       ((g.household.adults.zipIdx.filter fun (a, _) => a.wages > 0).flatMap fun (a, k) =>
         if VnTax.statutoryOldAgePensionAllYear g.household k then
           -- Law51/2024 art1(11), HealthLaw13(5)(d): full-year SIF priority in2026.
           []
         else
           [charge .sscEmployer "BHXH + BHYT (employer 20.5 %)" a.wages siBase26 (fun b => divR .down (2050 * b) BP) (event := s!"adult {k + 1}") (level := .social) (bearer := .employer) (statute := "Luật BHXH 41/2024 art. 33-34 (17.5 %), Luật BHYT (3 %): wages up to 20 x lương cơ sở, 2,340,000 to 30.6.2026 and 2,530,000 from 1.7.2026 (Nghị định 161/2026 art. 3 (2)); research D2, B"),
          charge .sscEmployer "BHTN (employer 1 %)" a.wages (uiBaseWith26 g) (fun b => divR .down (100 * b) BP) (event := s!"adult {k + 1}") (level := .social) (bearer := .employer) (statute := "EmploymentLaw74/2025 arts34(2),54; Decree374/2025 arts4(2),45; Decree293/2025 arts3,5: declared applicable monthly ceiling; RegionI default")]) }

def socialFamilies26 : List Family := [socialF26]

def hh (w : Int) : CanonGlobal := { id := "t", household := { id := "t", adults := [{ wages := w }] } }
-- below every cap: 20.5 % + 1 % of 100 m, as the 2025 family's 21.5 %
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (socialF26.run [] (hh 100000000) []).map (·.due) == [20500000, 1000000]
#guard ((VnGlobal.Social.fam0).run [] (hh 100000000) []).map (·.due) == [20500000, 1000000]
-- 1 200 m (100 m a month): BHXH base 6 x 46.8 m + 6 x 50.6 m = 584.4 m -> 119,802,000; BHTN 12 x 100 m -> 12 m;
-- 2025: Employment Law38/2013 arts57(1)(b),58(2), Decree74/2024 art3: separate UI base, 11,904,000.
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (socialF26.run [] (hh 1200000000) []).map (·.due) == [119802000, 12000000]
#guard ((VnGlobal.Social.fam0).run [] (hh 1200000000) []).map (·.due) == [115128000, 11904000]
-- BHTN cap: 1 500 m (125 m a month) -> 12 x 106.2 m x 1 % = 12,744,000
#guard (socialF26.run [] (hh 1500000000) []).map (·.due) == [119802000, 12744000]
-- Pensioner with wages: 2025 employer H1 HI only (1,012,500), 2026 employer SSC = 0
private def hhPen (y : Nat) (w p : Int) : CanonGlobal :=
  { id := "tp", year := y, household := { id := "tp", year := y, adults := [{ age := 40, wages := w, pension := p }] } }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((VnGlobal.Social.fam0).run [] (hhPen 2025 67500000 202500000) []).map (·.due) == [1012500]
#guard (socialF26.run [] (hhPen 2026 67500000 202500000) []).map (·.due) == []

end VnGlobal.Y2026
