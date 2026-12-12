import VnGlobal.Pit

/-!
# Viet Nam 2025: employer social, health and unemployment insurance (2200)
(B.) Luật BHXH 41/2024 (from 2025-07-01) art. 33-34: employer 17.5 %; Luật BHYT: 3 %; Luật Việc làm: 1 %; base capped at 20 ×
the reference level (2,340,000: 46.8 m a month, 561.6 m a year; the unemployment cap is 20 × the regional minimum wage, taken
separately here). Household inputs without a declared region use Region I, with vnUiBaseCapMonthly available for another applicable ceiling. Trade union fee 2 % (Law 50/2024) is not a tax (paid to the union).
Gap-closing session: 3000 is a cited absence and the trade union fee is out of scope. Luật Công đoàn 50/2024/QH15 (read in
lexifina/vietnam-law `luat/2024/50-2024-qh15`, official source vbpl.vn; in force 1 July 2025, art. 37, replacing Law
12/2012/QH13) art. 29 (1) (b): kinh phí công đoàn, 2 % of the wage fund on which social insurance is paid, is one of "the
financial sources of the trade union" (nguồn tài chính công đoàn). A levy paid to a trade union is excluded from taxes even
where it is compulsory (OECD Interpretative Guide §6); Law 12/2012 (to 30 June 2025, not read here) had the same 2 %. No
payroll tax (3000) is levied.
-/

namespace VnGlobal.Social
open TaxKernel TaxKernel.Global

/-- A region from 1 to 4 declares ordinary Vietnamese employees insured for
all twelve months of 2025, with the supplied salary being the assessable salary.
Company wages use employer-set salaries (Employment Law38/2013 art58(2));
household wages use that regional default unless the final applicable UI ceiling
is supplied, including insured state-set pay under art58(1).
The regional classification and any approved reduced accident rate are final
facts, uniform across the workforce. Partial periods and salary floors are not
resolved by this profile. -/
def ordinaryAssessment2025 (g : CanonGlobal) : Bool :=
  let region := (g.raw.getObjValAs? Nat "vnEmployerRegion").toOption.getD 0
  g.year == 2025 && region >= 1 && region <= 4 &&
    (g.entity != .company || (g.raw.getObjValAs? Bool "vnEmployerOrdinaryInsured").toOption.getD true)

/-- Decree 74/2024 art.3(1), effective 1 July 2024 under art.5:
https://vanban.chinhphu.vn/?pageid=27160&docid=210536 .
Employment Law 38/2013 arts.57(1)(b),58(2) uses twenty regional minimum wages
for unemployment insurance; it does not use the social-insurance ceiling. -/
def regionalMinimum2025 (g : CanonGlobal) : Int :=
  match (g.raw.getObjValAs? Nat "vnEmployerRegion").toOption.getD 0 with
  | 1 => 4960000
  | 2 => 4410000
  | 3 => 3860000
  | _ => 3450000

/-- Social Insurance Law 58/2014 arts.86,89; Law 41/2024 arts.31,34,141(13).
Decree 73/2024 art.3(2) sets the basic/reference salary at VND 2,340,000.
Accident insurance: Decree 58/2020 arts.4,5,8,9, 0.5% normally or 0.3%
under a valid approval. Health: Law art.13/14, Law 51/2024 art.1(11)-(12),
Decrees 146/2018 art.7 and 188/2025 art.6(1)(a), 4.5% split two-thirds/one-third.
https://vss.gov.vn/english/legal/Pages/default.aspx?ItemID=3571
https://datafiles.chinhphu.vn/cpp/files/vbpq/2020/05/58.signed.pdf
https://vanban.chinhphu.vn/?pageid=27160&docid=210537
https://vanban.chinhphu.vn/?pageid=27160&docid=214515
https://vanban.chinhphu.vn/?pageid=27160&docid=212479 -/
def ordinaryCharges2025 (g : CanonGlobal) (w : Int) (n : Nat)
    (event : String) (bearer : Bearer) (pensionAllYear : Bool := false) : List Charge :=
  if n == 0 || w <= 0 then [] else
  -- Law84/2015 art43(1), as amended by Law41/2024 art139(1)(b):
  -- occupational insurance requires compulsory SI participation.
  let siCap : Int := if pensionAllYear then 0 else 561600000
  let accident : Int := if (g.raw.getObjValAs? Bool "vnInjuryReducedApproved").toOption.getD false then 30 else 50
  -- EmploymentLaw38/2013 arts58(1)-(2): "hai mươi tháng lương cơ sở" or
  -- "hai mươi tháng lương tối thiểu vùng"; a household supplies its final applicable ceiling.
  let uiCap := if pensionAllYear then 0 else if g.entity == .company then 240 * regionalMinimum2025 g
    else 12 * ((explicitUiCapMonthly g).getD (20 * regionalMinimum2025 g))
  let parts : List (String × Int × Int × String) :=
    [("BHXH sickness and maternity (employer)", 300, siCap,
      "Law58/2014 art86(1)(a); Law41/2024 art34(1)(a)"),
     ("BHXH retirement and survivorship (employer)", 1400, siCap,
      "Law58/2014 art86(1)(c); Law41/2024 art34(1)(b)"),
     ("BHXH occupational injury and disease (employer)", accident, siCap,
      "Law84/2015 art44; Decree58/2020 arts4,5,8,9"),
     ("BHYT health insurance (employer)", 300, 561600000,
      "HealthInsuranceLaw arts13,14; Decree146/2018 art7; Decree188/2025 art6(1)(a)"),
     ("BHTN unemployment insurance (employer)", 100, uiCap,
      "EmploymentLaw38/2013 arts57(1)(b),58(1)-(2); Decree74/2024 art3: final household UI ceiling or regional employer-set default")]
  let q := pos w / (n : Int)
  let r := pos w % (n : Int)
  parts.map fun (nm, rate, cap, citation) =>
    let citation := citation ++ (if pensionAllYear then
      if nm == "BHYT health insurance (employer)" then
        "; declared SIF old-age pension: ordinary payroll HI January-June2025 under Law46/2014 art1(6)-(7), HealthLaw13(2); Law51/2024 art1(11), HealthLaw13(5)(d), effective1July2025 gives Fund coverage priority"
      else "; declared SIF old-age pension all year: Law58/2014 art123(9), Law41/2024 arts2(7)(a),139(1)(b), Law84/2015 art43(1), EmploymentLaw38/2013 art43(2); participation excluded"
      else "")
    charge .sscEmployer nm w
      (fun _ =>
        let b := ((n : Int) - r) * min q cap + r * min (q + 1) cap
        -- Law51/2024 art1(11), HealthLaw13(5)(d): Fund priority from1July2025.
        if pensionAllYear && nm == "BHYT health insurance (employer)" then VnTax.firstHalfWages b else b)
      (fun b => divR .down (rate * b) BP)
      (event := event) (level := .social) (bearer := bearer) (statute := citation)

def fam0 : Family :=
  { name := "2200 employer social contributions", covers := [.sscEmployer],
    run := fun _ g _ =>
      if ordinaryAssessment2025 g then
        if g.entity == .company then
          ordinaryCharges2025 g g.company.payroll g.company.employees "company workforce" .entity
        else
          (g.household.adults.zipIdx.filter fun (a, _) => a.wages > 0).flatMap fun (a, k) =>
            ordinaryCharges2025 g a.wages 1 s!"adult {k + 1}" .employer (VnTax.statutoryOldAgePensionAllYear g.household k)
      else if g.entity == .company then [] else
      ((g.household.adults.zipIdx.filter fun (a, _) => a.wages > 0).flatMap fun (a, k) =>
        if VnTax.statutoryOldAgePensionAllYear g.household k then
          -- Law51/2024 art1(11), HealthLaw13(5)(d): payroll HI throughJune2025 only.
          [charge .sscEmployer "BHYT health insurance (employer)" a.wages (fun w => VnTax.firstHalfWages (min (pos w) 561600000))
            (fun b => divR .down (300 * b) BP) (event := s!"adult {k + 1}") (level := .social) (bearer := .employer)
            (statute := "Ordinary payroll HI January-June2025 under Law46/2014 art1(6)-(7), HealthLaw13(1)(a),13(2), Decree146art7; Law51/2024 art1(11), HealthLaw13(5)(d), effective1July2025 gives SIF coverage priority. SI/occupational excluded by Law58art123(9), Law41arts2(7)(a),139(1)(b), Law84art43(1); UI excluded by EmploymentLaw38art43(2)")]
        else
          [charge .sscEmployer "BHXH + BHYT (employer 20.5 %)" a.wages (fun w => min (pos w) 561600000) (fun b => divR .down (2050 * b) BP) (event := s!"adult {k + 1}") (level := .social) (bearer := .employer) (statute := "Luật BHXH 41/2024 art. 34; Luật BHYT art. 13"),
         -- Employment Law38/2013 arts57(1)(b),58(2): employer 1%, cap20 regional minimum wages.
         charge .sscEmployer "BHTN unemployment insurance (employer)" a.wages
           (fun w => perPeriod 12 (fun m => min (pos m) ((explicitUiCapMonthly g).getD VnTax.uiCapRegionI)) w)
           (fun b => divR .down (100 * b) BP) (event := s!"adult {k + 1}") (level := .social) (bearer := .employer)
           (statute := "EmploymentLaw38/2013 arts57(1)(b),58(1)-(2); Decree74/2024 art3(1): declared applicable monthly ceiling; RegionI default")]) }

def families : List Family := [fam0]

def absent : List Absent :=
  [{ oecd := .payroll, why := "No payroll tax (3000) in Viet Nam. The trade union fee (kinh phí công đoàn, 2 % of the social-insurance wage fund; Luật Công đoàn 50/2024/QH15 art. 29 (1) (b), read in lexifina/vietnam-law) is a financial source of the trade union, not general government: not a tax (OECD Interpretative Guide §6); grade B" }]

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  if g.entity != .company && (g.household.adults.zipIdx).any (fun ai => VnTax.statutoryOldAgePensionAllYear g.household ai.2) then
    [if g.year == 2026 then
      "Declared full-year SIF old-age pension excludes employer SI, occupational and UI participation; HealthLaw13(5)(d) gives Fund coverage priority throughout2026, with no payroll HI; labour-law cash compensation is not imputed"
    else "Declared full-year SIF old-age pension excludes employer SI, occupational and UI participation; ordinary payroll HI applies January-June2025 only, with Fund priority from1July2025 under HealthLaw13(5)(d); labour-law cash compensation is not imputed"]
  else if g.entity != .company && !ordinaryAssessment2025 g && g.household.adults.any (fun a => a.wages > 0) then
    ["employer contributions assume fully insured wages spread across twelve months; unemployment insurance uses Region I unless vnUiBaseCapMonthly is supplied; public-sector pay requires its applicable ceiling"]
  else []

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (fam0.run [] { id := "t", household := { id := "t", adults := [{ wages := 100000000 }] } } []).map (·.due) == [20500000, 1000000]
-- Employment Law38/2013 arts57(1)(b),58(2); Decree74/2024 art3: monthly90m below RegionI UI cap99.2m.
#guard (fam0.run [] { id := "t", household := { id := "t", adults := [{ wages := 1080000000 }] } } []).map (·.due) == [115128000, 10800000]

end VnGlobal.Social
