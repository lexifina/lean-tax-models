import MyGlobal.Pit

/-!
# Malaysia 2025: employer SOCSO, EIS and the HRD levy (2200, 3000)
(B.) Employees' Social Security Act 1969 Third Schedule: employer 1.75 % (both schemes) on wages capped at RM 6,000 a month;
Employment Insurance System Act 2017: 0.2 %, same cap; PSMB Act 2001 (Act 612): HRD levy 1 % of wages for employers with
10+ Malaysian employees. EPF (Act 452, employer 13 %/12 %) is a provident fund credited to members: non-tax (as CPF).
-/

namespace MyGlobal.Social
open TaxKernel TaxKernel.Global

/-- Act4 s6 and Third Schedule, AGC updated text as at1October2024.
https://lom.agc.gov.my/act-detail.php?act=4&lang=BI
Monthly employer amounts in sen; caller supplies final category and constant
twelve-month assessable wages. Category1 includes disability and injury,
category2 injury only. English A1724 corroborates rows55-65. -/
def socsoMonthlySen (w : Int) (category : Nat) : Int :=
  let bounds : List Int := [30,50,70,100,140,200] ++
    (List.range 58).map (fun k => 300 + 100 * Int.ofNat k)
  let cat1 : List Int := [40,70,110,150,210,295,435,615,785,965,1135,1315,
    1485,1665,1835,2015,2185,2365,2535,2715,2885,3065,3235,3415,3585,
    3765,3935,4115,4285,4465,4635,4815,4985,5165,5335,5515,5685,5865,
    6035,6215,6385,6565,6735,6915,7085,7265,7435,7615,7785,7965,8135,
    8315,8485,8665,8835,9015,9185,9365,9535,9715,9885,10065,10235,10415]
  let cat2 : List Int := [30,50,80,110,150,210,310,440,560,690,810,940,
    1060,1190,1310,1440,1560,1690,1810,1940,2060,2190,2310,2440,2560,
    2690,2810,2940,3060,3190,3310,3440,3560,3690,3810,3940,4060,4190,
    4310,4440,4560,4690,4810,4940,5060,5190,5310,5440,5560,5690,5810,
    5940,6060,6190,6310,6440,6560,6690,6810,6940,7060,7190,7310,7440]
  let amounts := if category == 2 then cat2 else cat1
  if w <= 0 then 0 else
    ((bounds.zip amounts).find? (fun p => w <= p.1)).map Prod.snd |>.getD
      (if category == 2 then 7440 else 10415)

def socsoCategory (g : CanonGlobal) : Nat :=
  (g.raw.getObjValAs? Nat "mySocsoCategory").toOption.getD 0

def socsoDeclared (g : CanonGlobal) : Bool :=
  g.year == 2025 && (g.raw.getObjValAs? Bool "mySocsoUniformFullYear").toOption.getD false &&
    (socsoCategory g == 1 || socsoCategory g == 2)

def socsoTableCharges (g : CanonGlobal) : List Charge :=
  if g.entity == .company then
    if g.company.employees == 0 then [] else
      let n := Int.ofNat g.company.employees
      if g.company.payroll <= 0 || g.company.payroll % (12*n) != 0 then [] else
      [charge .sscEmployer "SOCSO (employer table)" g.company.payroll id
        (fun _ => divR .down (socsoMonthlySen (g.company.payroll/(12*n)) (socsoCategory g) * 12*n) 100)
        (event := "company workforce") (level := .social) (bearer := .entity)
        (statute := "Act4s6;ThirdScheduleparas2/4 asat1October2024; declareduniformqualifiedcategory andconstantmonthlywages; annualwholeMYRrepresentation")]
  else
    (g.household.adults.zipIdx.filter fun (a,_) => a.wages > 0 && a.wages % 12 == 0).map fun (a,k) =>
      charge .sscEmployer "SOCSO (employer table)" a.wages id
        (fun _ => divR .down (socsoMonthlySen (a.wages/12) (socsoCategory g) * 12) 100)
        (event := s!"adult {k+1}") (level := .social) (bearer := .employer)
        (statute := "Act4s6;ThirdScheduleparas2/4 asat1October2024; declaredqualifiedcategory andconstantmonthlywages; annualwholeMYRrepresentation")

/-- PU(A)229/2024 regs1/2 and Schedule, effective1September2024.
One qualified licensed hawker/trader, one twelve-month period; class is chosen
insured earning, not actual self-employment receipts. Subsidies are separate.
https://lom.agc.gov.my/act-view.php?type=pua&no=P.U.+%28A%29+229%2F2024&status=PRINCIPAL -/
def hawkerCharges (g : CanonGlobal) : List Charge :=
  if g.year != 2025 || g.entity == .company || g.household.adults.length != 1 ||
    !(g.raw.getObjValAs? Bool "myHawkerQualifiedLicence").toOption.getD false then [] else
  let chosen := (g.raw.getObjValAs? Nat "myHawkerInsuredMonthlyEarning").toOption.getD 0
  let sen := if chosen == 1050 then 15720 else if chosen == 1550 then 23280
    else if chosen == 2950 then 44280 else if chosen == 3950 then 59280 else 0
  if sen == 0 then [] else
    [charge .sscSelf "Self-employment social security (licensed hawker/trader)" (Int.ofNat chosen) id
      (fun _ => divR .down sen 100) (event := "insured period") (level := .social) (bearer := .entity)
      (statute := "PU(A)229/2024reg2 andSchedule: qualifiedlicensedhawker/trader; chosenclass; twelveconsecutivemonths; annualwholeMYRrepresentation")]

def legacyFam0 : Family :=
  { name := "2200 employer social contributions", covers := [.sscEmployer],
    run := fun _ g _ => if g.entity == .company then [] else
      ((g.household.adults.zipIdx.filter fun (a, _) => a.wages > 0).map fun (a, k) =>
        charge .sscEmployer "SOCSO (employer 1.75 %)" a.wages (fun w => min (pos w) 72000) (fun b => divR .down (175 * b) BP) (event := s!"adult {k + 1}") (level := .social) (bearer := .employer) (statute := "Employees' Social Security Act 1969 Third Schedule"))
      ++ ((g.household.adults.zipIdx.filter fun (a, _) => a.wages > 0).map fun (a, k) =>
        charge .sscEmployer "EIS (employer 0.2 %)" a.wages (fun w => min (pos w) 72000) (fun b => divR .down (20 * b) BP) (event := s!"adult {k + 1}") (level := .social) (bearer := .employer) (statute := "Employment Insurance System Act 2017 Second Schedule")) }

def fam0 : Family :=
  { legacyFam0 with covers := [.sscEmployer,.sscSelf], run := fun args g ts =>
      let prior := legacyFam0.run args g ts
      (if socsoDeclared g then
        socsoTableCharges g ++ prior.filter (fun c => !c.tax.startsWith "SOCSO")
      else prior) ++ hawkerCharges g }

def legacyHrdF : Family :=
  { name := "3000 HRD levy", covers := [.payroll],
    run := fun _ g _ => if g.entity != .company || g.company.employees < 10 then [] else
      [charge .payroll "HRD levy (1 %)" g.company.payroll id (fun b => divR .down (100 * b) BP) (statute := "PSMB Act 2001 s. 14 (1 %)")] }

/-- Act612 ss2,14,15 and First Schedule as replaced PU(A)84/2021.
Final full-year status and assessable payroll are supplied facts. A PartII
organization that never registered owes no levy. Prior registration and the
current-year retained rate are distinct from the current employee count.
https://lom.agc.gov.my/act-detail.php?act=612&lang=BI -/
def hrdRate (g : CanonGlobal) : Option Int :=
  let p := (g.raw.getObjValAs? String "myHrdProfile").toOption.getD ""
  let n := g.company.employees
  if p == "partI" && n >= 10 then some 100
  else if p == "retainedOnePercent" && n >= 5 && n <= 9 then some 100
  else if p == "partIIRegistered" && n >= 5 && n <= 9 then some 50
  else if p == "partIIUnregistered" && n >= 5 && n <= 9 then some 0
  else if p == "ngoRegistered" && n >= 5 && n < 500000 then some 50
  else if p == "ngoUnregistered" && n >= 5 && n < 500000 then some 0
  else none

def hrdF : Family :=
  { legacyHrdF with run := fun args g ts =>
      if g.year != 2025 || g.entity != .company then legacyHrdF.run args g ts else
      match (hrdRate g), ((g.raw.getObjValAs? Int "myHrdAnnualAssessablePayroll").toOption) with
      | some rate, some b =>
        [charge .payroll "HRD levy (declared statutory status)" b pos
          (fun v => divR .down (rate*v) BP)
          (statute := "Act612ss2,14,15;PU(A)84/2021FirstSchedule: suppliedstablelegalstatus andfinalassessablepayroll; 1%/0.5%/unregisteredPartII")]
      | _, _ => legacyHrdF.run args g ts }

def families : List Family := [fam0, hrdF]

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  (if socsoDeclared g then ["SOCSO table profile assumes final insured category and constant twelve-month assessable wages per worker; changing periods, wage components and category qualification are supplied facts. Employee/PIT and EIS retain prior treatment; fractional MYR liabilities use the integer output convention."] else []) ++
  (if g.year == 2025 && (g.raw.getObjValAs? Bool "myHawkerQualifiedLicence").toOption.getD false then
    ["Hawker/trader profile requires one qualified licensed person and one valid insured earnings class, twelve consecutive months; subsidies and exact sen payment output remain unrepresented."] else [])


#guard (fam0.run [] { id := "t", household := { id := "t", adults := [{ wages := 100000 }] } } []).map (·.due) == [1260, 144]

end MyGlobal.Social
