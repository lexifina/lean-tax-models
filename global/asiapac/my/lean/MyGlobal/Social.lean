import MyGlobal.Pit

/-!
# Malaysia 2025: employer SOCSO, EIS and the HRD levy (2200, 3000)
(B.) Employees' Social Security Act 1969 Third Schedule: employer 1.75 % (both schemes) on wages capped at RM 6,000 a month;
Employment Insurance System Act 2017: 0.2 %, same cap; PSMB Act 2001 (Act 612): HRD levy 1 % of wages for employers with
10+ Malaysian employees. EPF statutory employer payments are exposed on an explicitly declared full-year PartA profile.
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

/-- Act452 Third Schedule PartA, AGC text as at2025-10-01, fixed monthly
amounts used for2025/2026. Official PDF SHA256
4c032e1749ea5a73c2fcb2441d9ff4746cfda0ca89b86206d4d62a9da6c7483c.
https://lom.agc.gov.my/ilims/upload/portal/akta/outputaktap/3465885_BI/Act%20452%20%28Online%202026%29.pdf
The full401 employer-column rows were independently read and boundary-checked:
"From80.01 to100.00 ... By the Employer13.00";
"From4,980.01 to5,000.00 ...650.00";
"From5,000.01 to5,100.00 ...612.00";
"From14,500.01 to14,600.00 ...1,752.00".
The arithmetic below compresses that read table, not an assumed rate table.
PartA: employees "until ... attain the age of sixty years", Malaysian citizens,
permanent residents, or qualifying pre1August1998 elections. The explicit
myEmployerEpfPartA profile certifies this category and full-year uniform monthly
assessable cash wages; accommodation in kind is not cash wages (Act452s2).
AboveRM20,000 monthly: employer "12% of the amount of wages for the month";
"The total contribution which includes cents shall be rounded to the next ringgit".
The PartA paragraph1 after-table proviso says employee "11%", employer
"12%", and "The total contribution which includes cents shall be rounded
to the next ringgit". Above that limit, final payments are priced only when
both monthly shares have no cents; other final amounts remain unpriced.
Integral unrounded employer percentage components are identified separately. -/
def employerEpfAnnual (w : Int) : Option Int :=
  if w <= 0 then some 0 else
  if w <= 240000 then
    let monthly := ceilDiv w 12
    let band := if monthly <= 5000 then ceilDiv monthly 20 * 20
                else ceilDiv monthly 100 * 100
    let amount := if monthly <= 10 then 0
                  else if monthly <= 5000 then ceilDiv (13 * band) 100
                  else ceilDiv (12 * band) 100
    some (12 * amount)
  -- Twelve equal monthly wages, with 11% and 12% shares: denominator1200.
  -- Both shares are integral here, so next-ringgit allocation cannot differ.
  else if w % 1200 == 0 then some (12 * (w / 100)) else none

def employerEpfUnrounded (w : Int) : Option Int :=
  if w > 240000 && w % 100 == 0 then some (12 * (w / 100)) else none

def employerEpfDeclared (g : CanonGlobal) : Bool :=
  g.entity != .company &&
  (g.raw.getObjValAs? Bool "myEmployerEpfPartA").toOption.getD false

def employerEpfCharges (g : CanonGlobal) : List Charge :=
  if !employerEpfDeclared g then [] else
    g.household.adults.zipIdx.filterMap fun (a,k) =>
      if a.age >= 60 || a.wages <= 0 then none else
      let stated : Option (Int × Bool) := match employerEpfAnnual a.wages with
        | some annual => some (annual, true)
        | none => (employerEpfUnrounded a.wages).map fun amount => (amount, false)
      stated.map fun (annual, isFinal) =>
        -- Act452s43(1), Third Schedule PartA paragraph1: "monthly contributions".
        -- The official 2025-10-01 copy supports October-December 2025;
        -- earlier 2025 table figures have not been independently read.
        let amount := if g.year == 2025 then annual / 4 else annual
        let period := if g.year == 2025 then "verified October-December 2025 only; annual total unpriced"
                      else "2026 held fixed PartA table carried forward; later amendment not independently read"
        let label := if isFinal then "memo: employer EPF payment"
                     else "memo: employer EPF unrounded percentage component"
        charge .sscEmployer label amount id
          (fun _ => 0) (event := s!"adult {k+1}") (level := .social)
          (bearer := .employer)
          (statute := "Act452s2,s43,ThirdSchedulePartApara1; AGC2025-10-01 fixed table, declared qualified full-year cash-wage profile; employer provident-fund payment; " ++ period)

def employerEpfUnpriced (g : CanonGlobal) : List String :=
  if !employerEpfDeclared g then [] else
  let representation := if g.household.adults.any (fun a => a.wages > 0 &&
      (a.age >= 60 || (employerEpfAnnual a.wages).isNone)) then
    ["EPF employer: declared PartA requires an under60 qualified category and uniform full-year cash-wage profile; the final payment for this age or high-wage monthly/rounding representation is unpriced. Any separately displayed percentage component is unrounded and is not the final payable contribution."]
    else []
  let coverage := if g.year == 2025 &&
      g.household.adults.any (fun a => a.wages > 0 && a.age < 60) then
    ["EPF employer 2025: only October-December is priced from the official 2025-10-01 PartA copy; January-September figures and the annual total are unpriced pending an official earlier schedule."]
    else []
  representation ++ coverage

def legacyFam0 : Family :=
  { name := "2200 employer social contributions", covers := [.sscEmployer],
    run := fun _ g _ => if g.entity == .company then [] else
      ((g.household.adults.zipIdx.filter fun (a, _) => a.wages > 0).map fun (a, k) =>
        charge .sscEmployer "SOCSO (employer 1.75 %)" a.wages (fun w => min (pos w) 72000) (fun b => divR .down (175 * b) BP) (event := s!"adult {k + 1}") (level := .social) (bearer := .employer) (statute := "Employees' Social Security Act 1969 Third Schedule"))
      ++ ((g.household.adults.zipIdx.filter fun (a, _) => a.wages > 0).map fun (a, k) =>
        charge .sscEmployer "EIS (employer 0.2 %)" a.wages (fun w => min (pos w) 72000) (fun b => divR .down (20 * b) BP) (event := s!"adult {k + 1}") (level := .social) (bearer := .employer) (statute := "Employment Insurance System Act 2017 Second Schedule")) ++ employerEpfCharges g }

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

def notes : List String := ["Employer EPF is a mandatory provident-fund payment shown in separate memo bases for declared PartA profiles; these payment amounts are excluded from the model's OECD2200 tax totals. For rows named employer EPF payment, the base gives the payable contribution. A separately named unrounded percentage component does not give a final payable amount. For 2025, this memo covers October-December only; January-September and the annual total are unpriced pending an official earlier schedule. For 2026, the held PartA table is carried forward."]

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  employerEpfUnpriced g ++
  (if socsoDeclared g then ["SOCSO table profile assumes final insured category and constant twelve-month assessable wages per worker; changing periods, wage components and category qualification are supplied facts. Employee/PIT and EIS retain prior treatment; fractional MYR liabilities use the integer output convention."] else []) ++
  (if g.year == 2025 && (g.raw.getObjValAs? Bool "myHawkerQualifiedLicence").toOption.getD false then
    ["Hawker/trader profile requires one qualified licensed person and one valid insured earnings class, twelve consecutive months; subsidies and exact sen payment output remain unrepresented."] else [])


#guard (fam0.run [] { id := "t", household := { id := "t", adults := [{ wages := 100000 }] } } []).map (·.due) == [1260, 144]

end MyGlobal.Social
