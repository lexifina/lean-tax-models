import MyGlobal.Pit
import TaxKernel.Keys
import MyGlobal.FamilyIds
import MyGlobal.ChargeIds

/-!
# Malaysia 2025: employer SOCSO, EIS and the HRD levy (2200, 3000)
(B.) Employees' Social Security Act 1969 Third Schedule: employer 1.75 % (both schemes) on wages capped at RM 6,000 a month;
Employment Insurance System Act 2017: 0.2 %, same cap; PSMB Act 2001 (Act 612): HRD levy 1 % of wages for employers with
10+ Malaysian employees. EPF statutory employer contributions (Act 452 Third Schedule Part A) are included under OECD 2200 for under-60 employees.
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

/-- Employees Provident Fund Act 1991 (Act 452) s. 2, s. 43(1), Third Schedule Part A para. 1.
Official AGC online 2026 consolidation as at 1 October 2025 (PDF SHA256
4c032e1749ea5a73c2fcb2441d9ff4746cfda0ca89b86206d4d62a9da6c7483c;
https://lom.agc.gov.my/ilims/upload/portal/akta/outputaktap/3465885_BI/Act%20452%20%28Online%202026%29.pdf).
List of Amendments confirms Part A rates in force continuously from P.U. (A) 218/2022 (01-07-2022)
across both 2025 and 2026 (Act A1760 in force 01-10-2025 deleted Part B and inserted Part F without
modifying Part A).
Verified Part A employer rows:
"From 0.01 to 10.00 ... NIL"; "From 10.01 to 20.00 ... 3.00";
"From 4,980.01 to 5,000.00 ... 650.00"; "From 5,000.01 to 5,100.00 ... 612.00";
"From 6,200.01 to 6,300.00 ... 756.00"; "From 8,300.01 to 8,400.00 ... 1,008.00";
"From 14,500.01 to 14,600.00 ... 1,752.00"; "From 19,900.01 to 20,000.00 ... 2,400.00".
Part A applies "until the employees attain the age of sixty years" to Malaysian citizens,
permanent residents, and pre-1 August 1998 electing non-citizens. Under s. 2, "wages" means
remuneration in money only (employer-provided accommodation / benefits in kind are excluded).
Above RM20,000 monthly: employer contribution is 12% of monthly wages, with cents rounded up
to the next ringgit. -/
def employerEpfAnnual (w : Int) : Int :=
  if w <= 0 then 0 else
  if w <= 240000 then
    let monthly := ceilDiv w 12
    let band := if monthly <= 5000 then ceilDiv monthly 20 * 20
                else ceilDiv monthly 100 * 100
    let amount := if monthly <= 10 then 0
                  else if monthly <= 5000 then ceilDiv (13 * band) 100
                  else ceilDiv (12 * band) 100
    12 * amount
  else
    -- Twelve equal monthly wages exceeding RM20,000: 12% of (w / 12) = w / 100 per month,
    -- rounded up to the next ringgit per month.
    12 * ceilDiv w 100

/-- Act 452 Third Schedule Part E para. 1 (AGC online 2026 consolidation, same PDF as Part A): « The rate of
monthly contributions specified in this Part shall apply to the employees who are Malaysian citizens who have
attained the age of sixty years. » Employer rows read: « From 10.01 to 20.00 1.00 0.00 »; « From 60.01 to 80.00
4.00 »; « From 4,980.01 to 5,000.00 200.00 0.00 »; « From 5,400.01 to 5,500.00 220.00 0.00 »; « From 19,900.01 to
20,000.00 800.00 0.00 »; above RM20,000 « the contribution by the employer shall be calculated at the rate of 4%
of the amount of wages for the month. The total contribution which includes cents shall be rounded to the next
ringgit. » Every row is 4 % of the upper end of its wage band, cents rounded up. -/
def employerEpfPartEAnnual (w : Int) : Int :=
  if w <= 0 then 0 else
  if w <= 240000 then
    let monthly := ceilDiv w 12
    let band := if monthly <= 5000 then ceilDiv monthly 20 * 20
                else ceilDiv monthly 100 * 100
    let amount := if monthly <= 10 then 0 else ceilDiv (4 * band) 100
    12 * amount
  else
    -- twelve equal monthly wages above RM20,000: 4 % of (w / 12) = w / 300 a month, rounded up to the ringgit
    12 * ceilDiv w 300

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard employerEpfPartEAnnual 64812 == 2640 ∧ employerEpfPartEAnnual 60000 == 2400 ∧ employerEpfPartEAnnual 960 == 48 ∧ employerEpfPartEAnnual 240000 == 9600

def employerEpfDeclared (g : CanonGlobal) : Bool :=
  g.entity != .company &&
  (g.raw.getObjValAs? Bool "myEmployerEpfPartA").toOption.getD false

/-- True only when the household input explicitly marks adult `k` as a non-citizen.
Ordinary household inputs without an explicit non-citizen flag default to Malaysian citizen
(Part A), consistent with employee EPF in `MyTax/Basic.lean`. -/
def isExplicitNonCitizen (g : CanonGlobal) (k : Nat) : Bool :=
  match (g.raw.getObjVal? TaxKernel.K.«household».name).bind (fun h => (h.getObjVal? TaxKernel.K.«adults».name).bind Lean.Json.getArr?) with
  | .ok arr =>
    match arr[k]? with
    | some aj =>
      let natFalse := (aj.getObjValAs? Bool "national").toOption == some false
      let nonMyNat := match (aj.getObjValAs? String "nationality").toOption with
        | some s => !s.isEmpty && s != "MY"
        | none => false
      natFalse || nonMyNat
    | none => false
  | .error _ => false

def employerEpfCharges (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else
    let declared := employerEpfDeclared g
    g.household.adults.zipIdx.filterMap fun (a, k) =>
      if a.wages <= 0 then none
      else if a.age >= 60 then
        -- Part E: Malaysian citizens who have attained sixty (a line that marks the adult a non-citizen is left out)
        let annual := employerEpfPartEAnnual a.wages
        if isExplicitNonCitizen g k || annual <= 0 then none else
        some (charge .sscEmployer "EPF (employer Part E)" a.wages id
          (fun _ => annual) (event := s!"adult {k + 1}") (level := .social)
          (bearer := .employer)
          (statute := "Employees Provident Fund Act 1991 (Act 452) s. 43(1), Third Schedule Part E para. 1 (Malaysian citizens who have attained the age of sixty years: employer 4 % by the wage bands, employee nil; AGC online 2026 consolidation as at 01-10-2025)"))
      else if !declared && isExplicitNonCitizen g k then none
      else
        let annual := employerEpfAnnual a.wages
        if annual <= 0 then none else
        some (charge .sscEmployer "EPF (employer Part A)" a.wages id
          (fun _ => annual) (event := s!"adult {k + 1}") (level := .social)
          (bearer := .employer)
          (statute := "Employees Provident Fund Act 1991 (Act 452) s. 2, s. 43(1), Third Schedule Part A para. 1 (P.U. (A) 218/2022 in force 01-07-2022; AGC online 2026 consolidation as at 01-10-2025; continuous for 2025 and 2026; cash wages only, age < 60)"))

def employerEpfUnpriced (_ : CanonGlobal) : List String := []

def legacyFam0 : Family :=
  { name := "2200 employer social contributions", id := some MyGlobal.FamilyIds.fam2200EmployerSocialContributions, covers := [.sscEmployer],
    run := fun _ g _ => if g.entity == .company then [] else
      ((g.household.adults.zipIdx.filter fun (a, _) => a.wages > 0).map fun (a, k) =>
        charge .sscEmployer "SOCSO (employer 1.75 %)" (chargeId := some MyGlobal.ChargeIds.SOCSOEmployer175) a.wages (fun w => min (pos w) 72000) (fun b => divR .down (175 * b) BP) (event := s!"adult {k + 1}") (level := .social) (bearer := .employer) (statute := "Employees' Social Security Act 1969 Third Schedule"))
      ++ ((g.household.adults.zipIdx.filter fun (a, _) => a.wages > 0).map fun (a, k) =>
        charge .sscEmployer "EIS (employer 0.2 %)" a.wages (fun w => min (pos w) 72000) (fun b => divR .down (20 * b) BP) (event := s!"adult {k + 1}") (level := .social) (bearer := .employer) (statute := "Employment Insurance System Act 2017 Second Schedule")) ++ employerEpfCharges g }

def fam0 : Family := Family.withFamilyId (
  { legacyFam0 with covers := [.sscEmployer,.sscSelf], run := fun args g ts =>
      let prior := legacyFam0.run args g ts
      (if socsoDeclared g then
        socsoTableCharges g ++ prior.filter (fun c => !c.isId MyGlobal.ChargeIds.SOCSOEmployer175)
      else prior) ++ hawkerCharges g }) MyGlobal.FamilyIds.fam2200EmployerSocialContributions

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

def notes : List String := ["Mandatory employer EPF (Employees Provident Fund Act 1991, Act 452, s. 2, s. 43(1), Third Schedule Part A para. 1; P.U. (A) 218/2022 continuous for 2025 and 2026) is included under OECD 2200 on cash wages for employees aged under 60 (Malaysian citizens by default, or permanent residents / pre-1 August 1998 elections via myEmployerEpfPartA); age 60+ (Part E) and non-citizen (Part F) schedules are not yet modelled."]

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  employerEpfUnpriced g ++
  (if socsoDeclared g then ["SOCSO table profile assumes final insured category and constant twelve-month assessable wages per worker; changing periods, wage components and category qualification are supplied facts. Employee/PIT and EIS retain prior treatment; fractional MYR liabilities use the integer output convention."] else []) ++
  (if g.year == 2025 && (g.raw.getObjValAs? Bool "myHawkerQualifiedLicence").toOption.getD false then
    ["Hawker/trader profile requires one qualified licensed person and one valid insured earnings class, twelve consecutive months; subsidies and exact sen payment output remain unrepresented."] else [])


-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (fam0.run [] { id := "t", household := { id := "t", adults := [{ wages := 100000 }] } } []).map (·.due) == [1260, 144, 12096]
#guard employerEpfAnnual 75000 == 9072
#guard employerEpfAnnual 100000 == 12096
#guard employerEpfAnnual 175000 == 21024
#guard employerEpfAnnual 120 == 0
#guard employerEpfAnnual 121 == 36
#guard employerEpfAnnual 60000 == 7800
#guard employerEpfAnnual 60001 == 7344
#guard employerEpfAnnual 240000 == 28800
#guard employerEpfAnnual 250000 == 30000
#guard (fam0.run [] { id := "t", household := { id := "t", adults := [{ age := 60, wages := 100000 }] } } []).map (·.due) == [1260, 144, 4032] -- Part E: 8 334 a month, band to 8 400, 336 x 12

-- Act 4 Third Schedule Part I (first category) employer column and Part III (second category), AGC online 2026
-- text `law/my_socso1969_act4_online2026_agc.txt` l. 4053-4130 and l. 4136+: rows 1-65, e.g. "1. Wages up to RM30 ... 40 sen",
-- "64. When wages exceed RM5,900 but not RM6,000 ... RM104.15", "65. When wages exceed RM6,000 ... RM104.15";
-- Part III "1. Wages up to RM30 ... 30 sen" ... "RM74.40". Input = RM1 below each row's upper bound (inside the row),
-- last input RM6,543 (row 65). Expected sen values were parsed from the statute text by a separate script, not the model.
-- provenance: statute (Act 4 Third Schedule paras 2 and 4, AGC online 2026)
#guard [(29, 40), (49, 70), (69, 110), (99, 150), (139, 210), (199, 295), (299, 435), (399, 615), (499, 785), (599, 965), (699, 1135), (799, 1315), (899, 1485), (999, 1665), (1099, 1835), (1199, 2015), (1299, 2185), (1399, 2365), (1499, 2535), (1599, 2715), (1699, 2885), (1799, 3065), (1899, 3235), (1999, 3415), (2099, 3585), (2199, 3765), (2299, 3935), (2399, 4115), (2499, 4285), (2599, 4465), (2699, 4635), (2799, 4815), (2899, 4985), (2999, 5165), (3099, 5335), (3199, 5515), (3299, 5685), (3399, 5865), (3499, 6035), (3599, 6215), (3699, 6385), (3799, 6565), (3899, 6735), (3999, 6915), (4099, 7085), (4199, 7265), (4299, 7435), (4399, 7615), (4499, 7785), (4599, 7965), (4699, 8135), (4799, 8315), (4899, 8485), (4999, 8665), (5099, 8835), (5199, 9015), (5299, 9185), (5399, 9365), (5499, 9535), (5599, 9715), (5699, 9885), (5799, 10065), (5899, 10235), (5999, 10415), (6543, 10415)].all fun (w, s) => socsoMonthlySen w 1 = s
-- provenance: statute (Act 4 Third Schedule para 4 Part III, AGC online 2026)
#guard [(29, 30), (49, 50), (69, 80), (99, 110), (139, 150), (199, 210), (299, 310), (399, 440), (499, 560), (599, 690), (699, 810), (799, 940), (899, 1060), (999, 1190), (1099, 1310), (1199, 1440), (1299, 1560), (1399, 1690), (1499, 1810), (1599, 1940), (1699, 2060), (1799, 2190), (1899, 2310), (1999, 2440), (2099, 2560), (2199, 2690), (2299, 2810), (2399, 2940), (2499, 3060), (2599, 3190), (2699, 3310), (2799, 3440), (2899, 3560), (2999, 3690), (3099, 3810), (3199, 3940), (3299, 4060), (3399, 4190), (3499, 4310), (3599, 4440), (3699, 4560), (3799, 4690), (3899, 4810), (3999, 4940), (4099, 5060), (4199, 5190), (4299, 5310), (4399, 5440), (4499, 5560), (4599, 5690), (4699, 5810), (4799, 5940), (4899, 6060), (4999, 6190), (5099, 6310), (5199, 6440), (5299, 6560), (5399, 6690), (5499, 6810), (5599, 6940), (5699, 7060), (5799, 7190), (5899, 7310), (5999, 7440), (6543, 7440)].all fun (w, s) => socsoMonthlySen w 2 = s
-- Ceiling RM6,000 a month (Act A1724; Third Schedule row 64/65): annual cap 12 x 6,000 = 72,000 on wages 98,765.
-- SOCSO 1.75 % x 72,000 = 1,260; EIS 0.2 % x 72,000 = 144 (model's rate form; Part I row 64 table amount is RM104.15 x 12 =
-- RM1,249.80, EIS row 64 RM11.90 x 12 = RM142.80: rate-vs-table difference recorded as open in the O3C report).
-- Employer EPF Part A: 98,765 / 12 = 8,230.42 -> band "From 8,200.01 to 8,300.00" 12 % x 8,300 = 996.00; x 12 = 11,952.
-- provenance: property (cap: wages above 12 x RM6,000 give the cap amount; ceiling RM6,000 from Act 4 Third Schedule row 64/65 and Act 800 Second Schedule row 64/65 per Act A1725; EPF figure from Act 452 Third Schedule Part A row read above)
#guard (legacyFam0.run [] { id := "t", household := { id := "t", adults := [{ age := 40, wages := 98765 }] } } []).map (·.due) == [1260, 144, 11952]

end MyGlobal.Social
