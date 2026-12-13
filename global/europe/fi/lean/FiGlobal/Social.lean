import FiGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# FI 2025: employer social contributions (2200) and payroll taxes (3000)

Source: Eläketurvakeskus (Finnish Centre for Pensions, statutory body), "Lakisääteiset sosiaalivakuutusmaksut Suomessa 2025" (`baltic/fi/refs/etk_sosiaalivakuutusmaksut_2025.pdf`, text `etk_2025.txt`, kept by the 1.x model).
* "Työeläkevakuutusmaksu kokonaisuudessaan on keskimäärin 24,85 % työntekijän palkasta. ... Työnantajan osuudeksi työeläkevakuutusmaksusta jää keskimäärin 17,38 %."
* "Vuonna 2025 työnantajan osuus on 0,20 % tai 0,80 % riippuen työantajan koko palkkasummasta."
* "Työnantajan sosiaaliturvamaksu (= sairausvakuutusmaksu) on 1,87 % palkasta."
-/

namespace FiGlobal.Social
open TaxKernel TaxKernel.Global

def c0 : Contribution := Contribution.withContribId ( { name := "Työeläkevakuutusmaksu (työnantajan osuus, keskimäärin)", sched := Schedule.flat 1738, ceiling := -1 }) ⟨"FiGlobal.Social.c0"⟩

-- provenance: property (well-formedness of the parameter record)
theorem c0_valid : TaxKernel.Contribution.wf c0 = true := by decide
def c1 : Contribution := Contribution.withContribId ( { name := "Työnantajan sairausvakuutusmaksu", sched := Schedule.flat 187, ceiling := -1 }) ⟨"FiGlobal.Social.c1"⟩

-- provenance: property (well-formedness of the parameter record)
theorem c1_valid : TaxKernel.Contribution.wf c1 = true := by decide
def c2 : Contribution := Contribution.withContribId ( { name := "Työttömyysvakuutusmaksu (työnantaja)", sched := Schedule.flat 20, ceiling := -1 }) ⟨"FiGlobal.Social.c2"⟩

-- provenance: property (well-formedness of the parameter record)
theorem c2_valid : TaxKernel.Contribution.wf c2 = true := by decide

def contribs : List (Contribution × Oecd × String) :=
  [(c0, .sscEmployer, "TyEL; Eläketurvakeskus 2025: työnantajan osuus keskimäärin 17,38 %"),
   (c1, .sscEmployer, "Sairausvakuutuslaki 18 luku; Eläketurvakeskus 2025: 1,87 % palkasta"),
   (c2, .sscEmployer, "Laki työttömyysetuuksien rahoituksesta; Eläketurvakeskus 2025: 0,20 % (pienempi palkkasumma)")]

/-- National Finland, 555/1998 section12a(1)(1)-(2), amendments1241/2020
and1419/2019: "ajalta ennen sitä seuraavaa kalenterikuukautta, jona työntekijä
täyttää 18 vuotta"; "sen kalenterikuukauden jälkeen, jona ennen vuotta 1965
syntynyt työntekijä täyttää 65 vuotta". Official consolidated source
https://www.finlex.fi/fi/lainsaadanto/1998/555, held2026-11-19,
HTMLSHA256 d191ade4af9b27183c5dcf491e5979c2051608e209c52a50a3faafb4f80ddb3a.
For2025/2026, age>=66 is a certain whole-year exclusion.
Birthday-month facts and the age-date convention at lower/upper boundaries
are not resolved here; lower-age rules and age65 retain existing treatment.
Other statutory insurance/status exceptions need independent facts. -/
def unemploymentHouseholdAgeEligible (year age : Nat) : Bool :=
  !(year == 2025 || year == 2026) || age < 66 -- 12a(1)(1)-(2),2025/2026.

/-- National Finland, TyEL395/2006 section4(2)(2), version69/2016.
Official Finlex https://www.finlex.fi/fi/lainsaadanto/2006/395,
held2026-11-27; HTML SHA2567a49871af7e9aaa7304c46ec7cbe7be34918231c2df39a28b79380f1dc69d443.
"sen kalenterikuukauden jälkeen, jona vuonna 1957 tai sitä ennen syntynyt
 työntekijä täyttää 68 vuotta, vuosina 1958–1961 syntynyt työntekijä täyttää
 69 vuotta ja vuonna 1962 ja sen jälkeen syntynyt työntekijä täyttää 70 vuotta".
In2025 and2026, age69+ certainly belongs to the first cohort and is beyond
its compulsory-insurance month. Age68 birthday-month facts are unresolved;
this correction preserves younger ages and concerns compulsory contributions.
Aggregate company payroll has no per-worker ages and is unchanged. -/
def pensionHouseholdAgeEligible (year age : Nat) : Bool :=
  !(year == 2025 || year == 2026) || age < 69 -- TyEL4(2)(2),both rule years.

/-- National Finland, Act771/2016 section4(2)(2), issued9.9.2016,
consolidated ELI2021-11-19, effective1.1.2017; same fixed rule in2025/2026.
Official https://www.finlex.fi/fi/lainsaadanto/2016/771,
fetched27.11.2026; HTML SHA256a35b00b31f4ef987728accd8292a062d9aa5efff8e1894aa93c5861e493d3a36.
"Työnantaja ei ole kuitenkaan velvollinen maksamaan työnantajan
 sairausvakuutusmaksua:"; "sen kalenterikuukauden jälkeen, jona työntekijä
 täyttää 68 vuotta;". Age69+ certainly falls after that month throughout
these taxyears. Age68 birthday-month treatment remains unresolved; no
rate, lower-age rule or company aggregate-payroll change is made. -/
def healthHouseholdAgeEligible (year age : Nat) : Bool :=
  !(year == 2025 || year == 2026) || age < 69 -- Act771/2016 4(2)(2).

/-- National Finland, 771/2016 sections4(1),5(1)-(3):
"Työnantaja maksaa työnantajan sairausvakuutusmaksun työntekijöille maksettavien
 palkkojen yhteismäärän perusteella"; coverage requires "Suomessa vakuutettu".
Official https://www.finlex.fi/fi/lainsaadanto/2016/771,
version2021-11-19, held2026-11-27, SHA256
 a35b00b31f4ef987728accd8292a062d9aa5efff8e1894aa93c5861e493d3a36.
TyEL395/2006 sections5,72: "sitä palkkaa, jota vastaavasta työstä Suomessa
 olisi maksettava"; Finnish applicable legislation and all other coverage
conditions must be established. Official https://www.finlex.fi/fi/lainsaadanto/2006/395,
held2026-11-27, SHA2567a49871af7e9aaa7304c46ec7cbe7be34918231c2df39a28b79380f1dc69d443.
For2025/2026 each adult may provide fiForeignHealthInsuranceWages and
fiForeignPensionInsuranceWages: annual EUR foreign-only eligible bases,
not already included in wages, with respective Finnish insurance established.
Health uses taxable salary in the ordinary resident case; TVL77-exempt or
nonresident cases require the section5(3) insurance salary/arrangement facts.
Pension uses section72 insurance salary, which need not equal actual salary.
Absent bases contribute zero; foreign taxability does not prove insurance.
Unemployment555/1998 sections12,19,19a: "Ulkomaan työstä työansiona on 1 ja 2
 momentista poiketen pidettävä sitä palkkaa, jota vastaavasta työstä Suomessa
 olisi maksettava"; section12 requires applicable Finnish legislation and
section19a retains sections12/12a exclusions. Official
https://www.finlex.fi/fi/lainsaadanto/1998/555, version2026-01-16,
held2026-11-27, SHA256 ba3ac70a41efb283ae23a9b4a5a9cf0ff1bf260e3cd353a8578b4cda1edd0b8a.
fiForeignUnemploymentInsuranceWages is the independently established annual
EUR foreign-only eligible comparable-Finnish-salary base, not in wages.
Applicable-legislation determination and other insurance eligibility remain
input facts. Existing age exclusions still apply in both2025/2026. -/
def householdForeignInsuranceWages (g : CanonGlobal) (i : Nat) (key : String) : Int :=
  if g.year == 2025 || g.year == 2026 then
    pos (intField (((TaxKernel.K.«adults».arr g.household.raw)[i]?).getD .null) key)
  else 0

def householdContributionWages (g : CanonGlobal) (i : Nat) (c : Contribution) (wages : Int) : Int :=
  let adult := ((TaxKernel.K.«adults».arr g.household.raw)[i]?).getD .null
  -- TyEL72;771/2016 5(1);555/1998 19a: the confirmed common assessment
  -- already establishes the complete insurable wage base, including foreign pay.
  if FiTax.centsField adult "socialContributionAssessmentBase" 0 > 0 then wages else
  wages + (if c.isContrib c1 then householdForeignInsuranceWages g i "fiForeignHealthInsuranceWages"
    else if c.isContrib c0 then householdForeignInsuranceWages g i "fiForeignPensionInsuranceWages"
    else if c.isContrib c2 then householdForeignInsuranceWages g i "fiForeignUnemploymentInsuranceWages"
    else 0) -- 771/2016 5;TyEL395/2006 72;555/1998 19/19a,2025/2026.

/-- Työtapaturma- ja ammattitautilaki 459/2015 section3: "Työnantaja on velvollinen vakuuttamaan
työntekijänsä työtapaturman ja ammattitaudin varalta"; no duty where yearly wages are "enintään 1 200 euroa".
Section161: "Vakuutusyhtiö määrää vakuutusmaksun maksuperusteidensa mukaan": the premium rate is an input
(adult key fiAccidentInsuranceRateBp, basis points of wages); absent means zero. Both rule years. -/
def accidentCharges (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else
  (g.household.adults.zipIdx.filter (fun (a, i) => 1200 < a.wages &&
    0 < pos (intField (((TaxKernel.K.«adults».arr g.household.raw)[i]?).getD .null) "fiAccidentInsuranceRateBp"))).map fun (a, i) =>
    let bp := pos (intField (((TaxKernel.K.«adults».arr g.household.raw)[i]?).getD .null) "fiAccidentInsuranceRateBp")
    let c : Contribution := { name := "Työtapaturmavakuutusmaksu (työnantaja)", sched := Schedule.flat bp, ceiling := -1 }
    charge .sscEmployer c.name a.wages id (fun x => c.amount x) (event := s!"adult {i + 1}") (level := .social)
      (bearer := .employer) (statute := "Työtapaturma- ja ammattitautilaki 459/2015 sections3,161")

/-- On the household's wages: each adult, each contribution (borne by the employer). -/
def householdCharges (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else
  accidentCharges g ++
  (g.household.adults.zipIdx.filter (fun (a, i) => 0 < a.wages ||
    0 < householdForeignInsuranceWages g i "fiForeignHealthInsuranceWages" ||
    0 < householdForeignInsuranceWages g i "fiForeignPensionInsuranceWages" ||
    0 < householdForeignInsuranceWages g i "fiForeignUnemploymentInsuranceWages")).flatMap fun (a, i) =>
    (contribs.filter (fun (c, _, _) =>
      0 < householdContributionWages g i c a.wages &&
      (!c.isContrib c2 || unemploymentHouseholdAgeEligible g.year a.age) &&
      (!c.isContrib c0 || pensionHouseholdAgeEligible g.year a.age) &&
      (!c.isContrib c1 || healthHouseholdAgeEligible g.year a.age))).map fun (c, o, st) => -- 771/2016 4(2)(2);TyEL4(2)(2);555/1998 12a.
      charge o c.name (householdContributionWages g i c a.wages) id (fun x => c.amount x) (event := s!"adult {i + 1}") (level := .social)
        (bearer := .employer) (statute := st)

/-- National Finland, 555/1998 12a(1)(3),12a(2),12b; amendment1223/2019
from2020: "enintään 1 300 euroa"; "Rahamäärä vastaa vuoden 2020 indeksitasoa";
"Rahamäärä pyöristetään lähimmäksi sadaksi euroksi". Annual coefficients,
each decree section1:1030/2019 "1,446 vuonna 2020",573/2024 "1,673 vuonna 2025",
952/2025 "1,712 vuonna 2026". For both2025/2026,1300*yearCoefficient/1.446,
rounded to nearest100EUR, is1500EUR; Vero "palkkaa yhteensä yli 1 500 euroa".
Official https://www.finlex.fi/fi/lainsaadanto/1998/555; coefficient XML:
https://opendata.finlex.fi/finlex/avoindata/v1/akn/fi/act/statute/2025/952/fin@
Full URLs, original quotes, dates, hashes and conditions:
cover/Y26D/sources/fi_small_employer_2025_2026_read.json.
The verified total is one employer's complete calendar-year paid wage sum in
EUR for g.year; company.payroll is separately established insurable wages.
Require total>=insurable payroll: other/foreign comparable-salary arrangements
remain outside this explicit profile. No per-worker/year-to-date inference.
12a(2): "peritään palkasta kuitenkin palkansaajan työttömyysvakuutusmaksu";
only employer unemployment changes, not employee withholding or other levies. -/
def unemploymentVerifiedCalendarWages (g : CanonGlobal) : Option Int :=
  if g.entity != .company || !(g.year == 2025 || g.year == 2026) ||
      (g.raw.getObjValAs? Bool "fiUnemploymentFullYearWagesVerified").toOption != some true then none else
  match (g.raw.getObjValAs? Int "fiUnemploymentCalendarYearWages").toOption with
  | some wages => if wages < 0 || wages < pos g.company.payroll then none else some wages
  | none => none

def unemploymentSmallEmployer (g : CanonGlobal) : Bool :=
  match unemploymentVerifiedCalendarWages g with
  | some wages => wages <= 1500
  | none => false

def unemploymentCalendarWagesNotes (g : CanonGlobal) : List String :=
  if g.entity != .company || !(g.year == 2025 || g.year == 2026) then [] else
  if !(g.raw.getObjVal? TaxKernel.K.«fiUnemploymentFullYearWagesVerified».name).toOption.isSome &&
      !(g.raw.getObjVal? TaxKernel.K.«fiUnemploymentCalendarYearWages».name).toOption.isSome then [] else
  match unemploymentVerifiedCalendarWages g with
  | some wages => if wages <= 1500 then
      ["Employer unemployment: verified whole-employer calendar-year paid wages are within the EUR1500 limit for2025/2026 under555/1998 sections12a(1)(3),12b. Employer unemployment is zero; employee withholding is retained under12a(2). Insurable company.payroll and coverage remain independently established inputs."]
    else ["Employer unemployment: verified calendar-year wages exceed the EUR1500 limit for2025/2026; the ordinary employer contribution calculation remains applicable under555/1998 sections12a,18."]
  | none => ["Employer unemployment annual exemption not established: fiUnemploymentFullYearWagesVerified must be true and fiUnemploymentCalendarYearWages must be a nonnegative integer EUR total for the selected complete employer calendar year, at least company.payroll. Ordinary treatment is retained; no inference from one employee or an incomplete wage total."]

/-- Law751/2024, effective1January2025, amending555/1998section18(1)-(4).
https://www.finlex.fi/fi/lainsaadanto/saadoskokoelma/2024/751
Ordinary employer0.20% to2455500EUR,0.80%above. Stateenterprises0.43%
and universities0.49%above; qualifyingpart-owner wages remain0.20%.
Company payroll is the entire insurable employer wage bill, not divided by
headcount. This profile requires covered workers and wages; mixedpart-owner
pay, small-employer exemption, age/foreign-insurance exceptions need facts. -/
def unemploymentCompany2025 (g : CanonGlobal) : Int :=
  if unemploymentSmallEmployer g then 0 else
  let wages := pos g.company.payroll
  let kind := (g.raw.getObjValAs? String "fiUnemploymentEmployerKind").toOption.getD "ordinary"
  let upperRate := if kind == "stateEnterprise" then 43
    else if kind == "university" then 49 else if kind == "partOwners" then 20 else 80
  divR .down (20 * min wages 2455500 + upperRate * pos (wages - 2455500)) BP

/-- On a company's payroll, spread evenly over its employees (ceilings per employee). -/
def companyCharges (g : CanonGlobal) : List Charge :=
  if g.entity != .company || g.company.payroll ≤ 0 then [] else
  let n : Int := max 1 (g.company.employees : Int)
  let avg := g.company.payroll / n
  contribs.map fun (c, o, st) =>
    charge o c.name g.company.payroll id
      (fun _ => if g.year == 2025 && c.isContrib c2 then unemploymentCompany2025 g else n * c.amount avg)
      (event := "payroll") (level := .social)
      (statute := if g.year == 2025 && c.isContrib c2 then
        (if unemploymentSmallEmployer g then "555/1998 sections12a(1)(3),12b; annual coefficients1030/2019,573/2024,952/2025: verified employer-year paid wages within EUR1500; employee contribution retained under12a(2)" else "Law555/1998section18as amended751/2024:2025employer0.20%to2455500EUR,then0.80%;stateenterprise0.43%,university0.49%,part-owner0.20%flat") else st)

/-- National Finland, Yrittäjän eläkelaki 1272/2006 sections 4, 112, 114,
115. Finlex consolidated text fetched 2026-11-27:
https://www.finlex.fi/fi/lainsaadanto/2006/1272
SHA256 0865ae832755df3924ed04c6b7cdfc109cbb93e18cd9cba4f3ed6102d34fd7ce.
112: "Eläkelaitos vahvistaa yrittäjälle vakuutuksen alkaessa yrittäjän
 työpanosta vastaavan vuotuisen työtulon."
114: "yrittäjä on velvollinen suorittamaan työtulon perusteella lasketun
 työeläkevakuutusmaksun."
ETK Työeläkemaksut, held 2026-11-19, annual confirmed rates:
https://www.etk.fi/suomen-elakejarjestelma/rahoitus-ja-sijoitustoiminta/tyoelakemaksut/
HTML SHA256 f0c7958f686150e150a1dccfdea74b43eb6c7f14f7d67a5d4fbaa81001934eb0.
2025: "Yrittäjät/YEL | 23,1 | 24,1 | 25,6", columns <53 or >=63 / 53-62.
2026: "Yrittäjät/YEL | 23,0 | 24,4" (entrepreneur share, not total yield).
115: "78 prosenttia ... 48 ensimmäiseltä kuukaudelta": starter discount
only on explicit entitlement. Existing fiYel identifies the first adult's
YEL insurance. fiYelWorkIncome is insurer-confirmed annual EUR work income,
NOT business profit; its assessment certifies coverage and indexed limits.
The caller supplies insured months (default annual 12) and any section115
entitlement. This calculation covers ages18-67, a constant rate/base in the
year, and no section116 payment adjustment or actuarial payment-date interest.
Age/birth-month transitions and other profiles remain unsupported. -/
def yelRateBp (year age : Nat) : Int :=
  if year == 2026 then 2440
  else if year == 2025 then (if age >= 53 && age <= 62 then 2560 else 2410)
  else 0

def yelAmount (year age : Nat) (workIncome months : Int) (starter : Bool) : Int :=
  divR .down (workIncome * yelRateBp year age * months * (if starter then 78 else 100))
    (BP * 12 * 100)

def yelCharges (g : CanonGlobal) : List Charge :=
  let c := g.household
  let workIncome := (c.raw.getObjValAs? Int "fiYelWorkIncome").toOption.getD 0
  let months := (c.raw.getObjValAs? Int "fiYelInsuredMonths").toOption.getD 12
  let starter := (c.bool? "fiYelStarterDiscount").getD false
  if g.entity == .company || !(c.bool? "fiYel").getD false || workIncome <= 0 ||
      months <= 0 || months > 12 || (g.year != 2025 && g.year != 2026) then []
  else match c.adults.head? with
  | none => []
  | some a =>
    if a.age < 18 || a.age > 67 then [] else
    [charge .sscSelf "Yrittäjän työeläkevakuutusmaksu" workIncome id
      (fun w => yelAmount g.year a.age w months starter)
      (event := "adult 1") (level := .social)
      (statute := "Yrittäjän eläkelaki1272/2006 sections4,112,114,115; ETK confirmed2025/2026 YEL rates; confirmed annual work income and insurance period")]

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard yelAmount 2025 40 15251 12 false == 3675
#guard yelAmount 2025 56 15251 12 false == 3904
#guard yelAmount 2026 40 15251 12 false == 3721
#guard yelAmount 2026 56 15251 12 false == 3721
#guard yelAmount 2025 40 15251 12 true == 2866
#guard yelAmount 2026 40 15251 6 false == 1860

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "2200/3000 employer contributions", covers := [.sscEmployer, .sscSelf],
     run := fun args g prev =>
       householdCharges g ++ companyCharges g ++ yelCharges g }]

def absent : List Absent :=
  []

def notes : List String := ["FI 2200/3000: ETK leaflet for 2025"]

/-- National Finland, TyEL395/2006 sections5 and72. Applicable-legislation
paragraph version14.5.2010/354: "johon sovelletaan Suomen lainsäädäntöä";
section72 (29.1.2016/69): "sitä palkkaa, jota vastaavasta työstä Suomessa
olisi maksettava". Official https://www.finlex.fi/fi/lainsaadanto/2006/395,
held2026-11-27, SHA2567a49871af7e9aaa7304c46ec7cbe7be34918231c2df39a28b79380f1dc69d443.
Coverage and comparable insurance salary are independent input facts in
both2025/2026. Generic foreign earnings alone do not establish them. -/
def foreignPensionCoverageNotes (g : CanonGlobal) : List String :=
  if g.entity == .company || (g.year != 2025 && g.year != 2026) then [] else
  if (TaxKernel.K.«adults».arr g.household.raw).any (fun j =>
      decide (0 < FiTax.centsField j "wagesForWorkAbroad" 0) &&
      decide (FiTax.centsField j "fiForeignPensionInsuranceWages" 0 <= 0) &&
      decide (FiTax.centsField j "socialContributionAssessmentBase" 0 <= 0)) then
    ["TyEL5/72: wagesForWorkAbroad does not declare Finnish pension coverage or comparable insurance salary. Unconfirmed foreign pension facts remain uncomputed; ordinary wage charges are partial. Supply fiForeignPensionInsuranceWages or a verified complete socialContributionAssessmentBase when those facts are established."]
  else []

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if g.household.adults.any (fun a => 0 < a.wages) then ["TyEL employer share taken at the 2025 average (it varies by employer size, insurer and the employee's age band); accident and group life insurance (insurer tariffs) not modelled"] else [])
  ++ (if g.household.adults.any (fun a => 0 < a.wages) then ["Unemployment employer charge: in2025/2026 ages above65 are whole-year age exclusions under555/1998 section12a(1)(2). Lower-age and birthday-month allocation, age-date convention at65, total employer payroll exemption and other insurance/status exclusions require further facts."] else [])
  ++ (if g.year != 2025 && g.entity == .company && g.company.payroll > 2000000 then ["unemployment insurance 0,80 % on the payroll above the threshold (the threshold is not in the leaflet) not modelled: 0,20 % on the whole payroll"] else [])
  ++ (if g.entity == .company && g.company.payroll > 0 then ["company payroll spread evenly over its employees (per-employee ceilings applied to the average wage)"] else [])
  ++ (if g.year == 2025 && g.entity == .company then ["2025unemploymentcontribution uses total employer insurable payroll, with2455500EURthreshold. fiUnemploymentEmployerKind may be ordinary(default),stateEnterprise,university,partOwners(allpayqualifying). Mixedownership, small-employer exemption, age and foreign-insurance exclusions require further facts; company.payroll must already be insurable wages. Pension/health calculations and household employer profile remain as before."] else [])

  ++ unemploymentCalendarWagesNotes g
  ++ foreignPensionCoverageNotes g

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard c0.amount 50000 == 8690
#guard c0.amount 200000 == 34760
#guard c1.amount 50000 == 935
#guard c1.amount 200000 == 3740
#guard c2.amount 50000 == 100
#guard c2.amount 200000 == 400

end FiGlobal.Social

-- B3 social statute tests: begin (expected values: arithmetic on the rates printed in the saved official text, found by the build tools and reviewed by B3; not the model's output)
-- provenance: statute (law/vero_sosiaalivakuutusmaksut_20261119.txt: ",65 % | Sopimustyönantajan eläkemaksu keskimäärin Sopimustyönantajalla tarkoitetaan työnantajaa, jolla on palveluksessaan jatkuvasti henkilökuntaa. | 17,10 % | 17,38 % | Työnantajan merimieseläkevakuu", quoted; TyEL 2025 17,38 %): earnings 10,000 and 50,000, below any ceiling, bear 1,738 and 8,690
#guard FiGlobal.Social.c0.amount 10000 == 1738
#guard FiGlobal.Social.c0.amount 50000 == 8690
-- provenance: statute (law/vero_sosiaalivakuutusmaksut_20261119.txt: "ys) ja työnantajan sairausvakuutusmaksu pitää periä vakuutuspalkasta. | Verohallinnolle maksettavat | 2026 | 2025 | Työnantajan sairausvakuutusmaksu | 1,91 % | 1,87 % | Vakuutetun sairausvakuutusmaksu", quoted; sairausvakuutusmaksu 2025 1,87 %): earnings 10,000 and 50,000, below any ceiling, bear 187 and 935
#guard FiGlobal.Social.c1.amount 10000 == 187
#guard FiGlobal.Social.c1.amount 50000 == 935
-- B3 social statute tests: end
