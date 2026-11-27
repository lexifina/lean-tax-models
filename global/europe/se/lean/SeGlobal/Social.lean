import SeGlobal.Pit

/-!
# SE 2025: employer social contributions (2200) and payroll taxes (3000)

Source: riksdagen.se (official) as captured: socialavgiftslagen 2025-07-10, lag om allmän löneavgift 2024-12-11 (the live text, `alf_riksdagen`, shows 12,62 procent from Lag 2025:1360, for 2026).
* 2 kap. 26 §: "Arbetsgivaravgifterna är 19,80 procent av avgiftsunderlaget och utgörs av 1. sjukförsäkringsavgift 3,55 % 2. föräldraförsäkringsavgift 2,60 % 3. ålderspensionsavgift 10,21 % 4. efterlevandepensionsavgift 0,60 % 5. arbetsmarknadsavgift 2,64 % 6. arbetsskadeavgift 0,20 % Lag (2018:2085)"
* Lag om allmän löneavgift 3 §: "Allmän löneavgift tas ut med 11,62 procent av underlaget och tillfaller staten. Lag (2023:749)"
-/

namespace SeGlobal.Social
open TaxKernel TaxKernel.Global

def c0 : Contribution := { name := "Arbetsgivaravgifter", sched := Schedule.flat 1980, ceiling := -1 }
def c1 : Contribution := { name := "Allmän löneavgift", sched := Schedule.flat 1162, ceiling := -1 }

def contribs : List (Contribution × Oecd × String) :=
  [(c0, .sscEmployer, "Socialavgiftslagen (2000:980) 2 kap. 26 §: 19,80 procent (Lag 2018:2085)"),
   (c1, .payroll, "Lag (1994:1920) om allmän löneavgift 3 §: 11,62 procent (Lag 2023:749)")]

/-- Socialavgiftslagen2000:980,2kap14/26/27 andtransition2000:980point5;
Lag1994:1920,1/3ss. Held parliamentary text dated2025-07-10,2024-12-11.
https://www.riksdagen.se/sv/dokument-och-lagar/dokument/svensk-forfattningssamling/socialavgiftslag-2000980_sfs-2000-980/
https://www.riksdagen.se/sv/dokument-och-lagar/dokument/svensk-forfattningssamling/lag-19941920-om-allman-loneavgift_sfs-1994-1920/
2025: born1938..1958 only10.21% pension; born1937orbefore noemployercontributions.
Below1000annualpayment perrecipient is exempt. sePrivatePayerEligible declares
all2kap6/7conditions for private nonbusiness payments below10000 (no guardian
exception or agreement to pay employercontributions). Company input is uniform.
Adultage means ageattained during2025; seEmployerBirthYear explicitly overrides
allhouseholdadults, sePayrollBirthYear describes allcompanyworkers(default1985). -/
def applicable2025 (g : CanonGlobal) (w birthYear : Int) : List (Contribution × Oecd × String) :=
  if g.year != 2025 then contribs else
  let privateExempt := g.entity != .company &&
    (g.raw.getObjValAs? Bool "sePrivatePayerEligible").toOption.getD false && w < 10000
  if w < 1000 || privateExempt || birthYear <= 1937 then [] else
  if birthYear <= 1958 then
    [({ c0 with sched := Schedule.flat 1021 }, .sscEmployer,
      "Socialavgiftslagen2kap26/27 (Lag2022:888),transition2000:980point5; Lag1994:1920s1:2025born1938..1958pension10.21%,nopayrolllevy")]
  else contribs

/-- On the household's wages: each adult, each contribution (borne by the employer). -/
def householdCharges (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else
  (g.household.adults.zipIdx.filter (fun (a, _) => 0 < a.wages)).flatMap fun (a, i) =>
    -- Socialavgiftslagen (2000:980) 2 kap. 27 §: use the declared birth year when present.
    let householdYear := (g.household.int? "seEmployerBirthYear").getD 0
    let globalYear := (g.raw.getObjValAs? Int "seEmployerBirthYear").toOption.getD 0
    let birthYear := if householdYear > 0 then householdYear else if globalYear > 0 then globalYear else 2025 - (a.age : Int)
    (applicable2025 g a.wages birthYear).map fun (c, o, st) =>
      charge o c.name a.wages id (fun x => c.amount x) (event := s!"adult {i + 1}") (level := .social)
        (bearer := .employer) (statute := st)

/-- On a company's payroll, spread evenly over its employees (ceilings per employee). -/
def companyCharges (g : CanonGlobal) : List Charge :=
  if g.entity != .company || g.company.payroll ≤ 0 then [] else
  let n : Int := max 1 (g.company.employees : Int)
  let avg := g.company.payroll / n
  let declaredYear := (g.raw.getObjValAs? Int "sePayrollBirthYear").toOption.getD 0
  let birthYear := if declaredYear > 0 then declaredYear else 1985
  (applicable2025 g avg birthYear).map fun (c, o, st) =>
    charge o c.name g.company.payroll id (fun _ => n * c.amount avg) (event := "payroll") (level := .social)
      (statute := st)

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "2200/3000 employer contributions", covers := [.payroll, .sscEmployer],
     run := fun args g prev =>
       householdCharges g ++ companyCharges g }]

def absent : List Absent :=
  []

def notes : List String := ["SE 2200/3000: riksdagen.se via copy of 2024-12-11 / 2025-07-10"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  if g.year == 2025 then
    ["2025 employer profile: adultage is ageattained duringyear, with optional seEmployerBirthYear overriding alladults; companysePayrollBirthYear(default1985) andequalannualpay apply to allworkers. Annual1000payment threshold is perrecipient from onepayer; sePrivatePayerEligible declares all2kap6/7conditions for nonbusiness privatepayments. Other reliefs, specialpaymenttypes, socialinsuranceagreements andmixedworkforce profiles are not represented."]
  else
  (if g.household.adults.any (fun a => 0 < a.wages) then ["persons over 66/67 (only ålderspensionsavgift, 2 kap. 27 §) and the young-person reductions not modelled; adults' ages not used"] else [])
  ++ (if g.entity == .company && g.company.payroll > 0 then ["company payroll spread evenly over its employees (per-employee ceilings applied to the average wage)"] else [])

#guard c0.amount 50000 == 9900
#guard c0.amount 200000 == 39600
#guard c1.amount 50000 == 5810
#guard c1.amount 200000 == 23240

end SeGlobal.Social
