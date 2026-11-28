import DkGlobal.Pit

/-!
# DK 2025: employer social contributions (2200) and payroll taxes (3000)

Source: the dated statute quotes carried by the 1.x model's parameters (`lean/DKTax/Params.lean`, rounds 15: BEK nr 1621 af 12/12/2023 read from retsinformation.dk, `nordic/dk/refs/web/atp_bek_2023_1621.xml`).
* BEK nr 1621 af 12/12/2023 § 2, stk. 1: "Det almindelige årsbidrag udgør 3.564 kr. (A-satsen)"; Bilag 1, månedslønnede "Mindst 117 (fuldtid) 99 198 297"; § 13: "træder i kraft den 1. januar 2024"
* ATP-loven § 15, stk. 6: "Arbejdsgiveren betaler 2/3 af bidraget og medlemmet 1/3" (1.x `atpEmployer := 2376` for 2025)
-/

namespace DkGlobal.Social
open TaxKernel TaxKernel.Global

/-- ATP, full-time (A-sats): BEK nr 1621 af 12/12/2023 § 2, stk. 1 "Det almindelige årsbidrag udgør 3.564 kr.
(A-satsen)" (in force 1.1.2024, unchanged for 2025); ATP-loven § 15, stk. 6 "Arbejdsgiveren betaler 2/3 af bidraget":
2.376 kr. a year, a fixed amount per full-time employee, not a share of the pay. -/
def atpEmployer (wages : Int) : Int := if 0 < wages then 2376 else 0

def atpRateClass (g : CanonGlobal) : String :=
  (g.raw.getObjValAs? String "dkAtpRateClass").toOption.getD "A"

def atpHoursKnown (g : CanonGlobal) : Bool :=
  (g.raw.getObjValAs? Bool "dkAtpMonthlyHoursKnown").toOption.getD false

def atpHours (g : CanonGlobal) : Option Int :=
  (g.raw.getObjValAs? Int "dkAtpMonthlyHours").toOption

def usesMonthlyAtp (g : CanonGlobal) : Bool :=
  g.year == 2025 || (g.year == 2026 && ["A", "C", "E", "F"].contains (atpRateClass g) && atpHoursKnown g && -- ATP-loven § 15; ATP's published 2026 monthly tables
    (atpHours g).any (fun hours => 0 ≤ hours))

/-- BEK nr 1621/2023 §§ 2–5 and bilag 1–6 (2025); ATP-loven § 15 and ATP's
2026 monthly A/C/E/F tables: "Under 39 timer" — "0,00" employer contribution.
Monthly employer amounts in hundredths of DKK, for covered employees. B-F
require final public-sector rate classification; B and D are only implemented for 2025.
Hours include paid/credited absences.
https://www.retsinformation.dk/eli/lta/2023/1621
Annual12-month constant hours/class only; round the final aggregate once. -/
def atpMonthly (g : CanonGlobal) : Int :=
  let full : Int := match atpRateClass g with
    | "B" => 6480
    | "C" => 13320
    | "D" => 11400
    | "E" => 15480
    | "F" => 17640
    | _ => 19800
  let hours := if atpHoursKnown g then (atpHours g).getD 0 else 117
  if hours >= 117 then full else if hours >= 78 then full * 2 / 3
  else if hours >= 39 then full / 3 else 0

def atpStatute (g : CanonGlobal) (legacy : String) : String :=
  if g.year == 2025 then "BEK1621/2023 sections2-5,annexes1-6;monthly employer ATP A-F by39/78/117hours;constant12months"
  else if usesMonthlyAtp g then s!"ATP-loven § 15; borger.dk 2026 monthly employer {atpRateClass g}-rate by 39/78/117 hours; constant 12 months"
  else legacy

def contribs : List (String × (Int → Int) × Oecd × String) :=
  [("ATP-bidrag (arbejdsgiverandel)", atpEmployer, .sscEmployer, "ATP-loven § 15, stk. 6 (arbejdsgiveren betaler 2/3); BEK nr 1621 af 12/12/2023 § 2, stk. 1 (A-satsen 3.564 kr. årligt): 2.376 kr.")]

/-- On the household's wages: each adult, each contribution (borne by the employer). -/
def householdCharges (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else
  (g.household.adults.zipIdx.filter (fun (a, _) => 0 < a.wages)).flatMap fun (a, i) =>
    contribs.map fun (nm, f, o, st) =>
      charge o nm a.wages id (fun x => if usesMonthlyAtp g then divR .down (12 * atpMonthly g) 100 else f x) (event := s!"adult {i + 1}") (level := .social)
        (bearer := .employer) (statute := atpStatute g st)

/-- On a company's payroll, spread evenly over its employees. -/
def companyCharges (g : CanonGlobal) : List Charge :=
  if g.entity != .company || g.company.payroll ≤ 0 then [] else
  let n : Int := max 1 (g.company.employees : Int)
  let avg := g.company.payroll / n
  contribs.map fun (nm, f, o, st) =>
    charge o nm g.company.payroll id (fun _ => if usesMonthlyAtp g then divR .down (n * 12 * atpMonthly g) 100 else n * f avg) (event := "payroll") (level := .social)
      (statute := atpStatute g st)

/-- LAL2(2),4(2)(1),5(2), primaryconsolidation1079/2013 and
rateamendment792/2013section8,effective2014,15.3%from2021onward.
https://www.retsinformation.dk/eli/lta/2013/1079
https://www.retsinformation.dk/eli/lta/2013/792
The read2026Skatlegalamendmenthistory lists no subsequent financialrate
change through2025. Only purefinancialmethod2, legallynonexemptactivities
withpaidemployees, is represented. Eligibility is a final declaredfact.
company.payroll is the complete taxablebase (includingpension/noncashwhere
applicable, netoflawfulrefunds/exclusions). Threshold is annual80000DKK;
crossing it makes the entirebase taxable, not merely the excess. -/
def financial2025 (g : CanonGlobal) : List Charge :=
  if g.year != 2025 || g.entity != .company ||
      !((g.raw.getObjValAs? Bool "dkFinancialPayrollLiable").toOption.getD false) then [] else
  let wages := pos g.company.payroll
  [charge .payroll "Lønsumsafgift (finansielle virksomheder)" wages id
    (fun b => if b <= 80000 then 0 else divR .down (1530 * b) BP)
    (bearer := .entity)
    (statute := "LAL2(2),4(2)(1),5(2);Law792/2013s8:15.3%from2021onward,fullannualbaseifabove80000DKK")]

def financialFamily2025 : Family :=
  { name := "3000 Lønsumsafgift financial sector", covers := [.payroll],
    run := fun _ g _ => financial2025 g }

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "2200/3000 employer contributions", covers := [.sscEmployer],
     run := fun args g prev =>
       householdCharges g ++ companyCharges g }, financialFamily2025]

def absent : List Absent :=
  []

def notes : List String := ["DK 2200/3000: BEK nr 1621 af 12/12/2023 (A-sats for 2024, still in force in 2025)"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if g.household.adults.any (fun a => 0 < a.wages) then [(if g.year == 2025 then "ATP defaults to full-time monthly A-sats. dkAtpMonthlyHoursKnown=true activates declared paid/credited monthlyhours; dkAtpRateClass B-F requires final public-sector classification. Constant hours/class for12months and covered employees assumed; company workers share these facts. Weekly,fortnightly,casual,multiple-employer,age/foreign exemptions and partial-year rules remain unrepresented. AUB,AES,Barsel.dk,finansieringsbidrag and other payroll-tax methods remain unrepresented; financialmethod2 requires an explicitcompanyprofile." else "Employer ATP uses declared monthly A/C/E/F class and known credited hours for 12 months in 2026; C/E/F require final public-sector classification. Other cases retain the full-time A assumption. AUB, AES, Barsel.dk, finansieringsbidrag and lønsumsafgift are not modelled.") ++
    " Under ATP-loven § 15(6), a confirmed private A-rate employee with twelve equal monthly periods uses both table shares. Declare dkAtpCoveredAnnualMonthly and the rate and hours at the root for one adult, or on each covered worker in a two-adult household; employer hours alone do not set employee ATP."] else [])
  ++ (if g.entity == .company && g.company.payroll > 0 then [(if g.year == 2025 then "Company ATP assumes all declared workers covered for12months, sharing dkAtpMonthlyHoursKnown/hours and final dkAtpRateClass; full-time A bydefault. Headcount missing/zero retains one-worker default; mixedclasses, partialyears and exemptions unrepresented." else "Company payroll is spread evenly across employees. The 2026 monthly ATP route assumes all employees are covered and share the declared class and credited hours for 12 months.")] else [])
  ++ (if g.year == 2025 && g.entity == .company then ["Financialmethod2payrolltax requires dkFinancialPayrollLiable=true, declaring paidemployment in nonexemptfinancialactivities underLAL4(2)(1). company.payroll must be the complete liablewagebase including applicablepensions/noncash and netoflawfulexclusions/refunds. No automaticmixedsectorallocation, othermethods, monthlyrounding or income-taxdeduction interaction. Annualbase<=80000DKK is exempt; above it,15.3%onfullbase."] else [])

#guard atpEmployer 0 == 0
#guard atpEmployer 50000 == 2376
#guard atpEmployer 500000 == 2376

end DkGlobal.Social
