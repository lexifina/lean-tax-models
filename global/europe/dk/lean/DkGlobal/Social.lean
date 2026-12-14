import DkGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead
import DkGlobal.FamilyIds
import DkGlobal.ChargeIds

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

/-- BEK nr 1621 af 12/12/2023 § 3, stk. 6–7 & Bilag 1 (A-sats, månedslønnede); ATP-loven
(LBK nr 976 af 05/11/2026) § 15, stk. 6; borger.dk 2026 timelønssats (mænd 258,69 kr. = 25869 øre,
kvinder 233,62 kr. = 23362 øre). When working hours cannot be determined ("Hvis en lønmodtagers
arbejdstimer ikke kan opgøres, beregnes det timetal, der skal betales ATP-bidrag for, jf. stk. 1,
ved at dividere indtægten i lønperioden hos samme arbejdsgiver med en timeløn for henholdsvis mænd
og kvinder"), implied monthly hours = (annual wages / 12) / timelønssats across 12 equal months,
mapped to the Bilag 1 tiers (< 39 h/mo = 0, 39–<78 = 1/3, 78–<117 = 2/3, >= 117 = full A-sats).
Returns `(employee, employer)` annual DKK; defaults to the male divisor when sex is unstated. -/
def isFemaleSex (s : String) : Bool :=
  let t := (String.ofList (s.toList.filter (!·.isWhitespace))).toLower
  t == "f" || t == "female" || t == "k" || t == "kvinde" || t == "woman"

def adultSexJson (a : Lean.Json) : String :=
  (a.getObjValAs? String "sex").toOption.getD ((a.getObjValAs? String "gender").toOption.getD "")

def adultSex (g : CanonGlobal) (i : Nat) : String :=
  match (TaxKernel.K.«adults».arr g.household.raw)[i]? with
  | some a => adultSexJson a
  | none => ""

def adultAtpExplicit (g : CanonGlobal) (i : Nat) : Bool :=
  match (TaxKernel.K.«adults».arr g.household.raw)[i]? with
  | some a => TaxKernel.K.«dkAtpMonthlyHoursKnown».bool a || (a.getObjVal? TaxKernel.K.«atpEmployer».name).isOk || (a.getObjVal? TaxKernel.K.«atpOwn».name).isOk
  | none => false

def atpUnknownHours2026 (wages : Int) (sex : String) : Int × Int :=
  if wages <= 0 then (0, 0) else
  let rateCents : Int := if isFemaleSex sex then 23362 else 25869
  let scaled : Int := wages * 100
  if scaled >= 117 * 12 * rateCents then (1188, 2376)
  else if scaled >= 78 * 12 * rateCents then (792, 1584)
  else if scaled >= 39 * 12 * rateCents then (396, 792)
  else (0, 0)

def isConventionMode (args : List String) (g : CanonGlobal) : Bool :=
  args.contains "--oecd" || args.contains "--euromod" ||
    TaxKernel.K.«oecd».bool g.household.raw || TaxKernel.K.«oecd».bool g.raw

def usesUnknownHours2026 (args : List String) (g : CanonGlobal) : Bool :=
  g.year == 2026 && !usesMonthlyAtp g && !atpHoursKnown g && !isConventionMode args g

/-- On the household's wages: each adult, each contribution (borne by the employer). -/
def householdCharges (args : List String) (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else
  (g.household.adults.zipIdx.filter (fun (a, _) => 0 < a.wages)).flatMap fun (a, i) =>
    let useDiv := usesUnknownHours2026 args g && !adultAtpExplicit g i
    let sex := adultSex g i
    contribs.map fun (nm, f, o, st) =>
      { charge o nm a.wages id
        (fun x =>
          if useDiv then (atpUnknownHours2026 x sex).2
          else if usesMonthlyAtp g then divR .down (12 * atpMonthly g) 100
          else f x)
        (event := s!"adult {i + 1}") (level := .social) (bearer := .employer)
        (chargeId := some DkGlobal.ChargeIds.AtpBidragArbejdsgiverandel)
        (statute := if useDiv then "BEK nr 1621/2023 § 3, stk. 6-7 & bilag 1 (A-sats); ATP-loven § 15, stk. 6; borger.dk 2026 timelønssats (258,69/233,62 kr.)" else atpStatute g st) with adult := some i }

/-- On a company's payroll, spread evenly over its employees. -/
def companyCharges (g : CanonGlobal) : List Charge :=
  if g.entity != .company || g.company.payroll ≤ 0 then [] else
  let n : Int := max 1 (g.company.employees : Int)
  let avg := g.company.payroll / n
  contribs.map fun (nm, f, o, st) =>
    charge o nm g.company.payroll id (fun _ => if usesMonthlyAtp g then divR .down (n * 12 * atpMonthly g) 100 else n * f avg) (event := "payroll") (level := .social)
      (statute := atpStatute g st) (chargeId := some DkGlobal.ChargeIds.AtpBidragArbejdsgiverandel)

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
  [{ name := "2200/3000 employer contributions", id := some DkGlobal.FamilyIds.fam22003000EmployerContributions, covers := [.sscEmployer],
     run := fun args g prev =>
       householdCharges args g ++ companyCharges g }, financialFamily2025]

def absent : List Absent :=
  []

def notes : List String := ["DK 2200/3000: BEK nr 1621 af 12/12/2023 (A-sats for 2024, still in force in 2025)"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if g.household.adults.any (fun a => 0 < a.wages) then [(if g.year == 2025 then "ATP defaults to full-time monthly A-sats. dkAtpMonthlyHoursKnown=true activates declared paid/credited monthlyhours; dkAtpRateClass B-F requires final public-sector classification. Constant hours/class for12months and covered employees assumed; company workers share these facts. Weekly,fortnightly,casual,multiple-employer,age/foreign exemptions and partial-year rules remain unrepresented. AUB,AES,Barsel.dk,finansieringsbidrag and other payroll-tax methods remain unrepresented; financialmethod2 requires an explicitcompanyprofile." else "Employer ATP uses declared monthly A/C/E/F class and known credited hours for 12 months in 2026; C/E/F require final public-sector classification. Other cases retain the full-time A assumption. AUB, AES, Barsel.dk, finansieringsbidrag and lønsumsafgift are not modelled.") ++
    " Under ATP-loven § 15(6), a confirmed private A-rate employee with twelve equal monthly periods uses both table shares. Declare dkAtpCoveredAnnualMonthly and the rate and hours at the root for one adult, or on each covered worker in a two-adult household; employer hours alone do not set employee ATP."] else [])
  ++ (if g.entity == .company && g.company.payroll > 0 then [(if g.year == 2025 then "Company ATP assumes all declared workers covered for12months, sharing dkAtpMonthlyHoursKnown/hours and final dkAtpRateClass; full-time A bydefault. Headcount missing/zero retains one-worker default; mixedclasses, partialyears and exemptions unrepresented." else "Company payroll is spread evenly across employees. The 2026 monthly ATP route assumes all employees are covered and share the declared class and credited hours for 12 months.")] else [])
  ++ (if g.year == 2025 && g.entity == .company then ["Financialmethod2payrolltax requires dkFinancialPayrollLiable=true, declaring paidemployment in nonexemptfinancialactivities underLAL4(2)(1). company.payroll must be the complete liablewagebase including applicablepensions/noncash and netoflawfulexclusions/refunds. No automaticmixedsectorallocation, othermethods, monthlyrounding or income-taxdeduction interaction. Annualbase<=80000DKK is exempt; above it,15.3%onfullbase."] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard atpEmployer 0 == 0
#guard atpEmployer 50000 == 2376
#guard atpEmployer 500000 == 2376
#guard atpUnknownHours2026 0 "" == (0, 0)
#guard atpUnknownHours2026 1 "" == (0, 0)
#guard atpUnknownHours2026 121066 "" == (0, 0)
#guard atpUnknownHours2026 121067 "" == (396, 792)
#guard atpUnknownHours2026 242133 "" == (396, 792)
#guard atpUnknownHours2026 242134 "" == (792, 1584)
#guard atpUnknownHours2026 363200 "" == (792, 1584)
#guard atpUnknownHours2026 363201 "" == (1188, 2376)
#guard atpUnknownHours2026 109334 "female" == (0, 0)
#guard atpUnknownHours2026 109335 "female" == (396, 792)
#guard atpUnknownHours2026 218669 "female" == (792, 1584)
#guard atpUnknownHours2026 328003 "female" == (1188, 2376)

end DkGlobal.Social
