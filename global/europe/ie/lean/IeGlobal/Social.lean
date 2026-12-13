import IeGlobal.Pit
import TaxKernel.Keys

/-!
# IE 2025: employer social contributions (2200) and payroll taxes (3000)

Source: Social Welfare Consolidation Act 2005, revised act (Law Reform Commission, updated to 21 January 2026, `anglo/ie/refs/swca_rev.pdf`), Social Welfare (Miscellaneous Provisions) Act 2024 (`swmp2024.txt`) and Social Welfare Act 2024 (`swa2024.txt`), irishstatutebook.ie, kept by the 1.x model.
* SWCA s. 13 (2) (d) (revised): "a contribution shall be payable by the employed contributor's employer— (i) at the rate of [..] per cent of the amount of the reckonable earnings in that week to which that payment relates where those reckonable earnings do not exceed €527 ... and (ii) at the rate of [..] per cent ... where those reckonable earnings exceed €527"
* SW(MP)A 2024 s. 3 (1): provisions amended "on and from 1 October 2024" by column (4); (2): "on and from 1 October 2025" by column (5); Table amendments 2-3 (s. 13 (2) (d) (i), (ii)): "7.8 per cent" -> "7.9 per cent" -> "8 per cent"; "10.05 per cent" -> "10.15 per cent" -> "10.25 per cent"
* Social Welfare Act 2024: "by the substitution, in subparagraph (i), of '€527' for '€496', and (b) ... in subparagraph (ii), of '€527' for '€496'"
-/

namespace IeGlobal.Social
open TaxKernel TaxKernel.Global

/-- Employer PRSI, SWCA 2005 s. 13 (2) (d): a contribution "at the rate of [x] per cent of the amount of the reckonable
earnings in that week ... where those reckonable earnings do not exceed €527" and at the higher rate "where those
reckonable earnings exceed €527": the whole week's pay at one rate (a cliff, not a band). Rates for 2025 from the
Social Welfare (Miscellaneous Provisions) Act 2024 s. 3 and Table: 7.9 % / 10.15 % on and from 1 October 2024 (col. (4)),
8 % / 10.25 % on and from 1 October 2025 (col. (5)). Threshold €527 from 1 January 2025 (Social Welfare Act 2024 s. 2 (1), in operation 1.1.2025 by s. 2 (2):
"€527" for "€496"). Year convention of the 1.x model (IeTax.Params `payWeeksAt41 = 39`): 52 equal weekly payments, the
first 39 at the January-September rate. Annual pay `w` (euros): weekly pay w / 52 exceeds €527 iff w > 52 × 527. -/
def prsiThresholdYear : Int := 52 * 527
def prsiEmployerRaw (w : Int) : Int :=
  if w ≤ 0 then 0 else
  let low := decide (w ≤ prsiThresholdYear)
  let w1 := w * 39 / 52
  let w2 := w - w1
  w1 * (if low then 790 else 1015) + w2 * (if low then 800 else 1025)

def prsiEmployer (w : Int) : Int :=
  prsiEmployerRaw w / 10000

/-- SWCA 2005 s. 13(2)(d), SW(MP)A 2024 s. 3 Table items 2-3, Social Welfare Act 2024 s. 2:
employer PRSI applies per employed contributor's weekly reckonable earnings (<= EUR 527/week
lower rate; > EUR 527/week higher rate). Spread payroll across `n` employees preserving `payroll % n`. -/
def prsiEmployerCompany (payroll n : Int) : Int :=
  if payroll ≤ 0 then 0 else
  let cnt := max 1 n
  let avg := payroll / cnt
  let rem := payroll % cnt
  ((cnt - rem) * prsiEmployerRaw avg + rem * prsiEmployerRaw (avg + 1)) / 10000

/-- Extract company headcount from `company.employees` with fallbacks to `company.substance.employees`,
`substance.employees`, root `employees`, and common count aliases (SWCA 2005 s. 13(2)(d)). -/
def companyEmployees (g : CanonGlobal) : Int :=
  let posJson (j : Lean.Json) (k : String) : Option Int :=
    match (j.getObjValAs? Int k).toOption with
    | some v => if v > 0 then some v else none
    | none =>
      match (j.getObjValAs? (Array Lean.Json) k).toOption with
      | some arr => if arr.size > 0 then some (arr.size : Int) else none
      | none => none
  if g.company.employees > 0 then (g.company.employees : Int) else
  let co := g.raw.getObjValD TaxKernel.K.«company».name
  let cands : List (Option Int) := [
    posJson (co.getObjValD TaxKernel.K.«substance».name) "employees",
    posJson (g.raw.getObjValD TaxKernel.K.«substance».name) "employees",
    posJson g.raw "employees",
    posJson co "employeeCount", posJson co "headcount", posJson co "staff", posJson co "workers",
    posJson g.raw "employeeCount", posJson g.raw "headcount"
  ]
  (cands.findSome? id).getD 1

/-- SWCA 2005 Sch. 1 Pt. 2 para. 5 & S.I. No. 312/1996 arts. 88(1), 90 (DSP PRSI Classes,
gov.ie, updated 5 June 2025): reckonable pay of less than €38 a week is employment of
inconsiderable extent (Class J, occupational injuries only). On the 52-equal-weeks
convention, weekly pay < €38 iff annual wages < 52 * 38 (€1,976). -/
def prsiClassJThresholdYear : Int := 52 * 38

-- SWCA 2005 ss. 3(1)(a),(c), 12(1)(a)(i)-(ii) (substituted by SW(MP)A 2023 s. 30), Sch. 1 Pt. 2 para. 5 &
-- S.I. No. 312/1996 arts. 88(1)(a),(c), 90 (art. 88(1)(a) substituted by S.I. No. 34/2024 art. 3(b), eff. 1 Jan 2024):
-- Class J applies to employment: (1) under age 16 (s. 12(1)(a)(i)); (2) < EUR 38/week (art. 90);
-- (3) attained age 70 (art. 88(1)(a)(ii)); (4) attained pensionable age (66) and born before 1 Jan 1958
-- (explicit iePrsiBirthYear < 1958, or implied mathematically when year - age <= 1957: age >= 68 in 2025, >= 69 in 2026);
-- (5) attained pensionable age (66) and awarded State pension (contributory) (art. 88(1)(a)(ii)).
-- Persons aged 66-69 born on/after 1 Jan 1958 without an SPC award continue in Class A under s. 12(1)(a)(ii).
def isHouseholdClassJ (year : Int) (h : HouseholdLine) (i : Nat) (w : Int) : Bool :=
  let ageClassJ := match h.adults[i]? with
    | some a =>
      if a.age < 16 || a.age ≥ 70 then true
      else if a.age ≥ IeTax.prsiAgeLimit then
        let spcAwarded := IeTax.statePensionContributoryAwarded h i == some true
        let bornPre1958 := year - (a.age : Int) ≤ 1957 ||
          (match IeTax.prsiBirthYear h i with | some b => b < 1958 | none => false)
        spcAwarded || bornPre1958
      else false
    | none => false
  IeTax.prsiClassJEmployment h i ||
    ((year == 2025 || year == 2026) && 0 < w && (w < prsiClassJThresholdYear || ageClassJ))

/-- SI312/1996 art.88(2)(a)(ii), amended by SI534/2024 art.4, Table19:
"0.6 percent" from 1Oct2024, "0.7 percent" from 1Oct2025,
"0.85 percent" from 1Oct2026. Existing 52-week equal-pay profile,
39 weeks before October; whole-euro charge. -/
def prsiEmployerJRaw (year w : Int) : Int :=
  if w ≤ 0 || (year != 2025 && year != 2026) then 0 else
  let w1 := w * 39 / 52
  let w2 := w - w1
  let first := if year == 2025 then 60 else 70
  let second := if year == 2025 then 70 else 85
  w1 * first + w2 * second

def prsiEmployerJ (year w : Int) : Int :=
  prsiEmployerJRaw year w / 10000

/-- SWCA 2005 Sch. 1 Pt. 2 para. 5 & S.I. No. 312/1996 arts. 88(1),(2)(a)(ii), 90 (S.I. No. 534/2024 art. 4 Table 19):
company employer PRSI Class J across `n` employees preserving `payroll % n`. -/
def prsiEmployerJCompany (year payroll n : Int) : Int :=
  if payroll ≤ 0 then 0 else
  let cnt := max 1 n
  let avg := payroll / cnt
  let rem := payroll % cnt
  ((cnt - rem) * prsiEmployerJRaw year avg + rem * prsiEmployerJRaw year (avg + 1)) / 10000

def classJStatute : String :=
  "SI312/1996 art.88(1)/(2)(a); SI534/2024 art.4(a)/(b)/(c), Table19: employer-only0.6% then0.7% in2025,0.7% then0.85% in2026; declared eligible whole-year employment,52equalweeklypayments39beforeOctober"

/-- Company workers share the declared status; owner employment is separate. -/
def companyClassJ (g : CanonGlobal) : Bool :=
  (g.year == 2025 || g.year == 2026) &&
    ((g.raw.getObjValD TaxKernel.K.«company».name).getObjValAs? Bool "iePrsiClassJ").toOption.getD false

def contribs : List (String × (Int → Int) × Oecd × String) :=
  [("Employer PRSI (Class A)", prsiEmployer, .sscEmployer, "Social Welfare Consolidation Act 2005 s. 13 (2) (d) (i)-(ii), as amended by SW(MP)A 2024 s. 3 and Table cols. (4)-(5): 7.9 % / 10.15 % to 30.9.2025, 8 % / 10.25 % from 1.10.2025, the whole week's pay at one rate; weekly threshold €527 (Social Welfare Act 2024)")]

/-- On the household's wages: each adult, each contribution (borne by the employer). -/
def householdCharges (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else
  (g.household.adults.zipIdx.filter (fun (a, _) => 0 < a.wages)).flatMap fun (a, i) =>
    if isHouseholdClassJ g.year g.household i a.wages then
      [charge .sscEmployer "Employer PRSI (Class J)" a.wages id
        (fun w => prsiEmployerJ g.year w) (event := s!"adult {i + 1}")
        (level := .social) (bearer := .employer) (statute := classJStatute)]
    else contribs.map fun (nm, f, o, st) =>
      charge o nm a.wages id (fun x => f x) (event := s!"adult {i + 1}") (level := .social)
        (bearer := .employer) (statute := st)

/-- On a company's payroll, spread evenly over its employees (SWCA 2005 s. 13(2)(d); Sch. 1 Pt. 2 para. 5 &
S.I. No. 312/1996 arts. 88(1),(2)(a)(ii), 90 for < EUR 38/week inconsiderable-extent Class J). -/
def companyCharges (g : CanonGlobal) : List Charge :=
  if g.entity != .company || g.company.payroll ≤ 0 then [] else
  let n : Int := companyEmployees g
  let avg := g.company.payroll / n
  let rem := g.company.payroll % n
  let allLow := (g.year == 2025 || g.year == 2026) &&
    ((rem == 0 && avg < prsiClassJThresholdYear) || (rem > 0 && avg + 1 < prsiClassJThresholdYear))
  let classASt := "Social Welfare Consolidation Act 2005 s. 13 (2) (d) (i)-(ii), as amended by SW(MP)A 2024 s. 3 and Table cols. (4)-(5): 7.9 % / 10.15 % to 30.9.2025, 8 % / 10.25 % from 1.10.2025, the whole week's pay at one rate; weekly threshold €527 (Social Welfare Act 2024)"
  if companyClassJ g || allLow then
    [charge .sscEmployer "Employer PRSI (Class J)" g.company.payroll id
      (fun _ => prsiEmployerJCompany g.year g.company.payroll n) (event := "payroll")
      (level := .social) (statute := classJStatute)]
  else if (g.year == 2025 || g.year == 2026) && avg < prsiClassJThresholdYear && rem > 0 then
    let lowPay := (n - rem) * avg
    let hiPay := rem * (avg + 1)
    [charge .sscEmployer "Employer PRSI (Class J)" lowPay id
      (fun _ => ((n - rem) * prsiEmployerJRaw g.year avg) / 10000) (event := "payroll")
      (level := .social) (statute := classJStatute),
     charge .sscEmployer "Employer PRSI (Class A)" hiPay id
      (fun _ => (rem * prsiEmployerRaw (avg + 1)) / 10000) (event := "payroll")
      (level := .social) (statute := classASt)]
  else
    [charge .sscEmployer "Employer PRSI (Class A)" g.company.payroll id
      (fun _ => prsiEmployerCompany g.company.payroll n) (event := "payroll") (level := .social)
      (statute := classASt)]

/-- National Training Fund Act2000 ss.1,3,4(1),(4), as amended by
Social Welfare (No.2) Act2019 s.29 from1January2020: uncapped employer1%.
https://www.irishstatutebook.ie/eli/2019/act/48/section/29/enacted/en/html
https://revisedacts.lawreform.ie/eli/2000/act/41/revised/en/html
NTFAct1 excludes specified public-service/occupational-only employment;
s.4(4) exempts the qualifying employer PRSI exemption period.
Liable employment and exemption are explicit facts: existing ClassA PRSI
calculation does not determine NTF eligibility. Company workers share status.
This levy finances training and is a3000payroll charge, separate from PRSI. -/
def ntf (g : CanonGlobal) : List Charge :=
  if g.year != 2025 && g.year != 2026 then [] else
  -- The registered household record carries these facts in wrapped payloads.
  -- Legacy root facts take precedence; owner employment facts do not establish
  -- the status of a company's payroll.
  let explicitFact (key : String) : Option Bool :=
    match (g.raw.getObjValAs? Bool key).toOption with
    | some b => some b
    | none =>
      if g.entity == .company then
        ((g.raw.getObjValD TaxKernel.K.«company».name).getObjValAs? Bool key).toOption
      else g.household.bool? key
  -- NTF Act 2000 ss. 3, 4(1) (substituted by Social Welfare and Pensions Act 2011 s. 23(1)(b)
  -- and Social Welfare (No. 2) Act 2019 s. 29): payable by every employer at 1.0% of reckonable
  -- earnings with no annual earnings floor; defaults to liable when omitted for both household
  -- and company employers unless explicitly excluded (ieNtfLiableEmployment=false) or exempt (s. 4(4)).
  let explicitLiable := explicitFact "ieNtfLiableEmployment"
  let liable := explicitLiable.getD true
  let exempt := (explicitFact "ieNtfPrsiExemption").getD false
  if !liable || exempt then [] else
  -- NTF Act 2000 s. 1(1)(b) excludes employed contributors under S.I. No. 312/1996
  -- art. 88(1) (Class J). When ieNtfLiableEmployment is explicitly declared true,
  -- only explicit Class J excludes wages (not the inferred <€38/wk 52-week floor).
  let wages := if g.entity == .company then
      if companyClassJ g then 0
      else match explicitLiable with
        | some true => pos g.company.payroll
        | _ =>
          let pay := pos g.company.payroll
          if pay == 0 then 0 else
          let n : Int := companyEmployees g
          let avg := pay / n
          let rem := pay % n
          let allLow := (rem == 0 && avg < prsiClassJThresholdYear) ||
            (rem > 0 && avg + 1 < prsiClassJThresholdYear)
          if allLow then 0
          else if avg < prsiClassJThresholdYear && rem > 0 then rem * (avg + 1)
          else pay
    else (g.household.adults.zipIdx.map (fun (a, i) =>
      let excluded := match explicitLiable with
        | some true => IeTax.prsiClassJEmployment g.household i
        | _ => isHouseholdClassJ g.year g.household i a.wages
      if excluded then 0 else pos a.wages)).foldl (· + ·) 0
  if wages <= 0 then [] else
  -- OECD Revenue Statistics: Ireland NTF is classified under 2200 (employer
  -- social security contributions) for household; company retains 3000.
  let oecd := if g.entity == .company then Oecd.payroll else Oecd.sscEmployer
  [charge oecd "National Training Fund levy (1%)" wages id
    (fun b => divR .down (100 * b) BP) (event := "payroll")
    (bearer := if g.entity == .company then .entity else .employer)
    (statute := "NTFAct2000 ss.1,3,4(1)/(4); SocialWelfare(No.2)Act2019s29:1%from1January2020, liable nonexempt reckonable earnings")]

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "2200/3000 employer contributions", covers := [.sscEmployer, .payroll],
     run := fun args g prev =>
       householdCharges g ++ companyCharges g ++ ntf g }]

def absent : List Absent :=
  []

def notes : List String := ["IE 2200/3000: 2025: SW(MP)A 2024 cols. (4)-(5); Social Welfare Act 2024 threshold"]

set_option linter.unusedVariables false in
/-- Company workers have independent declared status; owner status is not their basis. -/
def classJUnsupported (g : CanonGlobal) : List String :=
  if g.entity == .company then
    if companyClassJ g then
      ["Class J statutory basis not represented (S.I.312/1996 art.88(1)): pension/age, subsidiary employment (art.89 and Schedule C), employment of inconsiderable extent (arts.90,91,95), or prescribed course (SWCA71(10)). Results are conditional on the declared qualification. Annual pay does not establish weekly aggregate earnings, concurrent employment or systematic short-time conditions. Company worker basis is independent of the owner."] else []
  else IeTax.classJUnsupported g.household

def unsupportedBase (args : List String) (g : CanonGlobal) : List String :=
  if g.year != 2025 then
    (if g.household.adults.any (fun a => 0 < a.wages) then ["National Training Fund levy (1 %, collected with employer PRSI; NTF Act 2000 s. 2 not read) and the 2025 weekly pay pattern (evenly paid, 39 weeks at the January-September rate) taken by convention"] else [])
    ++ (if g.entity == .company && g.company.payroll > 0 then ["company payroll spread evenly over its employees"] else [])
  else
    (if g.household.adults.any (fun a => 0 < a.wages) then ["The 2025 weekly pay pattern (evenly paid, 39 weeks at the January-September rate) taken by convention"] else [])
    ++ (if g.entity == .company && g.company.payroll > 0 then ["company payroll spread evenly over its employees"] else [])
    ++ ["2025 National Training Fund levy (1%, NTF Act 2000 ss. 1, 3, 4(1)) applies by default to liable non-Class-J payroll unless ieNtfLiableEmployment=false or ieNtfPrsiExemption=true (s. 4(4)). Household wage aggregation assumes all included employment has the declared status; company workers share it. Weekly rounding and special employer income-tax agreements under s.4(14) are not represented."]


def unsupported (args : List String) (g : CanonGlobal) : List String :=
  classJUnsupported g ++ unsupportedBase args g

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard prsiEmployer 20000 == 1585
#guard prsiEmployer 27404 == 2171
#guard prsiEmployer 27405 == 2788
#guard prsiEmployer 60000 == 6105
#guard prsiEmployerCompany 54808 2 == 4343
#guard prsiEmployerCompany 54808 1 == 5576
#guard prsiClassJThresholdYear == 1976
#guard prsiEmployerJ 2025 869 == 5
#guard prsiEmployerJ 2025 1931 == 12
#guard prsiEmployerJ 2026 1500 == 11
#guard prsiEmployerJCompany 2025 500 1 == 3 && prsiEmployerJCompany 2026 500 1 == 3
#guard prsiEmployerJCompany 2025 1000 2 == 6 && prsiEmployerJCompany 2026 1000 2 == 7
-- SWCA 2005 s. 12(1)(a)(i)-(ii) (SW(MP)A 2023 s. 30), S.I. No. 312/1996 art. 88(1)(a) (S.I. No. 34/2024 art. 3(b)):
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard !isHouseholdClassJ 2025 { id := "g", year := 2025, adults := [{ age := 65, wages := 30000 }] } 0 30000
#guard !isHouseholdClassJ 2025 { id := "g", year := 2025, adults := [{ age := 66, wages := 30000 }] } 0 30000
#guard isHouseholdClassJ 2025 { id := "g", year := 2025, adults := [{ age := 68, wages := 30000 }] } 0 30000
#guard isHouseholdClassJ 2026 { id := "g", year := 2026, adults := [{ age := 69, wages := 30000 }] } 0 30000
#guard isHouseholdClassJ 2026 { id := "g", year := 2026, adults := [{ age := 70, wages := 30000 }] } 0 30000
#guard isHouseholdClassJ 2025 { id := "g", year := 2025, adults := [{ age := 67, wages := 30000 }], raw := Lean.Json.mkObj [("adults", Lean.Json.arr #[Lean.Json.mkObj [("age", 67), ("wages", 30000), ("iePrsiBirthYear", 1957)]])] } 0 30000
#guard !isHouseholdClassJ 2025 { id := "g", year := 2025, adults := [{ age := 67, wages := 30000 }], raw := Lean.Json.mkObj [("adults", Lean.Json.arr #[Lean.Json.mkObj [("age", 67), ("wages", 30000), ("iePrsiBirthYear", 1958), ("ieStatePensionContributoryAwarded", false)]])] } 0 30000
#guard isHouseholdClassJ 2026 { id := "g", year := 2026, adults := [{ age := 67, wages := 30000 }], raw := Lean.Json.mkObj [("adults", Lean.Json.arr #[Lean.Json.mkObj [("age", 67), ("wages", 30000), ("iePrsiBirthYear", 1959), ("ieStatePensionContributoryAwarded", true)]])] } 0 30000

end IeGlobal.Social
