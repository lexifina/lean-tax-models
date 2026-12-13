import SkGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# SK 2025: employer social contributions (2200) and payroll taxes (3000)

Source: Slov-Lex (official), versions effective 2025-01-01: zákon 461/2003 Z. z. o sociálnom poistení (`sk/law/z461_2003_20250101.html`), zákon 580/2004 Z. z. o zdravotnom poistení (`sk/law/z580_2004_20250101.html`).
* § 130: "Sadzba poistného na nemocenské poistenie je pre ... b) zamestnávateľa 1,4 % z vymeriavacieho základu"; § 131 (1): "b) zamestnávateľa za zamestnanca 14 %"; § 132: "b) zamestnávateľa 3 %"
* § 133: "Sadzba poistného na úrazové poistenie pre zamestnávateľa je 0,8 %"; § 135: garančné "0,25 %"; § 136 b) 1.: zamestnávateľ, ktorý platí poistné na financovanie podpory, "0,5 %"; § 136a: "0,5 %"; § 137 a): "zamestnávateľa 4,75 %"
* zákon 580/2004 § 38ezg ods. 4 písm. c) overrides § 12 ods. 1 písm. d) in 2025:
  "pre zamestnávateľa 11 % z vymeriavacieho základu"; disability rate "5,5 %" (not modelled).
  Official https://static.slov-lex.sk/static/SK/ZZ/2004/580/20250101.html; held HTML SHA256
  773ac81d2c59a7ec2e8596141e437945b244edecd7a67b0d5b8e3b17551f6821.
-/

namespace SkGlobal.Social
open TaxKernel TaxKernel.Global

def c0 : Contribution := { name := "Nemocenské poistenie (zamestnávateľ)", sched := Schedule.flat 140, ceiling := -1 }

-- provenance: property (well-formedness of the parameter record)
theorem c0_valid : TaxKernel.Contribution.wf c0 = true := by decide
def c1 : Contribution := { name := "Starobné poistenie (zamestnávateľ)", sched := Schedule.flat 1400, ceiling := -1 }

-- provenance: property (well-formedness of the parameter record)
theorem c1_valid : TaxKernel.Contribution.wf c1 = true := by decide
def c2 : Contribution := { name := "Invalidné poistenie (zamestnávateľ)", sched := Schedule.flat 300, ceiling := -1 }

-- provenance: property (well-formedness of the parameter record)
theorem c2_valid : TaxKernel.Contribution.wf c2 = true := by decide
def c3 : Contribution := { name := "Úrazové poistenie", sched := Schedule.flat 80, ceiling := -1 }

-- provenance: property (well-formedness of the parameter record)
theorem c3_valid : TaxKernel.Contribution.wf c3 = true := by decide
def c4 : Contribution := { name := "Garančné poistenie", sched := Schedule.flat 25, ceiling := -1 }

-- provenance: property (well-formedness of the parameter record)
theorem c4_valid : TaxKernel.Contribution.wf c4 = true := by decide
def c5 : Contribution := { name := "Poistenie v nezamestnanosti (zamestnávateľ)", sched := Schedule.flat 50, ceiling := -1 }

-- provenance: property (well-formedness of the parameter record)
theorem c5_valid : TaxKernel.Contribution.wf c5 = true := by decide
def c6 : Contribution := { name := "Poistné na financovanie podpory", sched := Schedule.flat 50, ceiling := -1 }

-- provenance: property (well-formedness of the parameter record)
theorem c6_valid : TaxKernel.Contribution.wf c6 = true := by decide
def c7 : Contribution := { name := "Rezervný fond solidarity (zamestnávateľ)", sched := Schedule.flat 475, ceiling := -1 }

-- provenance: property (well-formedness of the parameter record)
theorem c7_valid : TaxKernel.Contribution.wf c7 = true := by decide
def c8 : Contribution := { name := "Zdravotné poistenie (zamestnávateľ)", sched := Schedule.flat 1100, ceiling := -1 }

-- provenance: property (well-formedness of the parameter record)
theorem c8_valid : TaxKernel.Contribution.wf c8 = true := by decide

def contribs : List (Contribution × Oecd × String) :=
  [(c0, .sscEmployer, "zákon 461/2003 Z. z. § 130 písm. b): 1,4 %"),
   (c1, .sscEmployer, "zákon 461/2003 Z. z. § 131 ods. 1 písm. b): 14 %"),
   (c2, .sscEmployer, "zákon 461/2003 Z. z. § 132 písm. b): 3 %"),
   (c3, .sscEmployer, "zákon 461/2003 Z. z. § 133: 0,8 %"),
   (c4, .sscEmployer, "zákon 461/2003 Z. z. § 135: 0,25 %"),
   (c5, .sscEmployer, "zákon 461/2003 Z. z. § 136 písm. b) bod 1: 0,5 %"),
   (c6, .sscEmployer, "zákon 461/2003 Z. z. § 136a: 0,5 %"),
   (c7, .sscEmployer, "zákon 461/2003 Z. z. § 137 písm. a): 4,75 %"),
   (c8, .sscEmployer, "zákon 580/2004 Z. z. § 38ezg ods. 4 písm. c), § 12 ods. 1 písm. d): 11 % (2025)")]

/-- Annual employer estimate in cents, retaining each contribution's cent rounding.
The annual assessment profile is unchanged; actual monthly social-insurance bases are not supplied. -/
def employerAnnualCents (wages : Int) : Int :=
  sumInts (contribs.map fun (c, _, _) => c.amount (100 * max 0 wages))

/-- Actual monthly ordinary employer bases, wholeEUR, per adult via skEmployerMonthlyBases.
Exactly twelve nonnegative bases must agree with the annual ordinary wages. Supported profile:
one employer, ordinary non-disabled/non-pensioner employee, full covered months, no excluded
days, special insurance class, retrospective adjustment or exempt compensation. Other profiles
need their actual insured-class/day/base facts; annual wages alone do not establish twelve months. -/
def employerMonthlyBases (g : CanonGlobal) (i : Nat) (wages : Int) : Option (List Int) := do
  -- ZSP461/2003§138(11)2025/§138(10)2026: use actual per-adult monthly bases from the canonical household.
  let a ← ((TaxKernel.K.«adults».arr g.household.raw).toList)[i]?
  let values ← match a.getObjVal? TaxKernel.K.«skEmployerMonthlyBases».name with
    | .ok (.arr ds) => some ds.toList
    | _ => none
  let bases ← values.mapM fun v => match v with
    | .num n => some (numToInt n)
    | _ => none
  if bases.length == 12 && bases.all (fun b => decide (0 ≤ b)) && sumInts bases == pos wages
  then some bases else none

/-- Actual monthly ordinary employer bases in integer eurocents, with legacy wholeEUR input
converted exactly. ZSP461/2003§129(2), versions2025-01-01/2026-01-01:
"Jednotlivé sumy poistného ... sa zaokrúhľujú na najbližší eurocent nadol."
ZZP580/2004§16(1), both versions: "Preddavok na poistné sa zaokrúhľuje na najbližší
eurocent nadol." Exact monthly bases are facts, not inferred from annual wages. Ordinary
insured-class/full-month conditions of employerMonthlyBases still apply. Sources/URLs/raw
hashes: ownsk/employer-cent-law.json; social2025 1470697a24884dabe163fa0b9ef8dbd0a2f9f373763b6cd9056abca80f1550e3,
social2026 832f78ea2a48a62cc92cc06faec53d0d1c82c7485644e92bdfbd154e40036f8d;
health2025 773ac81d2c59a7ec2e8596141e437945b244edecd7a67b0d5b8e3b17551f6821,
health2026 eab1c41eac892a6cf1d0d838afdee01d3d625145558ef874d18f13fdc99ce9d0. -/
def employerMonthlyBasesCents (g : CanonGlobal) (i : Nat) (wages : Int) : Option (List Int) := do
  let a ← ((TaxKernel.K.«adults».arr g.household.raw).toList)[i]?
  match a.getObjVal? TaxKernel.K.«skEmployerMonthlyBasesCents».name with
  | .ok (.arr ds) =>
    let bases ← ds.toList.mapM fun v => match v with
      | .num n => if v == Lean.toJson (numToInt n) then some (numToInt n) else none
      | _ => none
    if bases.length == 12 && bases.all (fun b => decide (0 ≤ b)) &&
        sumInts bases == 100 * pos wages then some bases else none
  | .ok _ => none
  | .error _ => (employerMonthlyBases g i wages).map (fun ds => ds.map (fun b => 100 * b))

/-- ZSP§129(2)/§138 and ZZP§16(1): each monthly premium/advance down to cents;
use cent-valued bases directly, statutory social cap in cents, uncapped accident/health. -/
def employerExactMonthlyCents (limit : Int) (rates : List (Contribution × Oecd × String))
    (basesCents : List Int) : Int :=
  sumInts (basesCents.map fun b => sumInts (rates.zipIdx.map fun ((c, _, _), i) =>
    c.amount (if i == 3 || i == 8 then pos b else min (pos b) (100 * pos limit))))

/-- ZSP461/2003§138(11)2025/§138(10)2026: employer monthly social maximum;
"Vymeriavací základ ... na úrazové poistenie je neobmedzený". Health stays separate/uncapped.
The established component list has accident at index3 and health at index8. §129(2): each
monthly insurance amount "na najbližší eurocent nadol"; keep cents until annual display. -/
def employerMonthlyCents (limit : Int) (rates : List (Contribution × Oecd × String))
    (bases : List Int) : Int :=
  sumInts (bases.map fun b => sumInts (rates.zipIdx.map fun ((c, _, _), i) =>
    c.amount (100 * (if i == 3 || i == 8 then pos b else min (pos b) limit))))

/-- ZSP461/2003 §138(11)2025/§138(10)2026: the maximum applies "za každého zamestnanca";
"Vymeriavací základ zamestnávateľa na platenie poistného na úrazové poistenie je neobmedzený".
§129(2): "na najbližší eurocent nadol". Across the calendar year (the published maxima apply
1January through31December), each capped component cannot exceed twelve rounded monthly maxima.
Also retain the annual-income upper estimate if smaller. This bound does not assert an actual
monthly allocation; actual monthly bases still determine the monthly assessment.
Official dated laws and hashes: ownsk/employer-monthly-cap-sources.json; published indexed
maxima, source URLs and raw hashes beside employerMonthlyMaximum below/inY2026/Social.lean. -/
def employerBoundCents (limit : Int) (rates : List (Contribution × Oecd × String))
    (wages : Int) : Int :=
  sumInts (rates.zipIdx.map fun ((c, _, _), i) =>
    let annual := c.amount (100 * pos wages)
    if i == 3 || i == 8 then annual else min annual (12 * c.amount (100 * pos limit)))

/-- SP annual publication, effective1January-31December2025:
"Maximálny vymeriavací základ platný od 1. januára 2025 do 31. decembra 2025 ... v sume 15 730,00 eur".
https://www.socpoist.sk/socialne-poistenie/platenie-poistneho/tabulky-platenia-poistneho/tabulky-platenia-poistneho-od-1-5?ref=2375
RawSHA256 12e9719d872350da45bcaad66b9b3a283af56ab6b81e9d3b23be54c9eed4c830; heldownsk/employer-published-cap-2025.html.
ZSP§138(11), officialdatedsource/hashes in ownsk/employer-monthly-cap-sources.json. -/
def employerMonthlyMaximum : Int := 15730

/-- Actual already-awarded statutory old-age class, read from canonical household facts.
ZSP§128(4)2025/§128(3)2026 exempts employer disability; §19(3)(b) excludes unemployment.
§128(1)(g),§136a retain support financing for ordinary private regular employment.
Zero the two schedules in place: accident/health indices and monthly-cap handling stay intact. -/
def employerOldAgeAtYearStart (g : CanonGlobal) (i : Nat) : Bool :=
  match ((TaxKernel.K.«adults».arr g.household.raw).toList)[i]? with
  | some a => (g.year == 2025 || g.year == 2026) && SkTax.statutoryOldAgeAtYearStart a
  | none => false

def employerRatesFor (g : CanonGlobal) (i : Nat)
    (rates : List (Contribution × Oecd × String)) : List (Contribution × Oecd × String) :=
  if employerOldAgeAtYearStart g i then
    rates.zipIdx.map fun ((c, o, statute), k) =>
      if k == 2 || k == 5 then
        ({ c with sched := Schedule.flat 0 }, o,
          statute ++ "; ZSP§128(4)2025/§128(3)2026,§19(3)(b): actual statutory old-age/early-old-age pension already awarded, premium not payable")
      else (c, o, statute)
  else rates

def employerAssessmentCents (g : CanonGlobal) (i : Nat) (wages : Int) : Int :=
  let rates := employerRatesFor g i contribs
  if g.year = 2025 then
    match employerMonthlyBasesCents g i wages with
    | some ds => employerExactMonthlyCents employerMonthlyMaximum rates ds
    | none => employerBoundCents employerMonthlyMaximum rates wages
  else employerAnnualCents wages

/-- One whole-EUR summary of the annual estimate; whole-EUR formatting is not a statutory payment rule. -/
def employerAnnualUnits (wages : Int) : Int :=
  divR .halfUp (employerAnnualCents wages) 100

def employerAnnualStatute : String :=
  "zákon 461/2003 Z. z. §§ 129-139; zákon 580/2004 Z. z. §§ 16, 19: individual amounts rounded down to cents; annual estimate reported in whole EUR"

/-- Employer contributions on each adult's annual wage, aggregated before whole-EUR reporting. -/
def householdCharges (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else
  (g.household.adults.zipIdx.filter (fun (a, _) => 0 < a.wages)).map fun (a, i) =>
    charge .sscEmployer "Poistné zamestnávateľa (ročný súčet)" a.wages id
      (fun _ => divR .halfUp (employerAssessmentCents g i a.wages) 100)
      (event := s!"adult {i + 1}") (level := .social) (bearer := .employer)
      (statute := (if g.year = 2025 && (employerMonthlyBasesCents g i a.wages).isSome then
        "ZSP461/2003§138(11),§129(2): actual ordinary monthly bases, published2025social maximum; accident/health uncapped; monthly components down to cents, annual wholeEUR display"
        else employerAnnualStatute) ++
        (if employerOldAgeAtYearStart g i then "; ZSP§128(4)2025/§128(3)2026,§19(3)(b): actual statutory old-age class, disability/unemployment not payable; support financing retained§136a" else ""))

/-- Company's existing equal annual payroll allocation, retaining cents until the company total. -/
def companyCharges (g : CanonGlobal) : List Charge :=
  if g.entity != .company || g.company.payroll ≤ 0 then [] else
  let n : Int := max 1 (g.company.employees : Int)
  let avg := g.company.payroll / n
  [charge .sscEmployer "Poistné zamestnávateľa (ročný súčet)" g.company.payroll id
    (fun _ => divR .halfUp (n * employerAnnualCents avg) 100)
    (event := "payroll") (level := .social) (statute := employerAnnualStatute)]

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "2200/3000 employer contributions", covers := [.sscEmployer],
     run := fun args g prev =>
       householdCharges g ++ companyCharges g }]

def absent : List Absent :=
  []

def notes : List String := ["SK 2200/3000: Slov-Lex znenie účinné od 1.1.2025"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if (g.household.adults.zipIdx).any (fun (a, i) => 0 < a.wages &&
      (g.year != 2025 || (employerMonthlyBasesCents g i a.wages).isNone)) ||
      (g.entity == .company && g.company.payroll > 0) then
    ["Missing actual employer monthly bases: 2025/2026 household estimates are bounded by twelve statutory monthly amounts for each capped component; actual allocation still needs skEmployerMonthlyBases (wholeEUR) or skEmployerMonthlyBasesCents (integer eurocents), twelve nonnegative actual bases agreeing with annual ordinary wages. Other years and company payroll retain the existing annual estimate. Supported monthly profile: one employer, ordinary non-disabled insured employee; already-awarded old-age/early-old-age category only when skStatutoryPensionAtYearStart records that actual full-year status, full covered months, no excluded days, special class or retrospective adjustments; company monthly employee allocation is not modelled. Accident and health remain uncapped."] else [])
  ++ ["Employer pension class: canonical pension > 0 or skStatutoryPensionAtYearStart oldAge/earlyOldAge removes disability/unemployment premiums on full-year statutory old-age pension status (ZSP § 19(3)(b), § 128(4) 2025 / § 128(3) 2026); ordinary support financing (§ 136a) remains; set skStatutoryPensionAtYearStart to another value for non-old-age or midyear awards. Other pension types, midyear changes, special insured classes and company pensioner payroll allocation are not modelled."]
  ++ (if g.household.adults.any (fun a => 0 < a.wages) then ["employer health contribution uses the ordinary insured-employee rate; disability rate 5.5 % (§ 38ezg ods. 4 písm. c)) and cross-border insurance status not modelled"] else [])
  ++ (if g.entity == .company && g.company.payroll > 0 then ["company payroll spread evenly over its employees as an annual estimate; actual monthly employee bases and ceilings require further facts"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard c0.amount 50000 == 700
#guard c0.amount 200000 == 2800
#guard c1.amount 50000 == 7000
#guard c1.amount 200000 == 28000
#guard c2.amount 50000 == 1500
#guard c2.amount 200000 == 6000
#guard c3.amount 50000 == 400
#guard c3.amount 200000 == 1600
#guard c4.amount 50000 == 125
#guard c4.amount 200000 == 500
#guard c5.amount 50000 == 250
#guard c5.amount 200000 == 1000
#guard c6.amount 50000 == 250
#guard c6.amount 200000 == 1000
#guard c7.amount 50000 == 2375
#guard c7.amount 200000 == 9500
#guard c8.amount 50000 == 5500
#guard c8.amount 200000 == 22000

end SkGlobal.Social

-- B3 social statute tests: begin (expected values: arithmetic on the rates printed in the saved official text, found by the build tools and reviewed by B3; not the model's output)
-- provenance: statute (law/z461_2003_20250101.txt: "arity sa zaokrúhľujú na najbližší eurocent nadol. § 130 Sadzba poistného na nemocenské poistenie Sadzba poistného na nemocenské poistenie je pre a) zamestnanca 1,4 % z vymeriavacieho základu, b) zames", quoted; nemocenské 1,4 %): earnings 10,000 and 50,000, below any ceiling, bear 140 and 700
#guard SkGlobal.Social.c0.amount 10000 == 140
#guard SkGlobal.Social.c0.amount 50000 == 700
-- provenance: statute (law/z461_2003_20250101.txt: "zba poistného na starobné poistenie, ak v odseku 2 nie je ustanovené inak, je pre a) zamestnanca 4 % z vymeriavacieho základu, b) zamestnávateľa za zamestnanca 14 % z vymeriavacieho základu, c) povinn", quoted; starobné 14 %): earnings 10,000 and 50,000, below any ceiling, bear 1,400 and 7,000
#guard SkGlobal.Social.c1.amount 10000 == 1400
#guard SkGlobal.Social.c1.amount 50000 == 7000
-- provenance: statute (law/z461_2003_20250101.txt: "nasledujúcich rokoch 14 % z vymeriavacieho základu. § 132 Sadzba poistného na invalidné poistenie Sadzba poistného na invalidné poistenie je pre a) zamestnanca 3 % z vymeriavacieho základu, b) zamestn", quoted; invalidné 3 %): earnings 10,000 and 50,000, below any ceiling, bear 300 and 1,500
#guard SkGlobal.Social.c2.amount 10000 == 300
#guard SkGlobal.Social.c2.amount 50000 == 1500
-- provenance: statute (law/z461_2003_20250101.txt: "avacieho základu, e) štát 6 % z vymeriavacieho základu. § 133 Sadzba poistného na úrazové poistenie Sadzba poistného na úrazové poistenie pre zamestnávateľa je 0,8 % z vymeriavacieho základu. § 135 Sa", quoted; úrazové 0,8 %): earnings 10,000 and 50,000, below any ceiling, bear 80 and 400
#guard SkGlobal.Social.c3.amount 10000 == 80
#guard SkGlobal.Social.c3.amount 50000 == 400
-- provenance: statute (law/z461_2003_20250101.txt: "pre zamestnávateľa je 0,8 % z vymeriavacieho základu. § 135 Sadzba poistného na garančné poistenie Sadzba poistného na garančné poistenie pre zamestnávateľa je 0,25 % z vymeriavacieho základu. § 136 S", quoted; garančné 0,25 %): earnings 10,000 and 50,000, below any ceiling, bear 25 and 125
#guard SkGlobal.Social.c4.amount 10000 == 25
#guard SkGlobal.Social.c4.amount 50000 == 125
-- provenance: statute (law/z461_2003_20250101.txt: "0,5 % z vymeriavacieho základu. § 137 Sadzba poistného do rezervného fondu solidarity Sadzba poistného do rezervného fondu solidarity je pre a) zamestnávateľa 4,75 % z vymeriavacieho základu, b) povi", quoted; rezervný fond 4,75 %): earnings 10,000 and 50,000, below any ceiling, bear 475 and 2,375
#guard SkGlobal.Social.c7.amount 10000 == 475
#guard SkGlobal.Social.c7.amount 50000 == 2375
-- provenance: statute (law/z580_2004_20250101.txt: "du; ak je samostatne zárobkovo činná osoba osobou so zdravotným postihnutím, sadzba poistného je 7,5 % z vymeriavacieho základu, c) písm. d) pre zamestnávateľa 11 % z vymeriavacieho základu; ak zamest", quoted; zdravotné zamestnávateľ 11 %): earnings 10,000 and 50,000, below any ceiling, bear 1,100 and 5,500
#guard SkGlobal.Social.c8.amount 10000 == 1100
#guard SkGlobal.Social.c8.amount 50000 == 5500
-- B3 social statute tests: end
