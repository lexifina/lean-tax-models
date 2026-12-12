import SkGlobal.Social

/-!
# SK 2026: employer contributions (2200) (builder 2, y2026 S3)

Employer health: zákon 580/2004 § 38ezk písm. c), effective 2026-2027:
"pre zamestnávateľa 11 % z vymeriavacieho základu"; disability rate "5,5 %" (not modelled).
This overrides § 12 ods. 1 písm. d). Official Slov-Lex versions 2026-01-01 and 2026-07-01 read:
https://static.slov-lex.sk/static/SK/ZZ/2004/580/20260101.html (SHA256 eab1c41eac892a6cf1d0d838afdee01d3d625145558ef874d18f13fdc99ce9d0);
https://static.slov-lex.sk/static/SK/ZZ/2004/580/20260701.html (SHA256 d06c38b39598a19a6ce47127be600dada4e5401996ed5c969ebda1fdf332af51). The social-insurance items of zákon 461/2003 (§§ 130-137: nemocenské, starobné,
invalidné, úrazové, garančné, v nezamestnanosti, podpora, rezervný fond) were not read for 2026: not charged, grade C.

Builder 5 (errata reviewer L sk 13-20): zákon 461/2003 §§ 130-137 in the slovakia-law versions of 1.7.2025 and 1.9.2026
(diff read): the employer rates 1,4 / 14 / 3 / 0,8 / 0,25 / 0,5 / 0,5 / 4,75 % are unchanged; charged for 2026 as in 2025
(the § 138 maximum assessment base is not applied, as in 2025).
-/

namespace SkGlobal.Y2026.Social
open TaxKernel TaxKernel.Global SkGlobal.Social

def contribs26 : List (Contribution × Oecd × String) :=
  [(c0, .sscEmployer, "zákon 461/2003 Z. z. § 130 písm. b): 1,4 %; 2026: slovakia-law 461/2003 versions 1.7.2025 and 1.9.2026, diff read: unchanged (errata reviewer L sk 13-20, A)"),
   (c1, .sscEmployer, "zákon 461/2003 Z. z. § 131 ods. 1 písm. b): 14 %; 2026: slovakia-law 461/2003 versions 1.7.2025 and 1.9.2026, diff read: unchanged (errata reviewer L sk 13-20, A)"),
   (c2, .sscEmployer, "zákon 461/2003 Z. z. § 132 písm. b): 3 %; 2026: slovakia-law 461/2003 versions 1.7.2025 and 1.9.2026, diff read: unchanged (errata reviewer L sk 13-20, A)"),
   (c3, .sscEmployer, "zákon 461/2003 Z. z. § 133: 0,8 %; 2026: slovakia-law 461/2003 versions 1.7.2025 and 1.9.2026, diff read: unchanged (errata reviewer L sk 13-20, A)"),
   (c4, .sscEmployer, "zákon 461/2003 Z. z. § 135: 0,25 %; 2026: slovakia-law 461/2003 versions 1.7.2025 and 1.9.2026, diff read: unchanged (errata reviewer L sk 13-20, A)"),
   (c5, .sscEmployer, "zákon 461/2003 Z. z. § 136 písm. b) bod 1: 0,5 %; 2026: slovakia-law 461/2003 versions 1.7.2025 and 1.9.2026, diff read: unchanged (errata reviewer L sk 13-20, A)"),
   (c6, .sscEmployer, "zákon 461/2003 Z. z. § 136a: 0,5 %; 2026: slovakia-law 461/2003 versions 1.7.2025 and 1.9.2026, diff read: unchanged (errata reviewer L sk 13-20, A)"),
   (c7, .sscEmployer, "zákon 461/2003 Z. z. § 137 písm. a): 4,75 %; 2026: slovakia-law 461/2003 versions 1.7.2025 and 1.9.2026, diff read: unchanged (errata reviewer L sk 13-20, A)"),
   (c8, .sscEmployer, "zákon 580/2004 Z. z. § 38ezk písm. c), § 12 ods. 1 písm. d): 11 % (2026); official Slov-Lex versions 1.1.2026 and 1.7.2026")]

/-- Annual employer estimate in cents, retaining each contribution's cent rounding.
The annual assessment profile is unchanged; actual monthly social-insurance bases are not supplied. -/
def employerAnnualCents (wages : Int) : Int :=
  sumInts (contribs26.map fun (c, _, _) => c.amount (100 * max 0 wages))

/-- SP annual publication, effective1January-31December2026:
"Maximálny vymeriavací základ platný od 1. januára 2026 do 31. decembra 2026 ... v sume 16 764 eur".
https://www.socpoist.sk/socialne-poistenie/platenie-poistneho/tabulky-platenia-poistneho/tabulky-platenia-poistneho-od-1-6?ref=2435
RawSHA256 5f682113bf6a8a55f8fde4a03c265f447c5f773b717cfaf242b576321989475e; heldownsk/employer-published-cap-2026.html.
ZSP§138(10), officialdatedsource/hashes in ownsk/employer-monthly-cap-sources.json. -/
def employerMonthlyMaximum : Int := 16764

def employerAssessmentCents (g : CanonGlobal) (i : Nat) (wages : Int) : Int :=
  let rates := SkGlobal.Social.employerRatesFor g i contribs26
  if g.year = 2026 then
    match SkGlobal.Social.employerMonthlyBasesCents g i wages with
    | some ds => SkGlobal.Social.employerExactMonthlyCents employerMonthlyMaximum rates ds
    | none => SkGlobal.Social.employerBoundCents employerMonthlyMaximum rates wages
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
      (statute := (if g.year = 2026 && (SkGlobal.Social.employerMonthlyBasesCents g i a.wages).isSome then
        "ZSP461/2003§138(10),§129(2): actual ordinary monthly bases, published2026social maximum; accident/health uncapped; monthly components down to cents, annual wholeEUR display"
        else employerAnnualStatute) ++
        (if SkGlobal.Social.employerOldAgeAtYearStart g i then "; ZSP§128(4)2025/§128(3)2026,§19(3)(b): actual statutory old-age class, disability/unemployment not payable; support financing retained§136a" else ""))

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
     run := fun args g prev => householdCharges g ++ companyCharges g }]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if (g.household.adults.zipIdx).any (fun (a, i) => 0 < a.wages &&
      (g.year != 2026 || (SkGlobal.Social.employerMonthlyBasesCents g i a.wages).isNone)) ||
      (g.entity == .company && g.company.payroll > 0) then
    ["Missing actual employer monthly bases: 2025/2026 household estimates are bounded by twelve statutory monthly amounts for each capped component; actual allocation still needs skEmployerMonthlyBases (wholeEUR) or skEmployerMonthlyBasesCents (integer eurocents), twelve nonnegative actual bases agreeing with annual ordinary wages. Other years and company payroll retain the existing annual estimate. Supported monthly profile: one employer, ordinary non-disabled insured employee; already-awarded old-age/early-old-age category only when skStatutoryPensionAtYearStart records that actual full-year status, full covered months, no excluded days, special class or retrospective adjustments; company monthly employee allocation is not modelled. Accident and health remain uncapped."] else [])
  ++ ["Employer pension class: canonical pension > 0 or skStatutoryPensionAtYearStart oldAge/earlyOldAge removes disability/unemployment premiums on full-year statutory old-age pension status (ZSP § 19(3)(b), § 128(4) 2025 / § 128(3) 2026); ordinary support financing (§ 136a) remains; set skStatutoryPensionAtYearStart to another value for non-old-age or midyear awards. Other pension types, midyear changes, special insured classes and company pensioner payroll allocation are not modelled."]
  ++ (if g.household.adults.any (fun a => 0 < a.wages) then ["employer health contribution uses the ordinary insured-employee rate; disability rate 5.5 % (§ 38ezk písm. c)) and cross-border insurance status not modelled"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard c8.amount 50000 == 5500

-- 2026 = 2025 for every employer item: 50 000 of wages, 9 items, 1 400 starobné, 2 375 rezervný fond
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard contribs26.length == 9
#guard (contribs26.map (·.1.name)) == (SkGlobal.Social.contribs.map (·.1.name))
#guard (contribs26.map fun (c, _, _) => c.amount 50000) == (SkGlobal.Social.contribs.map fun (c, _, _) => c.amount 50000)
#guard c1.amount 10000 == 1400
#guard c7.amount 50000 == 2375

end SkGlobal.Y2026.Social
