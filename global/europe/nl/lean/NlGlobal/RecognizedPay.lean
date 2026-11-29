import TaxKernel.Global2
import NlGlobal.Cover
import NlGlobal.HouseholdConcepts

namespace NlGlobal.RecognizedPay
open Lean TaxKernel TaxKernel.Global

/-- Recognized current-employment remuneration normalized into adult wages before annual assessment
(Netherlands national, tax years 2025 and 2026).

1. Recognized employee share pay (`employeeShareBenefit`):
   Wet LB 1964 art. 10(1) ("Loon is al hetgeen uit een dienstbetrekking ... wordt genoten"),
   art. 10a(1), art. 13(1) ("de waarde die daaraan in het economische verkeer kan worden toegekend");
   Wet IB 2001 arts. 3.81, 8.1; Wfsv arts. 8(1), 16(1); Zvw arts. 42, 43.
   Held official 2025/2026 texts, full hashes and conditions: `ownnlb/X815c438d_law.json`.

2. Taxable employer pension contribution (`employerPensionContribution`):
   Wet LB 1964 art. 10(2) ("Tot het loon behoren aanspraken om na verloop van tijd of onder een
   voorwaarde een of meer uitkeringen of verstrekkingen te ontvangen"), art. 11(1)(c) ("aanspraken
   ingevolge een pensioenregeling, een en ander volgens de in of krachtens hoofdstuk IIB gestelde
   normeringen en beperkingen"), art. 18(3), art. 18a(1)-(3) ("ten hoogste 30% van de
   pensioengrondslag"; franchise 2025 "EUR 18.475", 2026 "EUR 19.172"), art. 18ga(1) ("ten hoogste
   EUR 137.800" in 2025 and 2026); UR LB 2011 art. 3.12(1) ("wordt gesteld op de bedragen die bij
   een derde worden gestort teneinde de aanspraken te dekken").
   Official copies:
   - Wet LB 1964 2025: https://wetten.overheid.nl/BWBR0002471/2025-01-01
     (SHA256 `db093fd2d04a7154c1e814de49f88cdb17e2ff7e5baede06f2a701ab11c9aa4f`)
   - Wet LB 1964 2026: https://wetten.overheid.nl/BWBR0002471/2026-01-01 (indexed Stcrt. 2025, 40487 art. II(C))
     (SHA256 `516964643282c05b3eeb9d242dc32f3aff26744d59cb0e1aed4a51e0a83d9671`)
   - UR LB 2011 2025: https://wetten.overheid.nl/BWBR0028236/2025-01-01
     (SHA256 `0da7d15682336f97bb74395eab754ea85a446465df93fc6e4c1cda0727de6606`)
   - UR LB 2011 2026: https://wetten.overheid.nl/BWBR0028236/2026-01-01
     (SHA256 `3ed78ee01351ca7db31ab3413d7f79ced5709e8ef55271754a04aaee2b5884a5`)
   Conditions: positive `employerPensionContribution` (modelled via `HouseholdConcepts.pensionCashWagesCents`);
   classification flags and `pensionQualifiedExemptRight` (input flags); working controlling director
   (`nlWorkingControllingDirector`, input flag: left intact for `DirectorProfile`); past-service reserve
   catch-up under art. 18a(4)-(5) or transitional art. 38r (not modelled). `employerPensionContribution`
   is kept on the adult object so `HouseholdConcepts.pensionRequestStatus` preserves `assessmentStatus=incomplete`
   for unclassified funding, while `_pensionCashWagesIncluded=true` prevents double counting.

3. Private use of a company car (`carListPrice` / `companyCarListPrice`):
   Wet LB 1964 art. 13bis(1)(a) ("wordt het voordeel op kalenderjaarbasis gesteld op ten minste 22% van
   de waarde van de auto", with EV cohort rates, >15-year 35% rule, <=500 km private-use exclusion, and
   employee private-use contribution deduction modelled in `NlGlobal.Cover.bijtelling`);
   Wet IB 2001 art. 3.81 ("loon overeenkomstig de wettelijke bepalingen van de loonbelasting"), art. 8.1;
   Wfsv art. 8(1), art. 16(1) ("het loon en de gage overeenkomstig de Wet op de loonbelasting 1964");
   Zvw arts. 42, 43.
   Official copies:
   - Wet IB 2001 2025: https://wetten.overheid.nl/BWBR0011353/2025-01-01
     (SHA256 `02dd013826869b6940ec4adb7a2a330079fb5252a90d032d6578eb88be8e8f3c`)
   - Wet IB 2001 2026: https://wetten.overheid.nl/BWBR0011353/2026-01-01
     (SHA256 `e51ffd0438652c4d22aa7007564693dac6c927d1ce356701fe68bf896c3a6786`)
   - Wfsv 2025: https://wetten.overheid.nl/BWBR0017745/2025-01-01
     (SHA256 `59b4fa26ce46d43ba855e8a3a14124fb1a1caf2013a4aa0fce7b7c4dd54aec6c`)
   - Wfsv 2026: https://wetten.overheid.nl/BWBR0017745/2026-01-01
     (SHA256 `b15ee46d10d89fe71da0793f7be60f7503841c79dcf62deed73cb9e173154c99`)
   - Zvw 2025/2026: https://wetten.overheid.nl/BWBR0018450/2025-01-01 and `/2026-01-01`
     (`ownnlb/pension_severance_zvw_law.json`).
   Conditions: positive list price and private use > 500 km (modelled via `Cover.bijtelling`);
   simultaneous-car highest-addition single-driver rule (modelled matching `HouseholdConcepts.rules25`);
   working controlling director (`nlWorkingControllingDirector`, input flag: left intact for `DirectorProfile`);
   multi-car differing per-car profiles (not modelled). After folding `bijtelling` into `wages`/`wagesExact`,
   `carListPrice` and `companyCarListPrice` are cleared to `Json.null` so downstream `Cover.carCharges`,
   `Cover.sevCharges`, `Cover.personalZvwCharges`, and `HouseholdConcepts` do not double count.

Folding these recognized current-employment wages before the annual assessment ensures that `pit`
(including `incomeTax`, `employeeSocial`, `arbeidskorting`, and `algemeneHeffingskorting`),
employer social contributions, and `total` all evaluate the same statutory remuneration base. -/
def cents (j : Json) (key : String) : Int :=
  match j.getObjValD key with
  | .num n => n.mantissa * 100 / (10 : Int) ^ n.exponent
  | _ => 0

def addWagesCents (a : Json) (deltaCents : Int) : Json :=
  if deltaCents <= 0 then a else
  let wages := match a.getObjValD "wagesExact" with
    | .num _ => cents a "wagesExact"
    | _ => intField a "wages" * 100
  let total := wages + deltaCents
  ((a.setObjVal! "wages" (toJson (numToInt ⟨total, 2⟩))).setObjVal!
    "wagesExact" (.num ⟨total, 2⟩))

def carBijtelling (year : Int) (singleDriver : Bool) (a : Json) : Int :=
  let lp := Cover.num a "carListPrice"
  let clp := Cover.num a "companyCarListPrice"
  let effLp :=
    if singleDriver && 0 < lp && 0 < clp then max lp clp
    else (if lp > 0 then lp else 0) + (if clp > 0 then clp else 0)
  if effLp <= 0 then 0 else
  let yr := if year == 2026 then Cover.y26 else Cover.y25
  Cover.bijtelling yr (a.setObjVal! "carListPrice" (toJson effLp))

def adult (year : Int) (hYr : Json) (singleDriver : Bool) (a : Json) : Json :=
  -- 1. Recognized share pay (unconditional, preserving prior behavior).
  let share := cents a "employeeShareBenefit"
  let a1 :=
    if share <= 0 then a
    else (addWagesCents a share).setObjVal! "employeeShareBenefit" (toJson (0 : Int))
  -- Preserve DirectorProfile eligibility checks when nlWorkingControllingDirector is set.
  if boolField a1 "nlWorkingControllingDirector" then a1 else
  -- 2. Taxable employer pension contribution (excess over ordinary Chapter IIB ceiling or declared taxable profile).
  let penCents := HouseholdConcepts.pensionCashWagesCents a1 hYr
  let a2 :=
    if penCents <= 0 then a1
    else (addWagesCents a1 penCents).setObjVal! "_pensionCashWagesIncluded" (Json.bool true)
  -- 3. Private-use benefit of a company car (bijtelling).
  let bij := carBijtelling year singleDriver a2
  if bij <= 0 then a2
  else (((addWagesCents a2 (bij * 100)).setObjVal! "carListPrice" Json.null).setObjVal!
    "companyCarListPrice" Json.null)

def adultNeedsNorm (year : Int) (hYr : Json) (singleDriver : Bool) (a : Json) : Bool :=
  if cents a "employeeShareBenefit" > 0 then true
  else if boolField a "nlWorkingControllingDirector" then false
  else if HouseholdConcepts.pensionCashWagesCents a hYr > 0 then true
  else carBijtelling year singleDriver a > 0

def normalizeLine (line : String) : String :=
  match Json.parse line with
  | .error _ => line
  | .ok j =>
    match parseGlobal j with
    | .error _ => line
    | .ok g =>
      if g.entity != .household || !(g.year == 2025 || g.year == 2026) then line else
      let h := j.getObjValD "household"
      let hYr := h.setObjVal! "year" (toJson g.year)
      let people := arrField h "adults"
      let singleDriver := people.size == 1 && !(boolField h "married") && (arrField h "children").isEmpty
      if !(people.any (adultNeedsNorm g.year hYr singleDriver)) then line else
      (j.setObjVal! "household" (h.setObjVal! "adults" (.arr (people.map (adult g.year hYr singleDriver))))).compress

end NlGlobal.RecognizedPay
