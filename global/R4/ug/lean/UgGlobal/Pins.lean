import UgGlobal.Model
import UgGlobal.Y2026.Model
import UgGlobal.NssfEligibility

/-! # Uganda: exact-value pins for literal sites of the 2026 path (agent O9B, 13 Dec 2026)

Expected values are worked out by hand from the texts named in each provenance line, never from model output.
Sources: Excise Duty Act 2014 Sch. 2 consolidation at 31 Dec 2023 (`R4/fetch/ug8/exc2023.html`, sha256 9b46e0e5db128423...)
and Excise Duty (Amendment) Act 2024 (`R4/fetch/ug8/exc_amend_2024.pdf`, sha256 7ceaee43d7495286...); URA Guide to Taxation
FY2025/26, 8th ed. (`R4/ug/law/ug_ura_guide_fy2025-26_ed8_20261127.txt`, sha256 f3c88bf602a2617e...); NSSF Act Cap. 230
(owners/UG/NSSF_SOURCE.md, sha256 61adbe80...). The excise rows are used for 2026 events from 1 January to 30 June 2026
(`carriedJan26`) and, for beer, wine, cigarettes and non-alcoholic beverages, from 1 July 2026 (`carriedOther26`):
carried forward, 2026 unverified (the 2025/26 schedule was not read). -/

namespace UgGlobal.Pins
open TaxKernel TaxKernel.Global Lean

/-- Dues of the R4 excise rules on one consumption line. Test helper, no law figure. -/
def exc (g : Good) (amount qty : Int) (abv : Int := 0) (imp : List String := []) : List Int :=
  (R4.exciseCharges UgGlobal.accises [{ good := g, amount := amount, quantity := qty, abvBp := abv }] imp).map (·.due)

-- provenance: statute (Excise Duty Act Sch. 2 item 2 (a) "Malt beer 60%", item 4 (b) (Act 2024 s. 3 (d)) wine "100%", item 3 (c) (Act 2024 s. 3 (c)) spirits "80%", item 5 (a) non-alcoholic "12%"; VAT Act s. 24 / URA Guide "VAT at 18%". Price 12,345,678 incl. VAT for 1 litre: net 12,345,678 x 10,000 / 11,800 = 10,462,438; beer base 10,462,438 / 1.6 = 6,539,023.75 -> 6,539,023, 60 % = 3,923,413.8 -> 3,923,413; wine /2 = 5,231,219, 100 % = 5,231,219; spirits /1.8 = 5,812,465.6 -> 5,812,465, 80 % = 4,649,972; non-alcoholic /1.12 = 9,341,462.5 -> 9,341,462, 12 % = 1,120,975.44 -> 1,120,975; each above the per-litre minimum; carried forward, 2026 unverified)
#guard exc .beer 12345678 1000 == [3923413] && exc .wine 12345678 1000 == [5231219] && exc .spirits 12345678 1000 4000 == [4649972] && exc .nonAlcoholic 12345678 1000 == [1120975]

-- provenance: statute (same items, minimum "Ushs 2050 per litre" beer, "Shs 10,000 per litre" wine, "Shs 1700 per litre" spirits, "Ushs 250 per litre" non-alcoholic: 7,654.321 litres (quantity 7,654,321 thousandths) at price 1,000: ad valorem side below 1,000; minimum 7,654.321 x 2,050 = 15,691,358.05 -> 15,691,358; x 10,000 = 76,543,210; x 1,700 = 13,012,345.7 -> 13,012,345; x 250 = 1,913,580.25 -> 1,913,580; carried forward, 2026 unverified)
#guard exc .beer 1000 7654321 == [15691358] && exc .wine 1000 7654321 == [76543210] && exc .spirits 1000 7654321 4000 == [13012345] && exc .nonAlcoholic 1000 7654321 == [1913580]

-- provenance: statute (Excise Duty Act Sch. 2 item 3 (c) as amended 2024: "Un-denatured spirits of an alcoholic strength by volume of less than 80%": 79.99 % vol is charged (12,345,678 -> 4,649,972 as above), 80.00 % vol is not charged by this row)
#guard exc .spirits 12345678 1000 7999 == [4649972] && exc .spirits 12345678 1000 8000 == []

-- provenance: statute (Excise Duty Act Sch. 2 item 1 (b) Hinge lid "(i) locally manufactured Ushs. 80,000 per 1000 sticks (ii) imported Ushs. 100,000 per 1000 sticks": 7,654.321 sticks (quantity 7,654,321) x 80 = 612,345.68 -> 612,345 local; x 100 = 765,432.1 -> 765,432 imported; carried forward, 2026 unverified)
#guard exc .cigarettes 1000 7654321 == [612345] && exc .cigarettes 1000 7654321 0 ["cigarettes"] == [765432]

-- provenance: statute (Excise Duty Act Sch. 2 item 8 as amended by Act 2024 s. 3 (h): motor spirit "Shs 1550 per litre", gas oil "Shs 1230 per litre": 7,654.321 litres x 1,550 = 11,864,197.55 -> 11,864,197; x 1,230 = 9,414,814.83 -> 9,414,814; events 1 Jan - 30 Jun 2026, carried forward, 2026 unverified)
#guard exc .petrol 1000 7654321 == [11864197] && exc .diesel 1000 7654321 == [9414814]

def co (t : Int) : CanonGlobal :=
  { id := "c", year := 2026, entity := .company, household := { id := "c" }, company := { turnover := t, profit := 0, payroll := 0 } }

-- provenance: statute (URA Guide FY2025/26 l. 2676 small business turnover "not exceed UGX 150 million", l. 2746 "Taxpayers, whose turnover is above sh150m, must file ... net profits"; ITA Cap. 338 s. 4 (5) as cited in Corporate.lean: 149,999,999 in the presumptive regime, 150,000,000 outside)
#guard UgGlobal.presumptiveApplies (co 149999999) && !UgGlobal.presumptiveApplies (co 150000000)

-- provenance: statute (NSSF Act Cap. 230 s. 11 (1) employee share "five percent calculated on the total wages paid during that month": annual wages 7,234,567 = 7 months of 602,881 + 5 months of 602,880; 5 % of 602,881 = 30,144.05 -> 30,144; 5 % of 602,880 = 30,144; 12 x 30,144 = 361,728)
#guard (UgTax.person { age := 40, wages := 7234567 }).2.2 == 361728

/-! NSSF Act Cap. 230 s. 6 (1): "Any employee of or above the age of sixteen and below the age of fifty-five years ... shall
... be deemed to be an eligible employee." The model computes the share only strictly inside the ages 16 and 55 and marks
the year-end transition ages 16 and 55 (and 15 for a child turning 16) as not computable (model choice, NssfEligibility.lean). -/

def araw (a : Nat) : Json := Json.mkObj [("age", toJson a)]
def braw (a : Nat) : Json := Json.mkObj [("socialContributionAssessmentBase", toJson (1000 : Int)), ("age", toJson a)]
def hh (a : Nat) : HouseholdLine :=
  { id := "h", adults := [{ age := a, wages := 7234567 }], raw := Json.mkObj [("adults", Json.arr #[araw a])] }
def hhc (a : Nat) : HouseholdLine :=
  { id := "h", raw := Json.mkObj [("children", Json.arr #[Json.mkObj [("age", toJson a), ("childEarnings", toJson (1000 : Int))]])] }
def gh (a : Nat) : CanonGlobal := { id := "h", year := 2026, household := hh a }

-- provenance: statute (NSSF Act s. 6 (1) "of or above the age of sixteen and below the age of fifty-five years") + property (a supplied period base is relevant for the employee share at ages 16 to 55 and for the employer at 16 and above)
#guard [15, 16, 55, 56].map (fun a => UgGlobal.NssfEligibility.employeeBaseRelevant { age := a } (braw a)) == [false, true, true, false]
  && [15, 16].map (fun a => UgGlobal.NssfEligibility.employerBaseRelevant { age := a } (braw a)) == [false, true]

-- provenance: statute (NSSF Act s. 6 (1) ages 16 and 55; s. 11 (1) 5 %, 361,728 on wages 7,234,567 as above) + property (the share is computed only at ages 17 to 54; at 16 and 55 it is excluded)
#guard [16, 17, 54, 55].map (fun a => UgGlobal.NssfEligibility.excludedShare (hh a)) == [361728, 0, 0, 361728]

-- provenance: statute (NSSF Act s. 6 (1) ages 16 and 55) + property (a note at year-end age 16 or 55; for a child at 15, 16 or 55)
#guard [15, 16, 17, 54, 55, 56].map (fun a => (UgGlobal.NssfEligibility.transitionNotes (hh a)).length) == [0, 1, 0, 0, 1, 0]
  && [14, 15, 16, 17, 54, 55, 56].map (fun a => (UgGlobal.NssfEligibility.childTransitionNotes (hhc a)).length) == [0, 1, 1, 0, 0, 1, 0]
  && [14, 15, 16, 17].map (fun a => (UgGlobal.NssfEligibility.childEmployerTransitionNotes (hhc a)).length) == [0, 1, 1, 0]

-- provenance: statute (NSSF Act s. 6 (1) ages 16 and 55) + property (standard charge removed at age 16 or below; employer liability unknown at 16 and at 55 or above)
#guard [16, 17].map (fun a => UgGlobal.NssfEligibility.excludedStandardCharge (gh a) (charge .sscEmployee "x" 0 id id (event := "adult 1"))) == [true, false]
  && [15, 16, 17].map (fun a => UgGlobal.NssfEligibility.employerTransitionUnknown (gh a)) == [false, true, false]
  && [54, 55].map (fun a => UgGlobal.NssfEligibility.employerOlderUnknown (gh a)) == [false, true]

end UgGlobal.Pins
