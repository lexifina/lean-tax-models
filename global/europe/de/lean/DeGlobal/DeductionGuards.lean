import DeGlobal.MF
import DeGlobal.HouseholdConcepts

/-! # Germany: what is left of a wage after a deduction is not a job of its own

EStG § 3 Nr. 21 (Aktivrente, from 2026) exempts "Einnahmen aus nichtselbständiger Arbeit ... bis zu einer Höhe von insgesamt
24 000 Euro im Jahr"; § 40 (3) Satz 3 with § 40a (5) leaves only "der pauschal besteuerte Arbeitslohn" out of the
assessment, and § 40a (2) allows the flat tax only for pay from "geringfügigen Beschäftigungen im Sinne des § 8 Absatz 1
Nummer 1 ... des Vierten Buches Sozialgesetzbuch". A job of 31 236 euros is not one, although 7 236 euros of it (the
Minijob limit of 2026, 12 x 603) are taxable.

Hand arithmetic, single, aged 68, no children, pension 20 000 (taxable 82,5 %: 16 500), wages 31 236, 2026: taxable wages
7 236 - 1 230 (§ 9a) = 6 006; pension 16 500 - 102 = 16 398; § 24a: 14,0 % of 7 236, at most 665; § 10c: 36; contributions
on the taxable part (§ 10 (2) Satz 1 Nr. 1), wages 7 236 x (8,75 % x 96 % + 2,4 %) = 781,49, and pension 20 000 x (8,75 % +
4,2 %) = 2 590. zvE 6 006 + 16 398 - 665 - 36 - 3 371,49 = 18 331; § 32a (1): z = 0,0532: (173,10 z + 2 397) z + 1 034,87 =
1 162. The other rows the same way. -/

namespace DeGlobal.DeductionGuards
open TaxKernel TaxKernel.Global Lean

def line (y : Nat) (hh : String) : Option CanonGlobal :=
  match Json.parse ("{\"schema\":\"global/2.0\",\"kind\":\"household\",\"entity\":\"household\",\"country\":\"DE\",\"id\":\"a\",\"year\":"
      ++ toString y ++ ",\"household\":{\"country\":\"DE\",\"id\":\"a\",\"year\":" ++ toString y ++ "," ++ hh ++ "}}") with
  | .ok j => (parseGlobal j).toOption
  | .error _ => none

/-- Income tax and solidarity surcharge (1100) of a line; -1 when the line does not parse. -/
def pit (y : Nat) (hh : String) : Int :=
  let d := DeGlobal.HouseholdConcepts.dated DeGlobal.MF.dated
  match line y hh, (d.base :: d.years).find? (fun m => m.year == y) with
  | some g, some m => HouseholdConcepts.pitOf (HouseholdConcepts.chargesOf m [] g)
  | _, _ => -1

def pensioner (w : Nat) : String :=
  "\"married\":false,\"children\":[],\"adults\":[{\"age\":68,\"pension\":20000,\"wages\":" ++ toString w ++ "}]"

-- provenance: statute (EStG §§ 3 Nr. 21, 9a, 10, 24a, 32a, 40 (3), 40a; hand arithmetic above)
#guard [24000, 24001, 28000, 31236, 31237, 36000, 47999, 48000, 48001].map (fun w => pit 2026 (pensioner w)) ==
  [217, 217, 542, 1162, 1163, 2220, 5161, 5161, 5161]
-- provenance: property (one euro more of wages never lowers the tax or raises it by more than one euro, across the
-- Minijob limit of what is left, 24 000 + 7 236)
#guard (List.range 40).all fun k =>
  let d := pit 2026 (pensioner (31217 + k)) - pit 2026 (pensioner (31216 + k)); 0 ≤ d && d ≤ 1
-- provenance: statute (§ 40a (2): a job that is a Minijob before any deduction stays outside the assessment)
#guard pit 2026 (pensioner 7236) == pit 2026 (pensioner 0)

/-! Schulgeld (§ 10 (1) Nr. 9) is deducted "vom Gesamtbetrag der Einkünfte" (§ 2 (4)): it changes neither the wages nor the
contributions. 30 % of 10 000 less the Pauschbetrag of 72 (§ 10c) takes 2 928 off the zvE at any wage. Taken off wages of
8 000, it made the job a Minijob and saved the couple 1 736. -/
def couple (w : Nat) (fees : String) : String :=
  "\"married\":true,\"children\":[{\"age\":8}],\"adults\":[{\"age\":40,\"wages\":" ++ toString w ++ "},{\"age\":40,\"wages\":60000}]" ++ fees

-- provenance: property (the saving is the tax on 2 928 euros at the couple's marginal rate, 25 to 27 % here)
#guard [2025, 2026].all fun y => [0, 6000, 7236, 7237, 8000, 9000, 9600, 10236, 10237, 12000].all fun w =>
  let s := pit y (couple w "") - pit y (couple w ",\"tuitionPaid\":10000"); 28 * 25 ≤ s && s ≤ 30 * 27

end DeGlobal.DeductionGuards
