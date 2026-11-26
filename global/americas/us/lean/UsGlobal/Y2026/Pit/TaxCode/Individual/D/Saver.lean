import UsGlobal.Y2026.Pit.TaxCode.Individual.D.Basic

/-!
# §25B Saver's credit (elective deferrals and IRA contributions), tax year 2025

Source: 26 U.S.C. §25B (OLRC 119-138). §25B(a): "the applicable percentage of so much of the qualified retirement
savings contributions of the eligible individual ... as do not exceed $2,000". The 2025 Act's "$2,100" (§70116(b))
applies to taxable years beginning after December 31, 2026, so 2025 uses $2,000.

§25B(b)(1) joint-return tiers (50% / 20% / 10% / 0%), indexed by §25B(b)(3) "rounded to the nearest multiple of
$500"; Notice 2024-80 (2025): "$47,500", "$51,000", "$79,000". §25B(b)(2): a head of household uses "75 percent" and
everyone else "50 percent" of each (indexed) joint amount. AGI here is §25B(e) AGI (determined without §§911, 931,
933). Each spouse is a separate eligible individual with a separate $2,000.
-/

namespace TaxCode26.Individual.D
open TaxCode26.Individual

/-- Notice 2024-80: the three indexed joint-return amounts for 2025. -/
-- Y2026: Notice 2025-67: joint limits 48,500 / 52,500 / 80,500
def saverJoint : Int × Int × Int := (48500, 52500, 80500)

/-- §25B(b)(2): the amounts for each filing status, derived from the joint amounts as the statute directs. -/
def saverTiers : Filing → Int × Int × Int
  | .mfj => saverJoint
  | .hoh => (saverJoint.1 * 75 / 100, saverJoint.2.1 * 75 / 100, saverJoint.2.2 * 75 / 100)
  | _ => (saverJoint.1 / 2, saverJoint.2.1 / 2, saverJoint.2.2 / 2)

/-- §25B(b)(1): "not over" the first amount 50 percent; "over ... but not over" the second 20 percent; then 10
percent; "over" the third, zero. -/
def saverPercent (f : Filing) (agi : Int) : Int :=
  let (a, b, c) := saverTiers f
  if agi ≤ a then 50 else if agi ≤ b then 20 else if agi ≤ c then 10 else 0

/-- §25B(c): eligible if 18 or older, not claimed as a dependent, not a full-time student. -/
def saverEligible (age : Nat) (dependent student : Bool) : Bool := 18 ≤ age && !dependent && !student

/-- One eligible individual: contributions less distributions in the testing period (§25B(d)(2)), capped at $2,000,
times the percentage, rounded to the nearest dollar (Form 8880 line 10 × line 9 decimal). -/
def saverPerson (f : Filing) (agi contributions distributions : Int) : Int :=
  roundDollar (min (pos (contributions - distributions)) 2000 * saverPercent f agi) 100

/-- The credit for the return: one entry per eligible individual (the taxpayer, and the spouse on a joint return). -/
def saverCredit (f : Filing) (agi : Int) (people : List (Int × Int)) : Int :=
  (people.map fun (c, d) => saverPerson f agi c d).sum

/-! ## Tests -/

-- Notice 2024-80 (2025 amounts): heads of household "$35,625", "$38,250", "$59,250"; all other filers "$23,750",
-- "$25,500", "$39,500". The statute's 75% / 50% rule reproduces them exactly.
-- §25B(a): $2,000 at 50% gives $1,000 per person.
/-! ## Properties -/

end TaxCode26.Individual.D
