import UsGlobal.Y2026.Pit.TaxCode.Individual.D.Basic

/-!
# §25A American opportunity and lifetime learning credits, tax year 2025

Source: 26 U.S.C. §25A (OLRC 119-138). Pub. L. 119-21 §70606 rewrote §25A(g)(1) (SSN requirement) only "for taxable
years beginning after December 31, 2025", so for 2025 the earlier TIN rule applies (not modelled). The MAGI limits of
§25A(d) ($80,000–$90,000; $160,000–$180,000 joint) are not indexed since Pub. L. 116-260 §104; Form 8863
instructions (2025) repeat them: "between $80,000 and $90,000 ($160,000 and $180,000 if you file a joint return)".

* §25A(b)(1): "100 percent of so much of the qualified tuition and related expenses ... as does not exceed $2,000,
  plus (B) 25 percent of such expenses so paid as exceeds $2,000 but does not exceed $4,000" — per eligible student.
* §25A(c)(1): Lifetime learning credit "20 percent of so much of the qualified tuition and related expenses ... as
  does not exceed $10,000" — per taxpayer.
* §25A(d)(1): each credit "reduced ... by the amount which bears the same ratio to each such credit ... as (A) the
  excess of MAGI over $80,000 ($160,000 joint) bears to (B) $10,000 ($20,000 joint)".
* §25A(i): "Forty percent" of the AOTC (after (d)) is refundable, except for a child to whom §1(g) applies.
* §25A(g)(6): married individuals must file jointly.
-/

namespace TaxCode26.Individual.D
open TaxCode26.Individual

/-- §25A(b)(1), one student. Form 8863 line 28 multiplies by 25%; rounded to the nearest dollar. -/
def aotcPerStudent (q : Int) : Int := min (pos q) 2000 + pctRound (pos (min q 4000 - 2000)) 2500

/-- Sum over eligible students (each list entry is one student's adjusted qualified expenses). -/
def aotcTentative (students : List Int) : Int := (students.map aotcPerStudent).sum

/-- §25A(c)(1). -/
def llcTentative (expenses : Int) : Int := pctRound (min (pos expenses) 10000) 2000

def eduLower (joint : Bool) : Int := if joint then 160000 else 80000
def eduRange (joint : Bool) : Int := if joint then 20000 else 10000

/-- §25A(d)(1) exactly (rounded once to the nearest dollar): credit × (lower + range − MAGI) / range, clamped. -/
def eduPhaseStatute (joint : Bool) (magi credit : Int) : Int :=
  roundDollar (credit * max 0 (min (eduLower joint + eduRange joint - magi) (eduRange joint))) (eduRange joint)

/-- Form 8863 lines 2–7 (and 11–17): "divide line 5 by line 6. Enter the result as a decimal (rounded to at least
three places)" — we round to exactly three places — then multiply the credit by that decimal. -/
def eduPhaseForm (joint : Bool) (magi credit : Int) : Int :=
  let f := roundDollar (1000 * max 0 (min (eduLower joint + eduRange joint - magi) (eduRange joint))) (eduRange joint)
  roundDollar (credit * f) 1000

structure EduResult where
  aotcRefundable : Int
  aotcNonrefundable : Int
  llc : Int
  deriving Repr, DecidableEq

/-- Both credits for 2025. `kiddie` is §25A(i)'s last sentence (a child to whom §1(g) applies: no refundable part).
Refundable part = 40% of the AOTC after the phase-out (Form 8863 line 8), rest nonrefundable. -/
def education2025 (f : Filing) (magi : Int) (aotcStudents : List Int) (llcExpenses : Int) (kiddie : Bool := false) :
    EduResult :=
  if f = .mfs then ⟨0, 0, 0⟩ else
  let j := f == .mfj
  let aotc := eduPhaseStatute j magi (aotcTentative aotcStudents)
  let refundable := if kiddie then 0 else pctRound aotc 4000
  ⟨refundable, aotc - refundable, eduPhaseStatute j magi (llcTentative llcExpenses)⟩

/-! ## Tests -/

-- §25A(b)(1): $4,000 of expenses gives the maximum $2,500; $2,000 gives $2,000.
-- Form 8863 instructions (2025), "Example. You paid $8,000 tuition ... claimed a lifetime learning credit of $1,600
-- ($8,000 qualified education expense paid x 20% (0.20)). ... You must refigure your 2025 lifetime learning credit
-- using $6,600 ... The refigured credit is $1,320 and your tax liability increased by $280."
-- Form 8863 instructions (2025): no credit if MAGI is "$90,000 or more ($180,000 or more if you file a joint
-- return)"; full credit at or below $80,000 / $160,000.
-- 40% refundable: full AOTC $2,500 → $1,000 refundable, $1,500 nonrefundable.
/-! ## Properties -/

end TaxCode26.Individual.D
