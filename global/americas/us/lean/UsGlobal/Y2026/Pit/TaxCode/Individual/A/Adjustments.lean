import UsGlobal.Y2026.Pit.TaxCode.Individual.A.SelfEmployment

/-!
# §62 adjustments: educator expenses, §219 IRA deduction, §221 student loan interest, §223 HSA

2025 figures: educator expenses $300 (Rev. Proc. 2024-40); IRA deductible amount $7,000, catch-up $1,000, and the
§219(g) applicable dollar amounts $79,000 / $126,000 / $236,000 (Notice 2024-80, reproduced in Pub 590-A (2025)
Tables 1-2 and 1-3); student loan interest phase-out from $85,000 ($170,000 joint) (Rev. Proc. 2024-40, reproduced
in Pub 970 (2025) "What's New").
-/

namespace TaxCode26.Individual.A
open TaxCode26.Individual

/-! ## §62(a)(2)(D) educator expenses -/

/-- §62(a)(2)(D): "not in excess of $250", indexed by §62(d)(3) in $50 steps: $300 for 2025 (Rev. Proc. 2024-40). -/
def educatorLimit2025 : Int := 300

/-- §62(a)(2)(D) as indexed for 2026: Rev. Proc. 2025-32 §4.12, "For taxable years beginning in 2026, ... is $350"
(the 2026 path used `educatorLimit2025` = $300 until 11 Dec 2026). -/
def educatorLimit2026 : Int := 350

/-- The limit is per eligible educator. `Household` has one `educatorExpenses` amount and does not say which spouse is
an educator, so on a joint return the cap is $600 (both spouses educators) — an upper bound. -/
def educatorDeduction (h : Household) : Int :=
  max 0 (min h.educatorExpenses (educatorLimit2026 * (if h.filing == .mfj && h.spouse.isSome then 2 else 1)))

/-! ## §223 HSA (§62(a)(19)) -/

/-- §223(a): contributions are taken as given; the §223(b) monthly limits ($4,300 self-only / $8,550 family for 2025)
and the employer-contribution offset are not modelled. -/
def hsaDeduction (h : Household) : Int := max 0 h.hsaContributions

/-! ## §219 IRA deduction (§62(a)(7)) -/

/-- §219(b)(5)(A) deductible amount ($7,000 for 2025 after (b)(5)(C)) plus the (b)(5)(B) catch-up ($1,000 for 2025
after (b)(5)(C)(iii)) for an individual who has attained age 50 before the close of the year. -/
-- Y2026: Notice 2025-67: 219(b)(5)(A) "increased from $7,000 to $7,500"; catch-up "from $1,000 to $1,100"
def iraDollarLimit (age : Nat) : Int := if 50 ≤ age then 8600 else 7500

/-- Who is an active participant (§219(g)(1), (5)). -/
inductive Coverage where
  | none        -- neither the individual nor the spouse
  | self        -- the individual is an active participant
  | spouseOnly  -- (g)(7): "solely because their spouse is an active participant"
  deriving DecidableEq, Repr

/-- §219(g)(3)(B) applicable dollar amount (2026, after the (g)(8) inflation adjustment: IRS Notice 2025-67, "increased
from $126,000 to $129,000" (joint), "from $79,000 to $81,000" (other), (g)(7)(A) "from $236,000 to $242,000"; the 2025
amounts were kept here until 11 Dec 2026), or `none` when (g) does not
apply. MFS living apart all year are "not treated as married individuals" ((g)(4)). A qualifying surviving spouse does
not file "a joint return", so the statute gives the (ii) amount; Pub 590-A Table 1-2 gives the joint amount
(see `iraApplicableAmountIRS`). -/
def iraApplicableAmount (f : Filing) (livedApart : Bool) : Coverage → Option Int
  | .none => none
  | .self =>
    match f with
    | .mfj => some 129000                                  -- (3)(B)(i), $80,000 indexed (2026: Notice 2025-67)
    | .mfs => if livedApart then some 81000 else some 0   -- (4) / (3)(B)(iii)
    | _ => some 81000                                      -- (3)(B)(ii), $50,000 indexed (2026: Notice 2025-67)
  | .spouseOnly =>
    match f with
    | .mfj => some 242000                                  -- (7)(A), $150,000 indexed (2026: Notice 2025-67)
    | .mfs => if livedApart then none else some 0          -- (4): not married; else (3)(B)(iii)
    | _ => none                                            -- no spouse for (g)(1) purposes

/-- §219(g)(2)(A)(ii): $10,000, or $20,000 on a joint return — except $10,000 where (g)(7) applies. -/
def iraRange (f : Filing) (c : Coverage) : Int :=
  match f, c with
  | .mfj, .self => 20000
  | _, _ => 10000

/-- The IRS reading in Pub 590-A (2025) Table 1-2: a qualifying surviving spouse uses the joint-return amounts. -/
def iraApplicableAmountIRS (f : Filing) (livedApart : Bool) (c : Coverage) : Option Int :=
  if f == .qss && c == .self then some 129000 else iraApplicableAmount f livedApart c

def iraRangeIRS (f : Filing) (c : Coverage) : Int :=
  if f == .qss && c == .self then 20000 else iraRange f c

/-- §219(g)(2)(A),(C): the reduction is the limitation times excess/range, "rounded to the next lowest $10".
`excess` is MAGI minus the applicable dollar amount. -/
def phaseReduction (L excess R : Int) : Int :=
  if excess ≤ 0 then 0 else L * excess / R / 10 * 10

/-- §219(g)(1)–(2)(B): the dollar limitation reduced "but not below zero", and not below $200 "unless ... reduced to
zero". -/
def reducedLimit (L excess R : Int) : Int :=
  let v := L - phaseReduction L excess R
  if v ≤ 0 then 0 else if v < 200 then 200 else v

/-- The individual's §219(b)(1)(A)/(c)(1)(A) dollar limitation after (g). -/
def personLimit (age : Nat) (f : Filing) (livedApart : Bool) (c : Coverage) (magi : Int) : Int :=
  match iraApplicableAmount f livedApart c with
  | none => iraDollarLimit age
  | some s => reducedLimit (iraDollarLimit age) (magi - s) (iraRange f c)

/-- `Household.activeParticipant` is a single flag; it is read as "the individual(s) contributing are active
participants" (`Coverage.self`). The (g)(7) spouse-only case is reachable only through `personLimit`. -/
def iraCoverage (h : Household) : Coverage := if h.activeParticipant then .self else .none

/-- §219(f)(1) compensation of the head: wages plus earned income (§401(c)(2): net self-employment earnings after the
§164(f) deduction). A self-employment loss does not reduce wages (Pub 590-A, "Self-employment loss"). -/
def headCompensation (h : Household) : Int := max 0 (headWages h) + max 0 (headSeIncome h - halfSeTaxHead h)

def spouseCompensation (h : Household) : Int := max 0 h.wagesSpouse + max 0 (h.seIncomeSpouse - halfSeTaxSpouse h)

/-- §219 deduction for the household, given the §219(g)(3)(A) MAGI. `iraContributions` is the couple's total; its
split between spouses is not in `Household`, so the most favourable split is assumed: on a joint return the total is
capped by the sum of the two dollar limitations and, by §219(c) (spousal IRA), by the couple's combined
compensation. Otherwise §219(b)(1): lesser of the dollar limitation and compensation. -/
def iraDeduction (h : Household) (magi : Int) (livedApart : Bool := false) : Int :=
  let c := iraCoverage h
  let lh := personLimit h.head.age h.filing livedApart c magi
  let contrib := max 0 h.iraContributions
  match h.filing, h.spouse with
  | .mfj, some sp =>
    min contrib (min (lh + personLimit sp.age h.filing livedApart c magi)
      (headCompensation h + spouseCompensation h))
  | _, _ => min contrib (min lh (headCompensation h))

/-! ### Properties of the §219(g) phase-out -/

/-! ### The statute's "reduce, round the reduction down" equals Pub 590-A Worksheet 1-2's "multiply the distance to
the top of the range by a percentage, round the result up to $10, at least $200" — for every MAGI inside the range and
each 2025 (limit, range) pair. -/

/-- Pub 590-A (2025) Worksheet 1-2: line 3 = top of range − MAGI; line 4 = line 3 × (L/R) (70%, 80%, 35% or 40%),
rounded up to the next $10, and $200 if less than $200. -/
def worksheet12 (L R excess : Int) : Int :=
  let line3 := R - excess
  let line4 := (L * line3 + 10 * R - 1) / (10 * R) * 10
  if line4 < 200 then 200 else line4

/-! ## §221 student loan interest (§62(a)(17)) -/

/-- §221(b)(1): $2,500. -/
def studentLoanCap : Int := 2500

/-- §221(b)(2)(B) amounts for 2026 after the (f) adjustment (Rev. Proc. 2025-32 §4.29): start $85,000, range
$15,000; joint $175,000 and $30,000 (the 2025 joint start $170,000 was kept here until 11 Dec 2026). Married filing separately: no deduction (§221(e)(2)). -/
def studentLoanPhase : Filing → Option (Int × Int)
  | .mfj => some (175000, 30000)  -- 2026: Rev. Proc. 2025-32 §4.29 "$175,000 for joint returns" ... "$205,000"
  | .mfs => none
  | _ => some (85000, 15000)

/-- §221(b)(2): the capped interest reduced by capped × (MAGI − start)/range; the reduction rounded to the nearest
dollar (the statute has no rounding rule; Pub 970 Worksheet 4-1 rounds the ratio to three decimals). -/
def studentLoanCore (interest start R magi : Int) : Int :=
  let x := max 0 (min interest studentLoanCap)
  let e := magi - start
  if e ≤ 0 then x else if R ≤ e then 0 else x - roundDollar (x * e) R

/-- §221 deduction given the §221(b)(2)(C) MAGI. §221(c): none for an individual whom another taxpayer may claim
(`canBeClaimedAsDependent` — the statute says "is allowed"; Pub 970 reads it as "claims"). -/
def studentLoanDeduction (h : Household) (magi : Int) : Int :=
  if h.canBeClaimedAsDependent then 0
  else match studentLoanPhase h.filing with
    | none => 0
    | some (s, R) => studentLoanCore h.studentLoanInterest s R magi

end TaxCode26.Individual.A

-- B6 statute tests: begin (dollars, taxable year 2026; expected values from the anchored limit (UsGlobal/Anchors.lean) and IRC § 62 (a) (2) (D); not the model's output)
/- IRC § 62 (a) (2) (D) as indexed for 2026 (Rev. Proc. 2025-32 § 4.12): educator expenses up to $350 per eligible educator.
   single: 300 -> 300; 350 -> 350; 351 -> 350; joint return with both spouses educators, 800 -> 700. -/
-- provenance: statute (IRC § 62 (a) (2) (D), Rev. Proc. 2025-32 § 4.12 $350, via anchor anchor_TaxCode26_Individual_A_educatorLimit2026)
#guard TaxCode26.Individual.A.educatorDeduction { filing := .single, head := ⟨40, false⟩, educatorExpenses := 300 } == 300
#guard TaxCode26.Individual.A.educatorDeduction { filing := .single, head := ⟨40, false⟩, educatorExpenses := 350 } == 350
#guard TaxCode26.Individual.A.educatorDeduction { filing := .single, head := ⟨40, false⟩, educatorExpenses := 351 } == 350
#guard TaxCode26.Individual.A.educatorDeduction { filing := .mfj, head := ⟨40, false⟩, spouse := some ⟨40, false⟩, educatorExpenses := 800 } == 700
-- B6 statute tests: end

-- B9 statute tests: begin (student loan interest 2026, wrong-number detection)
/- B9 (dollars, 2026): IRC § 221 (b)(1) "$2,500" and (b)(2) with Rev. Proc. 2025-32 § 4.29 (law/usc26_221_olrc_20261211.txt,
law/rp-25-32.txt: phase-out from $85,000 over $15,000): interest 3,000 at MAGI 90,000 -> 2,500 - 2,500 x 5,000 / 15,000 =
2,500 - 833.33 -> 1,667; interest 2,000 at 91,234 -> 2,000 - 831.20 -> 1,169 (reduction to the nearest dollar). -/
-- provenance: statute (IRC § 221 (b)(1)-(2), Rev. Proc. 2025-32 § 4.29, law/usc26_221_olrc_20261211.txt, via anchor anchor_TaxCode26_Individual_A_studentLoanPhase)
#guard TaxCode26.Individual.A.studentLoanCore 3000 85000 15000 90000 == 1667
#guard TaxCode26.Individual.A.studentLoanCore 2000 85000 15000 91234 == 1169
-- B9 statute tests: end
