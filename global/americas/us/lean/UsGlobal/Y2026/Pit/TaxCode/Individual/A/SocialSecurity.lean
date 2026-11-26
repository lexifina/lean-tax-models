import UsGlobal.Y2026.Pit.TaxCode.Individual.Household

/-!
# §86: social security and tier 1 railroad retirement benefits (tax year 2025)

Copied from 26 U.S.C. §86 (OLRC release point 119-138). §86 has no inflation adjustment: the base amounts are the
statutory $25,000 / $32,000 / zero and the adjusted base amounts $34,000 / $44,000 / zero.

**Units.** The statute's amounts are exact fractions (one-half, 85 percent). To keep them exact the core function
`taxableSS40` works in fortieths of a dollar (every quantity is multiplied by 40): one-half of `B` is `20 * B`,
85 percent of an excess `E` is `34 * E`. The household-level amount is rounded to the nearest whole dollar, half up
(`roundDollar _ 40`), as Form 1040 permits; Pub 915 Worksheet 1 rounds line by line instead (see FINDINGS.md).
-/

namespace TaxCode26.Individual.A
open TaxCode26.Individual

/-- §86(c)(1) "base amount": (A) $25,000; (B) $32,000 "in the case of a joint return"; (C) zero for a taxpayer
married at the close of the year who does not file jointly and "does not live apart from his spouse at all times
during the taxable year". `livedApart` is not a `Household` field; callers pass it. -/
def baseAmount (f : Filing) (livedApart : Bool) : Int :=
  match f with
  | .mfj => 32000
  | .mfs => if livedApart then 25000 else 0
  | _ => 25000

/-- §86(c)(2) "adjusted base amount": $34,000; $44,000 joint; zero for a taxpayer described in (c)(1)(C). -/
def adjustedBaseAmount (f : Filing) (livedApart : Bool) : Int :=
  match f with
  | .mfj => 44000
  | .mfs => if livedApart then 34000 else 0
  | _ => 34000

/-- §86(a)–(b), exact, in fortieths of a dollar. `b` base amount, `a` adjusted base amount, `B` benefits received
(net of repayments, §86(d)(2)(A)), `M` the §86(b)(2) modified adjusted gross income.

* §86(b)(1): the taxpayer is "described" when `M + B/2` exceeds the base amount (`X > 0`).
* §86(a)(1): lesser of one-half of benefits and one-half of that excess (`a1`).
* §86(a)(2): when `M + B/2` exceeds the adjusted base amount (`Y > 0`): lesser of (A) 85% of that excess plus the
  lesser of the (a)(1) amount and one-half of (adjusted base − base), and (B) 85% of benefits. -/
def taxableSS40 (b a B M : Int) : Int :=
  let X := 40 * M + 20 * B - 40 * b
  if X ≤ 0 then 0
  else
    let a1 := min (20 * B) (X / 2)
    let Y := 40 * M + 20 * B - 40 * a
    if Y ≤ 0 then a1
    else min (34 * M + 17 * B - 34 * a + min a1 (20 * (a - b))) (34 * B)

/-- Pub 915 (2025) Worksheet 1, lines 1–19, in fortieths of a dollar (`M` = line 3 + line 4 + line 5 − line 7).
`mfsTogether` is the "married filing separately and lived with your spouse at any time in 2025" path, which skips
lines 9–16 and enters 85% of line 8 on line 17. -/
def worksheet1_40 (b a B M : Int) (mfsTogether : Bool) : Int :=
  let L2 := 20 * B
  let L8 := 40 * M + 20 * B
  let L18 := 34 * B
  if mfsTogether then
    if L8 ≤ 0 then 0 else min (17 * L8 / 20) L18
  else
    let L9 := 40 * b
    if L8 ≤ L9 then 0
    else
      let L10 := L8 - L9
      let L11 := 40 * (a - b)
      let L12 := max 0 (L10 - L11)
      let L13 := min L10 L11
      let L14 := L13 / 2
      let L15 := min L2 L14
      let L16 := 17 * L12 / 20
      min (L15 + L16) L18

/-! ## The statute and Pub 915 Worksheet 1 agree (for all inputs) -/

/-! ## Properties of §86 for all inputs -/

/-! ## Household level -/

/-- §86(b)(2) modified adjusted gross income: AGI "determined without regard to this section and sections 85(c),
135, 137, 221, 911, 931, and 933", "increased by" tax-exempt interest. The caller supplies AGI without §86 and
§221 (but with §219); §§85(c), 135, 137, 911, 931, 933 are not in `Household`. -/
def magi86 (h : Household) (agiWithout86and221 : Int) : Int := agiWithout86and221 + h.taxExemptInterest

/-- Taxable social security for a household, given AGI computed without §86 and §221. Net benefits below zero
(repayments exceeding benefits, §86(d)(2)) count as zero. -/
def taxableSocialSecurityGiven (h : Household) (livedApart : Bool) (agiWithout86and221 : Int) : Int :=
  roundDollar (taxableSS40 (baseAmount h.filing livedApart) (adjustedBaseAmount h.filing livedApart)
    (max 0 h.socialSecurity) (magi86 h agiWithout86and221)) 40

end TaxCode26.Individual.A
