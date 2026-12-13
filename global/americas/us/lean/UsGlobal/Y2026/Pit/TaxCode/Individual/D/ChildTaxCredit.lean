import UsGlobal.Y2026.Pit.TaxCode.Individual.D.Basic

/-!
# §24 Child tax credit, tax year 2025 (as amended by Pub. L. 119-21 §70104)

Source: 26 U.S.C. §24, OLRC release point 119-138. Pub. L. 119-21 §70104(f): the 2025 Act's amendments to §24 "shall
apply to taxable years beginning after December 31, 2024", so for 2025:
* §24(h)(2): "$2,200" per qualifying child (substituted for $2,000 by §70104(a)(2));
* §24(h)(4)(A): $500 for each other dependent;
* §24(h)(3): threshold $400,000 joint return, $200,000 any other case;
* §24(b)(1): reduced "by $50 for each $1,000 (or fraction thereof)" of MAGI over the threshold;
* §24(h)(5) and (i)(1): refundable portion at most $1,400, indexed from 2017 and rounded down to $100: $1,700 for
  2025 (Rev. Proc. 2024-40 §3.05);
* §24(h)(6): earned-income threshold $2,500 for §24(d)(1)(B)(i) (15 percent);
* §24(h)(7) as rewritten by §70104(b): an SSN is needed for the child AND for the taxpayer (on a joint return, at
  least one spouse). A child kept out by (h)(7) is an "other dependent" under (h)(4)(C).

The statute and Schedule 8812 differ on the refundable cap (see `actcForm`, `form_exceeds_statute`).
-/

namespace TaxCode26.Individual.D
open TaxCode26.Individual

/-- §24(h)(2): "$2,200" per qualifying child (2025). -/
def ctcPerChild : Int := 2200
/-- §24(h)(4)(A): "increased by $500 for each dependent" other than a qualifying child. -/
def odcPerDependent : Int := 500
/-- §24(h)(5) as indexed by §24(i)(1),(3): $1,700 (Rev. Proc. 2024-40 §3.05). -/
def actcPerChildCap : Int := 1700
/-- §24(h)(6): "$2,500" substituted for "$3,000" in §24(d)(1)(B)(i). -/
def actcEarnedFloor : Int := 2500
/-- §24(d)(1)(B)(i): "15 percent". -/
def actcRateBp : Int := 1500

/-- §24(h)(3): "$400,000 in the case of a joint return ($200,000 in any other case)". A qualifying surviving spouse
files jointly with nobody, so gets $200,000. -/
def ctcThreshold : Filing → Int
  | .mfj => 400000
  | _ => 200000

/-- §24(b)(1): "$50 for each $1,000 (or fraction thereof) by which the taxpayer's modified adjusted gross income
exceeds the threshold amount". -/
def ctcReduction (f : Filing) (magi : Int) : Int := 50 * ceilDiv (pos (magi - ctcThreshold f)) 1000

/-- Who counts for what, after the SSN rules. -/
structure CtcCounts where
  children : Int  -- qualifying children (§24(c)) for whom the $2,200 is allowed
  others : Int    -- dependents for whom only the $500 of §24(h)(4) is allowed
  deriving Repr, DecidableEq

/-- §24(h)(7)(A) and (h)(4)(C). Without the taxpayer's SSN (`taxpayerSSN = false`; on a joint return, neither spouse
has one) no child gets the $2,200, and every child "with respect to whom a credit is not allowed ... by reason of
paragraph (7)" is treated as an other dependent. The same happens to a child without an SSN. -/
def ctcCounts (taxpayerSSN : Bool) (childrenWithSSN childrenWithoutSSN otherDependents : Nat) : CtcCounts :=
  if taxpayerSSN then ⟨childrenWithSSN, childrenWithoutSSN + otherDependents⟩
  else ⟨0, childrenWithSSN + childrenWithoutSSN + otherDependents⟩

/-- §24(a) with (h)(2) and (h)(4): the credit before the phase-out. -/
def ctcTentative (c : CtcCounts) : Int := ctcPerChild * c.children + odcPerDependent * c.others

/-- §24(b)(1): the credit after the phase-out ("but not below zero"). This is Schedule 8812 line 12. -/
def ctcAfterPhaseout (f : Filing) (magi : Int) (c : CtcCounts) : Int :=
  pos (ctcTentative c - ctcReduction f magi)

/-- §24(d)(1)(A) as limited by §24(h)(5): "the credit which would be allowed under this section without regard to
this subsection and the limitation under section 26(a)", applied "without regard to paragraph (4)" (no $500 credits)
and at most $1,700 per qualifying child. -/
def actcCapA (f : Filing) (magi : Int) (c : CtcCounts) : Int :=
  min (pos (ctcPerChild * c.children - ctcReduction f magi)) (actcPerChildCap * c.children)

/-- §24(d)(1)(B): the amount by which the §26(a) limitation would be increased: the greater of (i) 15% of earned
income over $2,500 and (ii) for 3 or more qualifying children, social security taxes over the earned income credit.
Rounded to the nearest dollar as Schedule 8812 line 20 is. -/
def actcEarnedAmount (c : CtcCounts) (earned ssTaxes eic : Int) : Int :=
  max (pctRound (pos (earned - actcEarnedFloor)) actcRateBp) (if 3 ≤ c.children then pos (ssTaxes - eic) else 0)

/-- §24(a) as limited by §26(a): the nonrefundable part used, given the tax left after the credits the forms apply
first (Credit Limit Worksheet A, line 3). -/
def ctcNonrefundable (f : Filing) (magi : Int) (c : CtcCounts) (taxLeft : Int) : Int :=
  min (ctcAfterPhaseout f magi c) (pos taxLeft)

/-- §24(d)(1) by the statute: the lesser of (A) [capped by (h)(5)] and (B), where (B) — the increase in the credits
allowed if the §26(a) limitation were raised by the earned-income amount — is at most the credit left unused.
`foreign911` is §24(d)(3): no refundable credit for a taxpayer who elects §911. -/
def actcStatute (f : Filing) (magi : Int) (c : CtcCounts) (taxLeft earned ssTaxes eic : Int)
    (foreign911 : Bool := false) : Int :=
  if foreign911 then 0 else
  min (actcCapA f magi c)
    (min (actcEarnedAmount c earned ssTaxes eic) (ctcAfterPhaseout f magi c - ctcNonrefundable f magi c taxLeft))

/-- Schedule 8812 (2025) Part II-A as the instructions describe it (Credit Limit Worksheet B lines 1–2, 12–13; Schedule
8812 lines 16a, 16b, 17, 27): the cap is "number of qualifying children ... × $1,700" against the UNUSED COMBINED
credit (line 12 minus line 14), with no separate cap by the child-only credit after the phase-out. -/
def actcForm (f : Filing) (magi : Int) (c : CtcCounts) (taxLeft earned ssTaxes eic : Int) : Int :=
  min (min (ctcAfterPhaseout f magi c - ctcNonrefundable f magi c taxLeft) (actcPerChildCap * c.children))
    (actcEarnedAmount c earned ssTaxes eic)

/-! ## From a household -/

/-- A dependent who is a §24(c) qualifying child: under 17 at the end of the year (§24(c)(1)) and a §152(c) qualifying
child (lived with the taxpayer more than half the year; the age test of §152(c)(3) is implied by being under 17). -/
def isCtcChild (d : Dependent) : Bool := d.age < 17 && d.monthsWithTaxpayer > 6

/-- Counts from the household's dependents. `Household` has no field for the taxpayer's own SSN, so it is an
argument. -/
def householdCtcCounts (h : Household) (taxpayerSSN : Bool := true) : CtcCounts :=
  let kids := h.dependents.filter isCtcChild
  let withSSN := (kids.filter (·.ssn)).length
  ctcCounts taxpayerSSN withSSN (kids.length - withSSN) (h.dependents.length - kids.length)

/-! ## Tests -/

-- Rev. Proc. 2024-40 §3.05: "the amount used in § 24(d)(1)(A) ... is $1,700"; Schedule 8812 instructions (2025):
-- "CTC maximum is $2,200 per qualifying child", income limits "$400,000" joint, "$200,000" all others.
-- Credit Limit Worksheet B line 6 (2025 instructions): "Check whether line 2 is $5,100 or more" — three children.
-- Schedule 8812 instructions (2025), Example 1: a child who turned 17 on 30 Dec 2025 is not a CTC child; she is
-- still a dependent, so she gets the $500 credit for other dependents.
-- Instructions (2025): "A qualifying child without a valid SSN cannot be used for the CTC or ACTC" — ODC instead.
-- §24(b)(1) "or fraction thereof": $1 over the threshold costs a full $50.
-- One child, single: fully phased out once 44 steps are used, i.e. above $243,000.
/-! ## Properties -/

end TaxCode26.Individual.D

-- B9 statute tests: begin (child tax credit 2026, wrong-number detection)
/- B9 (dollars, 2026): IRC § 24 (law/usc26_24_olrc_20261211.txt) with Rev. Proc. 2025-32 § 4.05 (law/rp-25-32.txt: "the
maximum amount of the credit allowed under § 24(a) is $2,200"; refundable portion "$1,700"): (h)(4) $500 for each other
dependent; (b)(1) "$50 for each $1,000 (or fraction thereof)" above $200,000 ($400,000 joint): two children and one other
dependent, MAGI 212,345 single -> 4,900 - 13 x 50 = 4,250; 400,001 joint -> 4,900 - 50 = 4,850; (h)(5) cap 2 x 1,700 = 3,400
of the 4,400 child credit; (d)(1)(B)(i) with (h)(6): 15 % of earned income above $2,500, nearest dollar as Schedule 8812:
12,510 -> 1,501.50 -> 1,502; three children: social security taxes 5,000 less EIC 1,000 = 4,000 > 1,125; a single filer with
two children, MAGI and earned income 30,000 and 1,000 of tax left: the unused 3,400, capped at 3,400, below 4,125 -> 3,400. -/
-- provenance: statute (IRC § 24 (a), (b)(1), (d)(1), (h)(2)-(6), Rev. Proc. 2025-32 § 4.05, law/usc26_24_olrc_20261211.txt, via anchor anchor_TaxCode26_D_ctc_2026)
#guard TaxCode26.Individual.D.ctcAfterPhaseout .single 212345 ⟨2, 1⟩ == 4250
#guard TaxCode26.Individual.D.ctcAfterPhaseout .mfj 400001 ⟨2, 1⟩ == 4850
#guard TaxCode26.Individual.D.actcCapA .single 50000 ⟨2, 0⟩ == 3400
#guard TaxCode26.Individual.D.actcEarnedAmount ⟨1, 0⟩ 12510 0 0 == 1502
#guard TaxCode26.Individual.D.actcEarnedAmount ⟨3, 0⟩ 10000 5000 1000 == 4000
#guard TaxCode26.Individual.D.actcStatute .single 30000 ⟨2, 0⟩ 1000 30000 0 0 == 3400
-- B9 statute tests: end
