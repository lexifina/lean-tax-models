import UsGlobal.Y2026.Pit.TaxCode.Individual.Household

/-!
# §§1401–1402 self-employment tax, §164(f), and the 0.9% additional Medicare tax (§3101(b)(2), §1401(b)(2))

**Units.** Net earnings from self-employment are kept exact in ten-thousandths of a dollar (`se * 9235` is 92.35%
of `se` dollars, i.e. §1402(a)(12)). Taxes are computed exactly and rounded once to the nearest dollar, half up.
Schedule SE and Form 8959 work in cents line by line; the difference is at most a dollar (see FINDINGS.md).

**Who earns what.** `Household` tracks `wagesSpouse` (the spouse's share of `wages`) and `seIncomeSpouse` (the spouse's
share of `seIncome`), so §§1401(a), 1401(b)(1), 1402(b)(1)–(2), and 164(f) are computed per individual with each
spouse's own wages against the OASDI contribution and benefit base.
-/

namespace TaxCode26.Individual.A
open TaxCode26.Individual

/-- The contribution and benefit base under §230 of the Social Security Act for 2025 ($176,100; SSA announcement of
October 2024, printed on 2025 Schedule SE line 7), read by §1402(b)(1)(i). -/
-- Y2026: 1402(b)(1), 2026 contribution and benefit base 184,500 (SSA, FR 2025-19763)
def wageBase2025 : Int := 184500

/-- §1402(a)(12): in lieu of the §164(f) deduction, net earnings are reduced by the product of net earnings and
one-half of the §1401(a) and (b)(1) rates (12.4% + 2.9%)/2 = 7.65%; so net earnings are 92.35% of `se`. In
ten-thousandths of a dollar. -/
def nese10k (se : Int) : Int := se * 9235

/-- §1402(b)(2): self-employment income excludes net earnings "if such net earnings for the taxable year are less
than $400". (In ten-thousandths of a dollar.) -/
def seIncome10k (se : Int) : Int := if nese10k se < 400 * 10000 then 0 else nese10k se

/-- §1402(b)(1): for the §1401(a) tax, self-employment income excludes the part of net earnings in excess of the
contribution and benefit base "minus ... the amount of the wages paid to such individual". -/
def oasdiBase10k (se wages : Int) : Int := min (seIncome10k se) (10000 * max 0 (wageBase2025 - wages))

/-- §1401(a) 12.4% on the wage-base-limited amount plus §1401(b)(1) 2.9% on all self-employment income; rounded
to the nearest dollar (12.4% = 124/1000). -/
def seTaxCore (se wages : Int) : Int :=
  roundDollar (124 * oasdiBase10k se wages + 29 * seIncome10k se) 10000000

/-- §164(f)(1): "one-half of the taxes imposed by section 1401 (other than ... section 1401(b)(2))", exact half
rounded to the nearest dollar. -/
def halfSeTaxCore (se wages : Int) : Int :=
  roundDollar (124 * oasdiBase10k se wages + 29 * seIncome10k se) 20000000

/-- The head's wages, for §1402(b)(1). -/
def headWages (h : Household) : Int := h.wages - h.wagesSpouse

/-- The head's net earnings from self-employment before §1402(a)(12). -/
def headSeIncome (h : Household) : Int := h.seIncome - h.seIncomeSpouse

/-- Head's self-employment tax (26 U.S.C. §§ 1401(a), 1401(b)(1), 1402(b)(1)–(2)). -/
def seTaxHead (h : Household) : Int := seTaxCore (headSeIncome h) (headWages h)

/-- Spouse's self-employment tax (26 U.S.C. §§ 1401(a), 1401(b)(1), 1402(b)(1)–(2)). -/
def seTaxSpouse (h : Household) : Int := seTaxCore h.seIncomeSpouse h.wagesSpouse

/-- Head's §164(f)(1) deduction for one-half of self-employment tax. -/
def halfSeTaxHead (h : Household) : Int := halfSeTaxCore (headSeIncome h) (headWages h)

/-- Spouse's §164(f)(1) deduction for one-half of self-employment tax. -/
def halfSeTaxSpouse (h : Household) : Int := halfSeTaxCore h.seIncomeSpouse h.wagesSpouse

/-- Self-employment tax (26 U.S.C. §§ 1401(a), 1401(b)(1), 1402(b)(1)–(2)) for the household,
computed per individual using each spouse's own wages against the OASDI contribution and benefit base.
Official 2024 Code us_usc2024_1402.html SHA256 557324ea7bd53515f953997ceaf912a1f161fe9d2daf8084315adc842a800275. -/
def seTax (h : Household) : Int := seTaxHead h + seTaxSpouse h

/-- 26 U.S.C. § 164(f)(1) deduction (an adjustment under § 62(a)(1) by § 164(f)(2)),
summed across head and spouse. -/
def halfSeTax (h : Household) : Int := halfSeTaxHead h + halfSeTaxSpouse h

/-! ## Properties of the self-employment tax -/

/-! ## Additional Medicare tax: §3101(b)(2) on wages and §1401(b)(2) on self-employment income -/

/-- §3101(b)(2)(A)–(C) and §1401(b)(2)(A)(i)–(iii): $250,000 joint return; one-half of that ($125,000) for a married
taxpayer filing separately; $200,000 "in any other case" — which includes a qualifying surviving spouse. Not
indexed. -/
def amtThreshold : Filing → Int
  | .mfj => 250000
  | .mfs => 125000
  | _ => 200000

/-- 0.9% of wages over the threshold, plus 0.9% of self-employment income over the threshold "reduced (but not
below zero) by the amount of wages" (§1401(b)(2)(B)). `seInc10k` is self-employment income in ten-thousandths of a
dollar (already after the $400 floor; a loss is zero, Form 8959 line 8). Rounded once to the nearest dollar. -/
def additionalMedicareCore (f : Filing) (wages seInc10k : Int) : Int :=
  let t := amtThreshold f
  let wageExcess := max 0 (wages - t)
  let seExcess := max 0 (seInc10k - 10000 * max 0 (t - wages))
  roundDollar (9 * (10000 * wageExcess + seExcess)) 10000000

/-- Additional Medicare tax for the household (26 U.S.C. §§ 3101(b)(2), 1401(b)(2)): `wages` (both spouses,
as the joint threshold is a combined one) and combined self-employment income after each individual's §1402(b)(2)
$400 floor. `Household.wages` is Form W-2 box 1; the statute reads Medicare wages (box 5). -/
def additionalMedicare (h : Household) : Int :=
  additionalMedicareCore h.filing h.wages (seIncome10k (headSeIncome h) + seIncome10k h.seIncomeSpouse)

end TaxCode26.Individual.A

-- B9 statute tests: begin (self-employment tax 2026, wrong-number detection)
/- B9 (dollars, 2026): IRC § 1402 (a)(12) 92.35 %, § 1401 (a) 12.4 % up to the 2026 contribution and benefit base 184,500
less wages (§ 1402 (b)(1)), § 1401 (b)(1) 2.9 % (law/usc26_1401_olrc_20261211.txt, usc26_1402_olrc_20261211.txt): net
earnings 123,457 -> 114,012.54 x 15.3 % = 17,443.92 -> 17,444; 250,000 -> 12.4 % x 184,500 + 2.9 % x 230,875 = 22,878 +
6,695.38 -> 29,573; 123,457 with 150,000 of wages -> 12.4 % x 34,500 + 2.9 % x 114,012.54 = 4,278 + 3,306.36 -> 7,584. -/
-- provenance: statute (IRC §§ 1401 (a)-(b)(1), 1402 (a)(12), (b)(1), law/usc26_1402_olrc_20261211.txt, via anchor anchor_TaxCode26_Individual_A_seTaxCore)
#guard TaxCode26.Individual.A.seTaxCore 123457 0 == 17444
#guard TaxCode26.Individual.A.seTaxCore 250000 0 == 29573
#guard TaxCode26.Individual.A.seTaxCore 123457 150000 == 7584
-- B9 statute tests: end
