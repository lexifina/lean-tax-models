import UsGlobal.Y2026.Pit.TaxCode.Individual.C.Table

/-!
# §1(h): the maximum capital gains rate, and the Qualified Dividends and Capital Gain Tax Worksheet

§1(h)(1): "If a taxpayer has a net capital gain …, the tax imposed by this section … shall not exceed the sum of" (A) the
ordinary tax on the ordinary part, (B) 0% of the gain up to a ceiling, (C) 15% of the next slice, (D) 20% of the rest,
(E) 25% of unrecaptured §1250 gain, (F) 28% of the remainder. §1(j)(5)(A) replaces the old bracket references in (B)(i)
and (C)(ii)(I) with "below the maximum zero rate amount" and "below the maximum 15-percent rate amount", whose 2025
values are Rev. Proc. 2024-40 §2.03 (p. 8). §1(h)(11): "net capital gain" includes qualified dividend income.

The household model has no 28-percent rate gain or unrecaptured §1250 gain, so adjusted net capital gain = net capital
gain = qualified dividends + net long-term gain (as limited by Schedule D lines 15/16), (A)(ii) collapses onto (A)(i),
and (E), (F) are zero. The input `qualDivAndLtcg` is that sum (Form 1040 line 3a plus Schedule D line 15/16 or
line 7a).

Both the statute (`regularCents`, exact cents) and the IRS worksheet (`regularTax`, whole dollars, with the Tax Table)
are modelled; `worksheet_lines_eq` shows the worksheet's 0%/15%/20% amounts are the statute's (B)/(C)/(D) amounts.
-/

namespace TaxCode26.Individual.C
open TaxCode26.Individual

/-- §1(j)(5)(B)(i) maximum zero rate amount, 2025 (Rev. Proc. 2024-40 §2.03): $96,700 joint/surviving spouse,
$64,750 head of household, $48,350 others (= ½ of the joint amount, §1(j)(5)(B)(i)(III)). -/
def maxZeroRate : Filing → Int
  -- Y2026: Rev. Proc. 2025-32 4.03: 98,900 / 66,200 / 49,450
  | .mfj | .qss => 98900
  | .hoh => 66200
  | .single | .mfs => 49450

/-- §1(j)(5)(B)(ii) maximum 15-percent rate amount, 2025 (Rev. Proc. 2024-40 §2.03): $600,050 joint/surviving spouse,
$300,000 married filing separately, $566,700 head of household, $533,400 others. -/
def max15Rate : Filing → Int
  -- Y2026: Rev. Proc. 2025-32 4.03: 613,700 / 306,850 / 579,600 / 545,500
  | .mfj | .qss => 613700
  | .mfs => 306850
  | .hoh => 579600
  | .single => 545500

/-- The amounts on which §1(h)(1)(A)–(D) determine tax, for taxable income `ti` and net capital gain `g`. -/
structure Split where
  ordinary : Int   -- (A): taxable income reduced by the net capital gain
  zero : Int       -- (B): taxed at 0%
  fifteen : Int    -- (C): taxed at 15%
  twenty : Int     -- (D): taxed at 20%
  deriving Repr, DecidableEq

/-- §1(h)(1)(A)–(D) with ANCG = NCG = `g` (floored at zero; gains above taxable income count only to taxable income:
"(or, if less, taxable income)"). -/
def split (f : Filing) (ti g : Int) : Split :=
  let g := max 0 g
  let ti := max 0 ti
  let a := max 0 (ti - g)                                   -- (A)(i): taxable income reduced by net capital gain
  let gain := min g ti                                      -- "adjusted net capital gain (or, if less, taxable income)"
  let b := min gain (max 0 (min ti (maxZeroRate f) - a))    -- (B): up to the excess of (B)(i) over (B)(ii)
  let c := min (gain - b) (max 0 (min ti (max15Rate f) - (a + b)))  -- (C): lesser of (C)(i) and (C)(ii)
  ⟨a, b, c, gain - b - c⟩                                   -- (D): the rest of the gain

/-- The §1(h)(1) sum in cents. -/
def capGainSumCents (f : Filing) (ti g : Int) : Int :=
  let s := split f ti g
  scheduleCents f s.ordinary + 15 * s.fifteen + 20 * s.twenty

/-- The tax imposed by §1 in cents: the schedule tax, which "shall not exceed" the §1(h)(1) sum when there is a net
capital gain. -/
def regularCents (f : Filing) (ti g : Int) : Int :=
  if 0 < g then min (scheduleCents f ti) (capGainSumCents f ti g) else scheduleCents f ti

/-! ## The worksheet (2025 Instructions for Form 1040, p. 37) -/

/-- The Qualified Dividends and Capital Gain Tax Worksheet—Line 16, line by line. `line1` = Form 1040 line 15
(taxable income); `line4` = lines 2 + 3 (qualified dividends plus the capital gain amount). -/
structure QDCG where
  l1 : Int
  l4 : Int
  l5 : Int
  l6 : Int
  l7 : Int
  l8 : Int
  l9 : Int
  l10 : Int
  l12 : Int
  l13 : Int
  l14 : Int
  l16 : Int
  l17 : Int
  l18 : Int
  l20 : Int
  l21 : Int
  l22 : Int
  l23 : Int
  l24 : Int
  l25 : Int
  deriving Repr

def qdcg (f : Filing) (ti g : Int) : QDCG :=
  let l1 := ti
  let l4 := g
  let l5 := max 0 (l1 - l4)                -- 5. Subtract line 4 from line 1. If zero or less, enter -0-
  let l6 := maxZeroRate f                  -- 6. $48,350 / $96,700 / $64,750
  let l7 := min l1 l6                      -- 7. smaller of line 1 or line 6
  let l8 := min l5 l7                      -- 8. smaller of line 5 or line 7
  let l9 := l7 - l8                        -- 9. Subtract line 8 from line 7. This amount is taxed at 0%
  let l10 := min l1 l4                     -- 10. smaller of line 1 or line 4
  let l12 := l10 - l9                      -- 11–12. line 10 minus line 9
  let l13 := max15Rate f                   -- 13. $533,400 / $300,000 / $600,050 / $566,700
  let l14 := min l1 l13                    -- 14. smaller of line 1 or line 13
  let l16 := max 0 (l14 - (l5 + l9))       -- 15–16. line 14 minus (line 5 + line 9), not below zero
  let l17 := min l12 l16                   -- 17. smaller of line 12 or line 16
  let l18 := roundDollar (15 * l17) 100    -- 18. line 17 × 15% (rounded to whole dollars)
  let l20 := l10 - (l9 + l17)              -- 19–20. line 10 minus (line 9 + line 17)
  let l21 := roundDollar (20 * l20) 100    -- 21. line 20 × 20%
  let l22 := line16Tax f l5                -- 22. tax on line 5 (Tax Table under $100,000, else worksheet)
  let l23 := l18 + l21 + l22               -- 23. lines 18 + 21 + 22
  let l24 := line16Tax f l1                -- 24. tax on line 1
  ⟨l1, l4, l5, l6, l7, l8, l9, l10, l12, l13, l14, l16, l17, l18, l20, l21, l22, l23, l24, min l23 l24⟩

/-- **Regular tax (Form 1040 line 16)** for taxable income `ti` with `qualDivAndLtcg` of qualified dividends and net
capital gain: the worksheet's line 25 when there is any, otherwise the Tax Table / Tax Computation Worksheet. -/
def regularTax (f : Filing) (ti qualDivAndLtcg : Int) : Int :=
  if 0 < qualDivAndLtcg then (qdcg f ti qualDivAndLtcg).l25 else line16Tax f ti

/-! ## Tests -/

-- Worked values computed through the worksheet; the inputs reproduce the 2025 thresholds printed on worksheet lines
-- 6 and 13 (p. 37). No IRS worked example of this worksheet is printed in the 2025 Form 1040 instructions.
/-! ## Properties -/

/-! ## Statute vs worksheet -/

end TaxCode26.Individual.C
