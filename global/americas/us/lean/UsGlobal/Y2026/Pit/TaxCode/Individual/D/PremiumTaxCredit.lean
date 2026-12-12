import UsGlobal.Y2026.Pit.TaxCode.Individual.D.Basic
import UsGlobal.Y2026.Pit.TaxCode.Individual.D.PtcTable2Data

/-!
# §36B Premium tax credit, tax year 2025 (and the 2026 rule)

Source: 26 U.S.C. §36B (OLRC 119-138).

**2025.** §36B(b)(3)(A)(iii) ("Temporary percentages for 2021 through 2025", Pub. L. 117-2 §9661 as extended by Pub.
L. 117-169 §12001): for taxable years beginning before January 1, 2026 the applicable percentage table is
"Up to 150.0 percent 0.0 0.0; 150.0–200.0: 0.0 → 2.0; 200.0–250.0: 2.0 → 4.0; 250.0–300.0: 4.0 → 6.0; 300.0–400.0:
6.0 → 8.5; 400.0 percent and higher 8.5 8.5", sliding "on a sliding scale in a linear manner", and §36B(c)(1)(E)
applies §36B(c)(1)(A) "without regard to 'but does not exceed 400 percent'". Household income is compared with the
poverty line "most recently published ... as of the 1st day of the regular enrollment period" (§36B(d)(3)(B)): for
2025 coverage, the 2024 guidelines (Form 8962 instructions (2025) Table 1-1: $15,060 for one person, $5,380 for each
additional person, 48 states and D.C.).

The excess-advance-payment cap of §36B(f)(2)(B) still applies for 2025 (Pub. L. 119-21 §71305 removes it for
taxable years beginning after December 31, 2025); its 2025 amounts are in Rev. Proc. 2024-40 §3.07.

**2026.** The temporary table and (c)(1)(E) lapse: §36B(b)(3)(A)(i)'s table as indexed by Rev. Proc. 2025-25 §3.01
("Less than 133% 2.10% 2.10%; ... 133%–150% 3.14% 4.19%; 150%–200% 4.19% 6.60%; 200%–250% 6.60% 8.44%; 250%–300%
8.44% 9.96%; 300%–400% 9.96% 9.96%"), and eligibility again stops at 400% of the poverty line.

The credit is modelled on an annual basis (Form 8962 line 11: the same plan and benchmark all year; the
monthly sum of §36B(b)(1) then equals the annual figure up to rounding). `B` is the annual benchmark (second
lowest cost silver plan) premium, `P` the annual premium of the plan enrolled in, `F` the poverty line, `h`
household income (§36B(d)(2): MAGI of the taxpayer and of dependents required to file).
-/

namespace TaxCode26.Individual.D
open TaxCode26.Individual

/-- Form 8962 instructions (2025), Table 1-1: 2024 poverty guidelines, 48 contiguous states and D.C. -/
def fpl2024 (familySize : Nat) : Int := 15060 + 5380 * ((familySize : Int) - 1)

/-- Y2026 (WU): coverage year 2026 uses the 2025 HHS poverty guidelines (90 FR 5917, 17 January 2025): $15,650 for
one person plus $5,500 for each additional person (48 contiguous states). -/
def fpl2025 (familySize : Nat) : Int := 15650 + 5500 * ((familySize : Int) - 1)

/-! ## 2025: the statute -/

/-- The 2025 applicable percentage, in basis points, multiplied by `F`. The temporary table is one line of slope
4 percentage points per 100% of the poverty line from 150% to 300% (0 → 2 → 4 → 6), then 2.5 points per 100% to
8.5% at 400%, flat after that. As a function of `h`: `max 0 (min (400h − 600F) (250h − 150F) (850F))`. -/
def ptcRate2025 (F h : Int) : Int := max 0 (min (400 * h - 600 * F) (min (250 * h - 150 * F) (850 * F)))

/-- The required contribution `h × rate`, in units of 1/(10000·F) dollar. -/
def ptcContribScaled (F h : Int) : Int := h * ptcRate2025 F h

/-- §36B(b)(2): "the lesser of (A) the monthly premiums ... or (B) the excess (if any) of (i) the adjusted monthly
premium for ... the applicable second lowest cost silver plan ... over (ii) ... the applicable percentage and the
taxpayer's household income" — exactly, in units of 1/(10000·F) dollar, for an applicable taxpayer. -/
def ptcScaled (F B P h : Int) : Int := min (P * (10000 * F)) (pos (B * (10000 * F) - ptcContribScaled F h))

/-- The 2025 credit in whole dollars. §36B(c)(1)(A): an applicable taxpayer's household income "equals or exceeds
100 percent" of the poverty line; (c)(1)(E): no upper limit in 2025. -/
def ptcStatute2025 (F B P h : Int) : Int :=
  if h < F then 0 else min P (pos (B - roundDollar (ptcContribScaled F h) (10000 * F)))

/-! ## 2025: Form 8962 -/

/-- Form 8962 Worksheet 2: household income as a percentage of the poverty line, "drop any numbers after the decimal
point"; "401" if more than 400%. -/
def ptcLine5 (F h : Int) : Int := if 4 * F < h then 401 else 100 * h / F

/-- Form 8962 Table 2 (2025), "Applicable Figure", in basis points: 150 or less 0.0000; then 0.0004 per point to
0.0600 at 300; then 0.0025 per point, rounded to four places (half up), to 0.0850 at 400 or more. -/
def ptcFigure (p : Int) : Int :=
  if p ≤ 150 then 0 else if p ≤ 300 then 4 * (p - 150) else if p < 400 then (1200 + 5 * (p - 300) + 1) / 2 else 850

/-- Form 8962 lines 5–8a and 11 (annual): contribution = household income × applicable figure, "rounded to the
nearest whole dollar"; credit = smaller of the premium and benchmark minus contribution. -/
def ptcForm2025 (F B P h : Int) : Int :=
  if h < F then 0 else min P (pos (B - roundDollar (h * ptcFigure (ptcLine5 F h)) 10000))

-- The 2025 Table 2 transcription (`ptcTable2Text`) is checked in the 2025 model (TaxCode/Individual/D/PremiumTaxCredit.lean);
-- this 2026 copy checks the 2026 Table 2 instead (`ptcTable2_2026_from_formula` below).

/-! ## 2025: reconciliation -/

/-- §36B(f)(2)(B) (2025 text) and Rev. Proc. 2024-40 §3.07: the cap on the tax increase for excess advance payments,
by household income as a percent of the poverty line; unmarried individuals (other than surviving spouses and heads
of household) get the first column. `none` at 400% or more (no cap). -/
def repaymentCap2025 (unmarried : Bool) (pct : Int) : Option Int :=
  if pct < 200 then some (if unmarried then 375 else 750)
  else if pct < 300 then some (if unmarried then 975 else 1950)
  else if pct < 400 then some (if unmarried then 1625 else 3250)
  else none

/-- §36B(f)(2): the excess of advance payments over the credit is added to tax, capped for 2025. -/
def excessAptcTax2025 (unmarried : Bool) (F h aptc credit : Int) : Int :=
  match repaymentCap2025 unmarried (ptcLine5 F h) with
  | some cap => min (pos (aptc - credit)) cap
  | none => pos (aptc - credit)

/-- 2026: Pub. L. 119-21 §71305 struck the cap; the whole excess is added to tax. -/
def excessAptcTax2026 (aptc credit : Int) : Int := pos (aptc - credit)

/-! ## 2026 -/

/-- The 2026 applicable percentage (Rev. Proc. 2025-25), in basis points × 850·F (850 = 17 × 50 clears the tier
widths), sliding linearly within each tier on the exact percentage `100h/F`. -/
def ptcRate2026 (F h : Int) : Int :=
  if 100 * h < 133 * F then 210 * 850 * F
  else if 100 * h < 150 * F then 314 * 850 * F + 105 * 50 * (100 * h - 133 * F)
  else if 100 * h < 200 * F then 419 * 850 * F + 241 * 17 * (100 * h - 150 * F)
  else if 100 * h < 250 * F then 660 * 850 * F + 184 * 17 * (100 * h - 200 * F)
  else if 100 * h < 300 * F then 844 * 850 * F + 152 * 17 * (100 * h - 250 * F)
  else 996 * 850 * F

/-- The 2026 credit: §36B(c)(1)(A) applicable taxpayer 100%–400% ("does not exceed 400 percent"). -/
def ptc2026 (F B P h : Int) : Int :=
  if h < F ∨ 4 * F < h then 0 else min P (pos (B - roundDollar (h * ptcRate2026 F h) (8500000 * F)))

/-- Form 8962 (2026) Table 2's applicable figure for a whole line-5 percentage `p`: the 2026 applicable percentage
`ptcRate2026` at `p`, rounded to the nearest basis point (half up). -/
def ptcFigure2026 (p : Int) : Int := (2 * ptcRate2026 100 p + 85000) / 170000

-- source: official-example (published table: IRS, Instructions for Form 8962 (2026), draft of 5 Nov 2026, Table 2,
-- law/i8962_2026dft_20261211.pdf, sha256 06eb732540186302b2146e0ac61d86e39e4c9d28dc8b05969043e940797459fe, parsed by
-- the build tools)
-- provenance: statute (official table vs the statutory formula, 26 U.S.C. §36B(b)(3)(A) with Rev. Proc. 2025-25 §3.01; table: IRS Instructions for Form 8962 (2026, draft 5 Nov 2026) Table 2, law/i8962_2026dft_20261211.pdf, sha256 06eb732540186302b2146e0ac61d86e39e4c9d28dc8b05969043e940797459fe, parser the build tools)
/-- Every row of the IRS's 2026 Table 2 (line 5 = 133 ... 299, and the open rows "less than 133" and "300 thru 400")
equals the Rev. Proc. 2025-25 §3.01 applicable percentage of `ptcRate2026` at that whole percentage, rounded to the
nearest basis point. A wrong initial/final percentage or tier edge in `ptcRate2026`, or a wrong cell, breaks the build.
No row differs. (The model's `ptc2026` applies `ptcRate2026` to the exact ratio, not to Table 2's truncated line 5 and
rounded figure; that reading is not what this theorem checks.) -/
theorem ptcTable2_2026_from_formula :
    ptcTable2y2026.length = 167 ∧ ptcTable2y2026.all (fun (p, v) => ptcFigure2026 p == v) = true ∧
    ptcTable2y2026Open.length = 2 ∧
    ptcTable2y2026Open.all (fun (k, a, b, v) =>
      if k == "lt" then ptcFigure2026 100 == v && ptcFigure2026 (a - 1) == v
      else if k == "thru" then ptcFigure2026 a == v && ptcFigure2026 b == v && ptcFigure2026 ((a + b) / 2) == v
      else false) = true := by
  decide +kernel

/-! ## Tests -/

-- Form 8962 instructions (2025), Table 1-1: "1 $15,060", "2 $20,440", ..., "8 $52,720"; "if your family size is 11
-- ... Enter the result of $68,860".
-- Worksheet 2, line 4: "for 0.9984, enter the result as 99; for 1.8565, enter the result as 185; and for 3.997,
-- enter the result as 399." (Household income / poverty line = those ratios, F = $10,000.)
-- Table 2, all 251 rows ("150 0.0000" through "400 or more 0.0850").
-- Table 2's figure is the statute's 2025 percentage at whole percentages (exact at 150..300; within half a basis
-- point at 301..399).
-- Table 5 (2025): "Less than 200 ... $375 $750"; "At least 200 but less than 300 ... $975 $1,950"; "At least 300 but
-- less than 400 ... $1,625 $3,250"; "400 or more ... leave line 28 blank".
-- Rev. Proc. 2025-25 §3.01: 2026 initial/final percentages at the tier edges (F = 100, so h = percent).
-- ... and the 2026 tiers meet their final percentages at the top of each tier (continuity inside 133%–300%).
/-! ## Properties: 2025 -/

/-! ## Properties: 2026 -/

end TaxCode26.Individual.D
