import UsGlobal.Y2026.Pit.TaxCode.Individual.D.Basic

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

/-- Form 8962 (2025), Table 2, transcribed from the instructions: pairs "line 5 percentage, applicable figure ×
10000". -/
def ptcTable2Text : String := "
150 0  151 4  152 8  153 12  154 16  155 20  156 24  157 28  158 32  159 36
160 40  161 44  162 48  163 52  164 56  165 60  166 64  167 68  168 72  169 76
170 80  171 84  172 88  173 92  174 96  175 100  176 104  177 108  178 112  179 116
180 120  181 124  182 128  183 132  184 136  185 140  186 144  187 148  188 152  189 156
190 160  191 164  192 168  193 172  194 176  195 180  196 184  197 188  198 192  199 196
200 200  201 204  202 208  203 212  204 216  205 220  206 224  207 228  208 232  209 236
210 240  211 244  212 248  213 252  214 256  215 260  216 264  217 268  218 272  219 276
220 280  221 284  222 288  223 292  224 296  225 300  226 304  227 308  228 312  229 316
230 320  231 324  232 328  233 332  234 336  235 340  236 344  237 348  238 352  239 356
240 360  241 364  242 368  243 372  244 376  245 380  246 384  247 388  248 392  249 396
250 400  251 404  252 408  253 412  254 416  255 420  256 424  257 428  258 432  259 436
260 440  261 444  262 448  263 452  264 456  265 460  266 464  267 468  268 472  269 476
270 480  271 484  272 488  273 492  274 496  275 500  276 504  277 508  278 512  279 516
280 520  281 524  282 528  283 532  284 536  285 540  286 544  287 548  288 552  289 556
290 560  291 564  292 568  293 572  294 576  295 580  296 584  297 588  298 592  299 596
300 600  301 603  302 605  303 608  304 610  305 613  306 615  307 618  308 620  309 623
310 625  311 628  312 630  313 633  314 635  315 638  316 640  317 643  318 645  319 648
320 650  321 653  322 655  323 658  324 660  325 663  326 665  327 668  328 670  329 673
330 675  331 678  332 680  333 683  334 685  335 688  336 690  337 693  338 695  339 698
340 700  341 703  342 705  343 708  344 710  345 713  346 715  347 718  348 720  349 723
350 725  351 728  352 730  353 733  354 735  355 738  356 740  357 743  358 745  359 748
360 750  361 753  362 755  363 758  364 760  365 763  366 765  367 768  368 770  369 773
370 775  371 778  372 780  373 783  374 785  375 788  376 790  377 793  378 795  379 798
380 800  381 803  382 805  383 808  384 810  385 813  386 815  387 818  388 820  389 823
390 825  391 828  392 830  393 833  394 835  395 838  396 840  397 843  398 845  399 848
400 850"

def pairUp : List Int → List (Int × Int)
  | a :: b :: rest => (a, b) :: pairUp rest
  | _ => []

def ptcTable2 : List (Int × Int) :=
  pairUp (((ptcTable2Text.splitOn "\n").flatMap (·.splitOn " ")).filterMap String.toInt?)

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
