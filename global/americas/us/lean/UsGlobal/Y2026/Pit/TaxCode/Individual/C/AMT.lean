import UsGlobal.Y2026.Pit.TaxCode.Individual.C.CapitalGains

/-!
# §§55–59: the alternative minimum tax for individuals, tax year 2025

§55(a): the AMT is "the excess (if any) of (1) the tentative minimum tax … over (2) the regular tax".
§55(b)(1)(A): tentative minimum tax = 26% of the taxable excess up to $175,000 (indexed: $239,100 for 2025, $119,550
married filing separately, §55(b)(1)(C)) plus 28% above. §55(b)(1)(B): taxable excess = AMTI over the exemption amount.
§55(b)(1)(D): AMTI = taxable income with the §56/§58 adjustments plus §57 preferences.
§55(d)(1) as modified by (d)(4)(A)(i) and indexed: exemption $137,000 joint/surviving spouse, $88,100 unmarried,
$68,500 married filing separately. §55(d)(2) and (d)(4)(A)(ii): reduced by **25%** of AMTI over $1,252,700 (joint) or
$626,350 (others). All 2025 amounts: Rev. Proc. 2024-40 §2.11 (pp. 10–11).

**Which phase-out rate applies to 2025.** The OLRC text (release point 119-138) of §55(d)(4)(A)(ii)(IV) reads "by
substituting '50 percent' for '25 percent'", and (d)(4)(B) indexes the $1,000,000 for years after 2025; but Pub. L. 119-21
§70107(d) applies those amendments "to taxable years beginning after December 31, 2025". For 2025 the rate is 25% and
the thresholds are the old indexed ones (FINDINGS.md, F7). The 2025 Instructions for Form 6251 agree (Exemption
Worksheet line 5: "Multiply line 4 by 25% (0.25)").

**Adjustments modelled** (the ones the household model supports): §56(b)(1)(A)(ii) no deduction for state and local
taxes (Form 6251 line 2a: Schedule A line 7); §56(b)(1)(D) no standard deduction (line 2a, non-itemizers) and no
deduction under §151 — which includes the 2025 Act's §151(d)(5)(C) senior deduction (Form 6251 line 1b starts from taxable
income before Schedule 1-A line 37). Not modelled: everything else in §§56–58 (ISOs, depreciation, private-activity
bond interest, NOLs, the AMT foreign tax credit, §53 credit).

**Units.** Exact: AMTI-derived amounts are kept in sixteenths of a dollar (the 25% phase-out of a 25%-based MFS
add-back stays exact), tentative minimum tax in 1/1600 dollar (rate in percent × sixteenths); the final figure is
rounded half up to whole dollars.
-/

namespace TaxCode26.Individual.C
open TaxCode26.Individual

/-- §55(d)(1)(A)–(C) exemption amount, 2025 (Rev. Proc. 2024-40 §2.11). -/
def amtExemption : Filing → Int
  -- Y2026: Rev. Proc. 2025-32 4.10: 140,200 / 70,100 / 90,100
  | .mfj | .qss => 140200
  | .mfs => 70100
  | .single | .hoh => 90100

/-- §55(d)(2) threshold at which the exemption starts to phase out, 2025 (Rev. Proc. 2024-40 §2.11 "Threshold Phaseout
Amount"): $1,252,700 joint/surviving spouse; $626,350 unmarried and married filing separately. -/
def amtThreshold : Filing → Int
  -- Y2026: 55(d)(4)(A)(ii)(I), (B) (Pub. L. 119-21 70107; Rev. Proc. 2025-32 4.10): 1,000,000 joint, 500,000 others
  | .mfj | .qss => 1000000
  | .mfs | .single | .hoh => 500000

/-- §55(b)(1)(A)/(C): the taxable excess above which 28% applies, 2025 (Rev. Proc. 2024-40 §2.11). -/
def amtBreak : Filing → Int
  -- Y2026: Rev. Proc. 2025-32 4.10: 244,500 (122,250 separate)
  | .mfs => 122250
  | _ => 244500

/-- The AMTI at which the exemption reaches zero ("the minimum amount of such income … for which the exemption amount
… is zero", §55(d)(2) last sentence): threshold + exemption ÷ 25%. -/
-- Y2026: 55(d)(4)(A)(ii)(IV): "50 percent" for "25 percent" in paragraph (2): threshold + exemption / 50 %
def amtZeroPoint (f : Filing) : Int := amtThreshold f + 2 * amtExemption f

/-- §55(b)(1)(D), §56(b)(1)(A)(ii), §56(b)(1)(D): AMTI in whole dollars, before the MFS add-back. `saltDeducted` is
the state and local tax actually deducted on Schedule A (zero for non-itemizers); `stdDeduction` the standard
deduction claimed (zero for itemizers); `seniorDeduction` the §151(d)(5)(C) senior deduction (Schedule 1-A line 37). -/
def amtiBase (taxableIncome saltDeducted stdDeduction seniorDeduction : Int) : Int :=
  taxableIncome + saltDeducted + stdDeduction + seniorDeduction

/-- §55(d)(2) last sentence, married filing separately: AMTI "shall be increased by the lesser of (i) 25 percent of the
excess of [AMTI] over the minimum amount … for which the exemption amount … is zero, or (ii) such exemption amount".
In sixteenths. -/
def mfsAddBackQ (f : Filing) (amti : Int) : Int :=
  -- Y2026: 50 percent of the excess (55(d)(4)(A)(ii)(IV) applies to all of paragraph (2))
  if f = .mfs then min (8 * max 0 (amti - amtZeroPoint f)) (16 * amtExemption f) else 0

/-- AMTI in sixteenths of a dollar, after the MFS add-back. -/
def amtiQ (f : Filing) (amti : Int) : Int := 16 * amti + mfsAddBackQ f amti

/-- §55(d)(1)–(2): the exemption "reduced (but not below zero) by … 25 percent of the amount by which the [AMTI]
exceeds" the threshold. In sixteenths. -/
def exemptionQ (f : Filing) (aQ : Int) : Int :=
  -- Y2026: phase-out 50 %
  max 0 (16 * amtExemption f - max 0 (aQ - 16 * amtThreshold f) / 2)

/-- §55(b)(1)(B): taxable excess = AMTI over the exemption. In sixteenths. -/
def taxableExcessQ (f : Filing) (amti : Int) : Int :=
  let a := amtiQ f amti
  max 0 (a - exemptionQ f a)

/-- §55(b)(1)(A): 26% up to the break, 28% above, on an amount in sixteenths; result in 1/1600 dollar. -/
def rate2628 (f : Filing) (xQ : Int) : Int :=
  26 * min xQ (16 * amtBreak f) + 28 * max 0 (xQ - 16 * amtBreak f)

/-- §55(b)(3): with net capital gain `g` (= adjusted net capital gain; no unrecaptured §1250 gain), the first-sentence
amount "shall not exceed" (A) the 26/28% tax on the taxable excess reduced by the gain, plus (B) 0% of the gain up to
"the excess described in section 1(h)(1)(B)", (C) 15% up to "the excess described in section 1(h)(1)(C)(ii)", (D)
20% of the rest. (E) (25% of the remaining taxable excess) is zero here. The (B) and (C)(ii) excesses are the
*regular-tax* ones, computed from taxable income `ti`, not from the taxable excess. Since §55(b)(3)(B) points at
"the excess described in section 1(h)(1)(B)", it must be the same number `split` uses for the regular tax, where
"taxable income reduced by the adjusted net capital gain" is floored at zero (`s.ordinary`); 2025 Form 6251 line 20
likewise takes line 5 of the Qualified Dividends and Capital Gain Tax Worksheet ("If zero or less, enter -0-").
(Review fix: this used the unfloored `ti - g`, which put all of a gain exceeding taxable income in the 0% band.) -/
def tmtCapGainQ (f : Filing) (teQ ti g : Int) : Int :=
  let s := split f ti g
  let gainQ := min (16 * max 0 g) teQ                       -- "adjusted net capital gain (or, if less, taxable excess)"
  let aQ := teQ - gainQ                                       -- (A): taxable excess reduced by the net capital gain
  let exB := max 0 (min ti (maxZeroRate f) - s.ordinary)      -- §1(h)(1)(B): (B)(i) over (B)(ii), as in `split`
  let bQ := min gainQ (16 * exB)
  let exC := max 0 (min ti (max15Rate f) - (s.ordinary + s.zero))  -- §1(h)(1)(C)(ii)
  let cQ := min (gainQ - bQ) (16 * exC)
  let dQ := gainQ - bQ - cQ
  rate2628 f aQ + 15 * cQ + 20 * dQ

/-- Tentative minimum tax in 1/1600 dollar (§55(b)(1)(A) first sentence, capped by §55(b)(3) if there is a gain). -/
def tmtQ (f : Filing) (amti ti g : Int) : Int :=
  let te := taxableExcessQ f amti
  if 0 < g then min (rate2628 f te) (tmtCapGainQ f te ti g) else rate2628 f te

/-- Tentative minimum tax in whole dollars (rounded half up). -/
def tentativeMinimumTax (f : Filing) (amti ti g : Int) : Int := roundDollar (tmtQ f amti ti g) 1600

/-- **§55(a) AMT** for a household: `taxableIncome` (Form 1040 line 15), the add-backs the household model has
(`saltDeducted`, `stdDeduction`, `seniorDeduction`), `qualDivAndLtcg` (for §55(b)(3)) and the `regularTax` it is
compared with (§55(c): regular tax liability; pass `regularTax f ti g` from `CapitalGains`). AGI is not needed: no
2025 AMT rule for individuals reads it once the SALT deduction (whose cap depends on MAGI) is given. -/
def amt (f : Filing) (taxableIncome saltDeducted stdDeduction seniorDeduction qualDivAndLtcg regularTax : Int) : Int :=
  let amti := amtiBase taxableIncome saltDeducted stdDeduction seniorDeduction
  max 0 (tentativeMinimumTax f amti taxableIncome qualDivAndLtcg - regularTax)

/-- The household-level entry point: regular tax from §1(h)/the worksheet, AMT on top. -/
def amtForReturn (f : Filing) (taxableIncome saltDeducted stdDeduction seniorDeduction qualDivAndLtcg : Int) : Int :=
  amt f taxableIncome saltDeducted stdDeduction seniorDeduction qualDivAndLtcg
    (regularTax f taxableIncome qualDivAndLtcg)

/-! ## Tests: Rev. Proc. 2024-40 §2.11 and the 2025 Instructions for Form 6251 -/

/-! ## Marginal rates of the tentative minimum tax -/

/-- Tentative minimum tax on ordinary AMTI (no capital gain), in 1/1600 dollar. -/
def tmtOrdQ (f : Filing) (amti : Int) : Int := rate2628 f (taxableExcessQ f amti)

/-! ## Where the AMT cannot bite -/

/-- The largest add-back (SALT + standard deduction + senior deduction) for which no taxable income at all produces
an AMT, per status (computed: the regular tax at the top of the 24% bracket against the TMT there). -/
def amtSafeAddBack : Filing → Int
  | .single => 45411
  | .hoh => 38723
  | .mfj | .qss => 46614
  | .mfs => 23307

/-! ## Capital gains inside the AMT -/

end TaxCode26.Individual.C

-- B9 statute tests: begin (AMT 2026, wrong-number detection)
/- B9 (dollars, 2026, no capital gains): IRC § 55 (b)(1)(A), (d)(1), (2), (4) as amended by Pub. L. 119-21 § 70107 (law/
usc26_55_olrc_20261211.txt: "50 percent" for "25 percent" from 2026) with Rev. Proc. 2025-32 § 4.10 (law/rp-25-32.txt:
exemption 90,100 unmarried / 140,200 joint, 28 % above 244,500 of taxable excess, phase-out from 500,000 / 1,000,000):
single AMTI 500,000 -> 26 % x 244,500 + 28 % x 165,400 = 63,570 + 46,312 = 109,882; 600,000 -> exemption 90,100 - 50,000 =
40,100, 63,570 + 28 % x 315,400 = 151,882; 612,345 -> exemption 33,927.50, 63,570 + 28 % x 333,917.50 = 157,066.90 -> 157,067;
680,200 (exemption 0) -> 63,570 + 28 % x 435,700 = 185,566; joint 1,200,000 -> exemption 40,200, 63,570 + 28 % x 915,300 =
319,854. -/
-- provenance: statute (IRC § 55 (b)(1)(A), (d)(1)-(4), Rev. Proc. 2025-32 § 4.10, law/usc26_55_olrc_20261211.txt, via anchors anchor_TaxCode26_C_amtExemption_2026 / anchor_TaxCode26_C_amtBreak_2026 / anchor_TaxCode26_C_amtThreshold_2026)
#guard [(TaxCode26.Individual.Filing.single, 500000, 109882), (.single, 600000, 151882), (.single, 612345, 157067), (.single, 680200, 185566),
    (.mfj, 1200000, 319854)].all fun (f, amti, tmt) => TaxCode26.Individual.C.tentativeMinimumTax f amti 0 0 == tmt
-- B9 statute tests: end
