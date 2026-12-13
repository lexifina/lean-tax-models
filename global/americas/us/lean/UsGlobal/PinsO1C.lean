import UsGlobal.Y2026.Model
import UsGlobal.Y2026.Pit.TaxCode.Individual.Form1040
import UsGlobal.Y2026.Capital
import UsGlobal.WashingtonTaxes

/-! Exact-value pins (job ltm-o1c, 13 Dec 2026) for numeric literals on the 2026 federal individual path that had no
anchor theorem. Each expected value is worked out by hand from the statute (united-states-law title-26, current text,
mirror) and Rev. Proc. 2025-32 (law/rp-25-32.txt); inputs are chosen so that the literal changes the result.
Rounding: `roundDollar n d = (2n + d) / (2d)` (nearest dollar, half up). -/

namespace UsGlobal.PinsO1C
open TaxCode26.Individual

-- provenance: statute (26 U.S.C. §24(h)(4)(A): "shall be increased by $500 for each dependent of the taxpayer ... other than a qualifying child")
/- 3 other dependents: 3 × 500 = 1,500; 2 children + 3 others: 2 × 2,200 + 1,500 = 5,900. -/
#guard TaxCode26.Individual.D.ctcTentative ⟨0, 3⟩ == 1500
#guard TaxCode26.Individual.D.ctcTentative ⟨2, 3⟩ == 5900

-- provenance: statute (26 U.S.C. §24(d)(1)(B)(i) "15 percent of so much of the taxpayer's earned income ... as exceeds $3,000", §24(h)(6) "substituting "$2,500" for "$3,000"")
/- earned 37,117: 0.15 × 34,617 = 5,192.55 → 5,193 (a floor of 2,501 gives 5,192.40 → 5,192).
earned 37,123: 0.15 × 34,623 = 5,193.45 → 5,193 (a floor of 2,499 gives 5,193.60 → 5,194; 15.01 % gives 5,196.9).
§24(d)(1)(B)(ii) only with 3 or more qualifying children: social security taxes 9,000 − EIC 1,000 = 8,000 vs
0.15 × (2,600 − 2,500) = 15. -/
#guard TaxCode26.Individual.D.actcEarnedAmount ⟨1, 0⟩ 37117 0 0 == 5193
#guard TaxCode26.Individual.D.actcEarnedAmount ⟨1, 0⟩ 37123 0 0 == 5193
#guard TaxCode26.Individual.D.actcEarnedAmount ⟨3, 0⟩ 2600 9000 1000 == 8000
#guard TaxCode26.Individual.D.actcEarnedAmount ⟨2, 0⟩ 2600 9000 1000 == 15

-- provenance: statute (26 U.S.C. §221(b)(1): "shall not exceed $2,500")
/- interest 3,217, MAGI 50,000 below the 85,000 start: min(3,217, 2,500) = 2,500. -/
#guard TaxCode26.Individual.A.studentLoanCore 3217 85000 15000 50000 == 2500

-- provenance: statute (26 U.S.C. §25A(c)(1): "20 percent of so much of the qualified tuition and related expenses ... as does not exceed $10,000")
/- 13,457 → 20 % × 10,000 = 2,000; 7,321 → 1,464.2 → 1,464 (20.01 % gives 1,464.93 → 1,465). A cap one dollar
higher changes 2,000 by 0.2 only, which the nearest-dollar rounding hides; no input can show it. -/
#guard TaxCode26.Individual.D.llcTentative 13457 == 2000
#guard TaxCode26.Individual.D.llcTentative 7321 == 1464

-- provenance: statute (26 U.S.C. §25A(i): "Forty percent of so much of the credit allowed under subsection (a) as is attributable to the American Opportunity Tax Credit ... shall be treated as a credit allowable under subpart C"; §25A(b)(1) 100 % of the first $2,000 plus 25 % of the next $2,000)
/- 4 students with 4,000 each, single, MAGI 50,000 (below the phase-out): AOTC 4 × 2,500 = 10,000, refundable
40 % = 4,000 (40.01 % gives 4,001), nonrefundable 6,000; LLC on 7,321 = 1,464. A §1(g) child: no refundable part. -/
#guard TaxCode26.Individual.D.education2025 .single 50000 [4000, 4000, 4000, 4000] 7321 == ⟨4000, 6000, 1464⟩
#guard TaxCode26.Individual.D.education2025 .single 50000 [4000, 4000, 4000, 4000] 7321 true == ⟨0, 10000, 1464⟩

-- provenance: statute (26 U.S.C. §163(h)(4)(C)(i): "shall not exceed $10,000"; (C)(ii) $200 for each $1,000 (or portion) above $100,000)
/- interest 13,457, MAGI 50,000: 10,000. MAGI 104,321: excess 4,321 → 5 portions × 200 = 1,000 → 9,000. -/
#guard TaxCode26.Individual.B.carLoanDeduction { filing := .single, head := ⟨40, false⟩, carLoanInterest := 13457 } 50000 == 10000
#guard TaxCode26.Individual.B.carLoanDeduction { filing := .single, head := ⟨40, false⟩, carLoanInterest := 13457 } 104321 == 9000

-- provenance: statute (26 U.S.C. §170(b)(1)(G)(i)(I) "60 percent of the taxpayer's contribution base"; §170(b)(1)(I) allowed "only to the extent that the aggregate of such contributions exceeds 0.5 percent of the taxpayer's contribution base", for taxable years after 2025)
/- Itemizer, AGI 61,234: 0.5 % = 306.17 → 306. Cash 12,345 (below the 60 % limit): 12,345 − 306 = 12,039.
Cash 50,000: limited to 60 % × 61,234 = 36,740.4 → 36,740 (the amount "otherwise allowable"), less 306 = 36,434. -/
#guard TaxCode26.Individual.B.charityDeduction { filing := .single, head := ⟨40, false⟩, charitableCash := 12345 } 61234 == 12039
#guard TaxCode26.Individual.B.charityDeduction { filing := .single, head := ⟨40, false⟩, charitableCash := 50000 } 61234 == 36434

-- provenance: statute (26 U.S.C. §170(p) as amended by Pub. L. 119-21 §70424: "not in excess of $1,000 ($2,000 in the case of a joint return)", without regard to (b)(1)(I); 60 % limit of (b)(1)(G))
/- single cash 1,734 → 1,000; joint cash 2,734 → 2,000; joint cash 1,500 with AGI 2,345: 60 % = 1,407 → 1,407. -/
#guard TaxCode26.Individual.B.nonItemizerCharity26 { filing := .single, head := ⟨40, false⟩, charitableCash := 1734 } 98765 == 1000
#guard TaxCode26.Individual.B.nonItemizerCharity26 { filing := .mfj, head := ⟨40, false⟩, spouse := some ⟨40, false⟩, charitableCash := 2734 } 98765 == 2000
#guard TaxCode26.Individual.B.nonItemizerCharity26 { filing := .mfj, head := ⟨40, false⟩, spouse := some ⟨40, false⟩, charitableCash := 1500 } 2345 == 1407

-- provenance: statute (26 U.S.C. §164(b)(7)(B)(i) "reduced by 30 percent of the excess (if any) of the taxpayer's modified adjusted gross income over the threshold amount", (B)(iii) "shall not result in the applicable limitation amount being less than $10,000"; (A)(ii) 2026 $40,400, (B)(ii)(II) 2026 $505,000)
/- single MAGI 600,001: 30 % × 95,001 = 28,500.3 → 28,500; 40,400 − 28,500 = 11,900. MAGI 700,123: floor 10,000.
Separate return, MAGI 300,000 (threshold 252,500): 40,400 − 30 % × 47,500 = 26,150, halved 13,075. -/
#guard TaxCode26.Individual.B.saltLimitAmount .single 600001 == 11900
#guard TaxCode26.Individual.B.saltLimitAmount .single 700123 == 10000
#guard TaxCode26.Individual.B.saltCap .mfs 300000 == 13075

-- provenance: statute (26 U.S.C. §68(a) as amended by Pub. L. 119-21 §70111: "reduced by 2/37 of the lesser of" the itemized deductions or taxable income increased by them above the start of the 37 percent bracket; Rev. Proc. 2025-32 §4.01 2026 tables: 37 % begins over $640,600 single/head of household, $768,700 joint/surviving spouse, $384,350 separate)
/- Itemized = mortgage interest 30,000 only. Excess 9,703: 2 × 9,703 / 37 = 524.49 → 524 → 29,476 (a top one
dollar lower gives 524.54 → 525). Excess 9,722: 2 × 9,722 / 37 = 525.51 → 526 → 29,474 (a top one dollar higher
gives 525.46 → 525). AGI = top + excess. -/
#guard TaxCode26.Individual.B.itemized { filing := .single, head := ⟨40, false⟩, mortgageInterest := 30000 } 650303 == 29476
#guard TaxCode26.Individual.B.itemized { filing := .single, head := ⟨40, false⟩, mortgageInterest := 30000 } 650322 == 29474
#guard TaxCode26.Individual.B.itemized { filing := .hoh, head := ⟨40, false⟩, mortgageInterest := 30000 } 650303 == 29476
#guard TaxCode26.Individual.B.itemized { filing := .mfj, head := ⟨40, false⟩, spouse := some ⟨40, false⟩, mortgageInterest := 30000 } 778403 == 29476
#guard TaxCode26.Individual.B.itemized { filing := .mfj, head := ⟨40, false⟩, spouse := some ⟨40, false⟩, mortgageInterest := 30000 } 778422 == 29474
#guard TaxCode26.Individual.B.itemized { filing := .qss, head := ⟨40, false⟩, mortgageInterest := 30000 } 778422 == 29474
#guard TaxCode26.Individual.B.itemized { filing := .mfs, head := ⟨40, false⟩, spouse := some ⟨40, false⟩, mortgageInterest := 30000 } 394053 == 29476
#guard TaxCode26.Individual.B.itemized { filing := .mfs, head := ⟨40, false⟩, spouse := some ⟨40, false⟩, mortgageInterest := 30000 } 394072 == 29474

-- provenance: statute (26 U.S.C. §1402(a)(12) net earnings reduced by one-half of the §1401(a) 12.4 % and (b)(1) 2.9 % rates (× 92.35 %); §1402(b)(2) none "if such net earnings ... are less than $400"; §1401(a) 12.4 %, (b)(1) 2.9 %; §164(f) one-half)
/- se 54,321, no wages: 54,321 × 0.9235 = 50,165.4435; × 15.3 % = 7,675.31 → 7,675 (92.36 % gives 7,676.14);
half = 3,837.66 → 3,838. With 170,000 wages: OASDI base 184,500 − 170,000 = 14,500: 12.4 % × 14,500 = 1,798 plus
2.9 % × 50,165.4435 = 1,454.80 → 3,252.80 → 3,253. se 433: 399.88 < 400 → 0; se 434: 400.80 × 15.3 % = 61.32 → 61. -/
#guard TaxCode26.Individual.A.seTaxCore 54321 0 == 7675
#guard TaxCode26.Individual.A.halfSeTaxCore 54321 0 == 3838
#guard TaxCode26.Individual.A.seTaxCore 54321 170000 == 3253
#guard TaxCode26.Individual.A.seTaxCore 433 0 == 0
#guard TaxCode26.Individual.A.seTaxCore 434 0 == 61

-- provenance: statute (26 U.S.C. §151(d)(5)(C)(ii): "the taxpayer, if the taxpayer has attained age 65 before the close of the taxable year, and ... in the case of a joint return, the taxpayer's spouse, if such spouse has attained age 65")
/- single 65 → 1, single 64 → 0, joint 65 and 65 → 2, joint 65 and 64 → 1. -/
#guard TaxCode26.Individual.B.seniorCount { filing := .single, head := ⟨65, false⟩ } == 1
#guard TaxCode26.Individual.B.seniorCount { filing := .single, head := ⟨64, false⟩ } == 0
#guard TaxCode26.Individual.B.seniorCount { filing := .mfj, head := ⟨65, false⟩, spouse := some ⟨65, false⟩ } == 2
#guard TaxCode26.Individual.B.seniorCount { filing := .mfj, head := ⟨65, false⟩, spouse := some ⟨64, false⟩ } == 1

-- provenance: statute (26 U.S.C. §86(a)(1) "one-half of the social security benefits received" / "one-half of the excess"; §86(a)(2) "85 percent of the excess" plus "the lesser of ... one-half of the difference between the adjusted base amount and the base amount", capped at "85 percent of the social security benefits"; §86(c) base $25,000/$32,000/0, adjusted base $34,000/$44,000/0)
/- s1: B 23,457, M 31,123: provisional 31,123 + 11,728.5 = 42,851.5; (a)(1) min(11,728.5, (42,851.5 − 25,000)/2 = 8,925.75)
= 8,925.75; (a)(2) 85 % × (42,851.5 − 34,000) = 7,523.775 + min(8,925.75, 4,500) = 12,023.775 vs 85 % × 23,457 = 19,938.45
→ 12,023.775 → 12,024. s2: B 15,321, M 22,003: 29,663.5 < 34,000, (a)(1) min(7,660.5, 2,331.75) = 2,331.75 → 2,332.
s3: B 21,357, M 70,123: (a)(2)(A) far above, cap 85 % × 21,357 = 18,153.45 → 18,153. s5: B 2,345, M 30,123: 31,295.5;
(a)(1) min(1,172.5, 3,147.75) = 1,172.5 → 1,173. mfs (base 0): B 18,765, M 3,000: 12,382.5 × 85 % = 10,525.125 + min(9,382.5, 0)
vs 15,950.25 → 10,525.125 → 10,525. j1 (32,000/44,000): B 27,311, M 40,123: 53,778.5; (a)(1) min(13,655.5, 10,889.25)
= 10,889.25; 85 % × 9,778.5 = 8,311.725 + min(10,889.25, 6,000) = 14,311.725 vs 23,214.35 → 14,312. -/
#guard roundDollar (A.taxableSS40 25000 34000 23457 31123) 40 == 12024
#guard roundDollar (A.taxableSS40 25000 34000 15321 22003) 40 == 2332
#guard roundDollar (A.taxableSS40 25000 34000 21357 70123) 40 == 18153
#guard roundDollar (A.taxableSS40 25000 34000 2345 30123) 40 == 1173
#guard roundDollar (A.taxableSS40 0 0 18765 3000) 40 == 10525
#guard roundDollar (A.taxableSS40 32000 44000 27311 40123) 40 == 14312

-- provenance: statute (26 U.S.C. §55(b)(1)(A) 26 % / 28 % with the $244,500 ($122,250 MFS) 2026 break (Rev. Proc. 2025-32 §4.10); §55(d)(1) exemption $90,100 / $140,200 / $70,100 MFS; §55(d)(2)-(3) "25 percent" read as 50 % for 2026+ (PL 119-21 §70107) of AMTI over $500,000 / $1,000,000 ($500,000 MFS); §55(d)(3) MFS AMTI increased by the lesser of 50 % of the excess over the zero point and the exemption; §55(b)(3) 15 %/20 % capital-gain rates)
/- MFS 700,123: zero point 500,000 + 2 × 70,100 = 640,200; add-back min(50 % × 59,923, 70,100) = 29,961.5 → AMTI 730,084.5,
exemption 0; 122,250 × 26 % = 31,785 + 28 % × 607,834.5 = 170,193.66 → 201,978.66 → 201,979.
MFS 655,321: add-back 50 % × 15,121 = 7,560.5 → 662,881.5; 31,785 + 28 % × 540,631.5 = 151,376.82 → 183,161.82 → 183,162.
MFS 543,210: below zero point; exemption 70,100 − 50 % × 43,210 = 48,495 → base 494,715; 31,785 + 28 % × 372,465 = 104,290.2
→ 136,075.2 → 136,075. Single AMTI 650,000, ti 600,000, gain 100,000: exemption 90,100 − 50 % × 150,000 = 15,100 → base 634,900;
ordinary part 534,900: 63,570 + 28 % × 290,400 = 81,312 → 144,882; gain: 15 % up to 545,500 (ti 600,000 − 100,000 = 500,000
→ 45,500 × 15 % = 6,825) + 20 % × 54,500 = 10,900 → 162,607. Single 150,000/120,000/100,000: exemption 90,100 → base 59,900,
ordinary 0 (gain 100,000 > base); 0 % up to 49,450 (ti 20,000 → 29,450 at 0 %), 15 % × 30,450 = 4,567.5 → 4,568.
MFJ 1,123,457: exemption 140,200 − 50 % × 123,457 = 78,471.5 → base 1,044,985.5; 63,570 + 28 % × 800,485.5 = 224,135.94
→ 287,705.94 → 287,706. -/
#guard C.tentativeMinimumTax .mfs 700123 0 0 == 201979
#guard C.tentativeMinimumTax .mfs 655321 0 0 == 183162
#guard C.tentativeMinimumTax .mfs 543210 0 0 == 136075
#guard C.tentativeMinimumTax .single 650000 600000 100000 == 162607
#guard C.tentativeMinimumTax .single 150000 120000 100000 == 4568
#guard C.tentativeMinimumTax .mfj 1123457 0 0 == 287706

-- provenance: official-example (2025 Instructions for Form 1040, Tax Table layout: $25 lines below $3,000, $50 lines from $3,000, Tax Computation Worksheet from $100,000; layout carried to 2026, rates and brackets from Rev. Proc. 2025-32 Table 3: 10 % to $12,400, 12 % to $50,400, 22 % to $105,700)
/- Single. 25 → line 25–50, midpoint 37.5 × 10 % = 3.75 → 4. 2,311 → line 2,300–2,325, midpoint 2,312.5 → 231.25 → 231.
2,999 → 2,975–3,000, midpoint 2,987.5 → 298.75 → 299. 3,000 → 3,000–3,050, midpoint 3,025 → 302.5 → 303.
77,777 → 77,750–77,800, midpoint 77,775: 1,240 + 12 % × 38,000 = 4,560 + 22 % × 27,375 = 6,022.5 → 11,822.5 → 11,823.
99,999 → 99,950–100,000, midpoint 99,975: 5,800 + 22 % × 49,575 = 10,906.5 → 16,706.5 → 16,707.
100,000 (worksheet, exact): 5,800 + 22 % × 49,600 = 10,912 → 16,712. -/
#guard C.line16Tax .single 25 == 4
#guard C.line16Tax .single 2311 == 231
#guard C.line16Tax .single 2999 == 299
#guard C.line16Tax .single 3000 == 303
#guard C.line16Tax .single 77777 == 11823
#guard C.line16Tax .single 99999 == 16707
#guard C.line16Tax .single 100000 == 16712

end UsGlobal.PinsO1C

namespace UsGlobal.PinsO1Cqd
open UsGlobal.Y2026.Capital

-- provenance: statute (Rev. Proc. 2025-32 § 4.03, law/rp-25-32.txt: "the maximum zero rate amounts and maximum 15 percent rate amounts under § 1(j)(5)(B)": joint $98,900 / $613,700; separate $49,450 / $306,850; heads of household $66,200 / $579,600; all other $49,450 / $545,500)
/- § 1(h)(1)(B), (C): 0 % up to the maximum zero rate amount, 15 % up to the maximum 15 % amount, 20 % above.
Each pair of inputs sits on and one dollar above an amount, so a change of any figure by 1 changes one result. -/
#guard qdRateBp "mfj" 98900 == 0
#guard qdRateBp "mfj" 98901 == 1500
#guard qdRateBp "qss" 98901 == 1500
#guard qdRateBp "mfj" 613700 == 1500
#guard qdRateBp "mfj" 613701 == 2000
#guard qdRateBp "qss" 613701 == 2000
#guard qdRateBp "hoh" 66200 == 0
#guard qdRateBp "hoh" 66201 == 1500
#guard qdRateBp "hoh" 579600 == 1500
#guard qdRateBp "hoh" 579601 == 2000
#guard qdRateBp "mfs" 49450 == 0
#guard qdRateBp "mfs" 49451 == 1500
#guard qdRateBp "mfs" 306850 == 1500
#guard qdRateBp "mfs" 306851 == 2000
#guard qdRateBp "single" 49450 == 0
#guard qdRateBp "single" 49451 == 1500
#guard qdRateBp "single" 545500 == 1500
#guard qdRateBp "single" 545501 == 2000
end UsGlobal.PinsO1Cqd

namespace UsGlobal.PinsO1Cwa
-- provenance: statute (RCW 82.04.405(1), law/wa_rcw_82-04-405_gl_20261213.md: "this chapter shall not apply to the gross income of credit unions organized under the laws of this state, any other state, or the United States"; RCW 82.04.250(1) retailing 0.471 percent)
/- retailing 12,345,678 × 0.471 % = 58,148.14 → 58,148; credit-union income 9,876,543 adds nothing; SBC credit 0 at this tax. -/
#guard ((UsGlobal.WashingtonTaxes.waBoComputeWithSbc 2026 (Lean.Json.mkObj [("retailing", Lean.toJson (12345678:Int)), ("creditUnions", Lean.toJson (9876543:Int))])).map (fun c => (c.due, c.credit))) == [(58148, 0)]
end UsGlobal.PinsO1Cwa
