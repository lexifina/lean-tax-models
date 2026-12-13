import UsGlobal.PayrollEngine26
import UsGlobal.Usb10gTaxes
import UsGlobal.StateParams26
import UsGlobal.NyPit
import UsGlobal.StatePitUsb2

/-! Exact-value pins (job ltm-o1d, 13 Dec 2026) for the 2026 nonresident employer wage-withholding schedules
(`PayrollEngine26` and `Usb10gTaxes`). Each expected value is worked out by hand from the held statute text; inputs are
non-round and chosen so that each band edge and rate changes the result. Rounding: whole dollars, half up.
Texts: N.Y. Tax Law § 601(c)(1)(B)(vi)-(vii) (mirror united-states-new-york-law code/tax-law/sec-0601.md @6801070c);
Conn. Gen. Stat. § 12-700(a)(10)(A)(i) (mirror united-states-connecticut-law code/title-12/0012-0700.md @1479e021);
Va. Code § 58.1-320 (law/va_code_58.1-320_gl_20261212.md); W. Va. Code § 11-21-4j(a)
(law/wv_code_11-21-4j_wvlaw_d9f413b0887e.md); 35 ILCS 5/201(b)(5.4) (law/il_dor_income_rates_wb20261030_20261211.txt);
A.R.S. § 43-1011(A)(9) (law/az_ars_43-1011-v2_azlaw_f1f157911c5f.md). -/

namespace UsGlobal.PinsO1D
open UsGlobal.PayrollEngine26

-- provenance: statute (N.Y. Tax Law § 601(c)(1)(B)(vii), "after two thousand twenty-five and before two thousand twenty-seven")
/- 7,777 × 3.90 % = 303.303 → 303; 9,113: 332 + 4.40 % × 613 = 358.972 → 359; 12,907: 473 + 5.15 % × 1,207 = 535.16
→ 535; 15,321: 586 + 5.40 % × 1,421 = 662.734 → 663; 97,331: 4,191 + 5.90 % × 16,681 = 5,175.179 → 5,175;
237,513: 12,141 + 6.85 % × 22,113 = 13,655.7405 → 13,656; 1,234,567: 71,198 + 9.65 % × 157,017 = 86,350.14 → 86,350;
6,123,457: 449,714 + 10.30 % × 1,123,457 = 565,430.07 → 565,430; 27,345,679: 2,509,714 + 10.90 % × 2,345,679 =
2,765,393.01 → 2,765,393. -/
#guard nyWhTax 7777 == 303
#guard nyWhTax 9113 == 359
#guard nyWhTax 12907 == 535
#guard nyWhTax 15321 == 663
#guard nyWhTax 97331 == 5175
#guard nyWhTax 237513 == 13656
#guard nyWhTax 1234567 == 86350
#guard nyWhTax 6123457 == 565430
#guard nyWhTax 27345679 == 2765393
#guard UsGlobal.Usb10gTaxes.nyNrWhCalc 20 237513 2026 == 13656
#guard UsGlobal.Usb10gTaxes.nyNrWhCalc 14 237513 2026 == 0

-- provenance: statute (N.Y. Tax Law § 601(c)(1)(B)(vi), "beginning in two thousand twenty-three and before two thousand twenty-six")
/- 2025: 97,331: 4,271 + 6.00 % × 16,681 = 5,271.86 → 5,272; 237,513: 12,356 + 6.85 % × 22,113 = 13,870.74 → 13,871. -/
#guard UsGlobal.Usb10gTaxes.nyNrWhCalc 20 97331 2025 == 5272
#guard UsGlobal.Usb10gTaxes.nyNrWhCalc 20 237513 2025 == 13871

-- provenance: statute (Conn. Gen. Stat. § 12-700(a)(10)(A)(i), "taxable years commencing on or after January 1, 2024")
/- 7,321 × 2.0 % = 146.42 → 146; 31,117: 200 + 4.5 % × 21,117 = 1,150.265 → 1,150; 73,219: 2,000 + 5.5 % × 23,219 =
3,277.045 → 3,277; 137,113: 4,750 + 6.0 % × 37,113 = 6,976.78 → 6,977; 213,457: 10,750 + 6.5 % × 13,457 = 11,624.705
→ 11,625; 263,457: 14,000 + 6.9 % × 13,457 = 14,928.533 → 14,929; 613,457: 31,250 + 6.99 % × 113,457 = 39,180.644
→ 39,181. -/
#guard ctWhTax 7321 == 146
#guard ctWhTax 31117 == 1150
#guard ctWhTax 73219 == 3277
#guard ctWhTax 137113 == 6977
#guard ctWhTax 213457 == 11625
#guard ctWhTax 263457 == 14929
#guard ctWhTax 613457 == 39181
#guard UsGlobal.Usb10gTaxes.ctNrWhCalc 20 213457 == 11625
#guard UsGlobal.Usb10gTaxes.ctNrWhCalc 20 263457 == 14929
#guard UsGlobal.Usb10gTaxes.ctNrWhCalc 20 613457 == 39181

-- provenance: statute (Va. Code § 58.1-320: "Two percent on income not exceeding $3,000; Three percent ... $5,000; Five percent ... $17,000; Five and three-quarters percent on income in excess of $17,000")
/- 2,917 × 2 % = 58.34 → 58; 4,123: 60 + 3 % × 1,123 = 93.69 → 94; 11,111: 120 + 5 % × 6,111 = 425.55 → 426;
23,457: 720 + 5.75 % × 6,457 = 1,091.2775 → 1,091. -/
#guard vaWhTax 2917 == 58
#guard vaWhTax 4123 == 94
#guard vaWhTax 11111 == 426
#guard vaWhTax 23457 == 1091

-- provenance: statute (W. Va. Code § 11-21-4j(a), "taxable years beginning on and after January 1, 2026")
/- 7,321 × 2.11 % = 154.47 → 154; 17,123: 211 + 2.81 % × 7,123 = 411.156 → 411; 33,457: 632.50 + 3.16 % × 8,457 =
899.741 → 900; 51,234: 1,106.50 + 4.22 % × 11,234 = 1,580.575 → 1,581; 87,654: 1,950.50 + 4.58 % × 27,654 =
3,217.053 → 3,217. -/
#guard wvWhTax 7321 == 154
#guard wvWhTax 17123 == 411
#guard wvWhTax 33457 == 900
#guard wvWhTax 51234 == 1581
#guard wvWhTax 87654 == 3217
#guard UsGlobal.Usb10gTaxes.wvNrWhCalc 40 87654 == 3217
#guard UsGlobal.Usb10gTaxes.wvNrWhCalc 30 87654 == 0

-- provenance: statute (35 ILCS 5/201(b)(5.4): "4.95 percent of net income"; A.R.S. § 43-1011(A)(9): "the tax is 2.5% of taxable income")
/- 37,123 × 4.95 % = 1,837.5885 → 1,838; 37,123 × 2.5 % = 928.075 → 928. -/
#guard ilWhTax 37123 == 1838
#guard azWhTax 37123 == 928
#guard UsGlobal.Usb10gTaxes.ilNrWhCalc 31 37123 == 1838
#guard UsGlobal.Usb10gTaxes.ilNrWhCalc 30 37123 == 0

-- provenance: statute (Ala. Code § 40-18-5(1)-(2), law/al_code_40-18-5_gl_20261213.md: "Two percent of taxable income not in excess of five hundred dollars ($500)", "Four percent ... not in excess of three thousand dollars ($3,000)", "Five percent of taxable income in excess of three thousand dollars"; joint "$1,000" / "$6,000")
/- Dollars × bp (bracketBp). Single/HoH/MFS: 437 × 200 = 87,400; 2,345: 500×200 + 1,845×400 = 100,000 + 738,000 =
838,000; 12,345: 100,000 + 2,500×400 + 9,345×500 = 100,000 + 1,000,000 + 4,672,500 = 5,772,500 ($577.25).
Joint: 913 × 200 = 182,600; 4,321: 1,000×200 + 3,321×400 = 200,000 + 1,328,400 = 1,528,400; 23,457: 200,000 +
5,000×400 + 17,457×500 = 200,000 + 2,000,000 + 8,728,500 = 10,928,500 ($1,092.85). -/
#guard [437, 2345, 12345].map (UsGlobal.StateEngine26.bracketBp UsGlobal.StateParams26.pAL.brSingle) == [87400, 838000, 5772500]
#guard [437, 2345, 12345].map (UsGlobal.StateEngine26.bracketBp UsGlobal.StateParams26.pAL.brHoh) == [87400, 838000, 5772500]
#guard [437, 2345, 12345].map (UsGlobal.StateEngine26.bracketBp UsGlobal.StateParams26.pAL.brMfs) == [87400, 838000, 5772500]
#guard [913, 4321, 23457].map (UsGlobal.StateEngine26.bracketBp UsGlobal.StateParams26.pAL.brMfj) == [182600, 1528400, 10928500]


-- provenance: statute (Conn. Gen. Stat. § 12-700(a)(10)(A)(i), (B), (C), (D), law/ct_cgs_12-700_gl_20261213.md: "For taxable years commencing on or after January 1, 2024": single "Not over $10,000 2.0%", "$200.00, plus 4.5% of the excess over $10,000", "$2,000, plus 5.5% of the excess over $50,000", "$4,750, plus 6.0% of the excess over $100,000", "$10,750, plus 6.5% of the excess over $200,000", "$14,000, plus 6.9% of the excess over $250,000", "$31,250, plus 6.99% of the excess over $500,000"; HoH bases $320/$3,200/$7,600/$17,200/$22,400/$50,000 at 16,000/80,000/160,000/320,000/400,000/800,000; joint bases $400/$4,000/$9,500/$21,500/$28,000/$62,500 at 20,000/100,000/200,000/400,000/500,000/1,000,000)
/- Dollars × bp. Single 7,321×200 = 1,464,200. 23,457: 2,000,000 + 13,457×450 = 8,055,650. 77,777: 20,000,000 + 27,777×550
= 35,277,350. 123,457: 47,500,000 + 23,457×600 = 61,574,200. 234,567: 107,500,000 + 34,567×650 = 129,968,550. 345,679:
140,000,000 + 95,679×690 = 206,018,510. 765,432: 312,500,000 + 265,432×699 = 498,036,968. HoH 13,579×200 = 2,715,800;
45,678: 3,200,000 + 29,678×450 = 16,555,100; 123,457: 32,000,000 + 43,457×550 = 55,901,350; 234,567: 76,000,000 +
74,567×600 = 120,740,200; 356,789: 172,000,000 + 36,789×650 = 195,912,850; 654,321: 224,000,000 + 254,321×690 =
399,481,490; 987,654: 500,000,000 + 187,654×699 = 631,170,146. Joint 17,321×200 = 3,464,200; 56,789: 4,000,000 +
36,789×450 = 20,555,050; 154,321: 40,000,000 + 54,321×550 = 69,876,550; 345,678: 95,000,000 + 145,678×600 = 182,406,800;
456,789: 215,000,000 + 56,789×650 = 251,912,850; 876,543: 280,000,000 + 376,543×690 = 539,814,670; 1,234,567:
625,000,000 + 234,567×699 = 788,962,333. (The (A)(ii) 2% phase-down is a separate recapture step, not part of the brackets.) -/
#guard [7321, 23457, 77777, 123457, 234567, 345679, 765432].map (UsGlobal.StateEngine26.bracketBp UsGlobal.StateParams26.pCT.brSingle) == [1464200, 8055650, 35277350, 61574200, 129968550, 206018510, 498036968]
#guard [7321, 23457, 77777, 123457, 234567, 345679, 765432].map (UsGlobal.StateEngine26.bracketBp UsGlobal.StateParams26.pCT.brMfs) == [1464200, 8055650, 35277350, 61574200, 129968550, 206018510, 498036968]
#guard [13579, 45678, 123457, 234567, 356789, 654321, 987654].map (UsGlobal.StateEngine26.bracketBp UsGlobal.StateParams26.pCT.brHoh) == [2715800, 16555100, 55901350, 120740200, 195912850, 399481490, 631170146]
#guard [17321, 56789, 154321, 345678, 456789, 876543, 1234567].map (UsGlobal.StateEngine26.bracketBp UsGlobal.StateParams26.pCT.brMfj) == [3464200, 20555050, 69876550, 182406800, 251912850, 539814670, 788962333]

-- provenance: official-example (Missouri DOR 2026 Withholding Tax Formula, law/mo_dor_withholding_formula_2026.txt, https://dor.mo.gov/forms/Withholding%20Formula_2026.pdf: annual table $0-$1,348 0%, to $2,696 2.0%, to $4,044 2.5%, to $5,392 3.0%, to $6,740 3.5%, to $8,088 4.0%, to $9,436 4.5%, over $9,436 "4.70%"; RSMo 143.011, mirror united-states-missouri-law code/chapter-143/143-011.md @48e6bdb7: top rate reduced from "four and ninety-five hundredths percent" by tenths of a percent)
/- Dollars × bp. 1,111: 0. 2,345: 997×200 = 199,400. 3,333: 269,600 + 637×250 = 428,850. 4,567: 269,600 + 337,000 +
1,175×300 = 763,500. 6,001: 1,010,000 + 609×350 = 1,224,150. 7,777: 1,010,000 + 471,800 + 1,037×400 = 1,897,600. 8,888:
1,481,800 + 539,200 + 800×450 = 2,382,000. 23,457: 1,481,800 + 539,200 + 606,600 + 14,021×470 = 9,218,470. -/
#guard [1111, 2345, 3333, 4567, 6001, 7777, 8888, 23457].map (UsGlobal.StateEngine26.bracketBp UsGlobal.StateParams26.pMO.brSingle) == [0, 199400, 428850, 763500, 1224150, 1897600, 2382000, 9218470]

-- provenance: statute (ORS 316.037(1)(a), law/or_ors_316-037_gl_20261213.md: "Over $125,000 $10,798 plus 9.9% of the excess over $125,000"; (1)(b): the bracket at "$125,000 may not be adjusted"; ORS 316.042: joint = 2 × tax on half)
/- Top rate only: two single incomes above 125,000 differ by 100,000 dollars, so the tax differs by 100,000 × 990 bp =
99,000,000; joint brackets double, so 2 × 125,000 = 250,000 is the joint top threshold and the same difference holds above it. -/
#guard UsGlobal.StateEngine26.bracketBp UsGlobal.StateParams26.pOR.brSingle 234567 - UsGlobal.StateEngine26.bracketBp UsGlobal.StateParams26.pOR.brSingle 134567 == 99000000
#guard UsGlobal.StateEngine26.bracketBp UsGlobal.StateParams26.pOR.brMfj 456789 - UsGlobal.StateEngine26.bracketBp UsGlobal.StateParams26.pOR.brMfj 356789 == 99000000

-- provenance: statute (N.Y. Tax Law § 601(a)(1)(B)(vii), (b)(1)(B)(vii), (c)(1)(B)(vii), mirror united-states-new-york-law code/tax-law/sec-0601.md @6801070c blob a8d51462: "For taxable years beginning after two thousand twenty-five and before two thousand twenty-seven ... Over $27,900 but not over $161,550 $1,174 plus 5.40% of excess over $27,900" (joint) etc.)
/- One income in each of the nine 2026 brackets, tax = base + floor(excess × rate). Joint: 12,345×3.90% = 481;
669+2,727×4.40% = 788; 953+1,831×5.15% = 1,047; 1,174+70,865×5.40% = 5,000; 8,391+73,017×5.90% = 12,699;
17,928+911,367×6.85% = 80,356; 143,430+1,301,439×9.65% = 269,018; 417,939+7,345,678×10.30% = 1,174,543;
2,477,939+9,567,891×10.90% = 3,520,839. Head of household: 9,876×3.90% = 385; 499+2,633×4.40% = 614;
712+1,461×5.15% = 787; 879+44,532×5.40% = 3,283; 5,564+80,004×5.90% = 10,284; 15,101+718,353×6.85% = 64,308;
107,381+729,227×9.65% = 177,751; 433,894+4,876,543×10.30% = 936,177; 2,493,894+5,000,001×10.90% = 3,038,894.
Single: 7,777×3.90% = 303; 332+1,623×4.40% = 403; 473+1,299×5.15% = 539; 586+31,779×5.40% = 2,302;
4,191+42,807×5.90% = 6,716; 12,141+352,491×6.85% = 36,286; 71,198+1,268,129×9.65% = 193,572;
449,714+3,765,433×10.30% = 837,553; 2,509,714+2,654,321×10.90% = 2,799,034. -/
#guard [12345, 19877, 25431, 98765, 234567, 1234567, 3456789, 12345678, 34567891].map (UsGlobal.NyPit.nyTax 2026 "MFJ") == [481, 788, 1047, 5000, 12699, 80356, 269018, 1174543, 3520839]
#guard [9876, 15433, 19111, 65432, 187654, 987653, 2345677, 9876543, 30000001].map (UsGlobal.NyPit.nyTax 2026 "HOH") == [385, 614, 787, 3283, 10284, 64308, 177751, 936177, 3038894]
#guard [7777, 10123, 12999, 45679, 123457, 567891, 2345679, 8765433, 27654321].map (UsGlobal.NyPit.nyTax 2026 "S") == [303, 403, 539, 2302, 6716, 36286, 193572, 837553, 2799034]

-- provenance: statute (NMSA 1978 § 7-2-7, law/nm_nmsa_ch7_gl_20261212.txt: "for any taxable year beginning on or after January 1, 2025"; B. single "Over $210,000 $9,748 plus 5.9% of excess over $210,000"; A. joint "Over $315,000 $14,624 plus 5.9% of excess over $315,000"; C. separate "Over $157,500 $7,312 plus 5.9% of excess over $157,500")
/- Dollars × bp, one income per bracket. Single: 4,321×150 = 648,150; 12,345: 825,000 + 6,845×320 = 3,015,400;
23,457: 825,000 + 3,520,000 + 6,957×430 = 7,336,510; 345,679: statute 9,748 + 135,679 × 5.9% = 17,753.061 dollars =
177,530,610. Joint 456,789: 14,624 + 141,789 × 5.9% = 22,989.551 = 229,895,510. Separate 234,567: 7,312 + 77,067 × 5.9% =
11,858.953 = 118,589,530. Other points: the same bracket sums from the A-C schedules. -/
#guard [4321, 12345, 23457, 45679, 123457, 345679].map (UsGlobal.StateEngine26.bracketBp UsGlobal.StateParams26.pNM.brSingle) == [648150, 3015400, 7336510, 17379130, 55073930, 177530610]
#guard [6789, 17777, 34567, 77777, 234567, 456789].map (UsGlobal.StateEngine26.bracketBp UsGlobal.StateParams26.pNM.brMfj) == [1018350, 4328640, 10753810, 30445190, 106827830, 229895510]
#guard [3333, 9876, 18765, 37777, 98765, 234567].map (UsGlobal.StateEngine26.bracketBp UsGlobal.StateParams26.pNM.brMfs) == [499950, 2480320, 6013950, 14700190, 44339850, 118589530]

-- provenance: statute (30 Del. C. § 1102(a)(14), law/de_code_30-1102_gl_20261212.md: "For taxable years beginning after December 31, 2013 ... 2.2% of taxable income in excess of $2,000 but not in excess of $5,000; 3.9% ... $10,000; 4.8% ... $20,000; 5.2% ... $25,000; 5.55% ... $60,000; and 6.6% of taxable income in excess of $60,000")
/- Dollars × bp. 1,999: 0. 3,333: 1,333×220 = 293,260. 7,777: 660,000 + 2,777×390 = 1,743,030. 14,567: 660,000 +
1,950,000 + 4,567×480 = 4,802,160. 23,456: 7,410,000 + 3,456×520 = 9,207,120. 45,678: 10,010,000 + 20,678×555 =
21,486,290. 123,457: 10,010,000 + 19,425,000 + 63,457×660 = 71,316,620. -/
#guard [1999, 3333, 7777, 14567, 23456, 45678, 123457].map (UsGlobal.StateEngine26.bracketBp UsGlobal.StateParams26.pDE.brSingle) == [0, 293260, 1743030, 4802160, 9207120, 21486290, 71316620]

-- provenance: statute (68 O.S. § 2355(D), mirror united-states-oklahoma-law code/title-68/sec-2355.md: "For tax year 2026 and for subsequent tax years ... (a) 0% tax on first $3,750.00 ... (b) 2.5% tax on the next $1,150.00 ... (c) 3.5% tax on next $2,300.00 ... (d) 4.5% tax on the remainder"; joint and head of household "$7,500.00 ... $2,300.00 ... $4,600.00")
/- Dollars × bp. Single: 3,333: 0; 4,444: 694×250 = 173,500; 6,543: 287,500 + 1,643×350 = 862,550; 23,457: 287,500 +
805,000 + 16,257×450 = 8,408,150. Joint: 7,000: 0; 8,888: 1,388×250 = 347,000; 12,345: 575,000 + 2,545×350 = 1,465,750;
45,679: 575,000 + 1,610,000 + 31,279×450 = 16,260,550. -/
#guard [3333, 4444, 6543, 23457].map (UsGlobal.StateEngine26.bracketBp UsGlobal.StateParams26.pOK.brSingle) == [0, 173500, 862550, 8408150]
#guard [7000, 8888, 12345, 45679].map (UsGlobal.StateEngine26.bracketBp UsGlobal.StateParams26.pOK.brMfj) == [0, 347000, 1465750, 16260550]
#guard [7000, 8888, 12345, 45679].map (UsGlobal.StateEngine26.bracketBp UsGlobal.StateParams26.pOK.brHoh) == [0, 347000, 1465750, 16260550]

/-- Parse a 2026 household line and run the Illinois computation (helper for the guard below). -/
def o1dIlNetTax (j : String) : Option (Int × Int) :=
  match Lean.Json.parse j with
  | .error _ => none
  | .ok v => match TaxKernel.Global.parseGlobal v with
    | .error _ => none
    | .ok g => (UsGlobal.StatePitB.ilCompute g).map (fun r => (r.net, r.tax))

-- provenance: statute (Illinois DoR income tax rates page, law/il_dor_income_rates_wb20261030_20261211.txt, sha256 a48ee9cf6ac23558, an archived copy 2026-10-30 copy of tax.illinois.gov: "Individual Income Tax Effective July 1, 2017: 4.95 percent of net income"; 35 ILCS 5/201(b)(5.4))
/- Illinois 2026, single resident, wages $263,457 (no other income): federal AGI 263,457 is above the $250,000
limit of 35 ILCS 5/204(g) as modelled, so no exemption and net income = 263,457. Tax = 263,457 x 4.95 % =
13,041.1215 -> 13,041 (rounded down). Pins the 495 bp literal of `ilCompute` (a +1 bp change gives 13,067). -/
#guard o1dIlNetTax "{\"id\":\"b\",\"year\":2026,\"usState\":\"IL\",\"adults\":[{\"age\":40,\"wages\":263457}]}" == some (263457, 13041)

end UsGlobal.PinsO1D
