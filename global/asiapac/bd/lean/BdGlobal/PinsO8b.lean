import BdGlobal.Corporate
import BdGlobal.Environment
import BdGlobal.Y2026.Pit

/-! Exact-value pins (ltm-o8b, 13 Dec 2026) for literal sites listed in the build tools
Expected values are worked out by hand from the cited provisions; arithmetic in each comment. -/

namespace BdGlobal.PinsO8b
open TaxKernel TaxKernel.Global

-- Corporate rates, FA2026 s160(1)-(2), Schedule2 Part1 ঘ, AY2026-27; profit 1,234,567, turnover 0.
-- provenance: statute (FA2026 Sched2 Part1 ঘ(6) "উক্ত আয়ের ৫%": 1234567 x 5% = 61728.35 -> 61728)
#guard (BdGlobal.Corporate.citAnnual { profit := 1234567, flags := ["privateUniversity"] }).due == 61728
-- provenance: statute (Part1 ঘ(1)(ঘ) mobile listing "করের হার হইবে ৪০%": 1234567 x 40% = 493826.8 -> 493827)
#guard (BdGlobal.Corporate.citAnnual { profit := 1234567, flags := ["mobileQualifiedListing"] }).due == 493827
-- provenance: statute (Part1 ঘ(1)(ঘ) mobile operator "উক্ত আয়ের ৪৫%": 1234567 x 45% = 555555.15 -> 555555)
#guard (BdGlobal.Corporate.citAnnual { profit := 1234567, flags := ["mobileOperator"] }).due == 555555
-- provenance: statute (Part1 ঘ(1)(গ) tobacco manufacturer "উক্ত আয়ের ৪৫%": 1234567 x 45% = 555555.15 -> 555555)
#guard (BdGlobal.Corporate.citAnnual { profit := 1234567, flags := ["tobaccoManufacturer"] }).due == 555555
-- provenance: statute (Part1 ঘ(1)(ক)(আ) "১০% এর কম শেয়ার ... উক্ত আয়ের ২৫%": 1234567 x 25% = 308641.75 -> 308642)
#guard (BdGlobal.Corporate.citAnnual { profit := 1234567, flags := ["listedBelow10"] }).due == 308642
-- provenance: statute (same, bank-transfer condition "২২.৫%": 1234567 x 22.5% = 277777.575 -> 277778)
#guard (BdGlobal.Corporate.citAnnual { profit := 1234567, flags := ["listedBelow10", "cashless"] }).due == 277778

-- Turnover tax (minimum), ITA2023 s163(5)/(6) as amended by FA2026 s91; profit 1, turnover 98,765,432:
-- provenance: statute (tobacco 3%: 98765432 x 3% = 2962962.96 -> 2962963; 45% of 1 = 0.45 -> 0)
#guard (BdGlobal.Corporate.citAnnual { profit := 1, turnover := 98765432, flags := ["tobaccoManufacturer"] }).due == 2962963
-- provenance: statute (beverage 2.5%: 98765432 x 2.5% = 2469135.8 -> 2469136)
#guard (BdGlobal.Corporate.citAnnual { profit := 1, turnover := 98765432, flags := ["beverageManufacturer"] }).due == 2469136
-- provenance: statute (mobile operator 1.5%: 98765432 x 1.5% = 1481481.48 -> 1481481)
#guard (BdGlobal.Corporate.citAnnual { profit := 1, turnover := 98765432, flags := ["mobileOperator"] }).due == 1481481

-- provenance: statute (SRO 161 rule 5(1) Table item 20(2), dividend to a non-resident individual 30 %: 1234567 x 30% = 370370.1 -> 370370)
#guard BdGlobal.Corporate.wht.amount { kind := .dividend, amount := 1234567, toCompany := false } == 370370

-- Environmental surcharge, FA2026 s160(5) Schedule2 Part3 bands (cc): <=1500 25,000; <=2000 50,000; <=2500 75,000;
-- <=3000 1,50,000; <=3500 2,00,000; above 3,50,000.
-- provenance: statute (FA2026 Sched2 Part3 band edges, both sides of each edge)
#guard BdGlobal.Environment.tariff ⟨1500, 0⟩ == 25000 ∧ BdGlobal.Environment.tariff ⟨1501, 0⟩ == 50000
-- provenance: statute (FA2026 Sched2 Part3)
#guard BdGlobal.Environment.tariff ⟨2000, 0⟩ == 50000 ∧ BdGlobal.Environment.tariff ⟨2001, 0⟩ == 75000
-- provenance: statute (FA2026 Sched2 Part3)
#guard BdGlobal.Environment.tariff ⟨2500, 0⟩ == 75000 ∧ BdGlobal.Environment.tariff ⟨2501, 0⟩ == 150000
-- provenance: statute (FA2026 Sched2 Part3)
#guard BdGlobal.Environment.tariff ⟨3000, 0⟩ == 150000 ∧ BdGlobal.Environment.tariff ⟨3001, 0⟩ == 200000
-- provenance: statute (FA2026 Sched2 Part3)
#guard BdGlobal.Environment.tariff ⟨3500, 0⟩ == 200000 ∧ BdGlobal.Environment.tariff ⟨3501, 0⟩ == 350000
-- provenance: statute (decimal cc 1501.0 written as mantissa 15010, exponent 1 -> band above 1500 cc: 50,000)
#guard BdGlobal.Environment.tariff ⟨15010, 1⟩ == 50000

-- Salary exemption, ITA2023 Sixth Schedule Part1 (27): "এক-তৃতীয়াংশ বা ৫ (পাঁচ) লক্ষ টাকা যাহা কম".
-- provenance: statute (min(2400000/3 = 800000, 500000) = 500000; min(1234567/3 = 411522, 500000) = 411522)
#guard BdTax.salaryExempt 2400000 = 500000 ∧ BdTax.salaryExempt 1234567 = 411522

-- 2026 PIT (FA2026 Sched2 Part1 (ক), threshold 400,000, bands 10/15/20/25/30 %), single man aged 40.
-- provenance: statute (wages 2,400,000: exempt cap 500,000 -> TI 1,900,000)
#guard (BdGlobal.Y2026.Pit.compute26 { id := "a", year := 2026, adults := [{ age := 40, wages := 2400000 }] }).detail.lookup "taxableIncome" == some (Lean.toJson (1900000 : Int))
-- provenance: statute (TI 1,900,000: 0 + 10% x 300000 + 15% x 400000 + 20% x 500000 + 25% x 300000 = 30000+60000+100000+75000 = 265000; no s78 investment)
#guard (BdGlobal.Y2026.Pit.compute26 { id := "a", year := 2026, adults := [{ age := 40, wages := 2400000 }] }).incomeTax == 265000
-- provenance: statute (wages 1,234,567: one third exempt, TI = 1234567 x 2/3 = 823044.67 -> displayed 823045)
#guard (BdGlobal.Y2026.Pit.compute26 { id := "a", year := 2026, adults := [{ age := 40, wages := 1234567 }] }).detail.lookup "taxableIncome" == some (Lean.toJson (823045 : Int))
-- provenance: statute (TI 823044.67 unrounded (ITA s331 rounds only the payable): 30000 + 15% x 123044.67 = 48456.70 -> 48457)
#guard (BdGlobal.Y2026.Pit.compute26 { id := "a", year := 2026, adults := [{ age := 40, wages := 1234567 }] }).incomeTax == 48457
-- provenance: statute (wages 600,300: TI 400,200 > 400,000; 10% x 200 = 20 < minimum "৫,০০০" -> 5000)
#guard (BdGlobal.Y2026.Pit.compute26 { id := "a", year := 2026, adults := [{ age := 40, wages := 600300 }] }).incomeTax == 5000
-- provenance: statute (new taxpayer minimum "১,০০০": TI 400,200, tax 20 -> 1000)
#guard (BdGlobal.Y2026.Pit.compute26 { id := "a", year := 2026, adults := [{ age := 40, wages := 600300 }], raw := Lean.Json.mkObj [("bdNewTaxpayer", Lean.Json.bool true)] }).incomeTax == 1000
-- provenance: statute (dividends 1,000,000 enter total income in full: TI 1,000,000, taxed at 15 % separately)
#guard (BdGlobal.Y2026.Pit.compute26 { id := "a", year := 2026, adults := [{ age := 40 }], dividends := 1000000 }).detail.lookup "taxableIncome" == some (Lean.toJson (1000000 : Int))

end BdGlobal.PinsO8b
