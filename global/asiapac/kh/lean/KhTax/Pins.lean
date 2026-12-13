import KhTax.Basic

/-! # KhTax: exact-value pins for 2026 literal sites (O9B). Expected values from the law and hand arithmetic. -/

-- provenance: statute (Sub-decree 48/2024 art. 3(1) monthly bands via GDT FAQ law/kh_gdt_faq_20261126.html: 500,000x5% + 6,500,000x10% + 4,000,000x15% + 20x20% = 25,000+650,000+600,000+4 = 1,275,004)
#guard KhTax.sched.tax TaxKernel.Rule.unitDown 12500020 == 1275004
-- provenance: statute (Sub-decree 48/2024 art. 4 annual sole-proprietor bands: 6,000,000x5% + 78,000,000x10% + 48,000,000x15% + 20x20% = 300,000+7,800,000+7,200,000+4 = 15,300,004)
#guard KhTax.schedSP.tax TaxKernel.Rule.unitDown 150000020 == 15300004
-- provenance: statute (Sub-decree 48/2024 art. 4: 15,300,000 + 37,654,321x20% = 15,300,000 + 7,530,864.2 -> 22,830,864 floor)
#guard KhTax.schedSP.tax TaxKernel.Rule.unitDown 187654321 == 22830864
-- provenance: statute (Sub-decree 48/2024 art. 3(2) «១៥០ ០០០ រៀល» per dependent child and for a homemaker spouse, per month)
#guard KhTax.childRelief == 150000
#guard KhTax.spouseRelief == 150000
-- provenance: statute (SD144/2021 art.4 «៤០០ ០០០(បួនសែន)រៀល» monthly minimum: 12 x 400,000 = 4,800,000; owners/KH/LAW_NOTES.md)
#guard KhTax.nssfPensionBase 3000000 == 4800000
-- provenance: statute (SD144/2021 art.4 «១ ២០០ ០០០(មួយលានពីរសែន)រៀល» monthly ceiling: 12 x 1,200,000 = 14,400,000)
#guard KhTax.nssfPensionBase 99999999 == 14400000
#guard KhTax.nssfPensionBase 9876540 == 9876540
-- provenance: statute (SD32/2021 art.8 «២%(ពីរភាគរយ)»: 9,876,540/12 = 823,045 a month; 823,045 x 2 % = 16,460.9 -> 16,460 floor; x 12 = 197,520)
#guard KhTax.nssfPensionAmount 9876540 == 197520
