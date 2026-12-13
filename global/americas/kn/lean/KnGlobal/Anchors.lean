import KnGlobal.Consumption
import KnGlobal.Corporate
import KnGlobal.Social
import KnGlobal.Y2026.Model
import KnGlobal.Y2026.Pit.Basic

/-!
# KnGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/vat_ch18_47_2017.txt (sha256 ef0d6a997911b551, offset 66700), in force: Value Added Tax Act Cap. 18.47 (Revised Edition 31.12.2017) s. 27 (1) (a) 17 percent and (d) 10 percent (hotel accommodation); the temporary 13 % of January-June 2025 (vatH1) has ended; no later amendment held: "Rate of tax. 27. (1) The rate of tax payable under the provisions of this Act shall be calculated in accordance with the provisions of this Act at the rate of— (a) 17 percent of the value of every taxable supply by a taxable person in Saint Christopher and Nevis; (b) 17 percent of the value of every imported goods or imported services, other than an exempt imported goods or imported services; (c) ". Reviewed. -/
theorem anchor_KnGlobal_Consumption_vat : KnGlobal.Consumption.vat.standard = 17 * 100 ∧ KnGlobal.Consumption.vat.reduced = 10 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ssa_ch22_10_2017.txt (sha256 dd82aeafd37f341c, offset 240681), in force: Social Security (Self-Employed Persons) Regulations Schedule 2 Part One (Revised Edition 31 Dec 2017): categories A $200 to K $1,200 by $100, L $1,350; no later schedule held: "Special $100 $10 $40 or $50 Mobile sole traders A $200 $20 $80 or $100 Class I B $300 $30 $120 or $150 C $400 $40 $160 or $200 Class II D $500 $50 $200 or $250 E $600 $60 $240 or $300 F $700 $70 $280 or $350 G $800 $80 $320 or $400 H $900 $90 $360 or $450 Class III I $1000 $100 $400 or $500 J $1100 $110 $440 or $500 K $1200 $120 $480 or $600` L $1350 $135". Reviewed.B. -/
theorem anchor_KnGlobal_Y2026_seCategory_o7b : [150, 777, 1250, 1349, 1350, 2000].map KnGlobal.Y2026.seCategory = [200, 700, 1200, 1200, 1350, 1350] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ssa_ch22_10_2017.txt (sha256 dd82aeafd37f341c, offset 240681), in force: Self-Employed Persons Regulations Schedule 2 Part One: weekly contribution one tenth of the category ($10 Special to $135 L), 52 weeks: "Special $100 $10 $40 or $50 Mobile sole traders A $200 $20 $80 or $100 Class I B $300 $30 $120 or $150 C $400 $40 $160 or $200 Class II D $500 $50 $200 or $250 E $600 $60 $240 or $300 F $700 $70 $280 or $350 G $800 $80 $320 or $400 H $900 $90 $360 or $450 Class III I $1000 $100 $400 or $500 J $1100 $110 $440 or $500 K $1200 $120 $480 or $600` L $1350 $135". Reviewed.B. -/
theorem anchor_KnGlobal_Y2026_seContribution_o7b : KnGlobal.Y2026.seContribution 80000 0 = 135 * 52 ∧ KnGlobal.Y2026.seContribution 0 100 = 10 * 52 ∧ KnGlobal.Y2026.seContribution 30000 0 = 50 * 52 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ird_property_tax.txt (sha256 4a7f56ae041703f5, offset 5742), in force: Property Tax Act 2006 s. 49 rates as published by the Inland Revenue Department property tax page (read 2 Dec 2026): residential St. Kitts building 0.002, land 0.002; Nevis building 0.00156, land 0.0075; s. 7 deduction 80,000: "Residential building: 0.002 0.00156 land: 0.002 0.0075". Reviewed.B. -/
theorem anchor_KnGlobal_Y2026_propertyTax26_o7b : KnGlobal.Y2026.stKittsResPerMille = 2 ∧ KnGlobal.Y2026.nevisResBuildingPer100k = 156 ∧ KnGlobal.Y2026.nevisResLandPer100k = 750 ∧ KnGlobal.Y2026.resBuildingDeduction = 80000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/stamps_ch20_40_2020.txt (sha256 cc368507f31e23a2, offset 113011), in force: Stamps Act Cap. 20.40 Schedule (substituted by Act 6 of 1980), Revision Date 31 Dec 2020: "10% of the value of the land or $750 whichever is the greater". Reviewed.B. -/
theorem anchor_KnGlobal_Y2026_knAlienLicenceDuty_o7b : KnGlobal.Y2026.knAlienLicenceDuty 500000 = 500000 * 10 / 100 ∧ KnGlobal.Y2026.knAlienLicenceDuty 5000 = 750 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ita_ch20_22_2017.txt (sha256 5fdb564bc98654ef, offset 94784), in force: Income Tax Act Cap. 20.22 s. 36 (1) as substituted by Act 2 of 2016 (Revised Edition, IRD copy uploaded April 2026); 15 % on dividends, interest, royalties and service fees paid to non-residents; no later amendment held: "shall withhold from such payment, irrespective of whether the payment produces profits in the hands of the recipient or is of an income or expense nature, tax at the rate of fifteen percent of the amount paid.". Reviewed.B. -/
theorem anchor_KnGlobal_Corporate_wht_o7b : KnGlobal.Corporate.wht.rules.map (·.rateBp) = [1500, 1500, 1500, 1500] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/hsdl_ch20_21_2017.txt (sha256 3b288d5c10f07fdb, offset 3930), in force: Housing and Social Development Levy Act Cap. 20.21 s. 3 (2) (Revised Edition 31 Dec 2017): employer 3 % at every wage level; Acts 1/2024 and 14/2025 change the threshold only (as the model's sources state): "(a) in the case of an employee whose wages are up to $18,720.00 0% by the employee, and 3% by the employer". Reviewed.B. -/
theorem anchor_KnGlobal_Social_hsdl_o7b : KnGlobal.Social.hsdl.rateBp = 300 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ssa_ch22_10_2017.txt (sha256 dd82aeafd37f341c, offset 277253), in force: Social Security Regulations Schedule 1 Part II employer 5 % (16-62) to the Schedule 2 ceiling $6,500 a month; Revised Edition 31 Dec 2017 (the 1 % for under 16 / from 62 is listed in unsupported()): "PART II EMPLOYER’S CONTRIBUTION Description of Employed Person Rate of Contribution Person under 16 years 1% of wages subject to the ceiling on the contributions in force at any point in time Persons between 16 and 62 years 5% of wages". Reviewed.B. -/
theorem anchor_KnGlobal_Social_ss_o7b : KnGlobal.Social.ss.amount 100000 = 78000 * 5 / 100 ∧ KnGlobal.Social.ss.amount 50000 = 50000 * 5 / 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/hsdl_ch20_21_2017.txt (sha256 3b288d5c10f07fdb, offset 4096), in force: HSDL Act s. 3 (2) with the Act 14 of 2025 threshold all of 2026: 3.5 % x 78,000 + 10 % x 18,000 + 12 % x 27,457 = 7,824.84 -> 7,824: "(b) in the case of an employee whose wages range between $18,720.00 and $78,000.00, 3.5% by the employee, and 3% by the employer in respect of the wages the employer pays to the employee; (c) in the case of an employee whose wages range from $78,000.00 to $96,000.00— (i) 3.5% by the employee on the portion of the wages up to $78,000.00; (ii) 10% by the employee on the portion of the wages between ". Reviewed.B. -/
theorem anchor_KnTax26_hsdlPerson_o7b : KnTax26.hsdlPerson { age := 40, wages := 123457 } = (350 * 78000 + 1000 * 18000 + 1200 * 27457) / 10000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/hsdl_ch20_21_2017.txt (sha256 3b288d5c10f07fdb, offset 4096), in force: HSDL Act Cap. 20.21 s. 3 (2) (b)-(d) (Revised Edition 31 Dec 2017): 3.5 % to $78,000, 10 % $78,000.01-$96,000.01, 12 % above $96,000; bands unchanged by Acts 1/2024 and 14/2025 (threshold only): "(b) in the case of an employee whose wages range between $18,720.00 and $78,000.00, 3.5% by the employee, and 3% by the employer in respect of the wages the employer pays to the employee; (c) in the case of an employee whose wages range from $78,000.00 to $96,000.00— (i) 3.5% by the employee on the portion of the wages up to $78,000.00; (ii) 10% by the employee on the portion of the wages between ". Reviewed.B. -/
theorem anchor_KnTax26_hsdlTicks_o7b : KnTax26.hsdlTicks 27040 123457 = 350 * 78000 + 1000 * 18000 + 1200 * 27457 ∧ KnTax26.hsdlTicks 27040 27040 = 0 ∧ KnTax26.hsdlTicks 27040 27041 = 350 * 27041 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ssa_ch22_10_2017.txt (sha256 dd82aeafd37f341c, offset 276980), in force: Social Security Regulations Schedule 1 Part I (Revised Edition 31 Dec 2017); ceiling Schedule 2 $6,500 per month (S.R.O. 31/2002); no later instrument held: "PART I EMPLOYED PERSON’S CONTRIBUTION Description of Employed Person Rate of Contribution Person under 16 years Nil Persons between 16 and 62 years 5% of wages subject to the ceiling on the contributions in force at any point in time Persons who have attained 62 years Nil". Reviewed.B. -/
theorem anchor_KnTax26_ss_o7b : KnTax26.ss.amount 100000 = 78000 * 5 / 100 ∧ KnTax26.ss.amount 50000 = 50000 * 5 / 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ssa_ch22_10_2017.txt (sha256 dd82aeafd37f341c, offset 278356), in force: Social Security Regulations Schedule 2 (Inserted by S.R.O. 31/2002), Revised Edition 31 Dec 2017; no later ceiling instrument held: "January 1, 1998 $6,500 Per Month". Reviewed.B. -/
theorem anchor_KnTax26_ssCeiling_o7b : KnTax26.ssCeiling = 6500 * 12 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ssa_ch22_10_2017.txt (sha256 dd82aeafd37f341c, offset 276980), in force: Social Security Regulations Schedule 1 Part I (Revised Edition 31 Dec 2017): under 16 Nil, 16 to 62 5 %, from 62 Nil: "PART I EMPLOYED PERSON’S CONTRIBUTION Description of Employed Person Rate of Contribution Person under 16 years Nil Persons between 16 and 62 years 5% of wages subject to the ceiling on the contributions in force at any point in time Persons who have attained 62 years Nil". Reviewed.B. -/
theorem anchor_KnTax26_ssPerson_o7b : KnTax26.ssPerson { age := 15, wages := 50000 } = 0 ∧ KnTax26.ssPerson { age := 62, wages := 50000 } = 0 ∧ KnTax26.ssPerson { age := 16, wages := 50000 } = 2500 := by decide
