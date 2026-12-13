import PhGlobal.Capital
import PhGlobal.Consumption
import PhGlobal.Corporate
import PhGlobal.CxeConcepts
import PhGlobal.Property
import PhGlobal.Y2026.FourPs

/-!
# PhGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/train/p21.txt (sha256 e505837ecb52f439, offset 2831), in force: Republic Act No. 10963 (TRAIN, signed 19.12.2017), official copy (law/SOURCES.tsv: ra10963.pdf) with the OCR text by reviewer R3 in law/train, amending NIRC s. 109 (1) (BB): VAT-exempt below gross annual sales of P3,000,000 (the 12 % rate of s. 106 is not anchored here): "“(BB) Sale or lease of goods or properties or the performance of services other than the transactions mentioned in the preceding paragraphs, the gross annual sales and/or receipts do not exceed the amount of Three million pesos (P3,000,000).". Reviewed. -/
theorem anchor_PhGlobal_Consumption_vat : PhGlobal.Consumption.vat.threshold = 3000000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ph_ra11310_sec007.md (sha256 62f30ecde2294e62, offset 791), in force: RA 11310 (4Ps Act, 2019) s. 7 (d), in force 2026: not lower than P750/month, max 12 months; model uses the statutory minimum 750 x 12 = 9,000 (higher DSWD amounts not modelled): "Health and nutrition grant shall not be lower than Seven hundred fifty pesos (P750.00) per month for a maximum of twelve (12) months". Reviewed. -/
theorem anchor_PhGlobal_FourPs_healthGrantAnnual_o4 : PhGlobal.Y2026.FourPs.healthGrantAnnual = 750 * 12 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ph_ra11310_sec007.md (sha256 62f30ecde2294e62, offset 285), in force: RA 11310 s. 7 (a)-(c): minima P300 (day care/elementary), P500 (junior high), P700 (senior high) per month, max 10 months; ages mapped by RA 10533 s. 4. Fixtures: age 17 -> 7,000; 13 -> 5,000; 5 -> 3,000; 1 -> 0: "not be lower than Three hundred pesos (P300.00) per month per child for a maximum of ten (10) months per year; (b) Conditional cash transfer grant per child enrolled in junior high school shall not be lower than Five hundred pesos (P500.00) per month per child for a maximum of ten (10) months per year; (c) Conditional cash transfer grant per child enrolled in senior high school shall not be lower ". Reviewed. -/
theorem anchor_PhGlobal_FourPs_eduGrantForAge_o4 : PhGlobal.Y2026.FourPs.eduGrantForAge 17 = 700 * 10 ∧ PhGlobal.Y2026.FourPs.eduGrantForAge 13 = 500 * 10 ∧ PhGlobal.Y2026.FourPs.eduGrantForAge 5 = 300 * 10 ∧ PhGlobal.Y2026.FourPs.eduGrantForAge 1 = 0 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ph_ra12214_sec004.md (sha256 8401f1abbf8a05ed, offset 1686), in force: RA 12214 (CMEPA, from 1.7.2025) s. 4 amending NIRC s. 24 (C): 15 % final tax on net capital gains on shares not traded. Fixture: proceeds 2,345,678 - cost 1,000,000 = 1,345,678 x 15 % = 201,851.7 -> 201,851: "a final tax at the rate of fifteen percent (15%) is hereby imposed upon the net capital gains realized during the taxable year from the sale, exchange, or other disposition of shares of stock in a domes". Reviewed. -/
theorem anchor_PhGlobal_Capital_fam1_o4 : (PhGlobal.Capital.fam1.run [] { id := "t", household := { id := "t" }, disposals := [{ kind := .unlistedShares, proceeds := 2345678, cost := 1000000 }] } []).map (·.due) = [201851] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ph_ra12214_sec017.md (sha256 79dacf81a1f14dda, offset 613), in force: RA 12214 s. 17 amending NIRC s. 127 (A): 1/10 of 1 % = 10 bp from 1.7.2025 (in force 2026); earlier 6/10 of 1 % = 60 bp under RA 10963 (law/train/p23.txt). Theorem on sttBp: 30.6.2025 -> 60, 1.7.2025 -> 10, 2026 -> 10: "a tax at the rate of one-tenths of one percent (1/10 of 1%) of the gross selling price". Reviewed. -/
theorem anchor_PhGlobal_Capital_sttF_o4 : PhGlobal.Capital.sttBp 20250630 = 6 * 10 ∧ PhGlobal.Capital.sttBp 20250701 = 1 * 10 ∧ PhGlobal.Capital.sttBp 20260315 = 1 * 10 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ph_ra8794_2000.html (sha256 d255c66397cbb13e, offset 4987), in force: RA 8794 (2000) s. 3 (b): base rates P800 / 1,800 / 4,000 (private cars by GVW), motorcycles without sidecar P120, 'plus one hundred percent (100%) in the fourth year ... and their after'; no CPI adjustment found in force for 2026. Model = 2 x base: "GVW Up to 1,600 kgs.</TD><TD>P800</TD></TR> <TR><TD><dir><dir>(2) GVW more than 1,600 kgs. 2,300 kgs.</TD><TD>1,800</TD></TR> <TR><TD><dir><dir>(3) GVW more than 2,300 kgs.</TD><TD>4,000</TD></TR> <TR><TD COLSPAN="2"><dir>B. Utility Vehicles</TD></TR> <TR><TD><dir><dir>GCW up to 2,700 kgs.</TD><TD>P1,000</TD></TR> <TR><TD><dir><dir>GVW more than</TD><TD>1,000</TD></TR> <TR><TD><dir><dir>2,700 kgs.". Reviewed. -/
theorem anchor_PhGlobal_Consumption_phMvuc_o4 : PhGlobal.Consumption.phMvuc.map (·.fixed) = [800 * 2, 1800 * 2, 4000 * 2, 120 * 2] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ph_ra11534_sec006.md (sha256 644a76e8f30993c3, offset 633), in force: RA 11534 (CREATE, in force 11.4.2021) s. 6 amending NIRC s. 27 (A) first proviso, unamended by RA 12066/12214 on this point: 20 % where net taxable income does not exceed 'Five million pesos' (words only, so no text value; theorem checks 5,000,000): "corporations with net taxable income not exceeding Five million pesos and with total assets not exceeding One hundred million pesos (P 100,000,000.00)". Reviewed. -/
theorem anchor_PhGlobal_Corporate_smallLimitIncome_o4 : PhGlobal.Corporate.smallLimitIncome = 5000000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ph_ra11534_sec006.md (sha256 644a76e8f30993c3, offset 712), in force: RA 11534 s. 6 amending NIRC s. 27 (A) first proviso: total assets (excluding office/plant land) not exceeding P 100,000,000.00: "total assets not exceeding One hundred million pesos (P 100,000,000.00)". Reviewed. -/
theorem anchor_PhGlobal_Corporate_smallLimitAssets_o4 : PhGlobal.Corporate.smallLimitAssets = 100000000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ph_ra11534_sec006.md (sha256 644a76e8f30993c3, offset 256), in force: RA 11534 s. 6 amending NIRC s. 27 (A): domestic corporations 25 % from 1 July 2020 (in force 2026). Model rate 2500 bp: "an income tax rate of twenty-five percent (25%) effective July 1, 2020". Reviewed. -/
theorem anchor_PhGlobal_Corporate_generalRegime_o4 : PhGlobal.Corporate.generalRegime.sched = TaxKernel.Schedule.flat (25 * 100) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ph_ra11534_sec006.md (sha256 644a76e8f30993c3, offset 256), in force: RA 11534 s. 6, NIRC s. 27 (A): 25 %; proviso 20 % for net taxable income <= Five million pesos and assets <= P100 m (asset test = flag 'small'). Fixtures: no flag -> 2500 bp; flag small, profit 5,000,000 -> 2000; flag small, profit 5,000,001 -> 2500: "an income tax rate of twenty-five percent (25%) effective July 1, 2020, is hereby imposed upon the taxable income derived during each taxable year from all sources within and without the Philippines by every corporation, as defined in Section 22(B) of this Code and taxable under this Title as a corporation, organized in, or under the laws of the Philippines. "Provided, That corporations with net t". Reviewed. -/
theorem anchor_PhGlobal_Corporate_rateOf_o4 : PhGlobal.Corporate.rateOf { profit := 3456789 } = 2500 ∧ PhGlobal.Corporate.rateOf { profit := 5000000, flags := ["small"] } = 2000 ∧ PhGlobal.Corporate.rateOf { profit := 5000001, flags := ["small"] } = 2500 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ph_ra11534_sec007.md (sha256 a4aeb28ffdc7b132, offset 3560), in force: RA 11534 s. 7 amending NIRC s. 28 (B) (1): nonresident foreign corporation 25 % of gross income from 1.1.2021 (in force 2026); individuals NIRC s. 25 (B) 25 % (not in this file). All 8 rules 2500 bp: "shall pay a ta.x equal to twenty-five percent (25%) of the gross income received during each taxable year from all sources within the Philippines, such as interests, dividends, rents, royalties". Reviewed. -/
theorem anchor_PhGlobal_Corporate_wht_o4 : PhGlobal.Corporate.wht.rules.map (·.rateBp) = [2500, 2500, 2500, 2500, 2500, 2500, 2500, 2500] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ph_ra11534_sec007.md (sha256 a4aeb28ffdc7b132, offset 4147), in force: RA 11534 s. 7, NIRC s. 28 (B) (5) (b): dividends to a nonresident foreign corporation 15 % subject to the foreign tax credit condition (input flag qualifiedDividendCredit). Fixture: flag -> corporate dividend rule 1500 bp, rest 2500: "Intercorporate Dividends. - A final withholding tax at the rate of fifteen percent (15%)". Reviewed. -/
theorem anchor_PhGlobal_Corporate_whtFor_o4 : (PhGlobal.Corporate.whtFor { flags := ["qualifiedDividendCredit"] }).rules.map (·.rateBp) = [1500, 2500, 2500, 2500, 2500, 2500, 2500, 2500] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ph_ra12066_sec020.md (sha256 4910523f1b9f0425, offset 414), in force: RA 12066 (CREATE MORE, in force 2024) s. 20 amending NIRC s. 296 (A): ITH of four to seven years; model bounds the holiday at years 1-7 with 100 % relief (period granted is an input): "ITH of four (4) to seven (7) years". Reviewed. -/
theorem anchor_PhGlobal_CxeConcepts_params26_o4 : (PhGlobal.CxeConcepts.params26.hol.map (·.sched)) = some [(1, 7, 10000)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ph_ra7160_sec233.md (sha256 1db7f27632ebc9c8, offset 345), in force: RA 7160 (Local Government Code) s. 233 (b): Metro Manila city RPT up to 2 %; s. 235 SEF 1 % (law/ph_ra7160_sec235.md); s. 218 (a) residential land assessment level 20 % (law/ph_ra7160_sec218.md). Model: (2 + 1) % = 300 bp of 20/100 of market value (Metro Manila city at the ceiling; place: Metro Manila cities): "In the case of a city or a municipality within the Metropolitan Manila Area, at the rate not exceeding two percent (2%) of the assessed value". Reviewed. -/
theorem anchor_PhGlobal_Property_prop0_o4 : PhGlobal.Property.prop0.sched = TaxKernel.Schedule.flat ((2 + 1) * 100) ∧ PhGlobal.Property.prop0.ratioNum = 20 ∧ PhGlobal.Property.prop0.ratioDen = 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ph_ra7160_sec135.md (sha256 1ad5d009e755170d, offset 211), in force: RA 7160 s. 135 (province: up to 50 % of 1 % = 0.5 %) and s. 151 (cities may exceed by not more than 50 %, law/ph_ra7160_sec151.md): Metro Manila city ceiling 0.5 % x 1.5 = 0.75 % = 75 bp: "at the rate of not more than fifty percent (50%) of the one percent (1%) of the total consideration". Reviewed. -/
theorem anchor_PhGlobal_Property_duty1_o4 : PhGlobal.Property.duty1.sched = TaxKernel.Schedule.flat (50 * 100 * 150 / 10000) := by decide
