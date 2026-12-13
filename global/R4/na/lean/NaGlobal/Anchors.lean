import NaGlobal.Consumption
import NaGlobal.PropertyDuties

/-!
# NaGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/namiblii_vat_2023-01-01_wayback20241110.txt (sha256 6113bcfb9a51f061, offset 80155), in force: Value-Added Tax Act 10 of 2022 (NamibLII consolidation as at 1.1.2023, via an archived copy 10.11.2024) s. 6 (1): 15 %; no later rate change is in the record: "(b) on every import of goods or import of services , other than an exempt import , calculated at the rate of 15 per cent on the value of the supply or import .". Reviewed. -/
theorem anchor_NaGlobal_vatX : NaGlobal.vatX.standard = 15 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/na_tda14-1993_s2_lacmirror_20261212.md (sha256 eb28c643a3522e06, offset 605), in force: Transfer Duty Act 14 of 1993 s. 2(1) as substituted by Transfer Duty Amendment Act 6 of 2024 (in force 1 October 2024; text from the law mirror namibia-law, saved 2026-12-12); applies to the 2026 key through PropertyDuties.dated: s. 2(1)(a) natural-person bands: "(i) does not exceed N$1 100 000, nil per cent; (ii) exceeds N$1 100 000 but does not exceed N$1 580 000, one per cent of such amount of the said value or the said amount, as the case may be, as exceeds N$1 100 000; (iii) exceeds N$1 580 000 but does not exceed N$3 150 000, N$4 800 plus five per cent of so much of the said value or the said amount, as the case may be, as exceeds N$1 580 000; (iv) e". Reviewed. -/
theorem anchor_NaGlobal_PropertyDuties_ordinaryDuty_o8 : NaGlobal.PropertyDuties.ordinaryDuty 1100000 = 0 ∧ NaGlobal.PropertyDuties.ordinaryDuty 1580000 = 4800 ∧ NaGlobal.PropertyDuties.ordinaryDuty 3150000 = 83300 ∧ NaGlobal.PropertyDuties.ordinaryDuty 12100000 = 799300 ∧ NaGlobal.PropertyDuties.ordinaryDuty 13100000 = 909300 ∧ NaGlobal.PropertyDuties.ordinaryDuty 2345678 = 43083 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/na_tda14-1993_s2_lacmirror_20261212.md (sha256 eb28c643a3522e06, offset 2016), in force: Transfer Duty Act 14 of 1993 s. 2(1) as substituted by Transfer Duty Amendment Act 6 of 2024 (in force 1 October 2024; text from the law mirror namibia-law, saved 2026-12-12); applies to the 2026 key through PropertyDuties.dated: s. 2(1)(b) agricultural land with Agribank s. 5(c) advance: "(i) does not exceed N$1 500 000, nil per cent; (ii) exceeds N$1 500 000 but does not exceed N$2 500 000, one per cent of so much of the value of the agricultural land as exceeds N$1 500 000; and (iii) exceeds N$2 500 000, N$10 000 plus three per cent of so much of the value of the agricultural land as exceeds N$2 500 000;". Reviewed. -/
theorem anchor_NaGlobal_PropertyDuties_agriculturalDuty_o8 : NaGlobal.PropertyDuties.agriculturalDuty 1500000 = 0 ∧ NaGlobal.PropertyDuties.agriculturalDuty 2500000 = 10000 ∧ NaGlobal.PropertyDuties.agriculturalDuty 3500000 = 40000 ∧ NaGlobal.PropertyDuties.agriculturalDuty 1987654 = 4876 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/na_sda15-1993_sch1_lacmirror_20261212.md (sha256 8b6f2ebdc451fc6c, offset 35580), in force: Stamp Duties Act 15 of 1993 Schedule 1 item 16 as amended by Act 7 of 2024 (GN 279/2024; text from the law mirror namibia-law, saved 2026-12-12); 2026 key through PropertyDuties.dated: "(1) where the value or consideration does not exceed N$1 100 000: Exempt (2) where the value or consideration exceeds N$1 100 000 for every N$1 000 or part thereof of the value or consideration that exceeds N$1 100 000: N$10 A person (including a trust) other than a natural person - On the value or consideration for every N$1 000 or part thereof: N$12". Reviewed. -/
theorem anchor_NaGlobal_PropertyDuties_deedDuty_o8 : NaGlobal.PropertyDuties.deedDuty true 1100000 = 0 ∧ NaGlobal.PropertyDuties.deedDuty true 1100001 = 10 ∧ NaGlobal.PropertyDuties.deedDuty true 2345678 = 12460 ∧ NaGlobal.PropertyDuties.deedDuty false 1000 = 12 ∧ NaGlobal.PropertyDuties.deedDuty false 1001 = 24 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/na_tda14-1993_s2_lacmirror_20261212.md (sha256 eb28c643a3522e06, offset 2343), in force: Transfer Duty Act 14 of 1993 s. 2(1)(c) (Act 6/2013; unchanged by Act 6/2024), in force 2026: "(c) 12 per cent of the said value or the said amount, as the case may be, if the person by whom the property is acquired". Reviewed. -/
theorem anchor_NaGlobal_PropertyDuties_otherPersonRatePct_o8 : NaGlobal.PropertyDuties.otherPersonRatePct = 12 := by decide
