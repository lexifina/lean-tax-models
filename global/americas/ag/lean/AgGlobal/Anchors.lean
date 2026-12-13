import AgGlobal.Consumption
import AgGlobal.Corporate
import AgGlobal.Social
import AgGlobal.Y2026.Model

/-!
# AgGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/revmisc_2023.txt (sha256 dd5982f9689c4fad, offset 2427), in force: ABST Act 2006 s. 8(3)(b),(d) as amended by Revenue (Miscellaneous Provisions) Act No. 13 of 2023 s. 2(a)(b): 17 % (standard and taxable accommodation); in force 2026 (no later amendment found in ag/law, exchange/law/AG or the antigua-and-barbuda-law mirror; 2026 Budget Statement 4.12.2025 changes no rate): "in subsection 3(d), by deleting the figure 15 (fifteen) and substituting the figure 17". Reviewed.b. -/
theorem anchor_AgGlobal_Consumption_vat_o3b : AgGlobal.Consumption.vat.standard = 17 * 100 ∧ AgGlobal.Consumption.vat.reduced = 17 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ita_amd_2008-3.txt (sha256 0ce0bac3d111ebd4, offset 3346), in force: Income Tax Act Cap. 212 s. 5A as amended by Act No. 3 of 2008: companies 25 % from 2008 and subsequent income years; in force 2026 (no later amendment found in ag/law, exchange/law/AG or the antigua-and-barbuda-law mirror; 2026 Budget Statement 4.12.2025 changes no rate): "and for subsequent income years, be charged at the rate of twenty-five percent per dollar of the chargeable income". Reviewed.b. -/
theorem anchor_AgGlobal_Corporate_regime_o3b : AgGlobal.Corporate.regime.sched = TaxKernel.Schedule.flat (25 * 100) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ita_cap212_1992.txt (sha256 d7eb25e7211651af, offset 68905), in force: Income Tax Act Cap. 212 s. 40(1): payments chargeable under s. 5 to a non-resident, 25 cents on every dollar (25 %); interest to a company 25 % (s. 39(1) as substituted by Act No. 4 of 2003, law/ita_amd_2003-4.txt 'rate of twenty-five percentum (25%) in the case of payment as aforesaid to a company'); in force 2026 (no later amendment found in ag/law, exchange/law/AG or the antigua-and-barbuda-law mirror; 2026 Budget Statement 4.12.2025 changes no rate): "deduct therefrom tax at the rate of twenty-five cents on every dollar". Reviewed.b. -/
theorem anchor_AgGlobal_Corporate_wht_o3b : AgGlobal.Corporate.wht.rules.map (·.rateBp) = [25 * 100, 25 * 100, 25 * 100, 25 * 100, 25 * 100] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ss_coll_amend_2016_ocr_codeaudit.txt (sha256 f1bff41e2ab7e720, offset 3897), in force: S.I. 60 of 2016 Schedule 1 row 2025, private: employee 7 %, employer 9 %, total 16 % (reg. 4(1)(b)(ii) 'to a maximum of 16% by 1st January, 2025', law/ss_coll_amend_2016_ocr_o3b.txt); ceiling Schedule 2 '$6,500.00 per month' (same OCR); the Schedule ends at 2025, so 2026 keeps the 2025 row; in force 2026 (no later amendment found in ag/law, exchange/law/AG or the antigua-and-barbuda-law mirror; 2026 Budget Statement 4.12.2025 changes no rate): "2025 16% 0% 15% 7% 9% 16%". Reviewed.b. -/
theorem anchor_AgGlobal_Social_ss_o3b : AgGlobal.Social.ss.sched = TaxKernel.Schedule.flat (9 * 100) ∧ AgGlobal.Social.ss.ceiling = 6500 * 12 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mb_regs_2011.txt (sha256 5d8acae71e3ed287, offset 13441), in force: Medical Benefits Regulations 2011 (S.I. 27 of 2011) reg. 17(1): employer 3½ % = 350 bp (no ceiling printed); in force 2026 (no later amendment found in ag/law, exchange/law/AG or the antigua-and-barbuda-law mirror; 2026 Budget Statement 4.12.2025 changes no rate): "An employer shall pay contributions to the Scheme at the rate of 3½% of the salary or wages of all of his employees who are under the age of 60 years". Reviewed.b. -/
theorem anchor_AgGlobal_Social_mb_o3b : AgGlobal.Social.mb.sched = TaxKernel.Schedule.flat 350 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ubt2016_schedule01_mirror.md (sha256 de2606984731c52c, offset 13269), in force: Unincorporated Business Tax Act 2016 (No. 7 of 2016) s. 3(2) and Schedule I, income year 2017 and subsequent years, sole trader: 0 % to $42,000, 8 % to $186,000, 25 % above (mirror antigua-and-barbuda-law commit 18c6b01d); Act No. 33 of 2019 amends registration only; in force 2026 (no later amendment found in ag/law, exchange/law/AG or the antigua-and-barbuda-law mirror; 2026 Budget Statement 4.12.2025 changes no rate): "$42,001.00 to $186,000.00 8% $186,000.00 and over 25%". Reviewed.b. -/
theorem anchor_AgGlobal_Y2026_ubt_o3b : AgGlobal.Y2026.ubt 42000 = 0 ∧ AgGlobal.Y2026.ubt 186000 = 8 * (186000 - 42000) / 100 ∧ AgGlobal.Y2026.ubt 286000 = 8 * (186000 - 42000) / 100 + 25 * 100000 / 100 := by decide
