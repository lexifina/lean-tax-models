import SgGlobal.Consumption
import SgGlobal.Y2026.Pit.Basic

/-!
# SgGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/gsta_valid20250701.txt (sha256 e2b0b13f42c3b3ae, offset 72334), in force: Goods and Services Tax Act 1993 (2020 Rev. Ed.) s. 16 (3) (cb) as inserted by Act 35 of 2022: 9 % from 1 January 2024 (SSO informal consolidation, version in force from 1.7.2025; no later rate change held): "(cb) 9% from and including 1 January 2024". Reviewed. -/
theorem anchor_SgGlobal_Consumption_vat : SgGlobal.Consumption.vat.standard = 9 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cpf_marates2026_20261211.txt (sha256 07592401b0df600c, offset 1), in force: Central Provident Fund Board, Table 1: MediSave Contribution Rates for SEPs (Non-Pensioners), applicable for 2026 (cpf.gov.sg MARates2026.pdf): above 6,000 to 12,000 4.00 / 4.50 / 5.00 / 5.25 %; 12,000-18,000 phased in by 480 + 0.16 (NTI - 12000) etc.; above 18,000 8 / 9 / 10 / 10.5 % (maximum 7,680 / 8,640 / 9,600 / 10,080); seven points: "Table 1: MediSave Contribution Rates for SEPs (Non-Pensioners) – Applicable for 2026 Age as at 1 January Net Trade Income 35 to below 45 45 to below 50 Below 35 Years 50 Years and above Years Years Above $6,000 to 4.00% 4.50% 5.00% 5.25% $12,000 Above $12,000 Phased in** from Phased in** from Phased in** from Phased in** from to $18,000 4.00% to 8.00% 4.50% to 9.00% 5.00% to 10.00% 5.25% to 10.50%". Reviewed. -/
theorem anchor_SgTax26_medisave26 : SgTax26.medisave26 30 10000 = 4 * 10000 / 100 ∧ SgTax26.medisave26 30 15000 = 480 + 16 * (15000 - 12000) / 100 ∧ SgTax26.medisave26 40 15000 = 540 + 18 * (15000 - 12000) / 100 ∧ SgTax26.medisave26 40 20000 = 9 * 20000 / 100 ∧ SgTax26.medisave26 30 100000 = 7680 ∧ SgTax26.medisave26 55 100000 = 10080 ∧ SgTax26.medisave26 46 6000 = 0 := by decide
