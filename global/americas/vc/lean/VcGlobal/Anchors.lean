import VcGlobal.Consumption
import VcGlobal.Y2026.Social

/-!
# VcGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/nis_employers_guide.txt (sha256 2b098c42e3527767, offset 2448), in force: NIS St Vincent and the Grenadines, Employers guide (nissvg.org/employers-guide, fetched 21.11.2026): total 14 %, employee 6.5 %, employer 7.5 %, insurable earnings up to $62, 400.00 a year (.txt derived): "Currently, the total rate of contribution is 14% of insurable earnings. Of this total rate, the employee pays 6.5% and the employer pays 7.5%. Insurable earnings will correspond to all earnings up to $62, 400.00 per year or $5,200 per month or $1,200 per week.". Reviewed. -/
theorem anchor_VcGlobal_Y2026_Social_nis26 : VcGlobal.Y2026.Social.nis26.sched = TaxKernel.Schedule.flat (75 * 10) ∧ VcGlobal.Y2026.Social.nis26.ceiling = 62400 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ird_taxes_live_20261211.html (sha256 de36743e4f7d5cae, offset 21183), in force: IRD St Vincent and the Grenadines 'Taxes' page, live copy fetched 11.12.2026 from the laptop (same bytes as an archived copy 25.4.2025 copy): VAT standard 16 %, accommodation 11 %: "<h3>What is the current rate?</h3> <ul> <li>Standard Rated - 16%</li> <li>Accommodation (Rooms) - 11%</li>". Reviewed. -/
theorem anchor_VcGlobal_Consumption_vat : VcGlobal.Consumption.vat.standard = 16 * 100 ∧ VcGlobal.Consumption.vat.reduced = 11 * 100 := by decide
