import UgGlobal.Y2026.Consumption
import UgGlobal.Y2026.Pit

/-!
# UgGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ug_ura_tax_amendments_fy2026_27.txt (sha256 16fb372fcac596ae, offset 10722), in force: Income Tax (Amendment) Act 2026, amendment of ITA Schedule 4 Part 1 (resident individuals), from 1 July 2026 (year of income 2026/27), as printed in the URA booklet Tax Amendments FY 2026/27 (official URA publication); commencement confirmed by the URA notice of 23.9.2026 (law/ug_ura_notice_effective_date_2026.html) and the URA PAYE notice (monthly 335,000 / 410,000 / 485,000 / 10,000,000): "Part 1 - The Income tax rates applicable to resident individuals; Chargeable Income Rate of tax Not exceeding Ushs. 4,020,000 Nil Exceeding Ushs. 4,020,000 but not 20% of the amount by which chargeable exceeding Ushs. 4,920,000 income exceeds Ushs. 4,020,000 Exceeding Ushs. 4,920,000 but not Ushs. 180,000 plus 25% of the amount by exceeding Ushs. 5,820,000 which chargeable income exceeds Ushs. 4,9". Reviewed. -/
theorem anchor_UgGlobal_Y2026_Pit_sched27 : UgGlobal.Y2026.Pit.sched27 = TaxKernel.Schedule.ofList [(0, 0), (4020000, 2000), (4920000, 2500), (5820000, 3000), (120000000, 3000 + 1000)] ∧ UgGlobal.Y2026.Pit.sched27.tax TaxKernel.Rule.unitDown 4920000 = 180000 ∧ UgGlobal.Y2026.Pit.sched27.tax TaxKernel.Rule.unitDown 5820000 = 405000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ug_ura_tax_amendments_fy2026_27.txt (sha256 16fb372fcac596ae, offset 12124), in force: Excise Duty (Amendment) Act 2026, amendment of the Second Schedule, from 1 July 2026, as printed in the URA booklet Tax Amendments FY 2026/27: spirits 80 % or Ushs 3,500 per litre, motor spirit Ushs 1750 per litre, gas oil Ushs 1430 per litre: "Any other un- denatured spirits 80% or Ushs. To discourage the 3,500 per litre, importation of relatively (ii) that are imported, of alcoholic whichever is higher cheap spirits that strength by volume of less than 80% compete with locally produced alternatives thus support domestic manufacturers and enhance revenue mobilization. To promote the utilization of locally sourced raw materials. 2. Cemen". Reviewed. -/
theorem anchor_UgGlobal_Y2026_accises26 : UgGlobal.Y2026.accises26.map (fun e => (e.perUnitNum, e.perUnitDen, e.minNum, e.advBp)) = [(0, 1, 3500, 8000), (1750 * 1000, 1000, 0, 0), (1430 * 1000, 1000, 0, 0)] := by decide
