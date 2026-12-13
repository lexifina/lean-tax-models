import GdGlobal.Consumption
import GdGlobal.Corporate
import GdGlobal.Social
import GdGlobal.Y2026.Model
import GdGlobal.Y2026.Pit.Basic
import GdGlobal.Y2026.Social

/-!
# GdGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/vat_cap333a.txt (sha256 1cb9df59b3f02826, offset 38557), in force: Value Added Tax Act, Cap. 333A (Act 23 of 2009 as amended), s. 4 (3) (e) standard rate fifteen per cent, laws.gov.gd official PDF fetched 21.11.2026: "special rate is specified in another Act or in the Regulations, that rate; (e) in any other case, fifteen per cent.". Reviewed. -/
theorem anchor_GdGlobal_Consumption_vat : GdGlobal.Consumption.vat.standard = 15 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/gd_sro_2014_001.txt (sha256 7f1f16b9c4034340, offset 1665), in force: Income Tax Act Cap. 149 First Schedule as substituted by S.R.O. 1/2014 (band $24,000); rates 10 % (S.R.O. 2/2017: 'substituting therefor the figure "10%"') and 28 % (S.R.O. 25/2018: 'substituting therefor the figure "28%"'), in force from 1 Jan 2019, no later amendment found in the grenada-law mirror for 2026: "The first $24,000.00 or less of chargeable income". Reviewed.C. -/
theorem anchor_GdTax26_sched : GdTax26.sched = TaxKernel.Schedule.ofList [(0, 10 * 100), (24000, 28 * 100)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/gd_sro_2014_001.txt (sha256 7f1f16b9c4034340, offset 801), in force: Income Tax Act Cap. 149 s. 29 personal allowance as amended by S.R.O. 1/2014, in force 2014 onwards, unchanged in 2026 (no later amendment in mirror): "substituting therefor “thirty six thousand dollars.”". Reviewed.C. -/
theorem anchor_GdTax26_allowance : GdTax26.allowance = 36000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/gd_sro_2023_043_ni_collection_amendment.md (sha256 0ad25cbeb9610d8b, offset 2380), in force: NI (Collection of Contributions) Regs Cap. 205 Sched. Part I employee rate from 1 Jan 2026, 6.25 %, monthly maximum $5,200 (Part III), S.R.O. 43/2023; 6.25 % x 5200 = 325; 6.25 % x 1000 = 62.5 -> 62 (round down): "January 1, 2026 6.25%". Reviewed.C. -/
theorem anchor_GdTax26_niMonth : GdTax26.niMonth 5200 = 325 ∧ GdTax26.niMonth 100000 = 325 ∧ GdTax26.niMonth 1000 = 62 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/gd_cap205_2010rev.txt (sha256 df336a6541a7bb70, offset 175821), in force: NI (Collection of Contributions) Regs Cap. 205 Schedule (under-16 / over-60 employer rate), latest row from 1 Jan 2014; not changed by S.R.O. 38/2019 or 43/2023 (which amend the Part I main rates): "January 1, 2014 1% of employees earnings up to a maximum of $1160 per week or $5000 per month". Reviewed.C. -/
theorem anchor_GdGlobal_Social_niOuterAge : GdGlobal.Social.niOuterAge.sched = TaxKernel.Schedule.flat (1 * 100) ∧ GdGlobal.Social.niOuterAge.ceiling = 5000 * 12 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/gd_sro_2018_025_income_tax_amendment_order.md (sha256 408027a7076d1e12, offset 729), in force: Income Tax Act Cap. 149 Fifth Schedule company rate 28 % from 1 Jan 2019 (S.R.O. 25/2018); no later change in mirror for 2026: "substituting therefor the figure "28%"". Reviewed.C. -/
theorem anchor_GdGlobal_Corporate_regime : GdGlobal.Corporate.regime.sched = TaxKernel.Schedule.flat (28 * 100) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/gd_cap149_2016.txt (sha256 f169cc3c934cd23f, offset 211411), in force: Income Tax Act Cap. 149 s. 50(1), Third Schedule para. 3 (unchanged; para. 1(1) list substituted by Act 27/2015 s. 18): fifteen per cent on interest, royalty, rental; dividend not in the para. 1(1) list (0): "tax shall be deducted from the actual amount paid at the rate of fifteen per cent of every dollar of such payment". Reviewed.C. -/
theorem anchor_GdGlobal_Corporate_wht : GdGlobal.Corporate.wht.rules.map (·.rateBp) = [15 * 100, 15 * 100, 15 * 100, 0] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/gd_cap149_2016.txt (sha256 f169cc3c934cd23f, offset 211411), in force: Income Tax Act Cap. 149 Third Schedule para. 1(1)(d) as substituted by Act 27/2015 s. 18, para. 3 (2010 rev. ed.): technical assistance fees fifteen per cent: "tax shall be deducted from the actual amount paid at the rate of fifteen per cent of every dollar of such payment". Reviewed.C. -/
theorem anchor_GdGlobal_Corporate_technicalFeeDomesticWht : GdGlobal.Corporate.technicalFeeDomesticWht.rules.map (·.rateBp) = [15 * 100] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/gd_cap257b.txt (sha256 9145f16733938207, offset 12709), in force: Property Tax Act Cap. 257B s. 14 deduction $100,000 (owner-occupied); rates residential land 0.2 %, building 0.3 % from Property Tax Order S.R.O. 31/2013 ('Residential 0.2 0.3'); 0.2 % x 1000 = 2; 0.3 % x 1000 = 3; 0.3 % x (123457 - 100000) = 70.37 -> 70: "a sum of one hundred thousand dollars shall be allowed as a deduction from the taxable value of the building". Reviewed.C. -/
theorem anchor_GdGlobal_Y2026_gdPropertyTax : GdGlobal.Y2026.gdPropertyTax 1000 0 false = 2 ∧ GdGlobal.Y2026.gdPropertyTax 0 1000 false = 3 ∧ GdGlobal.Y2026.gdPropertyTax 0 123457 true = 70 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/gd_cap257c.txt (sha256 ce6aa30b89d22c65, offset 5767), in force: Property Transfer Tax Act Cap. 257C s. 5(1)(d) ten per cent, s. 5(3) 'tax shall only be payable on the value exceeding twenty thousand dollars'; 10 % x (123457 - 20000) = 10345.7 -> 10345; 10 % x 1 = 0.1 -> 0: "such a purchaser shall pay ten per cent of the market value of such property". Reviewed.C. -/
theorem anchor_GdGlobal_Y2026_gdNonCitizenTransferTax : GdGlobal.Y2026.gdNonCitizenTransferTax 123457 = 10345 ∧ GdGlobal.Y2026.gdNonCitizenTransferTax 20001 = 0 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/gd_sro_2023_043_ni_collection_amendment.md (sha256 0ad25cbeb9610d8b, offset 1334), in force: NI (Collection of Contributions) Regs Cap. 205 Sched. Part I employer rate 7.25 % from 1 Jan 2026 (S.R.O. 43/2023), maximum $5,200 a month (Part III): "January 1, 2026 7.25%". Reviewed.C. -/
theorem anchor_GdGlobal_Y2026_Social_ni26 : GdGlobal.Y2026.Social.ni26.sched = TaxKernel.Schedule.flat 725 ∧ GdGlobal.Y2026.Social.ni26.ceiling = 5200 * 12 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/vat_cap333a.txt (sha256 1cb9df59b3f02826, offset 38215), in force: Value Added Tax Act Cap. 333A s. 4(3)(b) hotel accommodation ten per cent, laws.gov.gd official PDF: "the supplier chooses not to treat the supply as exempt under item 6 or 7 of paragraph (1) of that Schedule, ten per cent;". Reviewed.C. -/
theorem anchor_GdGlobal_Consumption_vat_reduced : GdGlobal.Consumption.vat.reduced = 10 * 100 := by decide
