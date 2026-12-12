import GyGlobal.Consumption
import GyGlobal.Corporate

/-!
# GyGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/gra_how_to_calculate_vat.txt (sha256 e4fd0a386aebbe1d, offset 5739), in force: Guyana Revenue Authority, VAT rates and calculations page (gra.gov.gy, live 21.11.2026; VAT Act Cap. 81:05 s. 17 rate): 14 %: "Value Added Tax (VAT) is a 14% tax on all local or imported goods and services, except if those goods or services are Exempt". Reviewed. -/
theorem anchor_GyGlobal_Consumption_vat : GyGlobal.Consumption.vat.standard = 14 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/corporation_tax_amendment_act_10of2019.ocr.txt (sha256 650477f9c5d870b6, offset 1279), in force: Corporation Tax Act Cap. 81:03 s. 10 (1) (c) as amended by Act 5 of 2017 (30 -> 27.5 %) and Act 10 of 2019 (27.5 -> 25 %, parliament.gov.gy, OCR text); no later amendment of s. 10 (1) (c) in law/ (Act 3 of 2020 does not touch s. 10): "in paragraph (c), by the substitution for the words “twenty-seven and one half per cent”, of the words “twenty-five percent”". Reviewed. -/
theorem anchor_GyGlobal_Corporate_gyCorp : GyGlobal.Corporate.gyCorp.general.regime.sched = TaxKernel.Schedule.flat (25 * 100) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/corporation_tax_act_cap81-03_mola.txt (sha256 c2dd12e62325a548, offset 15306), in force: Corporation Tax Act Cap. 81:03 (L.R.O. 1/2012, MOLA) s. 10 (1) (a) telephone company 45 %, (b) commercial company 40 % (Acts 5 of 2017 and 10 of 2019 amend only para (c) and add (d)): "(a) forty-five per cent of the chargeable profits of a telephone company; (b) forty per cent of the chargeable profits of a commercial company, other than a telephone company;". Reviewed. -/
theorem anchor_GyGlobal_Corporate_gyCorp_sectors : (GyGlobal.Corporate.gyCorp.bySector.map (·.rule.regime.sched)) = [TaxKernel.Schedule.flat (45 * 100), TaxKernel.Schedule.flat (40 * 100)] := by decide
