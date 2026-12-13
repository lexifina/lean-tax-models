import BsGlobal.Consumption
import BsGlobal.Y2026.Model

/-!
# BsGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/vat_amend_act_2025.txt (sha256 12c0b0030c817fe4, offset 5645), in force: 2025-04-01 (VAT (Amendment) Act, 2025 s. 3 substituting s. 6; in force for 2026): "(b) a reduced rate of five percent on the value of such taxable supplies and taxable importations for the time being specified in the Fourth Schedule if sold unprepared in a food store and subject to such conditions and restrictions as may be prescribed in regulations and VAT Rules; and (c) a standard rate of ten per cent on the value of any taxable supply and taxable importation that is not zero ". Reviewed. -/
-- provenance: statute (VAT Act s. 6 as substituted by VAT (Amendment) Act 2025 s. 3: (b) 'reduced rate of five percent' Fourth Schedule unprepared food; (c) 'standard rate of ten per cent'; basis points 1000/500)
theorem anchor_bs_vat_o5 : BsGlobal.Consumption.vat.standard = 1000 ∧ BsGlobal.Consumption.vat.reduced = 500 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/vat_act_reprint_2024-11.raw.txt (sha256 8987cdcd5141e858, offset 667850), in force: Value Added Tax Act (reprint, Official Gazette 4.11.2024; Acts No. 3 and No. 45 of 2025 leave items (2), (3), (3A) unchanged) Third Schedule: Bahamian 2.5 / 4 / 6 / 8 / 9 / 10 %, first home of a citizen 4 % from $300,000 to $500,000 (zero up to $300,000, First Schedule), foreign person 10 %: "(2) Subject to item (3), every deed of conveyance, assignment or transfer of real property to a Bahamian individual or a Bahamian company that is used solely by the owner for holding real property and does not conduct business292 (a) 2.5% where the value does not exceed $100,000; (b) 4% where the value exceeds $100,000 but does not exceed $300,000; (c) 6% where the value exceeds $300,000 but does ". Reviewed. -/
theorem anchor_BsGlobal_Y2026_bsConveyanceVat : BsGlobal.Y2026.bsConveyanceVat 100000 true false = 25 * 100000 / 1000 ∧ BsGlobal.Y2026.bsConveyanceVat 300000 true false = 4 * 300000 / 100 ∧ BsGlobal.Y2026.bsConveyanceVat 500000 true false = 6 * 500000 / 100 ∧ BsGlobal.Y2026.bsConveyanceVat 700000 true false = 8 * 700000 / 100 ∧ BsGlobal.Y2026.bsConveyanceVat 1000000 true false = 9 * 1000000 / 100 ∧ BsGlobal.Y2026.bsConveyanceVat 2000000 true false = 10 * 2000000 / 100 ∧ BsGlobal.Y2026.bsConveyanceVat 300000 true true = 0 ∧ BsGlobal.Y2026.bsConveyanceVat 400000 true true = 4 * 400000 / 100 ∧ BsGlobal.Y2026.bsConveyanceVat 400000 false false = 10 * 400000 / 100 := by decide
