import MtGlobal.Consumption
import MtGlobal.Corporate
import MtGlobal.Y2026.Req58Childcare14n
import MtGlobal.Y2026.Req76Rental20

/-!
# MtGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x100, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cap123.txt (sha256 4ab01721e228a68e, offset 245936), in force: Income Tax Act (Cap. 123) art. 14 (1) (n), legislation.mt consolidated PDF fetched 21.11.2026: "up to a maximum of nine hundred and thirty- five Euro (€935) per child;". Reviewed. -/
theorem anchor_MtGlobal_Y2026_Req58Childcare14n_capEur : MtGlobal.Y2026.Req58Childcare14n.capEur = 935 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cap123.txt (sha256 4ab01721e228a68e, offset 347678), in force: Income Tax Act (Cap. 123) art. 31D (2), legislation.mt consolidated PDF fetched 21.11.2026: "be at the rate of fifteen cents (0.15) on every euro of the XV. 2016.19.; gross rental income received.". Reviewed. -/
theorem anchor_MtGlobal_Y2026_Req76Rental20_art31DRatePct : MtGlobal.Y2026.Req76Rental20.art31DRatePct = 15 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ita56_gl_20260310.txt (sha256 55a479281a0b1d58, offset 20110), in force: Income Tax Act (Cap. 123) art. 56(6), state in force from 2026-03-10 (malta-law@a4483712, legislation.mt): "(6) The tax shall be charged at the rate of thirty-five cents (0.35) on every euro of the chargeable income of every - (a) company;". Reviewed. -/
theorem anchor_A11_MtGlobal_Corporate_cit : MtGlobal.Corporate.cit.sched = TaxKernel.Schedule.flat (35 * 100) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/vat19_gl_20210701.txt (sha256 0b27d238e688f841, offset 19), in force: VAT Act (Cap. 406) art. 19(1), current consolidated text (malta-law@68ab638e, base consolidation, legislation.mt https://legislation.mt/eli/cap/406/eng; no change recorded up to 6 Oct 2026): 'eighteen per cent'; reduced rates (Eighth Schedule) not checked: "(1) The tax chargeable on every taxable supply, other than a supply referred to in sub-article (2), shall be at the rate of eighteen per cent of the taxable value of the supply.". Reviewed. -/
theorem anchor_A11_MtGlobal_Consumption_vat_standard : MtGlobal.Consumption.vat.standard = 18 * 100 := by decide
