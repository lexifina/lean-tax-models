import StGlobal.Consumption
import StGlobal.Corporate

/-!
# StGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/st_circ_lei10_2009.txt (sha256 84fdfb53125b9cb6, offset 92165), in force: CIRC (Lei 10/2009) art. 81(1), held official copy (Direcção dos Impostos download id 173, R4/fetch/st10/irc2009.pdf); Lei n.º 3/2026 (OGE 2026; mirror @528a2d2e, ARCHIVE_INDEX line) art. 8 amends only DL 6/2016 art. 3(2) among the tax codes (art. 8(7) is a legislative authorisation, no amendment text in the mirror); art. 21: effects from 1 Jan 2026. -> 25 % in force 2026. Conditions: IRC taxpayer, general rate: modelled; art. 81(2) 20 % withholding: separate (whtR).: "1. A taxa geral do IRC é de 25%.". Reviewed. -/
-- provenance: statute (CIRC art. 81(1) 'A taxa geral do IRC é de 25%')
theorem anchor_StGlobal_citR_o6 : StGlobal.citR.sched = TaxKernel.Schedule.flat 2500 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/st_civa_lei13_2019.txt (sha256 096a9d1d988a9c33, offset 24031), in force: CIVA (Lei 13/2019) art. 16(1), held official copy (Direcção dos Impostos download id 180, R4/fetch/st10/iva2019.pdf); Lei n.º 3/2026 (OGE 2026; mirror @528a2d2e, ARCHIVE_INDEX line) art. 8 amends only DL 6/2016 art. 3(2) among the tax codes (art. 8(7) is a legislative authorisation, no amendment text in the mirror); art. 21: effects from 1 Jan 2026. -> 15 % in force 2026. Conditions: standard rate: modelled; art. 17 exemptions: modelled by category (financial, insurance, rent); art. 16(2) Anexo I regime: not modelled.: "1. A taxa do imposto é de 15%.". Reviewed. -/
-- provenance: statute (CIVA art. 16(1) 'A taxa do imposto é de 15%')
theorem anchor_StGlobal_vatX_o6 : StGlobal.vatX.standard = 1500 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/st_oge2026_lei3_2026_art8.md (sha256 45a42ebcfbe38b79, offset 8651), in force: Lei n.º 3/2026 (OGE 2026) art. 8(10), rewriting DL 6/2016 art. 3(2); art. 21: effects from 1 Jan 2026 (mirror @528a2d2e). 2/1000 = 20 bp, floor 2.400. Conditions: IRC taxpayer: modelled; turnover: input.: "IRC a pagar é de 2/1000 sobre o volume de negócios, com limite mínimo de Dbs. 2.400,00". Reviewed. -/
-- provenance: statute (Lei 3/2026 art. 8(10) '2/1000 sobre o volume de negócios, com limite mínimo de Dbs. 2.400,00')
theorem anchor_StGlobal_minT2026_o6 : StGlobal.minT2026.bp = 20 ∧ StGlobal.minT2026.floor = 2400 ∧ StGlobal.minT2026.fixed = 0 := by decide
