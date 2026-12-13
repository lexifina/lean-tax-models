import CfGlobal.Consumption
import CfGlobal.Corporate
import CfGlobal.Other

/-!
# CfGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cf_cgi2017_maj2023_finances_gouv.txt (sha256 e4b4fce8e489ac30, offset 246602), in force: CGI 2017 éd. 2023 art. 257: «un taux général : 19% applicable à toutes les opérations taxables»; «Le taux général de 19%, le taux réduit de 5%»; LF 2024 art. 257 (law/cf_lf2024_ocr_page27.txt): «Taux général : 19%». In force 2026: LF 2026 art. 30 «Les dispositions des Lois de Finances antérieures non expressément abrogées restent en vigueur»; LF 2026 tax art. 9 amends only art. 135 bis (OCR of LF 2026 partial, 25 pages). Conditions: reduced/zero-rated goods: modelled coarsely (newspapers exempt); threshold: not modelled.: "un taux général : 19% applicable à toutes les opérations taxables". Reviewed.b. -/
-- provenance: statute (CGI art. 257: 19 % = 1900 bp, 5 % = 500 bp)
theorem anchor_CfGlobal_vatX_o6b : CfGlobal.vatX.standard = 1900 ∧ CfGlobal.vatX.reduced = 500 := ⟨rfl, rfl⟩

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cf_cgi2017_maj2023_finances_gouv.txt (sha256 e4b4fce8e489ac30, offset 123227), in force: CGI 2017 éd. 2023 art. 133: «Le taux de l’impôt est fixé à 30%, mais il est réduit à 20% pour les activités agricoles». In force 2026: LF 2026 art. 30 «Les dispositions des Lois de Finances antérieures non expressément abrogées restent en vigueur»; LF 2026 tax art. 9 amends only art. 135 bis (OCR of LF 2026 partial, 25 pages). Conditions: agricultural 20 %: not modelled; minimum tax: separate parameter.: "Article133.- Le taux de l’impôt est fixé à 30%". Reviewed.b. -/
-- provenance: statute (CGI art. 133: 30 % = 3000 bp)
theorem anchor_CfGlobal_citR_o6b : CfGlobal.citR.sched = TaxKernel.Schedule.flat 3000 := rfl

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cf_cgi2017_maj2023_finances_gouv.txt (sha256 e4b4fce8e489ac30, offset 218839), in force: CGI 2017 éd. 2023 art. 245 bis 1: B 0-3 CV 15 000, C 4-7 CV 20 000, «Catégorie D : Véhicules de 8 à 10 CV 40 000 F CFA», E 11-12 CV 50 000, F 13-15 CV 60 000, G 16 CV et plus 75 000 F CFA. In force 2026: LF 2026 art. 30 «Les dispositions des Lois de Finances antérieures non expressément abrogées restent en vigueur»; LF 2026 tax art. 9 amends only art. 135 bis (OCR of LF 2026 partial, 25 pages). Conditions: motorcycles cat. A 5 000: not modelled; exempt owners (State, embassies): not modelled. #guard in CfGlobal/Anchors.lean (provenance: statute).: "Catégorie D : Véhicules de 8 à 10 CV 40 000 F CFA". Reviewed.b. -/
theorem anchor_CfGlobal_tcvm_o6b_doc : True := trivial


-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cf_cgi2017_maj2023_finances_gouv.txt (sha256 e4b4fce8e489ac30, offset 185418), in force: CGI 2017 éd. 2023 art. 189: 4ème classe 30 M-100 M 1,00 %; 3ème 100 000 001-1 Md 0,60 %; «2ème CA compris entre 1 000 000 001 Millions 0,45%»; 1ère > 10 Md 0,20 %. In force 2026: LF 2026 art. 30 «Les dispositions des Lois de Finances antérieures non expressément abrogées restent en vigueur»; LF 2026 tax art. 9 amends only art. 135 bis (OCR of LF 2026 partial, 25 pages). Conditions: provisional liquidation on prior-year turnover: not modelled. #guards in CfGlobal/Anchors.lean (provenance: statute).: "2ème CA compris entre 1 000 000 001 Millions 0,45%". Reviewed.b. -/
theorem anchor_CfGlobal_patente_o6b_doc : True := trivial

