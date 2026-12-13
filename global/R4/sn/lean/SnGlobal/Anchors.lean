import SnGlobal.Consumption
import SnGlobal.Corporate
import SnGlobal.Y2026.Consumption

/-!
# SnGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sn_cgi2025_dgid_20261005.txt (sha256 adfaa2b78c603795, offset 100486), in force: Code général des impôts (loi 2012-31), édition DGID mise à jour janvier 2025, art. 40 (Loi 2019-17); the saved PLF 2026 does not amend art. 40 (O4 grep): "Article 40. Tarif de l’Impôt Minimum Forfaitaire L'impôt minimum forfaitaire est dû sur le chiffre d’affaires hors taxes réalisé l'année précédant celle de l'imposition, à raison de 0,5 %. (Loi n° 2019-17 du 20 décembre 2019). En aucun cas, le montant dû ne peut être supérieur à 5.000.000 francs". Reviewed. -/
theorem anchor_SnGlobal_imf_o4 : SnGlobal.imf.bp = 50 ∧ SnGlobal.imf.cap = 5000000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sn_jo7853_loi2025-17.txt (sha256 ba7705f77baf9d8e, offset 71649), in force: Loi n° 2025-17 du 27 septembre 2025 modifiant le CGI, JO n° 7853 du 2.10.2025, arts. 6 (CGI art. 413 a): 65 %, local 40 %) and 7 (CGI art. 434: 100 %); in force from 5.10.2025 (loi 70-14 art. 2), so for all of 2026; the saved PLF 2026 amends neither article (O4 grep): "a) 65% pour les alcools et liquides alcoolisés. Toute- de démocratisation de l'accès aux télécommunications et de stimu- lation du taux de pénétration du mobile, réduisant ainsi la fracture fois, pour les boissons alcoolisées produites localement, numérique qui était une préoccupation majeure au moment de le taux de la taxe est de 40% ». l'adoption de la loi. Art. 7. - Les dispositions de l'articl". Reviewed. -/
theorem anchor_SnGlobal_Y2026_accises26_o4 : ((SnGlobal.Y2026.accises26.filter (fun e => e.good == .cigarettes || e.good == .tobaccoOther)).all (fun e => e.advBp == 100 * 100) && (SnGlobal.Y2026.accises26.filter (fun e => e.imported == some true)).all (fun e => e.advBp == 65 * 100) && (SnGlobal.Y2026.accises26.filter (fun e => e.imported == some false)).all (fun e => e.advBp == 40 * 100) && (SnGlobal.Y2026.accises26.filter (fun e => e.imported == some false)).length == 9 && (SnGlobal.Y2026.accises26.filter (fun e => e.imported == some true)).length == 9) = true := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sn_cgi2025_dgid_20261005.txt (sha256 adfaa2b78c603795, offset 97588), in force: Code général des impôts (loi 2012-31), édition DGID mise à jour janvier 2025 (dgid.sn CGI-2025.pdf via an archived copy 5.10.2026); the saved projet de loi de finances 2026 (law/sn_plf2026.pdf.txt) amends none of the articles cited: art. 36: "Article 36. Le taux de l’impôt sur les sociétés est fixé à 30 % du bénéfice imposable.". Reviewed. -/
theorem anchor_SnGlobal_is : SnGlobal.is.sched = TaxKernel.Schedule.flat (30 * 100) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sn_cgi2025_dgid_20261005.txt (sha256 adfaa2b78c603795, offset 452556), in force: Code général des impôts (loi 2012-31), édition DGID mise à jour janvier 2025 (dgid.sn CGI-2025.pdf via an archived copy 5.10.2026); the saved projet de loi de finances 2026 (law/sn_plf2026.pdf.txt) amends none of the articles cited: art. 369: "Article 369. Le taux de la TVA est fixé à 18%. (Loi n° 2015-06 du 23 mars 2015). Ce taux est réduit à 10%". Reviewed. -/
theorem anchor_SnGlobal_tva : SnGlobal.tva.standard = 18 * 100 ∧ SnGlobal.tva.reduced = 10 * 100 := by decide
