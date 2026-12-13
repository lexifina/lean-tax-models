import TdGlobal.Corporate
import TdGlobal.RetailRegime
import TdGlobal.TrainingCredit
import TdGlobal.Y2026.Model

/-!
# TdGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/td_lf2026_loi008-an-senat-2025_20261127_ocr_eng.txt (sha256 1dff00179e4a6fc1, offset 48473), in force: Loi n° 008/AN/SENAT/2025 portant loi de finances pour 2026 (Tchad; scanned PDF from exchange/law/TD, OCR by A25 with tesseract -l eng, both in law/ + ARCHIVE_INDEX; the snippet keeps the OCR spelling), art. 10, CGI art. 82 (nouveau): IRCM 15 % (A25 law fix: the 2026 key had 18 %): "Art 82 (nouveau) : I. Les revenus des capitaux mobiliers entrant dans les provisions des articles 74 & 78 donnent lieu 4 I'application d'une retenue 4 la source au taux 15%. (Le reste sans changement)". Reviewed. -/
theorem anchor_TdGlobal_Y2026_ircm26_a25 : ((TdGlobal.Y2026.ircm26.run [] TdGlobal.ircmT []).map (·.due)) = [1000000 * 15 / 100] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/td_lf2026_loi008-an-senat-2025_20261127_ocr_eng.txt (sha256 1dff00179e4a6fc1, offset 49129), in force: Loi n° 008/AN/SENAT/2025 portant loi de finances pour 2026 (Tchad; scanned PDF from exchange/law/TD, OCR by A25 with tesseract -l eng, both in law/ + ARCHIVE_INDEX; the snippet keeps the OCR spelling), art. 11, CGI art. 84 (nouveau): 15 % (and art. 14, art. 118 (nouveau) 15 %): "Article 84 (nouveau) - Sous réserve des conventions internationales, les revenus des créances, dépéts et cautionnement, lorsqu’ils bénéficient 4 des personnes physiques ou morales qui n’ont pas leur domicile réel ou leur si¢ge au Tchad, sont assujettis 4 un prélévement libératoire de 15%". Reviewed. -/
theorem anchor_TdGlobal_Y2026_intWht26_a25 : ((TdGlobal.Y2026.intWht26.run [] TdGlobal.intWhtT []).map (·.due)) = [1000000 * 15 / 100] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/td_lf2026_loi008-an-senat-2025_20261127_ocr_eng.txt (sha256 1dff00179e4a6fc1, offset 49843), in force: Loi n° 008/AN/SENAT/2025 portant loi de finances pour 2026 (Tchad; scanned PDF from exchange/law/TD, OCR by A25 with tesseract -l eng, both in law/ + ARCHIVE_INDEX; the snippet keeps the OCR spelling), art. 12, CGI art. 90 (nouveau): plus-values 15 %: "Article 90 (nouveau) : Les plus-values sont soumises 4 une retenue a la source au taux de 15%". Reviewed. -/
theorem anchor_TdGlobal_Y2026_pv26_a25 : ((TdGlobal.Y2026.pv26.run [] TdGlobal.pvT []).map (·.due)) = [(5000000 - 3000000) * 15 / 100] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/td_lf2026_loi008-an-senat-2025_20261127_ocr_eng.txt (sha256 1dff00179e4a6fc1, offset 155691), in force: Loi n° 008/AN/SENAT/2025 portant loi de finances pour 2026 (Tchad), in force 1 January 2026; OCR text in law/ (A25), art. 47 II: CIFP 30 %: "Ce crédit d'impét est égal 4 30% du cout de la formation". Reviewed. -/
theorem anchor_TdGlobal_TrainingCredit_cifpRate_o4 : TdGlobal.TrainingCredit.cifpRate = 30 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/td_lf2026_loi008-an-senat-2025_20261127_ocr_eng.txt (sha256 1dff00179e4a6fc1, offset 155854), in force: Loi n° 008/AN/SENAT/2025 portant loi de finances pour 2026 (Tchad), in force 1 January 2026; OCR text in law/ (A25), art. 47 III: CIFP 35 % for female staff promoted after training: "Cemontant est porté 35% du cout de la formation si cette formation bénéficie au personnel féminin". Reviewed. -/
theorem anchor_TdGlobal_TrainingCredit_cifpRateWomen_o4 : TdGlobal.TrainingCredit.cifpRateWomen = 35 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/td_lf2026_loi008-an-senat-2025_20261127_ocr_eng.txt (sha256 1dff00179e4a6fc1, offset 93124), in force: Loi n° 008/AN/SENAT/2025 portant loi de finances pour 2026 (Tchad), in force 1 January 2026; OCR text in law/ (A25), art. 30, CGI art. 229 (nouveau) IV: simplified regime from 50 millions (art. 47 I: real or simplified profit): "IV. Sont imposables de plein droit selon le régime simplifié d’imposition les personnes physiques ou morales qui réalisent un chiffre d’ affaires annuel supérieur ou égale a 50 millions de FCFA hors TVA et inférieur 4 100 millions de FCFA hors TVA". Reviewed. -/
theorem anchor_TdGlobal_TrainingCredit_cifpTurnoverMin_o4 : TdGlobal.TrainingCredit.cifpTurnoverMin = 50 * 1000000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/td_lf2026_loi008-an-senat-2025_20261127_ocr_eng.txt (sha256 1dff00179e4a6fc1, offset 93373), in force: Loi n° 008/AN/SENAT/2025 portant loi de finances pour 2026 (Tchad), in force 1 January 2026; OCR text in law/ (A25), art. 30, CGI art. 229 (nouveau) IV: IGL below 50 millions: "Sont imposables selon le régime de l’impét Général Libératoire (IGL) les personnes physiques réalisant un chiffre d’affaires annuel hors taxe inférieur 4 50 millions de FCFA". Reviewed. -/
theorem anchor_TdGlobal_RetailRegime_iglMax_o4 : TdGlobal.RetailRegime.iglMax = 50 * 1000000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/td_lf2026_loi008-an-senat-2025_20261127_ocr_eng.txt (sha256 1dff00179e4a6fc1, offset 92575), in force: Loi n° 008/AN/SENAT/2025 portant loi de finances pour 2026 (Tchad), in force 1 January 2026; OCR text in law/ (A25), art. 30, CGI art. 229 (nouveau) II: RSI from 100 to 500 millions: "II. Sont imposables et éligibles de plein droit 4 la TVA selon le régime simplifié d’imposition (RSID) les personnes physiques ou morales qui réalisent un chiffre d’affaires annuel supérieur ou égale 4 100 millions de FCFA hors TVA et inférieur 4 500 millions de FCFA". Reviewed. -/
theorem anchor_TdGlobal_RetailRegime_rsiMin_o4 : TdGlobal.RetailRegime.rsiMin = 100 * 1000000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/td_lf2026_loi008-an-senat-2025_20261127_ocr_eng.txt (sha256 1dff00179e4a6fc1, offset 92337), in force: Loi n° 008/AN/SENAT/2025 portant loi de finances pour 2026 (Tchad), in force 1 January 2026; OCR text in law/ (A25), art. 30, CGI art. 229 (nouveau) I: réel from 500 millions: "Lire: Article 229 (nouveau) : I. Sont imposables et éligibles de plein droit 4 la TVA selon le régime du réel, les personnes physiques ou morales qui réalisent un chiffre d’affaires annuel supérieur ou égal 500 millions de FCFA hors TVA". Reviewed. -/
theorem anchor_TdGlobal_RetailRegime_rrnMin_o4 : TdGlobal.RetailRegime.rrnMin = 500 * 1000000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/td_lf2026_loi008-an-senat-2025_20261127_ocr_eng.txt (sha256 1dff00179e4a6fc1, offset 92337), in force: Loi n° 008/AN/SENAT/2025 portant loi de finances pour 2026 (Tchad), in force 1 January 2026; OCR text in law/ (A25), art. 30, CGI art. 229 (nouveau) I: réel from 500 millions: "Lire: Article 229 (nouveau) : I. Sont imposables et éligibles de plein droit 4 la TVA selon le régime du réel, les personnes physiques ou morales qui réalisent un chiffre d’affaires annuel supérieur ou égal 500 millions de FCFA hors TVA". Reviewed. -/
theorem anchor_TdGlobal_Y2026_realTurnoverMin_o4 : TdGlobal.Y2026.realTurnoverMin = 500 * 1000000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/td_lf2026_loi008-an-senat-2025_20261127_ocr_eng.txt (sha256 1dff00179e4a6fc1, offset 113720), in force: Loi n° 008/AN/SENAT/2025 portant loi de finances pour 2026 (Tchad), in force 1 January 2026; OCR text in law/ (A25), art. 32, CGI art. 238 (nouveau) I 2°: 9 %; art. 73 (offset 189483): "Le taux des centimes additionnels est fixé 4 10 % du principal" -> 9 x 1,10 = 9,9 % = 990 bp: "2° 9% applicable aux opérations de production et de vente portant sur les produits suivants : - Sucre, huile, lait, yaourt, beurre, fromage, viande, savon, textile, fer 4 béton et les produits et sous-produits de l'industrie agroalimentaire locale hors alcool ainsi que les matériels destinés 4 I'artisanat et 4 la péche ; - Prestations d’hébergement et de restauration fournies par les structures hé". Reviewed. -/
theorem anchor_TdGlobal_Y2026_serviceReducedBp_o4 : TdGlobal.Y2026.serviceReducedBp = 9 * (100 + 10) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/td_lf2026_loi008-an-senat-2025_20261127_ocr_eng.txt (sha256 1dff00179e4a6fc1, offset 28526), in force: Loi n° 008/AN/SENAT/2025 portant loi de finances pour 2026 (Tchad), in force 1 January 2026; OCR text in law/ (A25), art. 7: CGI art. 26 XXV (ancien text, kept: the nouveau text rewrites XIV only, "le reste sans changement"): 18 % on studies, head-office and technical assistance fees paid abroad: "XXV. Les frais d'études, de siége, d'assistance technique, financiére, comptable, les frais médicaux versés a des institutions sanitaires domiciliées 4 l'étranger, en rémunération des prestations médicales, les charges d'interconnexion des sociétés de téléphonie mobile versées aux sociétés non-résidentes admis dans les charges d'exploitation au Tchad, sont soumis 4 un prélévement libératoire reten". Reviewed. -/
theorem anchor_TdGlobal_whtR_services_o4 : TdGlobal.whtR.amount { kind := .services, amount := 12345600 } = 12345600 * 18 / 100 := by decide
