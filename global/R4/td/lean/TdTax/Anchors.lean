import TdTax.Basic

/-!
# TdTax: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/td_lf2026_loi008-an-senat-2025_20261127_ocr_eng.txt (sha256 1dff00179e4a6fc1, offset 6494), in force: Loi n° 008/AN/SENAT/2025 portant loi de finances pour 2026 (Tchad; scanned PDF from exchange/law/TD, OCR by A25 with tesseract -l eng, both in law/ + ARCHIVE_INDEX; the snippet keeps the OCR spelling), art. 3, CGI art. 1 IV (nouveau) from 1.1.2026: 0 % to 800 000; 10,5 % to 6 000 000; 15 % to 7 500 000; 20 % to 9 000 000; 25 % to 12 000 000; 30 % above: "Tranche de revenu net imposable (en FCFA)Taux \et800000 0% {800001 et6000000 10,5% 1600000147500000 15% 17500 001 a 9 000 000 20% 9 000 001 a 12 000 000 25% Plus de 12 000 000 30%". Reviewed. -/
theorem anchor_TdTax_sched_a25 : TdTax.sched = TaxKernel.Schedule.ofList [(0, 0), (800000, 1050), (6000000, 15 * 100), (7500000, 20 * 100), (9000000, 25 * 100), (12000000, 30 * 100)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/td_lf2026_loi008-an-senat-2025_20261127_ocr_eng.txt (sha256 1dff00179e4a6fc1, offset 6651), in force: Loi n° 008/AN/SENAT/2025 portant loi de finances pour 2026 (Tchad; scanned PDF from exchange/law/TD, OCR by A25 with tesseract -l eng, both in law/ + ARCHIVE_INDEX; the snippet keeps the OCR spelling), art. 3, CGI art. 1 V (nouveau): revenus du capital 15 % (the 2026 branch; 2025: 20 % in the old text quoted by the same article): "Plus de 12 000 000 30% V- Le calcul de ’impét sur les revenus du capital se fait par application du taux de 15% au revenu net de chaque catégorie". Reviewed. -/
theorem anchor_TdTax_capitalRate_a25 : TdTax.capitalRate 2026 = 15 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/td_lf2026_loi008-an-senat-2025_20261127_ocr_eng.txt (sha256 1dff00179e4a6fc1, offset 93373), in force: Loi n° 008/AN/SENAT/2025 portant loi de finances pour 2026 (Tchad), in force 1 January 2026; OCR text in law/ (A25), art. 30, CGI art. 229 (nouveau) IV: IGL below 50 millions: "Sont imposables selon le régime de l’impét Général Libératoire (IGL) les personnes physiques réalisant un chiffre d’affaires annuel hors taxe inférieur 4 50 millions de FCFA". Reviewed. -/
theorem anchor_TdTax_iglTurnoverMax_o4 : TdTax.iglTurnoverMax = 50 * 1000000 := by decide
