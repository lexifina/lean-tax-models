import LiTax.Params

/-!
# LiTax: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/steg_konso.txt (sha256 1995ccadf99323be, offset 37752), in force: Steuergesetz (SteG, LGBl. 2010 Nr. 340, LR 640.0), Lilex consolidated version "Fassung: 01.07.2026" (gesetze.li/konso/pdf/2010340000, saved 21.11.2026), in force for 2026; same figures as the 2025 version the model cites: Art. 19 Abs. 1 Bst. a: "a) für alle Steuerpflichtigen, vorbehaltlich Bst. b und c: bis 15 855 Franken (Grundfreibetrag): 0 von 15 856 Franken bis 21 140 Franken: 0,01 · x - 159 von 21 141 Franken bis 42 280 Franken: 0,03 · x - 581 von 42 281 Franken bis 73 990 Franken: 0,04 · x - 1 004 von 73 991 Franken bis 105 700 Franken: 0,05 · x - 1 744 von 105 701 Franken bis 137 410 Franken: 0,06 · x - 2 801 von 137 411 Franken bi". Reviewed. -/
theorem anchor_LiTax_tariffA : LiTax.tariffA.map (fun r => (r.lo, r.rate, r.sub)) = ([(0, 0, 0), (15856, 100, 159), (21141, 300, 581), (42281, 400, 1004), (73991, 500, 1744), (105701, 600, 2801), (137411, 650, 3488), (169121, 700, 4334), (211401, 800, 6448)] : List (Int × Int × Int)) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/steg_konso.txt (sha256 1995ccadf99323be, offset 38296), in force: Steuergesetz (SteG, LGBl. 2010 Nr. 340, LR 640.0), Lilex consolidated version "Fassung: 01.07.2026" (gesetze.li/konso/pdf/2010340000, saved 21.11.2026), in force for 2026; same figures as the 2025 version the model cites: Art. 19 Abs. 1 Bst. b: "b) für Alleinerziehende im Sinne des Familienzulagen- und Erwerbsersatz- gesetzes:46 bis 23 783 Franken (Grundfreibetrag): 0 von 23 784 Franken bis 31 710 Franken: 0,01 · x - 238 von 31 711 Franken bis 63 420 Franken: 0,03 · x - 872 von 63 421 Franken bis 110 985 Franken: 0,04 · x - 1 506 von 110 986 Franken bis 158 550 Franken: 0,05 · x - 2 616 von 158 551 Franken bis 206 115 Franken: 0,06 · x - ". Reviewed. -/
theorem anchor_LiTax_tariffB : LiTax.tariffB.map (fun r => (r.lo, r.rate, r.sub)) = ([(0, 0, 0), (23784, 100, 238), (31711, 300, 872), (63421, 400, 1506), (110986, 500, 2616), (158551, 600, 4202), (206116, 650, 5232), (253681, 700, 6501), (317101, 800, 9672)] : List (Int × Int × Int)) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/steg_konso.txt (sha256 1995ccadf99323be, offset 38868), in force: Steuergesetz (SteG, LGBl. 2010 Nr. 340, LR 640.0), Lilex consolidated version "Fassung: 01.07.2026" (gesetze.li/konso/pdf/2010340000, saved 21.11.2026), in force for 2026; same figures as the 2025 version the model cites: Art. 19 Abs. 1 Bst. c: "c) für gemeinsam zu veranlagende Ehegatten: bis 31 710 Franken (gemeinsamer Grundfreibetrag): 0 von 31 711 Franken bis 42 280 Franken: 0,01 · x - 317 von 42 281 Franken bis 84 560 Franken: 0,03 · x - 1 163 von 84 561 Franken bis 147 980 Franken: 0,04 · x - 2 008 20 Fassung: 01.07.2026 Steuergesetz (SteG) 640.0 von 147 981 Franken bis 211 400 Franken: 0,05 · x - 3 488 von 211 401 Franken bis 274 82". Reviewed. -/
theorem anchor_LiTax_tariffC : LiTax.tariffC.map (fun r => (r.lo, r.rate, r.sub)) = ([(0, 0, 0), (31711, 100, 317), (42281, 300, 1163), (84561, 400, 2008), (147981, 500, 3488), (211401, 600, 5602), (274821, 650, 6976), (338241, 700, 8667), (422801, 800, 12895)] : List (Int × Int × Int)) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/steg_konso.txt (sha256 1995ccadf99323be, offset 28550), in force: Steuergesetz (SteG, LGBl. 2010 Nr. 340, LR 640.0), Lilex consolidated version "Fassung: 01.07.2026" (gesetze.li/konso/pdf/2010340000, saved 21.11.2026), in force for 2026; same figures as the 2025 version the model cites: Art. 16 Abs. 2 Bst. c: "c) vom Erwerb nach Art. 14 Abs. 2 Bst. d 1 600 Franken;". Reviewed. -/
theorem anchor_LiTax_employmentExpenses : LiTax.employmentExpenses = 1600 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/steg_konso.txt (sha256 1995ccadf99323be, offset 29208), in force: Steuergesetz (SteG, LGBl. 2010 Nr. 340, LR 640.0), Lilex consolidated version "Fassung: 01.07.2026" (gesetze.li/konso/pdf/2010340000, saved 21.11.2026), in force for 2026; same figures as the 2025 version the model cites: Art. 16 Abs. 2 Bst. d: "d) bei Renten der Alters-, Hinterlassenen- und Invalidenversicherung oder Invalidenrenten aus einer Unfallversicherung nach Art. 14 Abs. 2 Bst. e: 70 % der Einkünfte.". Reviewed. -/
theorem anchor_LiTax_pensionDeductionRate : LiTax.pensionDeductionRate = 70 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/steg_konso.txt (sha256 1995ccadf99323be, offset 29460), in force: Steuergesetz (SteG, LGBl. 2010 Nr. 340, LR 640.0), Lilex consolidated version "Fassung: 01.07.2026" (gesetze.li/konso/pdf/2010340000, saved 21.11.2026), in force for 2026; same figures as the 2025 version the model cites: Art. 16 Abs. 3 Bst. a: "a) für jedes minderjährige, unter der Obsorge des Steuerpflichtigen stehende Kind und für jedes volljährige Kind, das in der schulischen oder beruf- lichen Ausbildung steht, wenn der Steuerpflichtige für dessen Unterhalt zur Hauptsache aufkommt und ihm kein Abzug nach Bst. b zusteht, ein Betrag von 12 700 Franken;". Reviewed. -/
theorem anchor_LiTax_childDeduction : LiTax.childDeduction = 12700 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/steg_konso.txt (sha256 1995ccadf99323be, offset 104803), in force: Steuergesetz (SteG, LGBl. 2010 Nr. 340, LR 640.0), Lilex consolidated version "Fassung: 01.07.2026" (gesetze.li/konso/pdf/2010340000, saved 21.11.2026), in force for 2026; same figures as the 2025 version the model cites: Art. 75 Abs. 3 (minimum 150 %): "3) Der Ansatz dieses Zuschlages wird jedes Jahr in Prozenten der Lan- dessteuer vom Gemeinderat festgesetzt, darf aber 150 % nicht unter-". Reviewed. -/
theorem anchor_LiTax_gemeindeZuschlagMin : LiTax.gemeindeZuschlagMin = 150 * 100 := by decide
