import ChGlobal.Consumption
import ChGlobal.Corporate
import ChGlobal.K3Records17
import ChGlobal.Social
import ChGlobal.Wealth
import ChGlobal.Y2026.Pit.Params
import ChGlobal.Y2026.Pit.Years

/-!
# ChGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mwstg_20250331_inforce2026.txt (sha256 e06d15b4845ad3dc, offset 58120), in force: MWSTG (SR 641.20), fedlex consolidation 31.3.2025 (the latest, in force throughout 2026), Art. 25 (1)-(2); (4) 3,8 % in the same file: "Art. 25 Steuersätze 1 Die Steuer beträgt 8,1 Prozent (Normalsatz); vorbehalten bleiben die Absätze 2 und 3. 82 2 Der reduzierte Steuersatz von 2,6 Prozent". Reviewed. -/
theorem anchor_ChGlobal_Consumption_vat : ChGlobal.Consumption.vat.standard = 810 ∧ ChGlobal.Consumption.vat.reduced = 260 ∧ ChGlobal.Consumption.vat.reduced2 = 380 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dbg_20260101.txt (sha256 dc34184ccf8f4f22, offset 66309), in force: DBG (SR 642.11), fedlex consolidation 1.1.2026 (Art. 36 as amended by the V des EFD vom 10. Sept. 2025, AS 2025 579), Art. 36 Abs. 1: "Franken bis 15 200 Franken Einkommen 0.00 und für je weitere 100 Franken Einkommen 0.77 ; für 33 200 Franken Einkommen 138.60 und für je weitere 100 Franken Einkommen 0.88 mehr; für 43 500 Franken Einkommen 229.20 und für je weitere 100 Franken Einkommen 2.64 mehr; für 58 000 Franken Einkommen 612.00 und für je weitere 100 Franken Einkommen 2.97 mehr; für 76 200 Franken Einkommen 1 152.50 und für ". Reviewed. -/
theorem anchor_ChTax26_fed2026_single : ChTax26.fed2026.single = [⟨15200, 0, 77⟩, ⟨33200, 13860, 88⟩, ⟨43500, 22920, 264⟩, ⟨58000, 61200, 297⟩, ⟨76200, 115250, 594⟩, ⟨82100, 150295, 660⟩, ⟨108900, 327175, 880⟩, ⟨141500, 614055, 1100⟩, ⟨185100, 1093655, 1320⟩, ⟨794000, 9131000, 1150⟩] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dbg_20260101.txt (sha256 dc34184ccf8f4f22, offset 67359), in force: DBG (SR 642.11), fedlex consolidation 1.1.2026 (Art. 36 as amended by the V des EFD vom 10. Sept. 2025, AS 2025 579), Art. 36 Abs. 2: "Franken bis 29 700 Franken Einkommen 0.00 und für je weitere 100 Franken Einkommen 1.00 ; für 53 400 Franken Einkommen 237.00 und für je weitere 100 Franken Einkommen 2.00 mehr; für 61 300 Franken Einkommen 395.00 und für je weitere 100 Franken Einkommen 3.00 mehr; für 79 100 Franken Einkommen 929.00 und für je weitere 100 Franken Einkommen 4.00 mehr; für 94 900 Franken Einkommen 1 561.00 und für ". Reviewed. -/
theorem anchor_ChTax26_fed2026_married : ChTax26.fed2026.married = [⟨29700, 0, 100⟩, ⟨53400, 23700, 200⟩, ⟨61300, 39500, 300⟩, ⟨79100, 92900, 400⟩, ⟨94900, 156100, 500⟩, ⟨108700, 225100, 600⟩, ⟨120600, 296500, 700⟩, ⟨130500, 365800, 800⟩, ⟨138400, 429000, 900⟩, ⟨144300, 482100, 1000⟩, ⟨148300, 522100, 1100⟩, ⟨150400, 545200, 1200⟩, ⟨152400, 569200, 1300⟩, ⟨941400, 10826100, 1150⟩] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dbg_20260101.txt (sha256 dc34184ccf8f4f22, offset 69037), in force: DBG (SR 642.11), fedlex consolidation 1.1.2026 (Art. 36 as amended by the V des EFD vom 10. Sept. 2025, AS 2025 579), Art. 36 Abs. 2bis: "Der so ermittelte Steuerbetrag ermässigt sich um 263 Franken für jedes Kind oder jede unterstützungsbedürftige Person". Reviewed. -/
theorem anchor_ChTax26_fed2026_childCredit : ChTax26.fed2026.childCreditRp = 263 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dbg_20260101.txt (sha256 dc34184ccf8f4f22, offset 69162), in force: DBG (SR 642.11), fedlex consolidation 1.1.2026 (Art. 36 as amended by the V des EFD vom 10. Sept. 2025, AS 2025 579), Art. 36 Abs. 3: "Steuerbeträge unter 25 Franken werden nicht erhoben". Reviewed. -/
theorem anchor_ChTax26_fedMinTax : ChTax26.fedMinTaxRp = 25 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dbg_20260101.txt (sha256 dc34184ccf8f4f22, offset 64382), in force: DBG (SR 642.11), fedlex consolidation 1.1.2026 (Art. 36 as amended by the V des EFD vom 10. Sept. 2025, AS 2025 579), Art. 35 Abs. 1 lit. a (unchanged by AS 2025 579): "6800 Franken für jedes minderjährige oder in der beruflichen oder schulischen Ausbildung stehende Kind". Reviewed. -/
theorem anchor_ChTax26_fed2026_deductions : ChTax26.fed2026.kidDed = 6800 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dbg_20260101.txt (sha256 dc34184ccf8f4f22, offset 65087), in force: DBG (SR 642.11), fedlex consolidation 1.1.2026 (Art. 36 as amended by the V des EFD vom 10. Sept. 2025, AS 2025 579), Art. 35 Abs. 1 lit. c: "2800 Franken für Ehepaare, die in rechtlich und tatsächlich ungetrennter Ehe leben". Reviewed. -/
theorem anchor_ChTax26_fed2026_marriedDed : ChTax26.fed2026.marriedDed = 2800 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dbg_20260101.txt (sha256 dc34184ccf8f4f22, offset 56522), in force: DBG (SR 642.11), fedlex consolidation 1.1.2026 (Art. 36 as amended by the V des EFD vom 10. Sept. 2025, AS 2025 579), Art. 33 Abs. 1 lit. g (1800: the item number 2. joins it in the number scanner): "3700 Franken für Ehepaare, die in rechtlich und tatsächlich ungetrennter Ehe leben, 2. 1800 Franken für die übrigen Steuerpflichtigen". Reviewed. -/
theorem anchor_ChTax26_fed2026_ins : ChTax26.fed2026.insMarried = 3700 ∧ ChTax26.fed2026.insOther = 1800 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dbg_20260101.txt (sha256 dc34184ccf8f4f22, offset 58089), in force: DBG (SR 642.11), fedlex consolidation 1.1.2026 (Art. 36 as amended by the V des EFD vom 10. Sept. 2025, AS 2025 579), Art. 33 Abs. 1bis lit. b: "um 700 Franken für jedes Kind oder jede unterstützungsbedürftige Person". Reviewed. -/
theorem anchor_ChTax26_fed2026_insKid : ChTax26.fed2026.insPerKid = 700 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dbg_20260101.txt (sha256 dc34184ccf8f4f22, offset 58394), in force: DBG (SR 642.11), fedlex consolidation 1.1.2026 (Art. 36 as amended by the V des EFD vom 10. Sept. 2025, AS 2025 579), Art. 33 Abs. 2: "vom niedrigeren Erwerbseinkommen 50 Prozent, jedoch mindestens 8600 Franken und höchstens 14 100 Franken abgezogen". Reviewed. -/
theorem anchor_ChTax26_fed2026_two : ChTax26.fed2026.twoMin = 8600 ∧ ChTax26.fed2026.twoMax = 14100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dbg_20260101.txt (sha256 dc34184ccf8f4f22, offset 30403), in force: DBG (SR 642.11), fedlex consolidation 1.1.2026 (Art. 36 as amended by the V des EFD vom 10. Sept. 2025, AS 2025 579), Art. 20 Abs. 1bis: "sind im Umfang von 70 Prozent steuerbar, wenn diese Beteiligungsrechte mindestens 10 Prozent". Reviewed. -/
theorem anchor_ChTax26_fedQualDiv : ChTax26.fedQualDivBp = 70 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/bvg_20250101_inforce2026.txt (sha256 6e8f1c432798c1be, offset 1668), in force: BVG (SR 831.40), fedlex consolidation 1.1.2025 (amounts of AS 2024 469), the latest, in force throughout 2026, Art. 2 Abs. 1 / Art. 7: "bei einem Arbeitgeber einen Jahreslohn von mehr als 22 680 Franken". Reviewed. -/
theorem anchor_ChTax26_fed2026_bvgEntry : ChTax26.fed2026.bvgEntry = 22680 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/bvg_20250101_inforce2026.txt (sha256 6e8f1c432798c1be, offset 6208), in force: BVG (SR 831.40), fedlex consolidation 1.1.2025 (amounts of AS 2024 469), the latest, in force throughout 2026, Art. 8 Abs. 1: "Zu versichern ist der Teil des Jahreslohnes von 26 460 bis und mit 90 720 Franken". Reviewed. -/
theorem anchor_ChTax26_fed2026_bvgCoord : ChTax26.fed2026.bvgCoordLo = 26460 ∧ ChTax26.fed2026.bvgCoordHi = 90720 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/bvg_20250101_inforce2026.txt (sha256 6e8f1c432798c1be, offset 6345), in force: BVG (SR 831.40), fedlex consolidation 1.1.2025 (amounts of AS 2024 469), the latest, in force throughout 2026, Art. 8 Abs. 2: "Beträgt der koordinierte Lohn weniger als 3780 Franken". Reviewed. -/
theorem anchor_ChTax26_fed2026_bvgMin : ChTax26.fed2026.bvgCoordMin = 3780 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ahvg_20260101.txt (sha256 2335a5c6ddb5413a, offset 14677), in force: AHVG (SR 831.10), fedlex consolidation 1.1.2026, Art. 8 Abs. 1 (AHV share; IV/EO separate): "Vom Einkommen aus selbstständiger Erwerbstätigkeit wird ein Beitrag von 8,1 Prozent erhoben". Reviewed. -/
theorem anchor_ChTax26_ahvSelf : ChTax26.ahvSelfBp = 810 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dbg_20260101.txt (sha256 dc34184ccf8f4f22, offset 66309), in force: DBG (SR 642.11), fedlex consolidation 1.1.2026 (Art. 36 as amended by the V des EFD vom 10. Sept. 2025, AS 2025 579), Art. 36 Abs. 1 (same printed rows as A1's fed2026 anchor, stated on the row list itself): "Franken bis 15 200 Franken Einkommen 0.00 und für je weitere 100 Franken Einkommen 0.77 ; für 33 200 Franken Einkommen 138.60 und für je weitere 100 Franken Einkommen 0.88 mehr; für 43 500 Franken Einkommen 229.20 und für je weitere 100 Franken Einkommen 2.64 mehr; für 58 000 Franken Einkommen 612.00 und für je weitere 100 Franken Einkommen 2.97 mehr; für 76 200 Franken Einkommen 1 152.50 und für ". Reviewed. -/
theorem anchor_ChTax26_fedSingleRows2026 : ChTax26.fedSingleRows2026 = [⟨15200, 0, 77⟩, ⟨33200, 13860, 88⟩, ⟨43500, 22920, 264⟩, ⟨58000, 61200, 297⟩, ⟨76200, 115250, 594⟩, ⟨82100, 150295, 660⟩, ⟨108900, 327175, 880⟩, ⟨141500, 614055, 1100⟩, ⟨185100, 1093655, 1320⟩, ⟨794000, 9131000, 1150⟩] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dbg_20260101.txt (sha256 dc34184ccf8f4f22, offset 67359), in force: DBG (SR 642.11), fedlex consolidation 1.1.2026 (Art. 36 as amended by the V des EFD vom 10. Sept. 2025, AS 2025 579), Art. 36 Abs. 2 (same printed rows as A1's fed2026 anchor, stated on the row list itself): "Franken bis 29 700 Franken Einkommen 0.00 und für je weitere 100 Franken Einkommen 1.00 ; für 53 400 Franken Einkommen 237.00 und für je weitere 100 Franken Einkommen 2.00 mehr; für 61 300 Franken Einkommen 395.00 und für je weitere 100 Franken Einkommen 3.00 mehr; für 79 100 Franken Einkommen 929.00 und für je weitere 100 Franken Einkommen 4.00 mehr; für 94 900 Franken Einkommen 1 561.00 und für ". Reviewed. -/
theorem anchor_ChTax26_fedMarriedRows2026 : ChTax26.fedMarriedRows2026 = [⟨29700, 0, 100⟩, ⟨53400, 23700, 200⟩, ⟨61300, 39500, 300⟩, ⟨79100, 92900, 400⟩, ⟨94900, 156100, 500⟩, ⟨108700, 225100, 600⟩, ⟨120600, 296500, 700⟩, ⟨130500, 365800, 800⟩, ⟨138400, 429000, 900⟩, ⟨144300, 482100, 1000⟩, ⟨148300, 522100, 1100⟩, ⟨150400, 545200, 1200⟩, ⟨152400, 569200, 1300⟩, ⟨941400, 10826100, 1150⟩] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/bvg_20250101_inforce2026.txt (sha256 6e8f1c432798c1be, offset 18622), in force: BVG (SR 831.40) fedlex consolidation 1.1.2025, in force 2026, Art. 16 (Altersjahr 65, the year the reference age is reached, gets credits until that age: the model gives 0 at 65, a whole-year convention, not changed): "Die Altersgutschriften werden jährlich in Prozenten des koordinierten Lohnes berechnet. Dabei gelten folgende Ansätze: Altersjahr Ansatz in Prozenten des koordinierten Lohnes 25–34 7 35–44 10 45–54 15 55–65 18". Reviewed. -/
theorem anchor_ChTax26_bvgCreditBp : ChTax26.bvgCreditBp 24 = 0 ∧ ChTax26.bvgCreditBp 25 = 700 ∧ ChTax26.bvgCreditBp 34 = 700 ∧ ChTax26.bvgCreditBp 35 = 1000 ∧ ChTax26.bvgCreditBp 44 = 1000 ∧ ChTax26.bvgCreditBp 45 = 1500 ∧ ChTax26.bvgCreditBp 54 = 1500 ∧ ChTax26.bvgCreditBp 55 = 1800 ∧ ChTax26.bvgCreditBp 64 = 1800 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/eschg_zh_071.txt (sha256 8f65c29208f97fb1, offset 9968), in force: ESchG ZH (LS 632.1) Nachtrag 71, zhlex (current Nachtrag held), § 22 Abs. 1 Ziff. 1: "1. Grundtarif für die ersten steuerpflichtigen Fr. 30 000 2% für die folgenden steuerpflichtigen Fr. 60 000 3% für die folgenden steuerpflichtigen Fr. 90 000 4% für die folgenden steuerpflichtigen Fr. 180 000 5% für die folgenden steuerpflichtigen Fr. 480 000 6% für die folgenden steuerpflichtigen Fr. 660 000 7%". Reviewed. -/
theorem anchor_ChGlobal_Wealth_grundtarif : ChGlobal.Wealth.grundtarif = TaxKernel.Schedule.ofList [(0, 200), (30000, 300), (30000 + 60000, 400), (90000 + 90000, 500), (180000 + 180000, 600), (360000 + 480000, 700)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/stgzh_127.txt (sha256 76526c0beea61564, offset 94222), in force: StG ZH (LS 631.1) Nachtrag 127, § 82 Abs. 1: "§ 82. 1 Die Kapitalsteuer beträgt 0,75 Promille des steuerbaren berechnung Eigenkapitals". Reviewed. -/
theorem anchor_ChGlobal_Wealth_kapitalsteuer : ChGlobal.Wealth.kapitalsteuer 1000000 100 = 750 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ahvv21_gl_20250101.txt (sha256 1fc99d46f8fa292c, offset 359), in force: AHVV (SR 831.101) Art. 21 Abs. 1 as amended by AS 2024 462, in force from 2025-01-01 and still the state on main in 2026 (Global law switzerland-law@d91e3659, from Fedlex https://www.fedlex.admin.ch/eli/cc/1947/1048_1078_1103/de); the model's 18th row (60 500, 810) is the ordinary rate, outside this table: "- 10 100 | 17 600 | 4,35 - 17 600 | 23 000 | 4,45 - 23 000 | 25 500 | 4,55 - 25 500 | 28 000 | 4,65 - 28 000 | 30 500 | 4,75 - 30 500 | 33 000 | 4,85 - 33 000 | 35 500 | 5,05 - 35 500 | 38 000 | 5,25 - 38 000 | 40 500 | 5,45 - 40 500 | 43 000 | 5,65 - 43 000 | 45 500 | 5,85 - 45 500 | 48 000 | 6,05 - 48 000 | 50 500 | 6,35 - 50 500 | 53 000 | 6,65 - 53 000 | 55 500 | 6,95 - 55 500 | 58 000 | 7,25 ". Reviewed. -/
theorem anchor_A11_ChTax26_ahvSelfScale : ChTax26.ahvSelfScale.take 17 = [(10100, 435), (17600, 445), (23000, 455), (25500, 465), (28000, 475), (30500, 485), (33000, 505), (35500, 525), (38000, 545), (40500, 565), (43000, 585), (45500, 605), (48000, 635), (50500, 665), (53000, 695), (55500, 725), (58000, 755)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/bstg11_gl_20070701.txt (sha256 9f14c317fdfb2929, offset 49), in force: Biersteuergesetz (SR 641.411) Art. 11 Abs. 1 a, unchanged since the state of 2007-07-01, still on main in 2026 (switzerland-law@99fb7f7c, Fedlex); per litre = 16.88 / 100: "a. | bis 10,0 Grad Plato (Leichtbier) | Fr. 16.88 je Hektoliter;". Reviewed. -/
theorem anchor_A11_ChGlobal_Consumption_bstLeicht : ChGlobal.Consumption.bstLeicht.perUnitNum = 1688 ∧ ChGlobal.Consumption.bstLeicht.perUnitDen = 100 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/bstg11_gl_20070701.txt (sha256 9f14c317fdfb2929, offset 116), in force: BStG Art. 11 Abs. 1 b (switzerland-law@99fb7f7c, state of 2007-07-01, still in force 2026): "b. | von 10,1 bis 14,0 Grad Plato (Normal- und Spezialbier) | Fr. 25.32 je Hektoliter;". Reviewed. -/
theorem anchor_A11_ChGlobal_Consumption_bstNormal : ChGlobal.Consumption.bstNormal.perUnitNum = 2532 ∧ ChGlobal.Consumption.bstNormal.perUnitDen = 100 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/bstg11_gl_20070701.txt (sha256 9f14c317fdfb2929, offset 205), in force: BStG Art. 11 Abs. 1 c (switzerland-law@99fb7f7c, state of 2007-07-01, still in force 2026): "c. | ab 14,1 Grad Plato (Starkbier) | Fr. 33.76 je Hektoliter.". Reviewed. -/
theorem anchor_A11_ChGlobal_Consumption_bstStark : ChGlobal.Consumption.bstStark.perUnitNum = 3376 ∧ ChGlobal.Consumption.bstStark.perUnitDen = 100 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/bstg11_gl_20070701.txt (sha256 9f14c317fdfb2929, offset 268), in force: BStG Art. 11 Abs. 2 (switzerland-law@99fb7f7c, still in force 2026): "2 Auf Bier mit einem Alkoholgehalt von höchstens 0,5 Volumenprozent (alkoholfreies Bier) wird keine Steuer erhoben.". Reviewed. -/
theorem anchor_A11_ChGlobal_Consumption_bstFrei : ChGlobal.Consumption.bstFrei.maxAbvBp = 5 * 10 ∧ ChGlobal.Consumption.bstFrei.perUnitNum = 0 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/vstg13_gl_20200101.txt (sha256 9812df588adccb35, offset 287), in force: VStG (SR 642.21) Art. 13 Abs. 1 lit. a, unchanged since the state of 2020-01-01, still on main in 2026 (switzerland-law@7005ba9f, Fedlex); dividends are VStG Art. 4 Abs. 1 lit. b (law/vstg4_gl_20200101.txt): "35 Prozent der steuerbaren Leistung;". Reviewed. -/
theorem anchor_A11_ChGlobal_Corporate_wht_dividend : ChGlobal.Corporate.wht.rules.head?.map (·.rateBp) = some (35 * 100) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/avig3_gl_20200926.txt (sha256 3297861bb79073e6, offset 172), in force: AVIG (SR 837.0) Art. 3 Abs. 2-3, unchanged since the state of 2020-09-26, still on main in 2026 (switzerland-law@b8cc35a3, Fedlex): employer half of 2,2 %: "2 Bis zum massgebenden, auf den Monat umgerechneten Höchstbetrag des versicherten Verdienstes der obligatorischen Unfallversicherung beträgt der Beitragssatz 2,2 Prozent. 3 Arbeitgeber und Arbeitnehmer tragen den Beitrag je zur Hälfte.". Reviewed. -/
theorem anchor_A11_ChGlobal_Social_c1_rate : ChGlobal.Social.c1.sched = TaxKernel.Schedule.flat (220 / 2) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/uvv22_gl_20220101.txt (sha256 815fdf0a984ad556, offset 25), in force: UVV (SR 832.202) Art. 22 Abs. 1, state in force from 2022-01-01 (AS 2021 706), still on main in 2026 (switzerland-law@065dfa09, Fedlex); the AVIG ceiling is this maximum (AVIG Art. 3 Abs. 2): "1 Der Höchstbetrag des versicherten Verdienstes beläuft sich auf 148 200 Franken im Jahr und 406 Franken im Tag.". Reviewed. -/
theorem anchor_A11_ChGlobal_Social_c1_ceiling : ChGlobal.Social.c1.ceiling = 148200 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ahvg13_gl_20210101.txt (sha256 0da9d9c298ae0445, offset 40), in force: AHVG (SR 831.10) Art. 13 (switzerland-law@c2709eae, state of 2021-01-01, still in force 2026) + IVG (SR 831.20) Art. 3 Abs. 1 '1,4 Prozent' (law/ivg3_gl_20250101.txt) + EOV (SR 834.11) Art. 36 Abs. 1 '0,5 Prozent' (law/eov36_gl_20250101.txt), each half borne by the employer as for AHV: 4,35 + 0,7 + 0,25 = 5,30 %: "Der Arbeitgeberbeitrag beträgt 4,35 Prozent der Summe der an beitragspflichtige Personen bezahlten massgebenden Löhne.". Reviewed. -/
theorem anchor_A11_ChGlobal_Social_c0 : ChGlobal.Social.c0.sched = TaxKernel.Schedule.flat (435 + 140 / 2 + 50 / 2) ∧ ChGlobal.Social.c0.ceiling = -1 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/stg16_gl_20200101.txt (sha256 0aff7e1e53193750, offset 75), in force: StG (SR 641.10) Art. 16 Abs. 1 a-b, with Art. 17 Abs. 2 'eine halbe Abgabe' per party (law/stg17_gl_20200101.txt); both unchanged since the state of 2020-01-01, still on main in 2026 (switzerland-law@63f97f7a, Fedlex): half of 1,5 per mille = 3 / 4000, half of 3 per mille = 3 / 2000: "a. 1,5 Promille für von einem Inländer ausgegebene Urkunden; - b. 3 Promille für von einem Ausländer ausgegebene Urkunden.". Reviewed. -/
theorem anchor_A11_ChGlobal_K3Records17_levies26 : ChGlobal.K3Records17.levies26.map (fun l => (l.rate.bands.map (·.rateNum), l.rate.rateDen)) = [([3], 4000), ([3], 2000)] := by decide
