import McGlobal.Consumption
import McGlobal.Corporate
import McGlobal.F2Gifts10
import McGlobal.Y2026.Model
import McGlobal.Y2026.Pit.Basic

/-!
# McGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mc_ctca_2026_art51.md (sha256 c2a6714cc23d7c59, offset 13), in force: Code des taxes sur le chiffre d'affaires art. 51 (20 %), art. 52-0 (5,5 %, mc_ctca_2026_art52-0.md), art. 56 (10 %, mc_ctca_2026_art56.md), art. 59 (2,10 %, mc_ctca_2026_art59.md); monaco-law mirror @43a9d284, current text, in force 2026; rates x100: "Le taux normal de la taxe sur la valeur ajoutée est fixé à 20 %.". Reviewed.B. -/
theorem anchor_McGlobal_Consumption_vat_o7b : McGlobal.Consumption.vat.standard = 2000 ∧ McGlobal.Consumption.vat.reduced = 1000 ∧ McGlobal.Consumption.vat.reduced2 = 550 ∧ McGlobal.Consumption.vat.superReduced = 210 := ⟨rfl, rfl, rfl, rfl⟩

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/legimonaco_isb_wb.txt (sha256 4059796cb81f54ba, offset 39024), in force: Ordonnance Souveraine n° 3.152 art. 21 (25 % from 1.1.2022) and the loss carry-back/forward limit «1 000 000 euro(s) majoré de 50%» (same file, offset 6728); legimonaco consolidated text, an archived copy 20260508, in force 2026: "À compter du 1er janvier 2022, le taux normal est fixé à 25 %. Article 22 🔗 Copier le texte de ce bloc Une entreprise qui reçoit des revenus de source étrangère, tels que des produits de la propriété industrielle, artistique ou littéraire ou des revenus de capitaux mobiliers ayant donné lieu, par vo". Reviewed.B. -/
theorem anchor_McGlobal_Corporate_p9cit_o7b : McGlobal.Corporate.p9cit.sched = TaxKernel.Schedule.flat 2500 ∧ McGlobal.Corporate.p9cit.lossFull = 1000000 ∧ McGlobal.Corporate.p9cit.lossExcessBp = 5000 := ⟨rfl, rfl, rfl⟩

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mc_loi276_art1.md (sha256 bbe4953275a6d7dc, offset 351), in force: Loi n° 276 art. 1 (as amended by loi 1.481 art. 56), in force 2026: siblings 8 % = 2/25, uncle/aunt-nephew/niece 10 % = 1/10, other collaterals 13 % = 13/100, non-relatives 16 % = 4/25; direct line and spouse no proportional duty: "entre frères et sœurs 8 % - entre oncles ou tantes, neveux ou nièces 10 % - entre collatéraux autres que frères, sœurs, oncles, tantes, neveux ou nièces 13 % - entre personnes non parentes 16 %.". Reviewed.B. -/
theorem anchor_McGlobal_F2Gifts10_classes26_o7b : ((McGlobal.F2Gifts10.classes26.filterMap fun c => c.rate.map fun r => (r.bands.map (·.rateNum), r.rateDen)).drop 3).take 4 = [([2], 25), ([1], 10), ([13], 100), ([4], 25)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mc_loi455_art9.md (sha256 dc8a7c9a7e035c61, offset 163), in force: Loi n° 455 art. 9 (6,15 % fixed base rate each) plus taux de base d'ajustement salarié 0,70 % (AM 2025-586, mc_jdm8772_am2025-586.txt, from 1.10.2025; AM 2026-640, mc_am2026-640_art1.md, from 1.10.2026): employee 6,85 % = 68500 ppm both periods of 2026: "Le taux de base fixe est établi pour l'employeur et le salarié à 6,15 % chacun. Le taux de base d'ajustement est fixé préalablement à chaque exercice par arrêté ministériel pris après avis du Comité de Contrôle et du Comité Financier de la Caisse. Ce dernier taux, qui ne peut avoir une valeur inféri". Reviewed.B. -/
theorem anchor_McTax26_carRate_o7b : McTax26.carRate = 68500 := rfl

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mc_loi1544_art28.md (sha256 759f0888a7c6d5c3, offset 1206), in force: Loi n° 1.544 art. 28 (TA 7,87 % + 2,15 %; TB 21,59 % + 2,70 %) and art. 27 (40 % employee share, mc_loi1544_art27.md), in force 2026: 40 % x 10,02 % = 4,008 % = 40080 ppm; 40 % x 24,29 % = 9,716 % = 97160 ppm: "Tranche A : - Taux d'acquisition des droits de base : 7,87 %, - Taux non générateur de droit : 2,15 % - Les employeurs qui, avant le 1er janvier 2024, cotisaient à un taux dérogatoire sur la tranche A cotiseront, sauf mention contraire de la part de l'employeur, notifiée à la Caisse Monégasque de Re". Reviewed.B. -/
theorem anchor_McTax26_cmrcA_o7b : McTax26.cmrcA = 40080 ∧ McTax26.cmrcB = 97160 := ⟨rfl, rfl⟩

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mc_loi1544_art28.md (sha256 759f0888a7c6d5c3, offset 1206), in force: Loi n° 1.544 art. 28 (TA 7,87 % + 2,15 %; TB 21,59 % + 2,70 %) and art. 27 (40 % employee share, mc_loi1544_art27.md), in force 2026: 40 % x 10,02 % = 4,008 % = 40080 ppm; 40 % x 24,29 % = 9,716 % = 97160 ppm: "Tranche A : - Taux d'acquisition des droits de base : 7,87 %, - Taux non générateur de droit : 2,15 % - Les employeurs qui, avant le 1er janvier 2024, cotisaient à un taux dérogatoire sur la tranche A cotiseront, sauf mention contraire de la part de l'employeur, notifiée à la Caisse Monégasque de Re". Reviewed.B. -/
theorem anchor_McTax26_cmrcB_o7b : McTax26.cmrcB = 97160 := rfl

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mc_jdm8772_am2025-584.txt (sha256 a121e0c463612c22, offset 943), in force: Exercice 2025-2026 (Jan-Sep 2026, 9 months): salaire de base 1.528 € (AM 2025-584), CAR ceiling quadruple (Loi 455 art. 8 ter, mc_loi455_art8ter.md) = 6112; TA ceiling 3.971 euros (AM 2025-589, mc_jdm8772_am2025-589.txt). The unemployment ceiling 16020 has no held text (see unempRate): "est fixé à 1.528 € pour l’exercice 2025‑2026. Art. 2. Le montant de la retraite entière annuelle prévue par l’article 17 de la loi n° 455 du 27 juin 1947, modifiée, susvisée, est fixé à 7.891,20 € pour l’exercice 2025‑2026. Art. 3. L’arrêté ministériel n° 2024‑579 du 24 octobre 2024, susvisé, est ab". Reviewed.B. -/
theorem anchor_McTax26_p1_o7b : McTax26.p1.months = 9 ∧ McTax26.p1.car = 4 * 1528 ∧ McTax26.p1.ta = 3971 := ⟨rfl, rfl, rfl⟩

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mc_am2026-638_art1.md (sha256 f0d36463151274c8, offset 130), in force: Exercice 2026-2027 (Oct-Dec 2026, 3 months): salaire de base 1.569 € (AM 2026-638), CAR ceiling quadruple (Loi 455 art. 8 ter) = 6276; TA ceiling 4.067 € (AM 2026-643, mc_am2026-643_art1.md). Unemployment ceiling 16020 not in a held text: "est fixé à 1.569 € pour l'exercice 2026-2027.". Reviewed.B. -/
theorem anchor_McTax26_p2_o7b : McTax26.p2.months = 3 ∧ McTax26.p2.car = 4 * 1569 ∧ McTax26.p2.ta = 4067 := ⟨rfl, rfl, rfl⟩

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mc_am2026-632_art1.md (sha256 06b5e53738601fb0, offset 202), in force: AM 2025-579 (mc_jdm8772_am2025-579.txt, from 1.10.2025: 171 / 256,50 / 307,80 / 359,10 €) for Jan-Sep 2026 and AM 2026-632 (from 1.10.2026: 175,10 / 262,70 / 315,20 / 367,80 €) for Oct-Dec 2026; euro cents: "Montant mensuel maximum 175,10 € - pour les enfants âgés de trois à six ans : - Montant mensuel maximum 262,70 € - pour les enfants âgés de six à dix ans : - Montant mensuel maximum 315,20 € - pour les enfants âgés de plus de dix ans : - Montant mensuel maximum 367,80 €". Reviewed.B. -/
theorem anchor_McTax26_afMonthCents_o7b : [0, 3, 6, 10].map (McTax26.afMonthCents true) = [17100, 25650, 30780, 35910] ∧ [0, 3, 6, 10].map (McTax26.afMonthCents false) = [17510, 26270, 31520, 36780] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mc_loi644_art10.md (sha256 d6ad21c57a0d8cad, offset 182), in force: Loi n° 644 art. 10 (lowest class 12 % of the salaire de base of Loi 455 art. 9) with 1.528 € (AM 2025-584) for 9 months and 1.569 € (AM 2026-638) for 3 months: 9 x 183,36 + 3 x 188,28 = 1650,24 + 564,84 = 2215,08 -> 2215 €: "La moins élevée de ces classes ne peut être inférieure à 12 % du salaire minimum de base prévu par l'article 9 de la loi n° 455 du 27 juin 1947 et la plus élevée ne peut dépasser 12 % du quadruple de ce même salaire. Toutefois, la faculté de choisir la classe la moins élevée est réservée aux travail". Reviewed.B. -/
theorem anchor_McGlobal_Y2026_cartiYear_o7b : McGlobal.Y2026.cartiYear 1 = 2215 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mc_am2026-640_art1.md (sha256 6a171be9ebf54b97, offset 138), in force: Employer CAR rate = 6,15 % (Loi 455 art. 9) + ajustement 1,30 % (AM 2025-586 / 2026-640) + taux additionnel 0,88 % (AM 2025-585, Jan-Sep 2026) / 0,94 % (AM 2026-639, Oct-Dec 2026) = 8,33 % / 8,39 %, ceiling 4 x salaire de base. Wage 100000: caps 73344 / 75312; 9/12 x 8,33 % x 73344 + 3/12 x 8,39 % x 75312 = 4582,1664 + 1579,6692 = 6161,8356 -> 6162: "est fixé à 1,30 % pour l'employeur et à 0,70 % pour le salarié, à compter du 1er octobre 2026.". Reviewed.B. -/
theorem anchor_McGlobal_Y2026_carEmp26_o7b : McGlobal.Y2026.carEmp26 100000 = 6162 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mc_loi1544_art27.md (sha256 eafc84cbd7243918, offset 155), in force: Loi 1.544 art. 27 (60 % employer) x art. 28 rates (TA 10,02 %, TB 24,29 %), TA 3.971 / 4.067 € (AM 2025-589 / 2026-643), TB to 8 x TA. Wage 100000: P1 TA 47652, TB 52348; P2 TA 48804, TB 51196; 9/12 x (6,012 % x 47652 + 14,574 % x 52348) + 3/12 x (6,012 % x 48804 + 14,574 % x 51196) = 10469,3772 -> 10469: "60 % à la charge de l'employeur et de 40 % à la charge du salarié. La double cotisation est versée par l'employeur, qui retient sur la rémunération du salarié le montant de la cotisation dont celui-ci est redevable. Elle est exigible le 10 du mois suivant celui au cours duquel les rémunérations ont". Reviewed.B. -/
theorem anchor_McGlobal_Y2026_cmrcEmp26_o7b : McGlobal.Y2026.cmrcEmp26 100000 = 10469 := by decide
