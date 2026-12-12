import LvGlobal.Capital
import LvGlobal.Consumption
import LvGlobal.Y2026.Pit.Params

/-!
# LvGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x100, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/pvn_2026-07-01.txt (sha256 a6438a8e5510e16e, offset 81119), in force: PVN likums 41. pants (1), likumi.lv redakcija 01.07.2026 (5 % in words: "piecu"): "1) nodokļa standartlikmi 21 procenta apmērā (turpmāk — nodokļa standartlikme), ja šajā likumā nav noteikts citādi; 2) nodokļa samazināto likmi saskaņā ar šā likuma 42. pantu: a) 12 procentu apmērā, b) piecu procentu apmērā". Reviewed. -/
theorem anchor_LvGlobal_Consumption_vat : LvGlobal.Consumption.vat.standard = 2100 ∧ LvGlobal.Consumption.vat.reduced = 1200 ∧ LvGlobal.Consumption.vat.superReduced = 500 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/vsapl_2026-07-01.txt (sha256 adf1bfdafbc1baf0, offset 37247), in force: Likums "Par valsts sociālo apdrošināšanu", likumi.lv redakcija 01.07.2026, 14. panta 5. daļa: "Obligāto iemaksu un brīvprātīgo iemaksu objekta maksimālais apmērs gadā ir 105 300 euro" -- text 105300 x 100 = 10530000. Reviewed. -/
theorem anchor_LvTax26_maxObject : LvTax26.maxObject = 10530000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/iin_2026-07-01.txt (sha256 e4134e3dbb5ef8d0, offset 213277), in force: Likums "Par iedzīvotāju ienākuma nodokli", likumi.lv redakcija 01.07.2026, 15. panta 2. daļa (threshold = VSAOI maximum object 105 300): "1) 25,5 procenti — gada ienākuma daļai, kas nepārsniedz likumā "Par valsts sociālo apdrošināšanu" noteikto obligāto iemaksu objekta maksimālo apmēru; 2) 33 procenti — gada ienākuma daļai, kas pārsniedz". Reviewed. -/
theorem anchor_LvTax26_iinSched : LvTax26.iinSched = TaxKernel.Schedule.ofList [(0, 2550), (105300 * 100, 3300)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/iin_2026-07-01.txt (sha256 e4134e3dbb5ef8d0, offset 213699), in force: Likums "Par iedzīvotāju ienākuma nodokli", likumi.lv redakcija 01.07.2026, 15. panta 3. daļa: "ja šā panta sešpadsmitajā daļā nav noteikts citādi, ir 25,5 procenti" -- text 25.5 x 100 = 2550. Reviewed. -/
theorem anchor_LvTax26_wageRate : LvTax26.wageRate = 2550 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/iin_2026-07-01.txt (sha256 e4134e3dbb5ef8d0, offset 213844), in force: Likums "Par iedzīvotāju ienākuma nodokli", likumi.lv redakcija 01.07.2026, 15. panta 5. daļa: "Nodokļa likmi 25,5 procentu apmērā piemēro ienākumam no kapitāla, tai skaitā no kapitāla pieauguma" -- text 25.5 x 100 = 2550. Reviewed. -/
theorem anchor_LvTax26_capitalRate : LvTax26.capitalRate = 2550 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/iin_2026-07-01.txt (sha256 e4134e3dbb5ef8d0, offset 205855), in force: Likums "Par iedzīvotāju ienākuma nodokli", likumi.lv redakcija 01.07.2026, 13. panta 1.2 daļa: "nodokļa atvieglojums par apgādībā esošu personu ir 250 euro mēnesī" -- text 250 x 100 = 25000. Reviewed. -/
theorem anchor_LvTax26_depMonth : LvTax26.depMonth = 25000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/iin_2026-07-01.txt (sha256 e4134e3dbb5ef8d0, offset 222545), in force: Likums "Par iedzīvotāju ienākuma nodokli", likumi.lv redakcija 01.07.2026, 15.1 panta 1. daļa: "kopējā šā panta otrajā daļā noteiktā taksācijas gada ienākumu pārsnieguma virs 200 000 euro , ir trīs procenti" -- text 200000 x 100 = 20000000. Reviewed. -/
theorem anchor_LvTax26_surtaxThreshold : LvTax26.surtaxThreshold = 20000000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/iin_2026-07-01.txt (sha256 e4134e3dbb5ef8d0, offset 222545), in force: Likums "Par iedzīvotāju ienākuma nodokli", likumi.lv redakcija 01.07.2026, 15.1 panta 1. daļa (rate in words: "trīs procenti"): "kopējā šā panta otrajā daļā noteiktā taksācijas gada ienākumu pārsnieguma virs 200 000 euro , ir trīs procenti". Reviewed. -/
theorem anchor_LvTax26_surtaxRate : LvTax26.surtaxRate = 3 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/iin_2026-07-01.txt (sha256 e4134e3dbb5ef8d0, offset 412307), in force: Likums "Par iedzīvotāju ienākuma nodokli", likumi.lv redakcija 01.07.2026, pārejas noteikumu 197. punkts: "mēneša neapliekamais minimums: 1) 2025. gadā ir 510 euro mēnesī; 2) 2026. gadā ir 550 euro mēnesī". Reviewed. -/
theorem anchor_LvTax26_ntmFor_2026 : LvTax26.ntmFor 2026 0 = 12 * 55000 ∧ LvTax26.ntmFor 2026 9000000 = 12 * 55000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/vsapl_2026-07-01.txt (sha256 adf1bfdafbc1baf0, offset 47673), in force: Likums "Par valsts sociālo apdrošināšanu", likumi.lv redakcija 01.07.2026, 18. panta 1. daļa: "ir 34,09 procenti, no kuriem 23,59 procentus maksā darba devējs un 10,50 procentus — darba ņēmējs" -- text 10.50 x 100 = 1050. Reviewed. -/
theorem anchor_LvTax26_eeRate : LvTax26.eeRate = 1050 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/vsapl_2026-07-01.txt (sha256 adf1bfdafbc1baf0, offset 47673), in force: Likums "Par valsts sociālo apdrošināšanu", likumi.lv redakcija 01.07.2026, 18. panta 1. daļa: "ir 34,09 procenti, no kuriem 23,59 procentus maksā darba devējs un 10,50 procentus — darba ņēmējs" -- text 23.59 x 100 = 2359. Reviewed. -/
theorem anchor_LvTax26_erRate : LvTax26.erRate = 2359 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mk656_likumi_278067_20261211.txt (sha256 0ae57620aeea6302, offset 953), in force: Ministru kabineta noteikumi Nr. 656 (24.11.2015) point 2 as worded by MK noteikumi Nr. 680 of 19.11.2025, likumi.lv version 01.01.2026-31.12.2026: 780 euro a month (the model holds cents): "Minimālā mēneša darba alga normālā darba laika ietvaros ir 780 euro". Reviewed. -/
theorem anchor_LvTax26_minWageFor : LvTax26.minWageFor 2026 = 780 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/iin_2026-07-01.txt (sha256 e4134e3dbb5ef8d0, offset 213841), in force: likums Par iedzīvotāju ienākuma nodokli 15. panta 5. daļa (likumi.lv version from 1.7.2026): 25,5 % on capital income incl. gains; point 1 000 000: "5. Nodokļa likmi 25,5 procentu apmērā piemēro ienākumam no kapitāla, tai skaitā no kapitāla pieauguma.". Reviewed. -/
theorem anchor_LvGlobal_Capital_p6cgSecTax : LvGlobal.Capital.p6cgSecTax 1000000 = 255 * 1000000 / 1000 := by decide
