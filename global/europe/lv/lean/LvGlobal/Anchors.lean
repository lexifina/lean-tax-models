import LvGlobal.Capital
import LvGlobal.Consumption
import LvGlobal.Corporate
import LvGlobal.F2Vehicles9
import LvGlobal.MF
import LvGlobal.Social
import LvGlobal.TableAnchorsVehicles
import LvGlobal.VehicleOperation
import LvGlobal.Y2026.Consumption
import LvGlobal.Y2026.Model
import LvGlobal.Y2026.Pit.Basic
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
/-- law/uin_2026-07-01.txt (sha256 e5e839fd457ea75d, offset 32975), in force: Uzņēmumu ienākuma nodokļa likums 3. panta piektā daļa, 4.² panta otrā daļa (03.12.2025 redakcija, spēkā 01.01.2026): "dala ar koeficientu 0,85". Reviewed. -/
theorem anchor_LvGlobal_distributionFamily_o8 : LvGlobal.Y2026.distributionCoeffPct = 85 ∧ LvGlobal.Y2026.alternativeRatePct = 15 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/akcizes.txt (sha256 3e34b2117d2fac95, offset 280391), in force: Par akcīzes nodokli Pārejas noteikumi 159. punkts 3), 1.1.-31.12.2026: "nedrīkst būt mazāks kā 197,7 euro par 1000 cigaretēm: a) 151,3 euro par 1000 cigaretēm, b) 15 procenti no maksimālās mazumtirdzniecības cenas". Reviewed. -/
-- (1000000·1513 + 5000·1500·1000)/10^7 = 901 > minimum 1000000·1977/10^7 = 197
theorem anchor_LvGlobal_cigaretteDue_o8 : LvGlobal.Consumption.cigaretteDue 1513 1977 { good := .cigarettes, amount := 5000, quantity := 1000000 } = 901 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/akcizes.txt (sha256 3e34b2117d2fac95, offset 24625), in force: Par akcīzes nodokli 6. panta otrā daļa, 2026: "kurā absolūtā spirta daudzums pārsniedz 0,5 tilpumprocentus". Reviewed. -/
theorem anchor_LvGlobal_beerAbvThresholdBp_o8 : LvGlobal.Consumption.beerAbvThresholdBp = 50 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/akcizes.txt (sha256 3e34b2117d2fac95, offset 65937), in force: Par akcīzes nodokli 15. pants (2), 2026: "Kafijai (par 100 kilogramiem) nodokļa likme ir 142,29 euro". Reviewed. -/
theorem anchor_LvGlobal_coffeeRate_o8 : LvGlobal.Consumption.coffeeRate = 14229 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/iin_2026-07-01.txt (sha256 e4134e3dbb5ef8d0, offset 213841), in force: IIN 15. pants (5), (8), 2026: "5. Nodokļa likmi 25,5 procentu apmērā piemēro ienākumam no kapitāla". Reviewed. -/
theorem anchor_LvGlobal_p9whti_o8 : (LvGlobal.Corporate.p9whti.rules.map (·.rateBp)) = [0, 2550, 500, 2550] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ten_likums_4pants_v20250101_latvia-law.md (sha256 f6a74ead2422c3ff, offset 2634), in force: Transportlīdzekļa ekspluatācijas nodokļa un uzņēmumu vieglo transportlīdzekļu nodokļa likums 4. pants (redakcija spēkā no 1.1.2025, unchanged in 2026; mirror latvia-law commit 50bdd7be identical): "14) automobiļiem ar oglekļa dioksīda (CO2) izmešu daudzumu no 401 g uz vienu km - 834 euro.". Reviewed. -/
theorem anchor_LvGlobal_taxes26_o8 : (LvGlobal.F2Vehicles9.amounts LvGlobal.F2Vehicles9.taxes26)[2]? = some (0, [[(0, 0), (51, 12), (96, 39), (116, 72), (131, 99), (156, 126), (176, 147), (201, 186), (226, 225), (251, 285), (276, 351), (301, 471), (351, 642), (401, 834)]]) ∧ (LvGlobal.F2Vehicles9.amounts LvGlobal.F2Vehicles9.taxes26)[5]? = some (0, [[(0, 42), (1501, 90), (1801, 150), (2101, 192), (2601, 231), (3001, 267), (3501, 303)]]) ∧ (LvGlobal.F2Vehicles9.amounts LvGlobal.F2Vehicles9.taxes26)[6]? = some (330, []) ∧ (LvGlobal.F2Vehicles9.amounts LvGlobal.F2Vehicles9.taxes26).length = 13 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ten_likums_4pants_v20250101_latvia-law.md (sha256 f6a74ead2422c3ff, offset 8001), in force: Transportlīdzekļa ekspluatācijas nodokļa un uzņēmumu vieglo transportlīdzekļu nodokļa likums 4. pants (redakcija spēkā no 1.1.2025, unchanged in 2026; mirror latvia-law commit 50bdd7be identical): "5) no 2601 kg līdz 3500 kg - 114 euro". Reviewed. -/
theorem anchor_LvGlobal_busTariff_o8 : (LvGlobal.F2Vehicles9.amounts (LvGlobal.VehicleOperation.schedules 2026))[13]? = some (0, [[(0, 21), (1501, 39), (1801, 72), (2101, 87), (2601, 114)]]) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ten_likums_4pants_v20250101_latvia-law.md (sha256 f6a74ead2422c3ff, offset 8613), in force: Transportlīdzekļa ekspluatācijas nodokļa un uzņēmumu vieglo transportlīdzekļu nodokļa likums 4. pants (redakcija spēkā no 1.1.2025, unchanged in 2026; mirror latvia-law commit 50bdd7be identical): "4) EURO VI un mazāk piesārņojošs - 159 euro". Reviewed. -/
theorem anchor_LvGlobal_commercialVehicleTariffs_o8 : (LvGlobal.F2Vehicles9.amounts (LvGlobal.VehicleOperation.schedules 2026)).drop 14 = [(0, [[(0, 279), (3, 198), (5, 132), (6, 105)]]), (0, [[(0, 330), (3, 231), (5, 171), (6, 132)]]), (0, [[(0, 477), (3, 330), (5, 213), (6, 159)]])] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mk656_likumi_278067_20261211.txt (sha256 0ae57620aeea6302, offset 953), in force: Ministru kabineta noteikumi Nr. 656 (24.11.2015) point 2 as worded by MK noteikumi Nr. 680 of 19.11.2025, likumi.lv version 01.01.2026-31.12.2026: 780 euro a month (the model holds cents): "Minimālā mēneša darba alga normālā darba laika ietvaros ir 780 euro". Reviewed. -/
theorem anchor_LvTax26_minWageFor : LvTax26.minWageFor 2026 = 780 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/iin_2026-07-01.txt (sha256 e4134e3dbb5ef8d0, offset 213841), in force: likums Par iedzīvotāju ienākuma nodokli 15. panta 5. daļa (likumi.lv version from 1.7.2026): 25,5 % on capital income incl. gains; point 1 000 000: "5. Nodokļa likmi 25,5 procentu apmērā piemēro ienākumam no kapitāla, tai skaitā no kapitāla pieauguma.". Reviewed. -/
theorem anchor_LvGlobal_Capital_p6cgSecTax : LvGlobal.Capital.p6cgSecTax 1000000 = 255 * 1000000 / 1000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ten_likums_4pants_v20250101_latvia-law.md (sha256 f6a74ead2422c3ff, offset 5473), in force: Transportlīdzekļa ekspluatācijas nodokļa un uzņēmumu vieglo transportlīdzekļu nodokļa likums 4. pants (redakcija spēkā no 1.1.2025, unchanged in 2026; mirror latvia-law commit 50bdd7be identical): "tiek noteikta likme 330 euro apmērā tiem automobiļiem, kuriem motora tilpums ir lielāks par 3500 cm³". Reviewed. -/
theorem anchor_LvTableAnchorsVehicles_expectedAmounts_o8 : LvTableAnchorsVehicles.expectedAmounts[0]? = some (0, [[(0, 21), (501, 39), (1001, 60), (1501, 81)]]) ∧ LvTableAnchorsVehicles.expectedAmounts[1]? = some (39, []) ∧ LvTableAnchorsVehicles.expectedAmounts[3]? = some (0, [[(0, 0), (51, 15), (96, 54), (116, 93), (131, 132), (156, 159), (176, 186), (201, 237), (226, 291), (251, 369), (276, 450), (301, 609), (351, 831)]]) ∧ LvTableAnchorsVehicles.expectedAmounts[4]? = some (0, [[(0, 18), (1501, 36), (1801, 60), (2101, 78), (2601, 93), (3001, 108), (3501, 120)], [(0, 12), (1501, 27), (2001, 42), (2501, 60), (3001, 102), (3501, 177), (4001, 252), (5001, 327)], [(0, 12), (56, 27), (93, 42), (130, 60), (167, 102), (204, 177), (241, 252), (301, 327)]]) := by refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lv_valsts_socialo_pabalstu_likums_r20260101_likumi_20261128.txt (sha256 633e3ef04b86646b, offset 8216), in force: Valsts sociālo pabalstu likums 6. pants (2), 2026: "ir vecumā no viena gada līdz 16 gadiem". Reviewed. -/
theorem anchor_LvTax26_benefitChild_o8 : LvTax26.benefitChild false 0 = false ∧ LvTax26.benefitChild false 1 = true ∧ LvTax26.benefitChild false 15 = true ∧ LvTax26.benefitChild false 16 = false ∧ LvTax26.benefitChild true 19 = true ∧ LvTax26.benefitChild true 20 = false := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/iin_2026-07-01.txt (sha256 e4134e3dbb5ef8d0, offset 203732), in force: IIN 13. pants (1) 1) a), b), 2026: "bet ne ilgāk kā līdz 24 gadu vecuma sasniegšanai". Reviewed. -/
theorem anchor_LvTax26_reliefChild_o8 : LvTax26.reliefChild true 23 = true ∧ LvTax26.reliefChild true 24 = false ∧ LvTax26.reliefChild false 17 = true ∧ LvTax26.reliefChild false 18 = false := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/akcizes.txt (sha256 3e34b2117d2fac95, offset 59538), in force: Par akcīzes nodokli (likumi.lv current text with the amendments of 04.12.2025 in force 01.01.2026, law/akcizes.txt saved 2026-11-21, never compared for this definition): 14. pants (1) 1) petrol 555 euro and 4) diesel 467 euro per 1000 l (from 1.1.2026, pārejas noteikumi 173, 179): "1) svinu nesaturošam benzīnam, tā aizstājējproduktiem un komponentiem (par 1000 litriem) — 555 euro ; 2) svinu saturošam benzīnam, tā aizstājējproduktiem un komponentiem (par 1000 litriem) — 640 euro ; 3) petrolejai, tās aizstājējproduktiem un komponentiem (par 1000 litriem) — 464 euro ; 4) dīzeļdegvielai (gāzeļļai), tās aizstājējproduktiem un komponentiem (par 1000 litriem) — 467 euro ;". Reviewed. -/
theorem anchor_LvGlobal_Y2026_Consumption_exciseJan_fuel_a22 : (LvGlobal.Y2026.Consumption.exciseJan.rates.filter (fun r => r.good == .petrol)).map (fun r => (r.perUnitNum, r.perUnitDen, r.minNum, r.minDen)) = [(555, 1000, 0, 1)] ∧ (LvGlobal.Y2026.Consumption.exciseJan.rates.filter (fun r => r.good == .diesel)).map (fun r => (r.perUnitNum, r.perUnitDen, r.minNum, r.minDen)) = [(467, 1000, 0, 1)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/akcizes.txt (sha256 3e34b2117d2fac95, offset 285778), in force: Par akcīzes nodokli (likumi.lv current text with the amendments of 04.12.2025 in force 01.01.2026, law/akcizes.txt saved 2026-11-21, never compared for this definition): pārejas noteikumi 168: marked gas oil for heating 324 euro per 1000 l from 1.1.2026: "(324 euro par 1000 litriem) piemēro ar 2026. gada 1. janvāri.". Reviewed. -/
theorem anchor_LvGlobal_Y2026_Consumption_exciseJan_heating_a22 : (LvGlobal.Y2026.Consumption.exciseJan.rates.filter (fun r => r.good == .heatingOil)).map (fun r => (r.perUnitNum, r.perUnitDen, r.minNum, r.minDen)) = [(324, 1000, 0, 1)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/akcizes.txt (sha256 3e34b2117d2fac95, offset 280206), in force: Par akcīzes nodokli (likumi.lv current text with the amendments of 04.12.2025 in force 01.01.2026, law/akcizes.txt saved 2026-11-21, never compared for this definition): pārejas noteikumi 159 3): 1.1.-31.12.2026 cigarettes 151,3 euro per 1000 + 15 % of the maximum retail price, at least 197,7 euro per 1000: "3) no 2026. gada 1. janvāra līdz 2026. gada 31. decembrim — summējot lielumus, kas iegūti, piemērojot šā punkta "a" un "b" apakšpunktā minētās nodokļa likmes, bet aprēķinātais nodoklis nedrīkst būt mazāks kā 197,7 euro par 1000 cigaretēm: a) 151,3 euro par 1000 cigaretēm, b) 15 procenti no maksimālās mazumtirdzniecības cenas;". Reviewed. -/
theorem anchor_LvGlobal_Y2026_Consumption_exciseJan_cigarettes_a22 : (LvGlobal.Y2026.Consumption.exciseJan.rates.filter (fun r => r.good == .cigarettes)).map (fun r => (r.perUnitNum, r.perUnitDen, r.adValoremBp, r.minNum, r.minDen)) = [(1513, 10000, 15 * 100, 1977, 10000)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/akcizes.txt (sha256 3e34b2117d2fac95, offset 271739), in force: Par akcīzes nodokli (likumi.lv current text with the amendments of 04.12.2025 in force 01.01.2026, law/akcizes.txt saved 2026-11-21, never compared for this definition): pārejas noteikumi 147 2): 1.3.2025-28.2.2026 beer 9,8 euro per % vol per 100 l (= 9,8 a litre of pure alcohol), at least 18,1 euro per 100 l: "2) no 2025. gada 1. marta līdz 2026. gada 28. februārim — 9,8 euro par katru absolūtā spirta tilpumprocentu, kas izteikts ar precizitāti līdz vienai desmitdaļai, bet ne mazāk kā 18,1 euro par 100 litriem alus;". Reviewed. -/
theorem anchor_LvGlobal_Y2026_Consumption_exciseJan_beer_a22 : (LvGlobal.Y2026.Consumption.exciseJan.rates.filter (fun r => r.good == .beer)).map (fun r => (r.perUnitNum, r.perUnitDen, r.minNum, r.minDen)) = [(98, 10, 181, 1000)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/akcizes.txt (sha256 3e34b2117d2fac95, offset 272971), in force: Par akcīzes nodokli (likumi.lv current text with the amendments of 04.12.2025 in force 01.01.2026, law/akcizes.txt saved 2026-11-21, never compared for this definition): pārejas noteikumi 149 2): 1.3.2025-28.2.2026 wine 134 euro per 100 l: "2) no 2025. gada 1. marta līdz 2026. gada 28. februārim — 134 euro par 100 litriem;". Reviewed. -/
theorem anchor_LvGlobal_Y2026_Consumption_exciseJan_wine_a22 : (LvGlobal.Y2026.Consumption.exciseJan.rates.filter (fun r => r.good == .wine)).map (fun r => (r.perUnitNum, r.perUnitDen, r.minNum, r.minDen)) = [(134, 100, 0, 1)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/akcizes.txt (sha256 3e34b2117d2fac95, offset 277440), in force: Par akcīzes nodokli (likumi.lv current text with the amendments of 04.12.2025 in force 01.01.2026, law/akcizes.txt saved 2026-11-21, never compared for this definition): pārejas noteikumi 155 2): 1.3.2025-28.2.2026 other alcoholic drinks 1955 euro per 100 l of absolute alcohol: "2) no 2025. gada 1. marta līdz 2026. gada 28. februārim — 1955 euro par 100 litriem absolūtā spirta;". Reviewed. -/
theorem anchor_LvGlobal_Y2026_Consumption_exciseJan_spirits_a22 : (LvGlobal.Y2026.Consumption.exciseJan.rates.filter (fun r => r.good == .spirits)).map (fun r => (r.perUnitNum, r.perUnitDen, r.minNum, r.minDen)) = [(1955, 100, 0, 1)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/akcizes.txt (sha256 3e34b2117d2fac95, offset 271949), in force: Par akcīzes nodokli (likumi.lv current text with the amendments of 04.12.2025 in force 01.01.2026, law/akcizes.txt saved 2026-11-21, never compared for this definition): pārejas noteikumi 147 3): 1.3.2026-28.2.2027 beer 10,58 euro per % vol per 100 l, at least 19,6 euro per 100 l: "3) no 2026. gada 1. marta līdz 2027. gada 28. februārim — 10,58 euro par katru absolūtā spirta tilpumprocentu, kas izteikts ar precizitāti līdz vienai desmitdaļai, bet ne mazāk kā 19,6 euro par 100 litriem alus;". Reviewed. -/
theorem anchor_LvGlobal_Y2026_Consumption_exciseMar_beer_a22 : (LvGlobal.Y2026.Consumption.exciseMar.rates.filter (fun r => r.good == .beer)).map (fun r => (r.perUnitNum, r.perUnitDen, r.minNum, r.minDen)) = [(1058, 100, 196, 1000)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/akcizes.txt (sha256 3e34b2117d2fac95, offset 273055), in force: Par akcīzes nodokli (likumi.lv current text with the amendments of 04.12.2025 in force 01.01.2026, law/akcizes.txt saved 2026-11-21, never compared for this definition): pārejas noteikumi 149 3): 1.3.2026-28.2.2027 wine 148 euro per 100 l: "3) no 2026. gada 1. marta līdz 2027. gada 28. februārim — 148 euro par 100 litriem;". Reviewed. -/
theorem anchor_LvGlobal_Y2026_Consumption_exciseMar_wine_a22 : (LvGlobal.Y2026.Consumption.exciseMar.rates.filter (fun r => r.good == .wine)).map (fun r => (r.perUnitNum, r.perUnitDen, r.minNum, r.minDen)) = [(148, 100, 0, 1)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/akcizes.txt (sha256 3e34b2117d2fac95, offset 277541), in force: Par akcīzes nodokli (likumi.lv current text with the amendments of 04.12.2025 in force 01.01.2026, law/akcizes.txt saved 2026-11-21, never compared for this definition): pārejas noteikumi 155 3): 1.3.2026-28.2.2027 other alcoholic drinks 2084 euro per 100 l of absolute alcohol: "3) no 2026. gada 1. marta līdz 2027. gada 28. februārim — 2084 euro par 100 litriem absolūtā spirta;". Reviewed. -/
theorem anchor_LvGlobal_Y2026_Consumption_exciseMar_spirits_a22 : (LvGlobal.Y2026.Consumption.exciseMar.rates.filter (fun r => r.good == .spirits)).map (fun r => (r.perUnitNum, r.perUnitDen, r.minNum, r.minDen)) = [(2084, 100, 0, 1)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mk656_likumi_278067_20261211.txt (sha256 0ae57620aeea6302, offset 950), in force: MK noteikumi Nr. 656, 2. punkts (MK 19.11.2025 noteikumu Nr. 680 redakcijā; likumi.lv text saved by A8, law/mk656_likumi_278067_20261211.txt, never compared for this definition): minimum monthly wage 780 euro in 2026: "2. Minimālā mēneša darba alga normālā darba laika ietvaros ir 780 euro.". Reviewed. -/
theorem anchor_LvGlobal_Social_annualMinimum_a22 : LvGlobal.Social.annualMinimum 2026 = 12 * 780 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/vsapl_2026-07-01.txt (sha256 adf1bfdafbc1baf0, offset 47572), in force: likums Par valsts sociālo apdrošināšanu 18. panta 1. daļa, redaction of 1.7.2026 (likumi.lv, law/vsapl_2026-07-01.txt saved by A19): employee 10,50 %; the pensioner splits 9,25 / 9,76 % (MK Nr. 786, saved only in its 2025 redaction) not anchored here: "(1) Obligāto iemaksu likme, ja darba ņēmējs tiek apdrošināts visiem sociālās apdrošināšanas veidiem, ir 34,09 procenti, no kuriem 23,59 procentus maksā darba devējs un 10,50 procentus — darba ņēmējs.". Reviewed. -/
theorem anchor_LvGlobal_Social_employeeRate_a22 : LvGlobal.Social.employeeRate { (default : TaxKernel.Adult) with age := 40 } (Lean.Json.mkObj []) = 1050 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lv_likums_par_valsts_socialo_apdrosinasanu_2026_likumi_20261127.txt (sha256 3c2c5f84d76ec360, offset 48049), in force: Likums "Par valsts sociālo apdrošināšanu", current consolidation on likumi.lv (fetched 27.11.2026, amendments to 16.04.2026; copied by A25 from exchange/law/LV + ARCHIVE_INDEX) 18. pants (1): employer 23,59 % of 34,09 %; 14. pants (5): maximum contribution object 105 300 euro a year (same file): "18.pants. Obligāto un brīvprātīgo iemaksu likme (1) Obligāto iemaksu likme, ja darba ņēmējs tiek apdrošināts visiem sociālās apdrošināšanas veidiem, ir 34,09 procenti, no kuriem 23,59 procentus maksā darba devējs". Reviewed. -/
theorem anchor_LvGlobal_Social_c0_a25 : LvGlobal.Social.c0.sched = TaxKernel.Schedule.flat 2359 ∧ LvGlobal.Social.c0.ceiling = 105300 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lv_valsts_socialo_pabalstu_likums_r20260101_likumi_20261128.txt (sha256 633e3ef04b86646b, offset 8944), in force: Valsts sociālo pabalstu likums, redakcija 1.1.2026 (likumi.lv; copied by A25 from exchange/law/LV + ARCHIVE_INDEX), 6. pants (2²): 25 euro for one child, 100 for two, 225 for three, 100 a child for four and more (month): "Ģimenes valsts pabalsta apmērs ir: 1) par vienu bērnu — 25 euro mēnesī; 2) par diviem bērniem — 100 euro mēnesī; 3) par trim bērniem — 225 euro mēnesī; 4) par četriem un vairāk bērniem — 100 euro mēnesī par katru bērnu.". Reviewed. -/
theorem anchor_LvTax26_fvpMonth_a25 : LvTax26.fvpMonth 1 = 2500 ∧ LvTax26.fvpMonth 2 = 10000 ∧ LvTax26.fvpMonth 3 = 22500 ∧ LvTax26.fvpMonth 4 = 4 * 10000 ∧ LvTax26.fvpMonth 5 = 5 * 10000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/iin_2026-07-01.txt (sha256 e4134e3dbb5ef8d0, offset 290769), in force: likums Par iedzīvotāju ienākuma nodokli 19. panta 2.1 daļa (redakcija 2026-07-01, likumi.lv 56880); literal lifted into LvGlobal.MF.seMinimumEur (model unit euro, as annualMinimum): "iemaksā vienotajā nodokļu kontā 50 euro". Reviewed. -/
theorem anchor_LvGlobal_MF_seMinimum_o8 : LvGlobal.MF.seMinimumEur = 50 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mk786_2025-07-01.txt (sha256 7a9f143162ae39a1, offset 2391), in force: MK noteikumi Nr. 786, 3. un 4. punkts (redakcija 01.01.2025-, likumi.lv 319695; redakcijas-datums 2026/07/01 shows the same version in force): "attiecīgi 20,77 % un 9,25 %". Reviewed. -/
theorem anchor_LvGlobal_Social_householdRule_o8 : (LvGlobal.Social.householdRule { (default : TaxKernel.Adult) with age := 40 } (Lean.Json.mkObj [("lvEmployerPensionClass", Lean.Json.str "stateOldAgePension")])).1.sched = TaxKernel.Schedule.flat 2077 ∧ (LvGlobal.Social.householdRule { (default : TaxKernel.Adult) with age := 40 } (Lean.Json.mkObj [("lvEmployerPensionClass", Lean.Json.str "servicePension")])).1.sched = TaxKernel.Schedule.flat 2194 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mk786_2025-07-01.txt (sha256 7a9f143162ae39a1, offset 3033), in force: MK noteikumi Nr. 786, 3. un 4. punkts (redakcija 01.01.2025-, in force 2026): "attiecīgi 21,94 % un 9,76 %". Reviewed. -/
theorem anchor_LvGlobal_Social_employeeRate_o8 : LvGlobal.Social.employeeRate { (default : TaxKernel.Adult) with age := 40 } (Lean.Json.mkObj [("lvEmployerPensionClass", Lean.Json.str "servicePension")]) = 976 ∧ LvGlobal.Social.employeeRate { (default : TaxKernel.Adult) with age := 40 } (Lean.Json.mkObj [("lvEmployerPensionClass", Lean.Json.str "stateOldAgePension")]) = 925 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mk656_likumi_278067_20261211.txt (sha256 0ae57620aeea6302, offset 950), in force: MK noteikumi Nr. 656, 2. punkts (redakcija 01.01.2026-31.12.2026); minimumShortfall uses annualMinimum 2026: "2. Minimālā mēneša darba alga normālā darba laika ietvaros ir 780 euro.". Reviewed. -/
theorem anchor_LvGlobal_Social_minimumShortfall_o8 : LvGlobal.Social.annualMinimum 2026 = 12 * 780 := by decide
