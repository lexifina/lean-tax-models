import RoGlobal.Consumption
import RoGlobal.Y2026.Consumption
import RoGlobal.Y2026.Other
import RoGlobal.Y2026.Property
import RoGlobal.Y2026.Req87MonumentLandTax

/-!
# RoGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cf_20261211.txt (sha256 856551c395343394, offset 1474977), in force: Codul fiscal art. 291 (1), (2) (la 01-08-2025, Legea 141/2025); reduced 11 % in (2): "Articolul 291 Cotele (1) Cota standard se aplică asupra bazei de impozitare pentru operațiunile impozabile care nu sunt scutite de taxă sau care nu sunt supuse cotei reduse, iar nivelul acesteia este 21%.". Reviewed. -/
theorem anchor_RoGlobal_Consumption_vat2 : RoGlobal.Consumption.vat2.standard = 21 * 100 ∧ RoGlobal.Consumption.vat2.reduced = 11 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cf_20261211.txt (sha256 856551c395343394, offset 2480365), in force: Codul fiscal (Legea 227/2015), legislatie.just.ro consolidated text fetched 2026-12-11 art. 470 (2) rows 1, 3-6 as amended by OUG 78/2025 (from 1.1.2026), lei / 200 cmc, five pollution columns (tenths of a leu in the model): "1 Motociclete, tricicluri, cvadricicluri și autoturisme cu capacitatea cilindrică de până la 1.600 cmc inclusiv 19,5 18,8 17,6 16,5 16,2 2 Motociclete, tricicluri și cvadricicluri cu capacitatea cilindrică de peste 1.600 cmc 22,1 21,3 19,9 18,7 18,4 3 Autoturisme cu capacitatea cilindrică între 1.601 cmc și 2.000 cmc inclusiv 29,7 28,5 26,7 25,1 24,6 4 Autoturisme cu capacitatea cilindrică între 2". Reviewed. -/
theorem anchor_RoGlobal_Y2026_Other_rows : RoGlobal.Y2026.Other.rows = [(-1, 1600, [195, 188, 176, 165, 162]), (1600, 2000, [297, 285, 267, 251, 246]), (2000, 2600, [922, 886, 828, 778, 763]), (2600, 3000, [1829, 1728, 1541, 1512, 1498]), (3000, TaxKernel.Global.VehicleTax.noBound, [3190, 2973, 2944, 2900, 2755])] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cf_20261211.txt (sha256 856551c395343394, offset 2480365), in force: Codul fiscal (Legea 227/2015), legislatie.just.ro consolidated text fetched 2026-12-11 art. 470 (2) rows 1-2 (OUG 78/2025, from 1.1.2026): "1 Motociclete, tricicluri, cvadricicluri și autoturisme cu capacitatea cilindrică de până la 1.600 cmc inclusiv 19,5 18,8 17,6 16,5 16,2 2 Motociclete, tricicluri și cvadricicluri cu capacitatea cilindrică de peste 1.600 cmc 22,1 21,3 19,9 18,7 18,4". Reviewed. -/
theorem anchor_RoGlobal_Y2026_Other_motorcycleRows26 : RoGlobal.Y2026.Other.motorcycleRows26 = [(-1, 1600, [195, 188, 176, 165, 162]), (1600, TaxKernel.Global.VehicleTax.noBound, [221, 213, 199, 187, 184])] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cf_20261211.txt (sha256 856551c395343394, offset 2577458), in force: Codul fiscal (Legea 227/2015), legislatie.just.ro consolidated text fetched 2026-12-11 art. 500^2 a) as amended by Legea 239/2025 (from 1.1.2026): 0,9 % above 2 500 000 lei; boundary points: "a) în cazul proprietăților reprezentând clădiri rezidențiale, prin aplicarea unei cote de 0,9% asupra diferenței dintre valoarea impozabilă a clădirii comunicată de către organul fiscal local și plafonul de 2.500.000 lei;". Reviewed. -/
theorem anchor_RoGlobal_Y2026_Property_hvBuilding : RoGlobal.Y2026.Property.hvBuilding 2500000 = 0 ∧ RoGlobal.Y2026.Property.hvBuilding 3500000 = 9000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cf_20261211.txt (sha256 856551c395343394, offset 2577910), in force: Codul fiscal (Legea 227/2015), legislatie.just.ro consolidated text fetched 2026-12-11 art. 500^2 b) as amended by Legea 239/2025 (from 1.1.2026): 0,9 % above 375 000 lei; boundary points: "prietăților reprezentând autoturisme, prin aplicarea unei cote de 0,9% asupra diferenței dintre valoarea de achiziție și plafonul de 375.000 lei.". Reviewed. -/
theorem anchor_RoGlobal_Y2026_Property_hvCar : RoGlobal.Y2026.Property.hvCar 375000 = 0 ∧ RoGlobal.Y2026.Property.hvCar 475000 = 900 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cf_20261211.txt (sha256 856551c395343394, offset 2348487), in force: Codul fiscal anexa 1 to title VIII, column 2026 (legislatie.just.ro consolidated): beer 5,83 lei/hl/°Plato, still wine 11 lei/hl, ethyl alcohol 5.848,49 lei/hl pure alcohol, unleaded petrol 3.059,80 and diesel 2.804,29 lei/1 000 l (also MF table 1 of 9.1.2026): "+ Anexa nr. 1 Nr. crt. Denumirea produsului sau a grupei de produse U.M. Acciza (lei/U.M.) 2024 2025 2026 0 1 2 3 4 5 Alcool și băuturi alcoolice 1. Bere, din care: 4,62 5,30 5,83 1.1. Bere produsă de producătorii independenți a căror producție anuală nu depășește 200 mii hl hl/1 grad Plato 2,54 2,92 3,21 2. Vinuri hl de produs 2.1. vinuri liniștite 0,00 10 11 2.2. vinuri spumoase 66,34 76,19 83,8". Reviewed. -/
theorem anchor_RoGlobal_Y2026_Consumption_acc26 : (RoGlobal.Y2026.Consumption.acc26.getD 0 default).perPlatoNum = 583 ∧ (RoGlobal.Y2026.Consumption.acc26.getD 1 default).perUnitNum = 11 ∧ (RoGlobal.Y2026.Consumption.acc26.getD 2 default).perUnitNum = 584849 ∧ (RoGlobal.Y2026.Consumption.acc26.getD 3 default).perUnitNum = 305980 ∧ (RoGlobal.Y2026.Consumption.acc26.getD 4 default).perUnitNum = 280429 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cf_20261211.txt (sha256 856551c395343394, offset 1961564), in force: Codul fiscal art. 343 (5) notes: specific excise 576,360 lei/1 000 to 31.3.2026 (Legea 141/2025 art. V (2)), 584,025 from 1.4.2026 (Ordinul 377/2026); minimum = total excise of anexa 1 for 2026, 718,97 lei/1 000 (art. 343 (6)); the 10 % ad valorem part not anchored here: "în perioada 1 august 2025-31 martie 2026 inclusiv, acciza specifică pentru țigarete este de 576,360 lei/1.000 de țigarete. Conform articolului 1 din ORDINUL nr. 377 din 27 martie 2026, publicat în MONITORUL OFICIAL nr. 252 din 31 martie 2026, nivelul accizei specifice la țigarete începând cu 1 aprilie 2026 este de 584,025 lei/1.000 țigarete.". Reviewed. -/
theorem anchor_RoGlobal_Y2026_Consumption_cigarettes26 : RoGlobal.Y2026.Consumption.cigarettes26.map (fun r => (r.perUnitNum, r.minNum)) = [(576360, 71897), (584025, 71897)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cf_20261211.txt (sha256 856551c395343394, offset 2455767), in force: Codul fiscal (Legea 227/2015), legislatie.just.ro consolidation fetched 11.12.2026, version in force 2026: art. 465 alin. (7) table row 1 as amended by Legea 239/2025 art. XII pct. 39 from 1.1.2026: teren cu construcții 60-83 lei/ha: "(7) În cazul unui teren amplasat în extravilan, impozitul/taxa pe teren se stabilește prin înmulțirea suprafeței terenului, exprimată în hectare, cu suma corespunzătoare prevăzută în următorul tabel, înmulțită cu coeficientul de corecție corespunzător prevăzut la art. 457 alin. (6) : + Nr. crt. Categoria de folosință Impozit (lei) 1. Teren cu construcții 60-83". Reviewed. -/
theorem anchor_RoGlobal_Y2026_Req87MonumentLandTax_art465_7BuiltRange : RoGlobal.Y2026.Req87MonumentLandTax.art465_7BuiltRange = (60, 83) := by decide
