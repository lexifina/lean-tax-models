import RoGlobal.Capital
import RoGlobal.Consumption
import RoGlobal.Corporate
import RoGlobal.CxeConcepts
import RoGlobal.Other
import RoGlobal.Social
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

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cf_20261211.txt (sha256 856551c395343394, offset 103373), in force: Codul fiscal (Legea 227/2015), consolidated text on legislatie.just.ro fetched 11.12.2026: art. 17: "Cota de impozit pe profit care se aplică asupra profitului impozabil este de 16%". Reviewed. -/
theorem anchor_RoGlobal_Corporate_cit : RoGlobal.Corporate.cit.sched = TaxKernel.Schedule.flat (16 * 100) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cf_20261211.txt (sha256 856551c395343394, offset 807734), in force: Codul fiscal (Legea 227/2015), consolidated text on legislatie.just.ro fetched 11.12.2026: art. 111 (1) as amended by OG 16/2022 (in force 1.1.2023; unchanged in the 2026 text): 3 % up to 3 years held, 1 % above: "a) 3% pentru construcțiile de orice fel și terenurile aferente acestora, precum și asupra terenurilor de orice fel fără construcții, deținute o perioadă de până la 3 ani inclusiv; ... b) 1% pentru imobilele descrise la lit. a) , deținute o perioadă mai mare de 3 ani.". Reviewed. -/
theorem anchor_RoGlobal_Capital_immovableRate : RoGlobal.Capital.immovableRate 36 = 3 ∧ RoGlobal.Capital.immovableRate 37 = 1 ∧ RoGlobal.Capital.immovableRate 0 = 3 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cf_20261211.txt (sha256 856551c395343394, offset 378984), in force: Codul fiscal (Legea 227/2015) consolidated by legislatie.just.ro, state of 11.12.2026 (law/cf_20261211.txt, saved earlier, not compared for this definition): art. 42^2 pct. 1 (i): fiscal group at 75 % held (in force from 1.1.2021, Legea 296/2020): "1. Grupul fiscal în domeniul impozitului pe profit se constituie din cel puțin două dintre următoarele entități, denumite în continuare membri: (i) o persoană juridică română/persoană juridică cu sediul social în România înființată potrivit legislației europene și una sau mai multe persoane juridice române/persoane juridice cu sediul social în România înființate potrivit legislației europene la ca". Reviewed. -/
theorem anchor_RoGlobal_CxeConcepts_params26_grp_a21 : RoGlobal.CxeConcepts.params26.grp.map (·.minStakeBp) = some (75 * 100) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cf_20261211.txt (sha256 856551c395343394, offset 182775), in force: Codul fiscal (Legea 227/2015) consolidated by legislatie.just.ro, state of 11.12.2026 (law/cf_20261211.txt, saved earlier, not compared for this definition): art. 25 (4) lit. i) as amended by OUG 115/2023 from 1.1.2024: sponsorship credit capped at the lower of 0,75 % of turnover and 20 % of the profit tax: "i) cheltuielile de sponsorizare și/sau mecenat, acordate potrivit legii; contribuabilii care efectuează sponsorizări și/sau acte de mecenat, potrivit prevederilor Legii nr. 32/1994 privind sponsorizarea, cu modificările și completările ulterioare, și ale Legii bibliotecilor nr. 334/2002, republicată, cu modificările și completările ulterioare, scad sumele aferente din impozitul pe profit datorat l". Reviewed. -/
theorem anchor_RoGlobal_CxeConcepts_params26_don_a21 : RoGlobal.CxeConcepts.params26.don.map (fun d => (d.creditCapTurnoverBp, d.creditCapTaxBp)) = some (75, 20 * 100) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cf_20261211.txt (sha256 856551c395343394, offset 2452719), in force: Codul fiscal art. 465 alin. (2) (Legea 196/2017, from 1.1.2018; unchanged in the consolidated text of 11.12.2026, legislatie.just.ro); table parsed by tables/ro_art465_457.py into RoGlobal/Y2026/TableAnchorsLand.lean; theorem art465_2Rows_matches_source: "Zona în cadrul localității Nivelurile impozitului/taxei, pe ranguri de localități - lei/ha - 0 I II III IV V A 8282-20706 6878-17194 6042-15106 5236-13090 711-1788 569-1422 B 6878-17194 5199-12998 4215-10538 3558-8894 569-1422 427-1068 C 5199-12998 3558-8894 2668-6670 1690-4226 427-1068 284-710 D 3558-8894 1690-4226 1410-3526 984-2439 278-696 142-356". Reviewed. -/
example := @RoGlobal.Y2026.Req87MonumentLandTax.art465_2Rows_matches_source

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cf_20261211.txt (sha256 856551c395343394, offset 2452719), in force: Codul fiscal art. 465 alin. (2) (Legea 196/2017, from 1.1.2018; unchanged in the consolidated text of 11.12.2026, legislatie.just.ro); table parsed by tables/ro_art465_457.py into RoGlobal/Y2026/TableAnchorsLand.lean; theorem art465_2Rows_matches_source: "Zona în cadrul localității Nivelurile impozitului/taxei, pe ranguri de localități - lei/ha - 0 I II III IV V A 8282-20706 6878-17194 6042-15106 5236-13090 711-1788 569-1422 B 6878-17194 5199-12998 4215-10538 3558-8894 569-1422 427-1068 C 5199-12998 3558-8894 2668-6670 1690-4226 427-1068 284-710 D 3558-8894 1690-4226 1410-3526 984-2439 278-696 142-356". Reviewed. -/
example := @RoGlobal.Y2026.Req87MonumentLandTax.art465_2Rows_matches_source

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cf_20261211.txt (sha256 856551c395343394, offset 2391519), in force: Codul fiscal art. 457 alin. (6) (consolidated text of 11.12.2026, legislatie.just.ro); table parsed by tables/ro_art465_457.py into RoGlobal/Y2026/TableAnchorsLand.lean; theorem art457_6Rows_matches_source: "(6) Valoarea impozabilă a clădirii se ajustează în funcție de rangul localității și zona în care este amplasată clădirea, prin înmulțirea valorii determinate conform alin. (2)-(5) cu coeficientul de corecție corespunzător, prevăzut în tabelul următor: Zona în cadrul localității Rangul localității 0 I II III IV V A 2,60 2,50 2,40 2,30 1,10 1,05 B 2,50 2,40 2,30 2,20 1,05 1,00 C 2,40 2,30 2,20 2,10 ". Reviewed. -/
example := @RoGlobal.Y2026.Req87MonumentLandTax.art457_6Rows_matches_source

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cf_20261211.txt (sha256 856551c395343394, offset 2391519), in force: Codul fiscal art. 457 alin. (6) (consolidated text of 11.12.2026, legislatie.just.ro); table parsed by tables/ro_art465_457.py into RoGlobal/Y2026/TableAnchorsLand.lean; theorem art457_6Rows_matches_source: "(6) Valoarea impozabilă a clădirii se ajustează în funcție de rangul localității și zona în care este amplasată clădirea, prin înmulțirea valorii determinate conform alin. (2)-(5) cu coeficientul de corecție corespunzător, prevăzut în tabelul următor: Zona în cadrul localității Rangul localității 0 I II III IV V A 2,60 2,50 2,40 2,30 1,10 1,05 B 2,50 2,40 2,30 2,20 1,05 1,00 C 2,40 2,30 2,20 2,10 ". Reviewed. -/
example := @RoGlobal.Y2026.Req87MonumentLandTax.art457_6Rows_matches_source

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cf_20261211.txt (sha256 856551c395343394, offset 1215533), in force: Codul fiscal art. 220^3 (1), consolidated text legislatie.just.ro saved 11.12.2026 (alin. (2)-(3) repealed by Legea 296/2023); in force 2026: "(1) Cota contribuției asiguratorii pentru muncă este de 2,25%.". Reviewed. -/
theorem anchor_RoGlobal_Social_c0_a28 : RoGlobal.Social.c0.sched = TaxKernel.Schedule.flat 225 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/hcgmb514_2025_pmb.txt (sha256 70274d1d1d6c8861, offset 9842), in force: HCGMB nr. 514/23.12.2025 annex 1 section 3.1.I row 9 (București, municipal level), local taxes for 2026; electric row: Codul fiscal art. 470 alin. (3^1) 40 lei/an (law/cf_20261211.txt): "9 Tractoare înmatriculate 30 lei/200". Reviewed. -/
theorem anchor_RoOther_bucharestTractors26 : (RoGlobal.Other.bucharestTractors26.take 2).map (·.parts) = [[(.engineCcm, RoGlobal.Other.p11roCcm 30)], [(.engineCcm, RoGlobal.Other.p11roCcm 30)]] ∧ (RoGlobal.Other.bucharestTractors26.take 2).map (·.multiplierBp) = [10000, 10000] ∧ (RoGlobal.Other.bucharestTractors26.drop 2).map (·.fixed) = [40] := ⟨rfl, rfl, rfl⟩
