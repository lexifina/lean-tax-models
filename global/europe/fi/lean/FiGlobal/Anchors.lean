import FiGlobal.Capital
import FiGlobal.CapitalBands
import FiGlobal.Consumption
import FiGlobal.Y2026.Consumption
import FiGlobal.Y2026.Pit.Assess
import FiGlobal.Y2026.Pit.Household
import FiGlobal.Y2026.Pit.Params
import FiGlobal.Y2026.Pit.Years
import FiGlobal.Y2026.Wealth

/-!
# FiGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x100, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/asteikko_2025_1140.txt (sha256 f59b2116c58dd7d7, offset 287), in force: Laki vuoden 2026 tuloveroasteikosta 1140/2025 (Finlex open data, as enacted), 1 §, in force 1.1.2026 (table cells join in the number scanner: no text_values): "Verotettava ansiotulo, euroa Vero alarajan kohdalla, euroa Vero alarajan ylittävästä tulon osasta, % 0 0 12,64 22 000 2 780,8 19 32 600 4 794,8 30,25 40 100 7 063,55 33,25 52 100 11 053,55 37,5". Reviewed. -/
theorem anchor_FiTax26_yp2026_sched : FiTax26.yp2026.sched = TaxKernel.Schedule.ofList [(0, 1264), (2200000, 1900), (3260000, 3025), (4010000, 3325), (5210000, 3750)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tvl_muutos_2025_1141.txt (sha256 4fed63fd534b2383, offset 3918), in force: Laki tuloverolain muuttamisesta 1141/2025 (Finlex open data), in force 1.1.2026, first applied to tax year 2026, TVL 106 §: "Jos verovelvollisen luonnollisen henkilön puhdas ansiotulo edellä mainittujen vähennysten jälkeen ei ole 4 265 euron määrää suurempi". Reviewed. -/
theorem anchor_FiTax26_yp2026_basic : FiTax26.yp2026.basicFull = 426500 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tvl_muutos_2025_1141.txt (sha256 4fed63fd534b2383, offset 5877), in force: Laki tuloverolain muuttamisesta 1141/2025 (Finlex open data), in force 1.1.2026, first applied to tax year 2026, TVL 125 § 2 mom: "Vähennys on 18 prosenttia 1 momentissa tarkoitettujen tulojen määrästä. Vähennyksen enimmäismäärä on kuitenkin 3 430 euroa. Verovelvollisen puhtaan ansiotulon ylittäessä 35 000 euroa vähennyksen määrä pienenee 2 prosentilla puhtaan ansiotulon 35 000 euroa ylittävältä osalta puhtaan ansiotulon 50 550 euroon saakka. Vähennyksen määrä ei pienene puhtaan ansiotulon 50 550 euroa ylittävältä osalta.". Reviewed. -/
theorem anchor_FiTax26_yp2026_wc : FiTax26.yp2026.wcRate = 1800 ∧ FiTax26.yp2026.wcMax = 343000 ∧ FiTax26.yp2026.wcTaper = TaxKernel.Schedule.ofList [(0, 0), (3500000, 200), (5055000, 0)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/vna_2025_1026.txt (sha256 98618138c29a1a73, offset 380), in force: Valtioneuvoston asetus sairausvakuutusmaksujen maksuprosenteista vuonna 2026, 1026/2025, 1 § (1,49 % on other income = 1,10 + 0,39): "Vakuutetulta vuonna 2026 perittävä sairausvakuutuksen sairaanhoitomaksu on 1,10 prosenttia kunnallisverotuksessa verotettavasta ansiotulosta". Reviewed. -/
theorem anchor_FiTax26_yp2026_med : FiTax26.yp2026.medR = 110 ∧ FiTax26.yp2026.medR + FiTax26.yp2026.medExtraR = 149 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/vna_2025_1026.txt (sha256 98618138c29a1a73, offset 892), in force: Valtioneuvoston asetus sairausvakuutusmaksujen maksuprosenteista vuonna 2026, 1026/2025, 2 §: "perittävä sairausvakuutuksen päivärahamaksu on 0,88 prosenttia palkka- ja yrittäjätulosta sekä muusta sairausvakuutuslain 18 luvun 15–18 §:ssä tarkoitetusta maksuperusteesta, jos vuotuisen palkka- ja yrittäjätulon yhteismäärä on vähintään 17 255 euroa". Reviewed. -/
theorem anchor_FiTax26_yp2026_daily : FiTax26.yp2026.dailyR = 88 ∧ FiTax26.yp2026.dailyLim = 1725500 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tvl_muutos_2025_1141.txt (sha256 4fed63fd534b2383, offset 5563), in force: Laki tuloverolain muuttamisesta 1141/2025 (Finlex open data), in force 1.1.2026, first applied to tax year 2026, TVL 124 § 4 mom (threshold 60 000 inline in pensionSurtax26): "Luonnollisen henkilön on suoritettava eläketulon lisäveroa 5,85 prosenttia siltä osin kuin eläketulo vähennettynä eläketulovähennyksen määrällä ylittää 60 000 euroa". Reviewed. -/
theorem anchor_FiTax26_pensionSurtax : FiTax26.pensionSurtaxRate = 585 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/alvl_muutos_2025_1358.txt (sha256 62f795eb02f96308, offset 369), in force: Laki arvonlisäverolain 85 §:n muuttamisesta 1358/2025 (Finlex open data), in force 1.1.2026: "suoritettava vero on 13,5 prosenttia veron perusteesta: Tämä laki tulee voimaan 1 päivänä tammikuuta 2026". Reviewed. -/
theorem anchor_FiGlobal_Y2026_Consumption_vat26 : FiGlobal.Y2026.Consumption.vat26.reduced = 1350 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tvl_cons_fin20251141.txt (sha256 9ded1cb20bbe81e0, offset 55703), in force: Tuloverolaki 1535/1992, Finlex consolidated version incl. L 1141/2025 (opendata.finlex.fi statute-consolidated/1992/1535/fin@20251141), in force 2026; 30 a §: "30 a § Yrittäjävähennys Luonnollisen henkilön ja kuolinpesän tulona verotettavasta verovuoden elinkeinotoiminnan, maatalouden, metsätalouden ja porotalouden tulosta vähennetään yrittäjävähennyksenä viisi prosenttia". Reviewed. -/
theorem anchor_FiTax26_entrepreneurDed_2026 : FiTax26.entrepreneurDed { taxYear := 2026, selfEmp := 1000000 } = 50000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tvl_cons_fin20251141.txt (sha256 9ded1cb20bbe81e0, offset 249075), in force: Tuloverolaki 1535/1992, Finlex consolidated version incl. L 1141/2025 (opendata.finlex.fi statute-consolidated/1992/1535/fin@20251141), in force 2026; 124 § 2 mom: "Pääomatulosta suoritetaan tuloveroa 30 prosenttia ( pääomatulon tuloveroprosentti ). Siltä osin kuin verovelvollisen verotettavan pääomatulon määrä ylittää 30 000 euroa, pääomatulosta suoritetaan veroa 34 prosenttia". Reviewed. -/
theorem anchor_FiTax26_capitalSchedule : FiTax26.capitalSchedule = TaxKernel.Schedule.ofList [(0, 3000), (3000000, 3400)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tvl_cons_fin20251141.txt (sha256 9ded1cb20bbe81e0, offset 131009), in force: Tuloverolaki 1535/1992, Finlex consolidated version incl. L 1141/2025 (opendata.finlex.fi statute-consolidated/1992/1535/fin@20251141), in force 2026; 54 d § 1 mom, wording in force until 31.12.2026 (L 377/2025 amends it from 1.1.2027): "maksuja yhteensä 5 000 euroa vuodessa. Vähennyskelpoinen enimmäismäärä on kuitenkin 2 500 euroa, jos verovelvollisen työnantaja on verovuonna maksanut verovelvolliselle ottamansa vapaaehtoisen yksilöllisen eläkevakuutuksen maksuja.". Reviewed. -/
theorem anchor_FiTax26_pensionSavingDeduction_2026 : FiTax26.pensionSavingDeduction { id := "a", year := 2026, pensionContributions := 6000 } = 500000 ∧ FiTax26.pensionSavingDeduction { id := "a", year := 2026, pensionContributions := 6000, raw := Lean.Json.mkObj [("fiEmployerPaidPensionInsurance", Lean.Json.bool true)] } = 250000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tvl_cons_fin20251141.txt (sha256 9ded1cb20bbe81e0, offset 259291), in force: Tuloverolaki 1535/1992, Finlex consolidated version incl. L 1141/2025 (opendata.finlex.fi statute-consolidated/1992/1535/fin@20251141), in force 2026; 125 § 4 mom as amended by L 1141/2025, in force 1.1.2026: "Edellä 2 momentissa tarkoitettua enimmäismäärää korotetaan 105 eurolla jokaisesta alaikäisestä lapsesta, jonka huoltaja verovelvollinen on verovuoden päättyessä. Jos verovelvolliseen ei sovelleta tämän lain puolisoita koskevia säännöksiä eikä hänellä ole puolisoa ulkomailla, korotus myönnetään kaksinkertaisena niiden lasten osalta, joiden ainoa huoltaja hän on.". Reviewed. -/
theorem anchor_FiTax26_workCreditY_2026_children : FiTax26.workCreditY FiTax26.yp2026 { wages := 3000000, kids := 1, taxYear := 2026 } - FiTax26.workCreditY FiTax26.yp2026 { wages := 3000000, taxYear := 2026 } = 10500 ∧ FiTax26.workCreditY FiTax26.yp2026 { wages := 3000000, kids := 2, sole := true, taxYear := 2026 } - FiTax26.workCreditY FiTax26.yp2026 { wages := 3000000, taxYear := 2026 } = 42000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tvl_cons_fin20251141.txt (sha256 9ded1cb20bbe81e0, offset 249995), in force: Tuloverolaki 1535/1992, Finlex consolidated version incl. L 1141/2025 (opendata.finlex.fi statute-consolidated/1992/1535/fin@20251141), in force 2026; 124 § 4 mom as amended by L 1141/2025, in force 1.1.2026: "Luonnollisen henkilön on suoritettava eläketulon lisäveroa 5,85 prosenttia siltä osin kuin eläketulo vähennettynä eläketulovähennyksen määrällä ylittää 60 000 euroa.". Reviewed. -/
theorem anchor_FiTax26_pensionSurtax26 : FiTax26.pensionSurtax26 { pension := 10000000, taxYear := 2026 } = 234000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/fin_statute_2025_1349_20261211.txt (sha256 81e2a6ee964f3cd1, offset 745), in force: Laki perintö- ja lahjaverolain muuttamisesta 1349/2025 (opendata.finlex.fi), voimaan 1.1.2026; 14 § (veroluokat I ja II): "14 § Perintöveroa maksetaan I veroluokassa seuraavan asteikon mukaan: | Verotettavan osuuden arvo euroina | Veron vakioerä osuuden alarajan kohdalla euroina | Veroprosentti ylimenevästä osasta | 30 000–40 000 | 100 | 7 | 40 000–60 000 | 800 | 10 | 60 000–200 000 | 2 800 | 13 | 200 000–1 000 000 | 21 000 | 16 | 1 000 000– | 149 000 | 19 Perintöveroa maksetaan II veroluokassa seuraavan asteikon muka". Reviewed. -/
theorem anchor_FiGlobal_Y2026_Wealth_p6perint26 : FiGlobal.Y2026.Wealth.p6perint26.classes.map (fun c => [30000, 40000, 60000, 200000, 1000000].map (c.sched.tax TaxKernel.Rule.unitHalfUp)) = [[100, 800, 2800, 21000, 149000], [100, 2000, 7000, 47600, 295600]] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/fin_statute_2025_1349_20261211.txt (sha256 81e2a6ee964f3cd1, offset 2150), in force: Laki perintö- ja lahjaverolain muuttamisesta 1349/2025 (opendata.finlex.fi), voimaan 1.1.2026; 19 a § (veroluokat I ja II): "19 a § Lahjaveroa maksetaan I veroluokassa seuraavan asteikon mukaan: | Verotettavan osuuden arvo euroina | Veron vakioerä osuuden alarajan kohdalla euroina | Veroprosentti ylimenevästä osasta | 7 500–25 000 | 100 | 8 | 25 000–55 000 | 1 500 | 10 | 55 000–200 000 | 4 500 | 12 | 200 000–1 000 000 | 21 900 | 15 | 1 000 000– | 141 900 | 17 Lahjaveroa maksetaan II veroluokassa seuraavan asteikon mukaa". Reviewed. -/
theorem anchor_FiGlobal_Y2026_Wealth_p6lahja26 : FiGlobal.Y2026.Wealth.p6lahja26.classes.map (fun c => [7500, 25000, 55000, 200000, 1000000].map (c.sched.tax TaxKernel.Rule.unitHalfUp)) = [[100, 1500, 4500, 21900, 141900], [100, 3425, 10925, 52975, 300975]] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/fin_statute_2025_1353_20261211.txt (sha256 d6808506ed0d830b, offset 1372), in force: Laki tupakkaverolain liitteen muuttamisesta 1353/2025 (opendata.finlex.fi), verotaulukko for 1.1.-30.6.2026: "| Savukkeet | 1. | 11,05/kpl | 52,0 | -- Savukkeiden vähimmäisvero | 1A. | 40,76/kpl |". Reviewed. -/
theorem anchor_FiGlobal_Y2026_Consumption_gx26C : FiGlobal.Y2026.Consumption.gx26C.perUnitNum = 1105 ∧ FiGlobal.Y2026.Consumption.gx26C.minNum = 4076 ∧ FiGlobal.Y2026.Consumption.gx26C.adValoremBp = 5200 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/fin_statute_2025_1051_20261211.txt (sha256 e2d6bf12fea777cc, offset 2013), in force: Laki alkoholi- ja alkoholijuomaverolain liitteen muuttamisesta 1051/2025, voimaan 1.1.2026 (opendata.finlex.fi), tuoteryhmä 12 (beer); groups 24 (504,97) and 43 (56,28) in the same table, unchanged by 1099/2025 from 1.4.2026: "– yli 3,5 | 12. | 36,71 senttiä senttilitralta etyylialkoholia". Reviewed. -/
theorem anchor_FiGlobal_Y2026_Consumption_excise26 : FiGlobal.Y2026.Consumption.excise26.rates.map (fun r => (r.perUnitNum, r.perUnitDen)) = [(3671, 100), (50497, 10000), (1407, 25)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tvl_cons_fin20251141.txt (sha256 9ded1cb20bbe81e0, offset 249075), in force: Tuloverolaki 1535/1992 124 § 2 mom., Finlex consolidated fin@20251141 (disposal amounts in euros): "Pääomatulosta suoritetaan tuloveroa 30 prosenttia ( pääomatulon tuloveroprosentti ). Siltä osin kuin verovelvollisen verotettavan pääomatulon määrä ylittää 30 000 euroa, pääomatulosta suoritetaan veroa 34 prosenttia". Reviewed. -/
theorem anchor_FiGlobal_Capital_p6cgSecTax : FiGlobal.Capital.p6cgSecTax 30000 = 9000 ∧ FiGlobal.Capital.p6cgSecTax 40000 = 12400 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tvl_cons_fin20251141.txt (sha256 9ded1cb20bbe81e0, offset 249075), in force: Tuloverolaki 1535/1992 124 § 2 mom., Finlex consolidated fin@20251141 (disposal amounts in euros): "Pääomatulosta suoritetaan tuloveroa 30 prosenttia ( pääomatulon tuloveroprosentti ). Siltä osin kuin verovelvollisen verotettavan pääomatulon määrä ylittää 30 000 euroa, pääomatulosta suoritetaan veroa 34 prosenttia". Reviewed. -/
theorem anchor_FiGlobal_Capital_p6cgReTax : FiGlobal.Capital.p6cgReTax 30000 = 9000 ∧ FiGlobal.Capital.p6cgReTax 40000 = 12400 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tvl_cons_fin20251141.txt (sha256 9ded1cb20bbe81e0, offset 249075), in force: Tuloverolaki 1535/1992 124 § 2 mom., Finlex consolidated fin@20251141 (cents x bp): "Pääomatulosta suoritetaan tuloveroa 30 prosenttia ( pääomatulon tuloveroprosentti ). Siltä osin kuin verovelvollisen verotettavan pääomatulon määrä ylittää 30 000 euroa, pääomatulosta suoritetaan veroa 34 prosenttia". Reviewed. -/
theorem anchor_FiGlobal_CapitalBands_taxNumerator : FiGlobal.CapitalBands.taxNumerator 3000000 = 3000 * 3000000 ∧ FiGlobal.CapitalBands.taxNumerator 4000000 = 3000 * 3000000 + 3400 * 1000000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/alvl_cons_fin20251358_20261211.txt (sha256 5d3cc665020e7995, offset 122197), in force: Arvonlisäverolaki 1501/1993, Finlex consolidated fin@20251358 (in force 1.1.2026), 84 §: "84 § Suoritettava vero on 25,5 prosenttia veron perusteesta, ellei 85 tai 85 a §:ssä toisin säädetä.". Reviewed. -/
theorem anchor_FiGlobal_Consumption_vat_standard : FiGlobal.Consumption.vat.standard = 2550 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/alvl_cons_fin20251358_20261211.txt (sha256 5d3cc665020e7995, offset 127481), in force: Arvonlisäverolaki 1501/1993, Finlex consolidated fin@20251358 (in force 1.1.2026), 85 a § (publications): "siirrosta varastointimenettelystä ja maahantuonnista suoritettava vero on 10 prosenttia veron perusteesta. Edellä 1 momentissa tarkoitettuna julkaisuna". Reviewed. -/
theorem anchor_FiGlobal_Consumption_vat_reduced2 : FiGlobal.Consumption.vat.reduced2 = 1000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/alvl_cons_fin20251358_20261211.txt (sha256 5d3cc665020e7995, offset 8731), in force: Arvonlisäverolaki 1501/1993, Finlex consolidated fin@20251358 (in force 1.1.2026), 3 §: "jos kuluvan kalenterivuoden ja sitä edeltäneen kalenterivuoden liikevaihto on enintään 20 000 euroa". Reviewed. -/
theorem anchor_FiGlobal_Consumption_vat_threshold : FiGlobal.Consumption.vat.threshold = 20000 := by decide
