import FiTax.Loopholes
import FiTax.Params

/-!
# FiTax: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x100, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tvl_cons_fin20251141.txt (sha256 9ded1cb20bbe81e0, offset 65775), in force: tuloverolaki 1535/1992, Finlex consolidated version up to 1141/2025 (in force 1.1.2026), 33 b § 1 mom as temporarily amended by 1086/2025 (8.12.2025-31.12.2027): 25/75 % up to the eight per cent (kahdeksan prosentin) return, 85/15 % above 150 000 euroa: "Muusta kuin julkisesti noteeratusta yhtiöstä saadusta osingosta 25 prosenttia on veronalaista pääomatuloa ja 75 prosenttia verovapaata tuloa siihen määrään saakka, joka vastaa varojen arvostamisesta verotuksessa annetussa laissa (1142/2005) tarkoitetulle osakkeen verovuoden matemaattiselle arvolle laskettua kahdeksan prosentin vuotuista tuottoa. Siltä osin kuin verovelvollisen saamien tällaisten o". Reviewed. -/
theorem anchor_FiTax_unlisted_33b1 : FiTax.unlistedReturnRate = 8 * 100 ∧ FiTax.unlistedCapitalPart = 25 * 100 ∧ FiTax.unlistedLimit = 150000 * 100 ∧ FiTax.unlistedCapitalPartAbove = 85 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tvl_cons_fin20251141.txt (sha256 9ded1cb20bbe81e0, offset 67511), in force: TVL 33 b § 2 mom, Finlex consolidated up to 1141/2025 (in force 1.1.2026): "Edellä 1 momentissa tarkoitetun vuotuisen tuoton ylittävältä osalta osingosta 75 prosenttia on ansiotuloa ja 25 prosenttia verovapaata tuloa.". Reviewed. -/
theorem anchor_FiTax_unlisted_33b2 : FiTax.unlistedEarnedPart = 75 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tvl_cons_fin20251141.txt (sha256 9ded1cb20bbe81e0, offset 212911), in force: TVL 95 § 1 kohta, Finlex consolidated up to 1141/2025 (in force 1.1.2026; 1 kohta unchanged): "95 § Tulonhankkimisvähennys Verovelvollinen saa vähentää palkkatulostaan: 1) tulonhankkimisvähennyksenä 750 euroa". Reviewed. -/
theorem anchor_FiTax_expenseDeduction : FiTax.expenseDeduction = 750 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tvl_cons_fin20251141.txt (sha256 9ded1cb20bbe81e0, offset 256303), in force: TVL 125 § 2 mom as amended by 1141/2025 (in force 1.1.2026): the rate stays 18 % (the 2026 maximum 3 430 € and phase-out differ from the 2025 model): "125 § Työtulovähennys Ansiotulosta valtiolle suoritettavasta tuloverosta vähennetään työtulovähennys. Siltä osin kuin vähennys ylittää ansiotulosta valtiolle suoritettavan tuloveron määrän, se tehdään kunnallisverosta, sairausvakuutuksen sairaanhoitomaksusta ja kirkollisverosta näiden verojen suhteessa. Vähennys lasketaan verovelvollisen veronalaisten palkkatulojen, muusta toiselle suoritetusta ty". Reviewed. -/
theorem anchor_FiTax_workCreditRate : FiTax.workCreditRate = 18 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tvl_cons_fin20251141.txt (sha256 9ded1cb20bbe81e0, offset 259138), in force: TVL 125 § 3 mom, Finlex consolidated up to 1141/2025 (in force 2026): "Edellä 2 momentissa tarkoitettua vähennyksen enimmäismäärää korotetaan 1 200 eurolla, jos verovelvollinen on täyttänyt 65 vuotta ennen verovuoden alkua.". Reviewed. -/
theorem anchor_FiTax_workCreditAge65 : FiTax.workCreditAge65 = 1200 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tvl_cons_fin20251141.txt (sha256 9ded1cb20bbe81e0, offset 280168), in force: TVL 131 § 1 mom, Finlex consolidated up to 1141/2025 (in force 2026): "131 § Alijäämähyvityksen määrä Alijäämähyvitys on pääomatulon tuloveroprosentin mukainen osuus samana verovuonna syntyneestä 60 §:ssä tarkoitetusta pääomatulolajin alijäämästä, kuitenkin enintään 1 400 euroa.". Reviewed. -/
theorem anchor_FiTax_deficitMax : FiTax.deficitMax = 1400 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tvl_cons_fin20251141.txt (sha256 9ded1cb20bbe81e0, offset 249075), in force: TVL 124 § 3 mom (pääomatulon tuloveroprosentti 30, the rate of the 131 § deficit credit), Finlex consolidated up to 1141/2025 (in force 2026): "Pääomatulosta suoritetaan tuloveroa 30 prosenttia ( pääomatulon tuloveroprosentti ).". Reviewed. -/
theorem anchor_FiTax_deficitRate : FiTax.deficitRate = 30 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tvl_cons_fin20251141.txt (sha256 9ded1cb20bbe81e0, offset 249995), in force: TVL 124 § 4 mom as amended by 1141/2025 (in force 1.1.2026): rate 5,85 % unchanged (threshold 60 000 €; the 2025 model's 47 000 € is the 2025 threshold): "Luonnollisen henkilön on suoritettava eläketulon lisäveroa 5,85 prosenttia siltä osin kuin eläketulo vähennettynä eläketulovähennyksen määrällä ylittää 60 000 euroa.". Reviewed. -/
theorem anchor_FiTax_pensionSurtaxRate : FiTax.pensionSurtaxRate = 585 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tvl_cons_fin20251141.txt (sha256 9ded1cb20bbe81e0, offset 223771), in force: TVL 105 a § 2 mom as in force in 2024 (the year the finding G2 is about; repealed by 702/2024 from 1.1.2025), printed as 'Aiempi sanamuoto' in the Finlex consolidation up to 1141/2025: "105 a § on kumottu L:lla 5.12.2024/702 , joka tuli voimaan 1.1.2025. Aiempi sanamuoto kuuluu: 105 a § Ansiotulovähennys Verovelvollisen puhtaasta ansiotulosta vähennetään verotuksen ansiotulovähennys. Vähennys lasketaan verovelvollisen ansaitsemien veronalaisten palkkatulojen, muusta toiselle suoritetusta työstä, tehtävästä tai palveluksesta saatujen ansiotulojen, ansiotulona pidettävien käyttökor". Reviewed. -/
theorem anchor_FiTax_earnedIncomeDeduction2024 : FiTax.earnedIncomeDeduction2024.full = 3570 * 100 ∧ FiTax.earnedIncomeDeduction2024.start = 14000 * 100 ∧ FiTax.earnedIncomeDeduction2024.num * 1000 = 45 * FiTax.earnedIncomeDeduction2024.den := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tvl_cons_fin20251141.txt (sha256 9ded1cb20bbe81e0, offset 257425), in force: TVL 125 § 2 mom as in force 1.1.2025-31.12.2025 (702/2024; the FiTax model year), printed as 'Aiempi sanamuoto' in the Finlex consolidation up to 1141/2025: "L:lla 1141/2025 muutettu 2 momentti tulee voimaan 1.1.2026. Aiempi sanamuoto kuuluu: Vähennys on 18 prosenttia 1 momentissa tarkoitettujen tulojen määrästä. Vähennyksen enimmäismäärä on kuitenkin 3 225 euroa.". Reviewed. -/
theorem anchor_FiTax_workCreditMax_2025 : FiTax.workCreditMax = 3225 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tvl_cons_fin20251141.txt (sha256 9ded1cb20bbe81e0, offset 259655), in force: TVL 125 § 4 mom as in force 1.1.2025-31.12.2025 (702/2024; the FiTax model year), printed as 'Aiempi sanamuoto' in the Finlex consolidation up to 1141/2025: "L:lla 1141/2025 muutettu 4 momentti tulee voimaan 1.1.2026. Aiempi sanamuoto kuuluu: Edellä 2 momentissa tarkoitettua enimmäismäärää korotetaan 50 eurolla jokaisesta alaikäisestä lapsesta, jonka huoltaja verovelvollinen on verovuoden päättyessä. Jos verovelvolliseen ei sovelleta tämän lain puolisoita koskevia säännöksiä eikä hänellä ole puolisoa ulkomailla, korotus myönnetään kaksinkertaisena niid". Reviewed. -/
theorem anchor_FiTax_workCreditChild_2025 : FiTax.workCreditChild = 50 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lapsilisalaki_cons_1992_796_fin@20231299_20261212.txt (sha256 c3f678043703cf54, offset 5366), in force: Lapsilisälaki 796/1992 as amended by 1299/2023 (7 §, in force 1.1.2024; no later change to 7 § before 2027), Finlex consolidated open data, 7 § 1-3 mom: "7 § Lapsilisän määrä Lapsilisä on lasta kohden 94,88 euroa kalenterikuukaudessa. Jos 6 §:ssä tarkoitetulla henkilöllä on oikeus nostaa lapsilisää useammasta kuin yhdestä lapsesta, lapsilisän määrä on toisesta lapsesta 104,84 euroa, kolmannesta lapsesta 133,79 euroa, neljännestä lapsesta 173,24 euroa ja jokaisesta seuraavasta lapsesta 192,69 euroa kalenterikuukaudessa. Yksinhuoltajan lapsesta lapsi". Reviewed. -/
theorem anchor_FiTax_childBenefit_7_2025 : FiTax.childBenefitBase 0 = 9488 ∧ FiTax.childBenefitBase 1 = 10484 ∧ FiTax.childBenefitBase 2 = 13379 ∧ FiTax.childBenefitBase 3 = 17324 ∧ FiTax.childBenefitBase 4 = 19269 ∧ FiTax.childBenefitSingle = 7330 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lapsilisalaki_cons_1992_796_fin@20231299_20261212.txt (sha256 c3f678043703cf54, offset 6644), in force: Lapsilisälaki 796/1992 as amended by 1299/2023 (7 §, in force 1.1.2024; no later change to 7 § before 2027), Finlex consolidated open data, 7 § 5 mom (the under-3 amounts; the model adds childBenefitUnder3 to each 7 § 1 mom amount): "lapsilisä on alle 3-vuotiasta lasta kohden 120,88 euroa kalenterikuukaudessa. Korotettu lapsilisä maksetaan sitä seuraavan kalenterikuukauden alusta, jonka kuluessa lapsi on syntynyt tai oikeus lapsilisään alkanut, sen kalenterikuukauden loppuun, jonka kuluessa lapsi täyttää 3 vuotta. Jos 6 §:ssä tarkoitetulla henkilöllä on oikeus nostaa lapsilisää useammasta kuin yhdestä alle 3-vuotiaasta lapsest". Reviewed. -/
theorem anchor_FiTax_childBenefitUnder3_2025 : FiTax.childBenefitBase 0 + FiTax.childBenefitUnder3 = 12088 ∧ FiTax.childBenefitBase 1 + FiTax.childBenefitUnder3 = 13084 ∧ FiTax.childBenefitBase 2 + FiTax.childBenefitUnder3 = 15979 ∧ FiTax.childBenefitBase 3 + FiTax.childBenefitUnder3 = 19924 ∧ FiTax.childBenefitBase 4 + FiTax.childBenefitUnder3 = 21869 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lapsilisalaki_cons_1992_796_fin@20231299_20261212.txt (sha256 c3f678043703cf54, offset 1583), in force: Lapsilisälaki 796/1992 as amended by 1299/2023 (7 §, in force 1.1.2024; no later change to 7 § before 2027), Finlex consolidated open data, 1 § 1 mom: "1 § Lain tarkoitus ja soveltamisala Alle 17-vuotiaan lapsen elatusta varten maksetaan". Reviewed. -/
theorem anchor_FiTax_childBenefitAgeLimit : FiTax.childBenefitAgeLimit = 17 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/asteikko_2024_701.txt (sha256 58e90a8b411903c6, offset 98), in force: Laki vuoden 2025 tuloveroasteikosta 701/2024 1 § (in force 1.1.2025) (text_values keep only the figures the checker reads apart in the table layout): "Vuodelta 2025 toimitettavassa verotuksessa määrätään tuloverolain (1535/1992) perusteella valtiolle ansiotulosta suoritettava tulovero progressiivisen tuloveroasteikon mukaan seuraavasti: Verotettava ansiotulo, euroa Vero alarajan kohdalla, euroa Vero alarajan ylittävästä tulon osasta, % 0 0 12,64 21 200 2 679,68 19 31 500 4 636,68 30,25 52 100 10 868,18 34 88 200 23 142,18 41,75 150 000 48 943,68". Reviewed. -/
theorem anchor_FiTax_stateSchedule_2025 : FiTax.stateSchedule = TaxKernel.Schedule.ofList [(0, 1264), (21200 * 100, 19 * 100), (31500 * 100, 3025), (52100 * 100, 34 * 100), (88200 * 100, 4175), (150000 * 100, 4425)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tvl_cons_fin20251141.txt (sha256 9ded1cb20bbe81e0, offset 249075), in force: Tuloverolaki 1535/1992, Finlex consolidation incl. 1141/2025, 124 § 2 mom (785/2012 wording, current and in force throughout 2025): "Pääomatulosta suoritetaan tuloveroa 30 prosenttia ( pääomatulon tuloveroprosentti ). Siltä osin kuin verovelvollisen verotettavan pääomatulon määrä ylittää 30 000 euroa, pääomatulosta suoritetaan veroa 34 prosenttia". Reviewed. -/
theorem anchor_FiTax_capitalSchedule_2025 : FiTax.capitalSchedule = TaxKernel.Schedule.ofList [(0, 30 * 100), (30000 * 100, 34 * 100)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tvl_cons_fin20251141.txt (sha256 9ded1cb20bbe81e0, offset 250347), in force: Tuloverolaki 1535/1992, Finlex consolidation incl. 1141/2025, 124 § 4 mom as worded before 1141/2025 (the wording in force in 2025; 1141/2025 raises it from 1.1.2026): "Aiempi sanamuoto kuuluu: Luonnollisen henkilön on suoritettava eläketulon lisäveroa 5,85 prosenttia siltä osin kuin eläketulo vähennettynä eläketulovähennyksen määrällä ylittää 47 000 euroa." -- text 47000 x 100 = 4700000. Reviewed. -/
theorem anchor_FiTax_pensionSurtaxThreshold : FiTax.pensionSurtaxThreshold = 4700000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tvl_cons_fin20251141.txt (sha256 9ded1cb20bbe81e0, offset 225135), in force: Tuloverolaki 1535/1992, Finlex consolidation incl. 1141/2025, 106 § as worded by 702/2024 (in force 1.1.2025-31.12.2025): "Aiempi sanamuoto kuuluu: 106 § Perusvähennys Jos verovelvollisen luonnollisen henkilön puhdas ansiotulo edellä mainittujen vähennysten jälkeen ei ole 4 115 euron määrää suurempi, siitä on vähennettävä tämän tulon määrä. Jos puhtaan ansiotulon määrä mainittujen vähennysten jälkeen ylittää täyden perusvähennyksen määrän, vähennystä pienennetään 18 prosentilla yli menevän tulon määrästä. L:lla 702/20". Reviewed. -/
theorem anchor_FiTax_basicTaper_2025 : FiTax.basicTaper.full = 4115 * 100 ∧ FiTax.basicTaper.start = 4115 * 100 ∧ FiTax.basicTaper.num * 100 = 18 * FiTax.basicTaper.den := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tvl_cons_fin20251141.txt (sha256 9ded1cb20bbe81e0, offset 257634), in force: Tuloverolaki 1535/1992, Finlex consolidation incl. 1141/2025, 125 § 2 mom as worded by 702/2024 (in force in 2025; replaced by 1141/2025 from 1.1.2026): "Verovelvollisen puhtaan ansiotulon ylittäessä 24 250 euroa vähennyksen määrä pienenee 2,22 prosentilla puhtaan ansiotulon 24 250 euroa ylittävältä osalta. Siltä osin kuin verovelvollisen puhdas ansiotulo ylittää 42 550 euroa, vähennyksen määrä kuitenkin pienenee 3,44 prosentilla ylittävältä osalta.". Reviewed. -/
theorem anchor_FiTax_workCreditTaper_2025 : FiTax.workCreditTaper = TaxKernel.Schedule.ofList [(0, 0), (24250 * 100, 222), (42550 * 100, 344)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tvl_cons_fin20251141.txt (sha256 9ded1cb20bbe81e0, offset 221830), in force: Tuloverolaki 1535/1992, Finlex consolidation incl. 1141/2025, 100 § 2 mom as worded by 702/2024 (in force from 1.1.2025, unchanged for 2026); full deduction = 783,41 x 12 x 1,173 = 11 027,27 -> 11 030 euro (Kela 2025 full national pension, `anchor_FiTax_nationalPension_2025`): "Täyden eläketulovähennyksen määrä lasketaan siten, että täyden kansaneläkkeen määrä kerrotaan luvulla 1,173 ja tulo pyöristetään seuraavaan täyteen kymmenen euron määrään. Eläketulovähennys ei kuitenkaan saa olla eläketulon määrää suurempi. Jos verovelvollisen puhdas ansiotulo ylittää täyden eläketulovähennyksen määrän, eläketulovähennystä pienennetään 51 prosentilla ylimenevän osan määrästä. Silt". Reviewed. -/
theorem anchor_FiTax_pensionDeduction_2025 : FiTax.pensionDeductionFull = 11030 * 100 ∧ FiTax.pensionReduction = TaxKernel.Schedule.ofList [(0, 0), (11030 * 100, 51 * 100), (22500 * 100, 1960)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/kela_elaketulo_verotaulukko_20261119.txt (sha256 db8bdbd6faf1035b, offset 3612), in force: Kela, Kokonaiseläkkeen ja nettoeläkkeen määrät 2025, single pensioner with no earnings-related pension: kansaneläke 783,41 euro/month (the full national pension of TVL 100 § 3 mom): "Kokonaiseläkkeen ja nettoeläkkeen määrät 2025 Yksin asuva eläkkeensaaja e/kk | | Työeläke | Kansaneläke | Takuueläke | Kokonaiseläke | Vero | Nettoeläke | - | - | 986,30 | 986,30 | - | 986,30 | - | 783,41". Reviewed. -/
theorem anchor_FiTax_nationalPension_2025 : FiTax.nationalPensionMonthly = 78341 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/yleverolaki_484_2012_20261119.txt (sha256 80fe9a76ee69652d, offset 7477), in force: Laki Yleisradioverosta 484/2012 2 § 1 mom as worded by 920/2024 (in force from 1.1.2025), Finlex consolidation: "on suoritettava yleisradioveroa 2,5 prosenttia tuloverolaissa tarkoitetun verovuoden puhtaan ansiotulon ja puhtaan pääomatulon yhteismäärän tai sitä korkeamman hänelle yrittäjän eläkelain (1272/2006) tai maatalousyrittäjän eläkelain (1280/2006) mukaan vahvistetun työtulon yhteismäärän 15 150 euroa ylittävästä osasta. Yleisradioveroa ei kuitenkaan ole suoritettava 160 euroa enempää. [L (19.12.2024/". Reviewed. -/
theorem anchor_FiTax_yle_2025 : FiTax.yleRate = 250 ∧ FiTax.yleThreshold = 15150 * 100 ∧ FiTax.yleMax = 160 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/vero_kuntaveroprosentit_2025_20261119.html (sha256 467f1dca74ed9ba5, offset 73542), in force: Verohallinto, Kuntien ja seurakuntien tuloveroprosentit vuonna 2025 (decision 47465; the page table as embedded JSON): Helsinki 5,30 %: "&quot;column_0&quot;:{&quot;text&quot;:&quot;Helsinki&quot;,&quot;sortValue&quot;:&quot;Helsinki&quot;},&quot;column_1&quot;:{&quot;text&quot;:&quot;5,30&quot;" -- text 5.30 x 100 = 530. Reviewed. -/
theorem anchor_FiTax_helsinkiRate : FiTax.helsinkiRate = 530 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/vero_sosiaalivakuutusmaksut_20261119.txt (sha256 6fd78056112b0e8c, offset 2405), in force: Verohallinto, Sosiaalivakuutusmaksut, table columns 2026 | 2025: the second figure is 2025 (sairausvakuutuslaki 18 luku / annual government decrees; TyEL and TVR rates as confirmed for 2025): "Sairaanhoitomaksu palkka- ja yrittäjätuloista | 1,10 % | 1,06 %" -- text 1.06 x 100 = 106. Reviewed. -/
theorem anchor_FiTax_medicalRate : FiTax.medicalRate = 106 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/vero_sosiaalivakuutusmaksut_20261119.txt (sha256 6fd78056112b0e8c, offset 2471), in force: Verohallinto, Sosiaalivakuutusmaksut, table columns 2026 | 2025: the second figure is 2025 (sairausvakuutuslaki 18 luku / annual government decrees; TyEL and TVR rates as confirmed for 2025): "Päivärahamaksu | 0,88 % 0,00 %, jos tulot ovat alle 17 255 euroa. | 0,84 % 0,00 %, jos tulot ovat alle 16 862 euroa.". Reviewed. -/
theorem anchor_FiTax_dailyAllowance_2025 : FiTax.dailyAllowanceRate = 84 ∧ FiTax.dailyAllowanceLimit = 16862 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/vero_sosiaalivakuutusmaksut_20261119.txt (sha256 6fd78056112b0e8c, offset 2824), in force: Verohallinto, Sosiaalivakuutusmaksut, table columns 2026 | 2025: the second figure is 2025 (sairausvakuutuslaki 18 luku / annual government decrees; TyEL and TVR rates as confirmed for 2025); 1,45 % on pensions = 1,06 % + the 0,39 % extra of SVL 18:20 3 mom: "Sairaanhoitomaksu eläke- ja etuustuloista | 1,49 % | 1,45 %". Reviewed. -/
theorem anchor_FiTax_medicalExtra_2025 : FiTax.medicalRate + FiTax.medicalExtraRate = 145 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/vero_sosiaalivakuutusmaksut_20261119.txt (sha256 6fd78056112b0e8c, offset 3561), in force: Verohallinto, Sosiaalivakuutusmaksut, table columns 2026 | 2025: the second figure is 2025 (sairausvakuutuslaki 18 luku / annual government decrees; TyEL and TVR rates as confirmed for 2025): "Työntekijän eläkevakuutusmaksu: 17–52-vuotiaat sekä 63 vuotta täyttäneet | 7,30 % | 7,15 % | Työntekijän eläkevakuutusmaksu: 53–62-vuotiaat | 7,30 % | 8,65 %". Reviewed. -/
theorem anchor_FiTax_tyel_2025 : FiTax.tyelRate = 715 ∧ FiTax.tyelRate53 = 865 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/vero_sosiaalivakuutusmaksut_20261119.txt (sha256 6fd78056112b0e8c, offset 4899), in force: Verohallinto, Sosiaalivakuutusmaksut, table columns 2026 | 2025: the second figure is 2025 (sairausvakuutuslaki 18 luku / annual government decrees; TyEL and TVR rates as confirmed for 2025): "Työntekijän osuus | 0,89 % | 0,59 %" -- text 0.59 x 100 = 59. Reviewed. -/
theorem anchor_FiTax_unemploymentRate : FiTax.unemploymentRate = 59 := by decide
