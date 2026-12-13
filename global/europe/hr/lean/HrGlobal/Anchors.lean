import HrGlobal.Consumption
import HrGlobal.Corporate
import HrGlobal.Y2026.Consumption
import HrGlobal.Y2026.Pit.Params

/-!
# HrGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x100, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/nn2025_150_2237_naredba_doprinosi2026.txt (sha256 1ddcb5bb4f6f37e8, offset 1864), in force: Naredba o iznosima osnovica za obračun doprinosa za obvezna osiguranja za 2026. godinu (NN 150/2025, broj 2237), from 1.1.2026, članak 4.: "Najviša mjesečna osnovica, prema članku 205. Zakona, umnožak je iznosa prosječne plaće i koeficijenta 6,00 te iznosi 11.958,00 eura". Reviewed. -/
theorem anchor_HrTax26_yp2026_maxMonthly : HrTax26.yp2026.maxMonthly = 1195800 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/nn2025_150_2237_naredba_doprinosi2026.txt (sha256 1ddcb5bb4f6f37e8, offset 2489), in force: Naredba o iznosima osnovica za obračun doprinosa za obvezna osiguranja za 2026. godinu (NN 150/2025, broj 2237), from 1.1.2026, članak 6. red 1 (šifra 0101): 1.295,45 (joins the article reference in the number scanner; text_value is the coefficient 0,65 x 1.993,00): "djelatnost obrta – utvrđuje dohodak od samostalne djelatnosti 0,65 čl. 66. st. 1. t. 1. 1.295,45". Reviewed. -/
theorem anchor_HrTax26_yp2026_seBase : HrTax26.yp2026.seBase = 129545 ∧ 199300 * 65 / 100 = 129545 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/nn2025_150_2237_naredba_doprinosi2026.txt (sha256 1ddcb5bb4f6f37e8, offset 5198), in force: Naredba o iznosima osnovica za obračun doprinosa za obvezna osiguranja za 2026. godinu (NN 150/2025, broj 2237), from 1.1.2026, članak 7. red 1 (šifra 0102): 0,4 x 1.993,00 = 797,20: "djelatnost obrta od koje se porez plaća prema paušalnom dohotku 0,4 čl. 70. 797,20". Reviewed. -/
theorem anchor_HrTax26_yp2026_pausalBase : HrTax26.yp2026.pausalBase = 79720 ∧ 199300 * 4 / 10 = 79720 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/nn2024_152_2505_zpd_20261211.txt (sha256 df5f33ad3e22bf5d, offset 1726), in force: Zakon o izmjenama i dopunama Zakona o porezu na dohodak, NN 152/2024-2505 (narodne-novine.nn.hr), in force 1.1.2025 and in 2026 (no later ZPD amendment is in law/; none checked beyond it); čl. 2 (ZPD čl. 14 st. 3 r.br. 2-10): "| 2. | Prvo uzdržavano dijete | 0,5 | 300,00 | 3. | Drugo uzdržavano dijete | 0,7 | 420,00 | 4. | Treće uzdržavano dijete | 1,0 | 600,00 | 5. | Četvrto uzdržavano dijete | 1,4 | 840,00 | 6. | Peto uzdržavano dijete | 1,9 | 1140,00 | 7. | Šesto uzdržavano dijete | 2,5 | 1500,00 | 8. | Sedmo uzdržavano dijete | 3,2 | 1920,00 | 9. | Osmo uzdržavano dijete | 4,0 | 2400,00 | 10. | Deveto uzdržavano dij". Reviewed. -/
theorem anchor_HrTax26_childCoefs : HrTax26.childCoefs = [5, 7, 10, 14, 19, 25, 32, 40, 49] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/nn2024_152_2505_zpd_20261211.txt (sha256 df5f33ad3e22bf5d, offset 3187), in force: Zakon o izmjenama i dopunama Zakona o porezu na dohodak, NN 152/2024-2505 (narodne-novine.nn.hr), in force 1.1.2025 and in 2026 (no later ZPD amendment is in law/; none checked beyond it); čl. 4 (ZPD čl. 19.a st. 2): "1. općina − nižu stopu u granicama od 15 % do 20 % te višu stopu u granicama od 25 % do 30 % 2. grad − nižu stopu u granicama od 15 % do 21 % te višu stopu u granicama od 25 % do 31 % 3. veliki grad i grad sjedište županije − nižu stopu u granicama od 15 % do 22 % te višu stopu u granicama od 25 % do 32 % 4. Grad Zagreb − nižu stopu u granicama od 15 % do 23 % te višu stopu u granicama od 25 % do ". Reviewed. -/
theorem anchor_HrTax26_rateRange : HrTax26.rateRange 1 = (1500, 2000, 2500, 3000) ∧ HrTax26.rateRange 2 = (1500, 2100, 2500, 3100) ∧ HrTax26.rateRange 3 = (1500, 2200, 2500, 3200) ∧ HrTax26.rateRange 4 = (1500, 2300, 2500, 3300) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/nn2024_152_2508_pdv.txt (sha256 88ae98a1705467ca, offset 6937), in force: Zakon o izmjenama i dopunama Zakona o PDV-u, NN 152/2024 (čl. 90 as amended, in force 1.1.2025); no later amendment of čl. 90 known: "čiji godišnji promet u tuzemstvu nije bio veći od 60.000,00 eura oslobođen je plaćanja PDV-a na isporuke dobara i usluga obavljene u tuzemstvu". Reviewed. -/
theorem anchor_HrGlobal_Consumption_vat_threshold : HrGlobal.Consumption.vat.threshold = 60000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/nn2023_114_1613_dobit.txt (sha256 e98d62b66f8905e9, offset 4600), in force: NN 114/2023 čl. 8 (law/nn2023_114_1613_dobit.txt, narodne-novine.nn.hr; in force 1.1.2024 per its čl. 15): ZPD čl. 28 st. 1 threshold 1.000.000,00 eura; the 2026 amendment Zakon o izmjenama i dopunama Zakona o porezu na dobit NN 151/2025 (in force 1.1.2026; Global law croatia-law@ae93cd0 zakon/2025/2261, law/hr_nn2025_151_2261_zpd_gl_20261212.md + ARCHIVE_INDEX) amends ZPD čl. 2, 6, 7, 13, 14.a, 18, 30, 32, 33, 35, 36 only and lists 114/23 as the previous amendment, so čl. 28 and 31 stay as below for 2026: "U članku 28. stavku 1. točki 1. riječi: »995.421,06 eura« zamjenjuju se riječima: 1.000.000,00 eura«.". Reviewed. -/
theorem anchor_HrGlobal_Corporate_cit_threshold_a22 : HrGlobal.Corporate.cit.smallTurnover = 1000000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/nn2020_138_2627_dobit.txt (sha256 d4428085b1a64fa5, offset 2469), in force: NN 138/2020 čl. 4 (law/nn2020_138_2627_dobit.txt, narodne-novine.nn.hr; applies from the 2021 period per its čl. 7): ZPD čl. 28 point 1 rate 10 %; NN 114/2023 changes only the threshold; the 2026 amendment Zakon o izmjenama i dopunama Zakona o porezu na dobit NN 151/2025 (in force 1.1.2026; Global law croatia-law@ae93cd0 zakon/2025/2261, law/hr_nn2025_151_2261_zpd_gl_20261212.md + ARCHIVE_INDEX) amends ZPD čl. 2, 6, 7, 13, 14.a, 18, 30, 32, 33, 35, 36 only and lists 114/23 as the previous amendment, so čl. 28 and 31 stay as below for 2026; the 18 % of point 2 is not printed in these texts: "U članku 28. točki 1. riječi: »12%« zamjenjuju se riječima: »10%«.". Reviewed. -/
theorem anchor_HrGlobal_Corporate_cit_small_a22 : HrGlobal.Corporate.cit.smallSched = TaxKernel.Schedule.flat (10 * 100) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/nn2023_114_1613_dobit.txt (sha256 e98d62b66f8905e9, offset 4794), in force: NN 114/2023 čl. 9 (law/nn2023_114_1613_dobit.txt; in force 1.1.2024): ZPD čl. 31 st. 6 15 % (interest, royalties), st. 7 dividends 10 %; the 2026 amendment Zakon o izmjenama i dopunama Zakona o porezu na dobit NN 151/2025 (in force 1.1.2026; Global law croatia-law@ae93cd0 zakon/2025/2261, law/hr_nn2025_151_2261_zpd_gl_20261212.md + ARCHIVE_INDEX) amends ZPD čl. 2, 6, 7, 13, 14.a, 18, 30, 32, 33, 35, 36 only and lists 114/23 as the previous amendment, so čl. 28 and 31 stay as below for 2026: "U članku 31. stavak 6. mijenja se i glasi: »(6) Porez po odbitku plaća se po stopi od 15 %.«. Stavak 7. mijenja se i glasi: »(7) Iznimno od stavka 6. ovoga članka, porez po odbitku na dividende i udjele u dobiti plaća se po stopi od 10 %.«.". Reviewed. -/
theorem anchor_HrGlobal_Corporate_p6wht_a22 : HrGlobal.Corporate.p6wht.rules.map (·.rateBp) = [10 * 100, 15 * 100, 15 * 100] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/uredba2025_2389_cl003_mirror.md (sha256 c144714072cf0d07, offset 77), in force: Uredba o visini trošarine na duhanske prerađevine i duhanske proizvode, NN 158/2025 (uredba-2025-2389), 1 version, in force from 2026-01-01 (croatia-law@c12457ef README; official https://narodne-novine.nn.hr/eli/sluzbeni/2025/158/2389). Conditions: cigarettes, retail price per 1000 pieces: input; minimum applies when čl. 3 total is lower: modelled.: "specifična trošarina 59,10 eura za 1000 komada cigareta 2. proporcionalna trošarina 34 % od maloprodajne cijene". Reviewed. -/
-- provenance: statute (Uredba NN 158/2025 čl. 3 t. 1 '59,10 eura za 1000 komada' = 5910 cents / 1000 pieces)
theorem anchor_HrGlobal_Y2026_cig26_specific_o6 : HrGlobal.Y2026.Consumption.cig26.perUnitNum = 5910 ∧ HrGlobal.Y2026.Consumption.cig26.perUnitDen = 100000 := by decide
-- provenance: statute (Uredba NN 158/2025 čl. 3 t. 2 '34 % od maloprodajne cijene' = 3400 bp)
theorem anchor_HrGlobal_Y2026_cig26_adval_o6 : HrGlobal.Y2026.Consumption.cig26.adValoremBp = 3400 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/uredba2025_2389_cl004_mirror.md (sha256 34aff7d67384b57a, offset 54), in force: Uredba o visini trošarine na duhanske prerađevine i duhanske proizvode, NN 158/2025 (uredba-2025-2389), 1 version, in force from 2026-01-01 (croatia-law@c12457ef README; official https://narodne-novine.nn.hr/eli/sluzbeni/2025/158/2389). Conditions: cigarettes, retail price per 1000 pieces: input; minimum applies when čl. 3 total is lower: modelled.: "Minimalna trošarina na cigarete iznosi 130,60 eura za 1000 komada cigareta". Reviewed. -/
-- provenance: statute (Uredba NN 158/2025 čl. 4 '130,60 eura za 1000 komada' = 13060 cents / 1000 pieces)
theorem anchor_HrGlobal_Y2026_cig26_min_o6 : HrGlobal.Y2026.Consumption.cig26.minNum = 13060 ∧ HrGlobal.Y2026.Consumption.cig26.minDen = 100000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zd2008_2716_cl013_mirror.md (sha256 17401cd7dd69855d, offset 176), in force: Zakon o doprinosima NN 84/2008 (zakon-2008-2716) čl. 13 st. 1 t. 1 and čl. 17 st. 1 t. 1, croatia-law@c12457ef (only the 2009 text is in the mirror; amending acts NN 2013/3140, 2016/2528, 2018/2063 and NN 152/2024-2506 amend other paragraphs and not these rates). In force 2026. Conditions: member of 2nd pillar: input; agricultural insurers (čl. 13 st. 2, 10 %/5 %) and extended-service additional rates: not modelled.: "1.1. za osobu koja je osiguranik samo mirovinskog osiguranja na temelju generacijske solidarnosti obračunava po stopi od 20% 1.2. za osobu koja je osiguranik i mirovinskog osiguranja na temelju individualne kapitalizirane štednje obračunava po stopi od 15%". Reviewed. -/
-- provenance: statute (ZD čl. 13 st. 1 t. 1.1 'po stopi od 20%', t. 1.2 'po stopi od 15%', bp)
theorem anchor_HrTax26_pillar1Rate_o6 : HrTax26.pillar1Rate false = 2000 ∧ HrTax26.pillar1Rate true = 1500 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zd2008_2716_cl017_mirror.md (sha256 6e9a67e74f3d0ceb, offset 152), in force: Zakon o doprinosima NN 84/2008 (zakon-2008-2716) čl. 13 st. 1 t. 1 and čl. 17 st. 1 t. 1, croatia-law@c12457ef (only the 2009 text is in the mirror; amending acts NN 2013/3140, 2016/2528, 2018/2063 and NN 152/2024-2506 amend other paragraphs and not these rates). In force 2026. Conditions: member of 2nd pillar: input; agricultural insurers (čl. 13 st. 2, 10 %/5 %) and extended-service additional rates: not modelled.: "doprinos za mirovinsko osiguranje na temelju individualne kapitalizirane štednje koji se obračunava po stopi od 5%". Reviewed. -/
-- provenance: statute (ZD čl. 17 st. 1 t. 1 'po stopi od 5%' for 2nd-pillar members, bp; 0 for non-members)
theorem anchor_HrTax26_pillar2Rate_o6 : HrTax26.pillar2Rate true = 500 ∧ HrTax26.pillar2Rate false = 0 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/nn2023_114_1609_zpd.html (sha256 0db419ee8b4a8cab, offset 43721), in force: Zakon o izmjenama i dopunama Zakona o porezu na dohodak NN 114/2023 čl. 9 (new ZPD čl. 19.a st. 5), in force 1.1.2024; NN 152/2024-2505 (in force 1.1.2025) does not amend čl. 19.a st. 5 (checked: exchange/law/HR/hr_nn2024_152_2505.html), no later ZPD amendment in force 2026 in the mirror. Conditions: unit without a rate decision: input (rates choice); threshold 50.400 EUR: anchored elsewhere.: "određuje se stopa od 20 % na poreznu osnovicu do visine 50.400,00 eura i 30 % na dio porezne osnovice koji prelazi iznos od 50.400,00 eura". Reviewed. -/
-- provenance: statute (ZPD čl. 19.a st. 5 'stopa od 20 % ... i 30 %', bp)
theorem anchor_HrTax26_defaultRates_o6 : HrTax26.defaultRates.lower = 2000 ∧ HrTax26.defaultRates.higher = 3000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/nn2019_121_2385_zpd.html (sha256 31666d5f97e083a9, offset 51978), in force: NN 121/2019 čl. 13 (ZPD čl. 46 st. 2), in force 1.1.2020; NN 114/2023 čl. 18 only replaces 'po stopi od 20 %' by 'po nižoj stopi' in st. 2 podst. 1 and 2; NN 152/2024-2505 adds st. 3-6 (returnee relief) and leaves st. 2. In force 2026. Conditions: age reached in the year: input; wage income only: modelled; lower-rate part only: modelled.: "fizičkim osobama do 25 godina života koje ostvare dohodak od nesamostalnog rada (plaću iz članka 21. stavka 1. točke 1. ovoga Zakona) i to za 100% razmjernog dijela porezne obveze". Reviewed. -/
-- provenance: statute (ZPD čl. 46 st. 2 'do 25 godina ... 100%', 'od 26 do 30 godina ... 50%' (NN 121/2019 čl. 13), bp)
theorem anchor_HrTax26_youngReliefBp_o6 : HrTax26.youngReliefBp 25 = 10000 ∧ HrTax26.youngReliefBp 26 = 5000 ∧ HrTax26.youngReliefBp 30 = 5000 ∧ HrTax26.youngReliefBp 31 = 0 := by decide
