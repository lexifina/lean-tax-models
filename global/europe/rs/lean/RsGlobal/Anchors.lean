import RsGlobal.Consumption
import RsGlobal.Corporate
import RsGlobal.CxeConcepts
import RsGlobal.F1Gains0
import RsGlobal.Other
import RsGlobal.Property
import RsGlobal.Social
import RsGlobal.Wealth
import RsGlobal.Y2026.Pit.Basic
import RsGlobal.Y2026.Pit.Params
import RsGlobal.Y2026.Req59NewlySettled

/-!
# RsGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zdoprinosi_cl44_gl_20230101.txt (sha256 e7d841549cbc9496, offset 30), in force: Закон о доприносима за обавезно социјално осигурање чл. 44 ст. 1 (last changed 1.1.2023, lexifina/serbia-law@5164d0c (Pravno-informacioni sistem consolidation)): ПИО 24 %: "Стопе по којима се обрачунавају и плаћају доприноси јесу: 1) за обавезно пензијско и инвалидско осигурање - 24%; 2) за обавезно здравствено осигурање - 10,3%; 3) за осигурање за случај незапослености - 0,75%.". Reviewed. -/
theorem anchor_RsGlobal_Social_selfPioSpec : RsGlobal.Social.selfPioSpec.2.1 = 24 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zdoprinosi_cl44_gl_20230101.txt (sha256 e7d841549cbc9496, offset 30), in force: Закон о доприносима чл. 44 ст. 1 т. 2 (last changed 1.1.2023, lexifina/serbia-law@5164d0c (Pravno-informacioni sistem consolidation)): здравствено 10,3 %: "Стопе по којима се обрачунавају и плаћају доприноси јесу: 1) за обавезно пензијско и инвалидско осигурање - 24%; 2) за обавезно здравствено осигурање - 10,3%; 3) за осигурање за случај незапослености - 0,75%.". Reviewed. -/
theorem anchor_RsGlobal_Social_selfHealthSpec : RsGlobal.Social.selfHealthSpec.2.1 = 103 * 10 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zdoprinosi_cl44_gl_20230101.txt (sha256 e7d841549cbc9496, offset 30), in force: Закон о доприносима чл. 44 ст. 1 т. 3 (last changed 1.1.2023, lexifina/serbia-law@5164d0c (Pravno-informacioni sistem consolidation)): незапосленост 0,75 %: "Стопе по којима се обрачунавају и плаћају доприноси јесу: 1) за обавезно пензијско и инвалидско осигурање - 24%; 2) за обавезно здравствено осигурање - 10,3%; 3) за осигурање за случај незапослености - 0,75%.". Reviewed. -/
theorem anchor_RsGlobal_Social_selfUnemploymentSpec : RsGlobal.Social.selfUnemploymentSpec.2.1 = 75 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zdoprinosi_cl44_gl_20230101.txt (sha256 e7d841549cbc9496, offset 30), in force: Закон о доприносима чл. 44 ст. 1 т. 1 (last changed 1.1.2023, lexifina/serbia-law@5164d0c (Pravno-informacioni sistem consolidation)): ПИО 24 %: "Стопе по којима се обрачунавају и плаћају доприноси јесу: 1) за обавезно пензијско и инвалидско осигурање - 24%;". Reviewed. -/
theorem anchor_RsGlobal_Social_selfPioOnlySpecs : RsGlobal.Social.selfPioOnlySpecs.map (·.2.1) = [24 * 100] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zdoprinosi_cl44_gl_20230101.txt (sha256 e7d841549cbc9496, offset 239), in force: Закон о доприносима чл. 44 ст. 2 (last changed 1.1.2023, lexifina/serbia-law@5164d0c (Pravno-informacioni sistem consolidation)): employer ПИО 10 %, здравствено 5,15 %: "Када се доприноси плаћају истовремено из основице и на основицу, обрачун доприноса врши се по следећим стопама: 1) за обавезно пензијско и инвалидско осигурање - 14% за лица из члана 7. став 1. тач. 1) до 5) овог закона, а 10% за послодавца, односно другог исплатиоца прихода лицима из члана 7. став 1. тач. 1) до 5) овог закона; 2) за обавезно здравствено осигурање - 5,15%.". Reviewed. -/
theorem anchor_RsGlobal_Social_gxSpecs : (RsGlobal.Social.gxSpecs.map (·.2.1)).take 2 = [10 * 100, 515] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zpdpl_cl39_gl_20250101.txt (sha256 a2cfaac2e3f23b8e, offset 103), in force: Закон о порезу на добит правних лица чл. 39 (lexifina/serbia-law@5164d0c (Pravno-informacioni sistem consolidation), latest version in force from 1.1.2025): 15 %: "Стопа пореза на добит правних лица износи 15%.". Reviewed. -/
theorem anchor_RsGlobal_Corporate_cit : RsGlobal.Corporate.cit.sched = TaxKernel.Schedule.flat (15 * 100) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zpdpl_cl40_gl_20250101.txt (sha256 f54d98adcf4f3118, offset 100), in force: Закон о порезу на добит правних лица чл. 40 ст. 1 т. 1-4 (lexifina/serbia-law@5164d0c (Pravno-informacioni sistem consolidation), in force from 1.1.2025): 20 % on dividends, royalties, interest and rent paid to a non-resident legal entity (company rules; the 15 % individual rules rest on the ZPDG, not saved): "порез на добит по одбитку по стопи од 20% обрачунава се и плаћа на приходе које оствари нерезидентно правно лице од резидентног правног лица по основу: 1) дивиденди и удела у добити у правном лицу, укључујући и дивиденду из члана 35. овог закона; 2) накнада од ауторског и сродних права и права индустријске својине (у даљем тексту: ауторска накнада); 3) камата; 4) накнада од закупа и подзакупа непо". Reviewed. -/
theorem anchor_RsGlobal_Corporate_p6wht : RsGlobal.Corporate.p6wht.amount { kind := .dividend, amount := 100000, toCompany := true, stakeBp := 0 } = 20 * 100000 / 100 ∧ RsGlobal.Corporate.p6wht.amount { kind := .interest, amount := 100000, toCompany := true, stakeBp := 0 } = 20 * 100000 / 100 ∧ RsGlobal.Corporate.p6wht.amount { kind := .royalty, amount := 100000, toCompany := true, stakeBp := 0 } = 20 * 100000 / 100 ∧ RsGlobal.Corporate.p6wht.amount { kind := .rent, amount := 100000, toCompany := true, stakeBp := 0 } = 20 * 100000 / 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zpi_cl13_gl_20250101.txt (sha256 200dee67defb2bd7, offset 27), in force: Закон о порезима на имовину чл. 13 ст. 1 (lexifina/serbia-law@5164d0c (Pravno-informacioni sistem consolidation), version from 1.1.2025): 50 %, at most 20.000 dinara; points below and above the cap: "Утврђени порез на кући за становање или стану у којем станује обвезник и у којој је пријављено његово пребивалиште, у складу са законом којим се уређује пребивалиште грађана, умањује се за 50%, а највише 20.000 динара.". Reviewed. -/
theorem anchor_RsGlobal_Property_homeCredit : RsGlobal.Property.homeCredit false { kind := .home, value := 0 } 30000 = 30000 * 50 / 100 ∧ RsGlobal.Property.homeCredit false { kind := .home, value := 0 } 100000 = 20000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zpi_cl19_gl_20140704.txt (sha256 f37b156f0e4d68a1, offset 11), in force: Закон о порезима на имовину чл. 19 (lexifina/serbia-law@5164d0c (Pravno-informacioni sistem consolidation), unchanged): second order 1,5 %, third and further / unrelated 2,5 %: "Обвезници који се, у односу на оставиоца, односно поклонодавца, налазе у другом наследном реду по законском реду наслеђивања (у даљем тексту: наследни ред), порез на наслеђе и поклон плаћају по стопи од 1,5%. Обвезници који се, у односу на оставиоца односно поклонодавца, налазе у трећем и даљем наследном реду, односно обвезници који са оставиоцем, односно поклонодавцем нису у сродству, порез на на". Reviewed. -/
theorem anchor_RsGlobal_Wealth_p6nasl : RsGlobal.Wealth.p6nasl.classes.map (·.sched) = [TaxKernel.Schedule.flat (15 * 10), TaxKernel.Schedule.flat (25 * 10)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zpdg15a_gl_20260101.txt (sha256 8e8daf4445afb922, offset 229), in force: Закон о порезу на доходак грађана чл. 15а ст. 2 as amended by Сл. гласник РС 109/2025, version in force from 2026-01-01 (Global law serbia-law@06403d33, from the official register https://www.pravno-informacioni-sistem.rs/reg/viewAct/a508349c-94de-4e51-93a6-85c0b155688a): "умaњeнa зa изнoс oд 34.221 динара мeсeчнo зa лицe кoje рaди сa пуним рaдним врeмeнoм." -- text 34221 x 1 = 34221. Reviewed. -/
theorem anchor_RsTax26_monthlyNonTaxable : RsTax26.monthlyNonTaxable = 34221 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zpdg64_gl_20170201.txt (sha256 e5b830f12850ec45, offset 16), in force: ЗПДГ чл. 64, unchanged since the state of 2017-02-01, in force 2026 (serbia-law@4e569827, official register); чл. 77 capital gains also 15 % (law/zpdg77_gl_20170201.txt): "Члан 64. Стопа пореза на приходе од капитала износи 15%." -- text 15 x 100 = 1500. Reviewed. -/
theorem anchor_RsTax26_capitalRate : RsTax26.capitalRate = 1500 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zpdg65v_gl_20181216.txt (sha256 9b0a5d42ad4d9ed2, offset 193), in force: ЗПДГ чл. 65в ст. 1, state in force from 2018-12-16, in force 2026 (serbia-law@2f7f9ad9); rate 20 % in чл. 65г (law/zpdg65g_gl_20170201.txt): "умањен за нормиране трошкове у висини од 25%.". Reviewed. -/
theorem anchor_A11_RsTax26_rent : RsTax26.rentCosts = 25 * 100 ∧ RsTax26.rentRate = 20 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zdoop44_gl_20230101.txt (sha256 e7d841549cbc9496, offset 351), in force: Закон о доприносима за обавезно социјално осигурање чл. 44 ст. 2 т. 1, state in force from 2023-01-01 (138/2022), in force 2026 (serbia-law@604f3114, official register https://www.pravno-informacioni-sistem.rs/reg/viewAct/04455352-c6cf-4ce5-9a7a-2d7550551): "1) за обавезно пензијско и инвалидско осигурање - 14% за лица из члана 7. став 1. тач. 1) до 5) овог закона, а 10% за послодавца" -- text 14 x 100 = 1400. Reviewed. -/
theorem anchor_RsTax26_pioEmployee : RsTax26.pioEmployee = 1400 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zdoop44_gl_20230101.txt (sha256 e7d841549cbc9496, offset 569), in force: Закон о доприносима чл. 44 ст. 2 т. 2 (serbia-law@604f3114, in force from 2023-01-01, still 2026): "2) за обавезно здравствено осигурање - 5,15%." -- text 5.15 x 100 = 515. Reviewed. -/
theorem anchor_RsTax26_healthEmployee : RsTax26.healthEmployee = 515 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zdoop44_gl_20230101.txt (sha256 e7d841549cbc9496, offset 615), in force: Закон о доприносима чл. 44 ст. 3 (serbia-law@604f3114, in force from 2023-01-01, still 2026): "Допринос за осигурање за случај незапослености плаћа се из основице по стопи од 0,75%." -- text 0.75 x 100 = 75. Reviewed. -/
theorem anchor_RsTax26_unemploymentEmployee : RsTax26.unemploymentEmployee = 75 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zpdv23_gl_20180701.txt (sha256 427488a3768ea9c9, offset 25), in force: Закон о порезу на додату вредност чл. 23 ст. 1-2, state in force from 2018-07-01, in force 2026 (serbia-law@3b1a3e44, official register https://www.pravno-informacioni-sistem.rs/reg/viewAct/4bde60fc-c101-40b3-853a-622119373352): "Општа стопа ПДВ за опорезиви промет добара и услуга или увоз добара износи 20%. По посебној стопи ПДВ од 10% опорезује се промет добара и услуга или увоз добара". Reviewed. -/
theorem anchor_A11_RsGlobal_Consumption_vat_rates : RsGlobal.Consumption.vat.standard = 20 * 100 ∧ RsGlobal.Consumption.vat.reduced = 10 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zpdv33_gl_20160125.txt (sha256 0a897f542170d9eb, offset 205), in force: ЗПДВ чл. 33 ст. 1 (мали обвезник), state of 2016-01-25, in force 2026 (serbia-law@b060a8b1): "чији укупан промет добара и услуга у претходних 12 месеци није већи од 8.000.000 динара". Reviewed. -/
theorem anchor_A11_RsGlobal_Consumption_vat_threshold : RsGlobal.Consumption.vat.threshold = 8000000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zpudnd_cl004_srlaw_5164d0c69d44.md (sha256 a07ca1d6284d5469, offset 105), in force: Закон о порезима на употребу, држање и ношење добара чл. 4 (register consolidation in force from 1.1.2026, with the 2026 indexed amounts) став 1 тачка 1 подтач. 1)-4): to 1 150 / 1 300 / 1 600 / 2 000 cm3: 1 910 / 3 740 / 8 230 / 16 890 RSD (the model's last band covers 1 600-2 000 cm3; above 2 000 cm3 is carLarge26): "1. Путничка возила Динара 1) до 1.150 cm³ 1.910 2) преко 1.150 до 1.300 cm³ 3.740 3) преко 1.300 до 1.600 cm³ 8.230 4) преко 1.600 до 2.000 cm³ 16.890 5) преко 2.000 до 2.500 cm³ 83.470 6) преко 2.500 до 3.000 cm³ 169.120 7) преко 3.000 cm³ 349.560". Reviewed. -/
theorem anchor_RsGlobal_Other_carSmall26_2026 : (RsGlobal.Other.carSmall26 == TaxKernel.Global.QtyTable.ofCeilings [(1150, 1910), (1300, 3740), (1600, 8230)] 16890) = true := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zpudnd_cl004_srlaw_5164d0c69d44.md (sha256 a07ca1d6284d5469, offset 105), in force: Закон о порезима на употребу, држање и ношење добара чл. 4 (register consolidation in force from 1.1.2026, with the 2026 indexed amounts) став 1 тачка 1 подтач. 5)-7): 2 000-2 500 / 2 500-3 000 / above 3 000 cm3: 83 470 / 169 120 / 349 560 RSD: "1. Путничка возила Динара 1) до 1.150 cm³ 1.910 2) преко 1.150 до 1.300 cm³ 3.740 3) преко 1.300 до 1.600 cm³ 8.230 4) преко 1.600 до 2.000 cm³ 16.890 5) преко 2.000 до 2.500 cm³ 83.470 6) преко 2.500 до 3.000 cm³ 169.120 7) преко 3.000 cm³ 349.560". Reviewed. -/
theorem anchor_RsGlobal_Other_carLarge26_2026 : (RsGlobal.Other.carLarge26 == TaxKernel.Global.QtyTable.ofCeilings [(2500, 83470), (3000, 169120)] 349560) = true := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zpudnd_cl004_srlaw_5164d0c69d44.md (sha256 a07ca1d6284d5469, offset 354), in force: Закон о порезима на употребу, држање и ношење добара чл. 4 (register consolidation in force from 1.1.2026, with the 2026 indexed amounts) став 1 тачка 2: motorcycles to 125 / 250 / 500 / 750 / 1 100 cm3 and above: 2 230 / 3 740 / 5 630 / 11 270 / 13 780 / 19 710 RSD: "2. Мотоцикле, односно за мотоцикле са бочним седиштем, односно за тешке трицикле Динара 1) до 125 cm³ 2.230 2) преко 125 до 250 cm³ 3.740 3) преко 250 до 500 cm³ 5.630 4) преко 500 до 750 cm³ 11.270 5) преко 750 до 1.100 cm³ 13.780 6) преко 1.100 cm³ 19.710". Reviewed. -/
theorem anchor_RsGlobal_Other_moto26_2026 : (RsGlobal.Other.moto26 == TaxKernel.Global.QtyTable.ofCeilings [(125, 2230), (250, 3740), (500, 5630), (750, 11270), (1100, 13780)] 19710) = true := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zpudnd_cl004_srlaw_5164d0c69d44.md (sha256 a07ca1d6284d5469, offset 1043), in force: Закон о порезима на употребу, држање и ношење добара чл. 4 (register consolidation in force from 1.1.2026, with the 2026 indexed amounts) став 3 (cars to 2 000 cm3 and motorcycles): reduced 15 % over 5 to 8 completed years (from age 6), 25 % over 8 to 10 (from 9), 40 % over 10 (from 11); став 5: 20 % of the amount at 20 years and more: "1) 15% - код моторних возила преко пет до осам навршених година старости; 2) 25% - код моторних возила преко осам до 10 навршених година старости; 3) 40% - код моторних возила преко 10 навршених година старости.". Reviewed. -/
theorem anchor_RsGlobal_Other_ageSmall_2026 : RsGlobal.Other.ageSmall = [(0, 10000), (6, 10000 - 1500), (9, 10000 - 2500), (11, 10000 - 4000), (20, 2000)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zpudnd_cl004_srlaw_5164d0c69d44.md (sha256 a07ca1d6284d5469, offset 1431), in force: Закон о порезима на употребу, држање и ношење добара чл. 4 (register consolidation in force from 1.1.2026, with the 2026 indexed amounts) став 4 (cars above 2 000 cm3): reduced 25 % / 40 % / 65 % from ages 6 / 9 / 11; став 5: 20 % at 20 years and more: "1) 25% - код моторних возила преко пет до осам навршених година старости; 2) 40% - код моторних возила преко осам до 10 навршених година старости; 3) 65% - код моторних возила преко 10 навршених година старости.". Reviewed. -/
theorem anchor_RsGlobal_Other_ageLarge_2026 : RsGlobal.Other.ageLarge = [(0, 10000), (6, 10000 - 2500), (9, 10000 - 4000), (11, 10000 - 6500), (20, 2000)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zpudnd_cl004_srlaw_5164d0c69d44.md (sha256 a07ca1d6284d5469, offset 1678), in force: Закон о порезима на употребу, држање и ношење добара чл. 4 (register consolidation in force from 1.1.2026, with the 2026 indexed amounts) став 5: vehicles 20 years and older pay 20 % of the prescribed amount: "за моторна возила старости 20 и више година, порез на употребу моторних возила износи 20% од прописаног износа". Reviewed. -/
theorem anchor_RsGlobal_Other_age20_2026 : (RsGlobal.Other.ageLarge.getLast? = some (20, 20 * 100)) ∧ (RsGlobal.Other.ageSmall.getLast? = some (20, 20 * 100)) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/akt2025_112-47_minbase2026_srlaw_5164d0c69d44.md (sha256 c995aecf6730a372, offset 3), in force: Износ најниже месечне основице доприноса за 2026. годину (Сл. гласник РС 112/2025; Закон о доприносима чл. 37), applied from 1.1.2026: 51 297 RSD: "Најнижа месечна основица на коју се обрачунавају и плаћају доприноси за обавезно социјално осигурање за 2026. годину износи 51.297 динара.". Reviewed. -/
theorem anchor_RsTax26_minMonthlyBase_2026 : RsTax26.minMonthlyBase = 51297 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/akt2025_112-47_minbase2026_srlaw_5164d0c69d44.md (sha256 c995aecf6730a372, offset 3), in force: Износ најниже месечне основице доприноса за 2026. годину (Сл. гласник РС 112/2025; Закон о доприносима чл. 37), applied from 1.1.2026: 51 297 RSD: "Најнижа месечна основица на коју се обрачунавају и плаћају доприноси за обавезно социјално осигурање за 2026. годину износи 51.297 динара.". Reviewed. -/
theorem anchor_RsGlobal_Social_minMonthlyBase26_2026 : RsGlobal.Social.minMonthlyBase26 = 51297 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/akt2025_112-47_maxbase2026_srlaw_5164d0c69d44.md (sha256 7d7708f88ea158a2, offset 3), in force: Износ највише месечне основице доприноса за 2026. годину (Сл. гласник РС 112/2025; Закон о доприносима чл. 38), applied from 1.1.2026: 732 820 RSD: "Највиша месечна основица на коју се обрачунавају и плаћају доприноси за обавезно социјално осигурање за 2026. годину износи 732.820 динара.". Reviewed. -/
theorem anchor_RsTax26_maxMonthlyBase_2026 : RsTax26.maxMonthlyBase = 732820 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/akt2025_112-47_maxbase2026_srlaw_5164d0c69d44.md (sha256 7d7708f88ea158a2, offset 3), in force: Износ највише месечне основице доприноса за 2026. годину (Сл. гласник РС 112/2025; Закон о доприносима чл. 38), applied from 1.1.2026: 732 820 RSD: "Највиша месечна основица на коју се обрачунавају и плаћају доприноси за обавезно социјално осигурање за 2026. годину износи 732.820 динара.". Reviewed. -/
theorem anchor_RsGlobal_Social_maxMonthlyBase26_2026 : RsGlobal.Social.maxMonthlyBase26 = 732820 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zpdg_cl015v_srlaw_5164d0c69d44.md (sha256 530a4ada8e323090, offset 1626), in force: ЗПДГ чл. 15в (register consolidation in force from 1.1.2026, with the 2026 amounts of Сл. гласник РС 115/2025) став 5: monthly salary above 439 692 RSD (category 1): "уколико је месечна зарада коју новонастањени обвезник из става 4. тачка 1) овог члана остварује већа од 439.692 динара.". Reviewed. -/
theorem anchor_RsGlobal_Y2026_Req59NewlySettled_threeAvgMonthly26 : RsGlobal.Y2026.Req59NewlySettled.threeAvgMonthly26 = 439692 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zpdg_cl015v_srlaw_5164d0c69d44.md (sha256 530a4ada8e323090, offset 1855), in force: ЗПДГ чл. 15в (register consolidation in force from 1.1.2026, with the 2026 amounts of Сл. гласник РС 115/2025) став 6: monthly salary above 293 128 RSD (category 2): "уколико је месечна зарада коју новонастањени обвезник из става 4. тачка 2) овог члана остварује већа од 293.128 динара.". Reviewed. -/
theorem anchor_RsGlobal_Y2026_Req59NewlySettled_twoAvgMonthly26 : RsGlobal.Y2026.Req59NewlySettled.twoAvgMonthly26 = 293128 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zpdg_cl015v_srlaw_5164d0c69d44.md (sha256 530a4ada8e323090, offset 1855), in force: ЗПДГ чл. 15в (register consolidation in force from 1.1.2026, with the 2026 amounts of Сл. гласник РС 115/2025) ст. 5-6: the two printed thresholds are 3 and 2 times one monthly amount: 439 692 / 3 = 293 128 / 2 = 146 564 RSD: "уколико је месечна зарада коју новонастањени обвезник из става 4. тачка 2) овог члана остварује већа од 293.128 динара.". Reviewed. -/
theorem anchor_RsGlobal_Y2026_Req59NewlySettled_avgMonthlySalary26 : RsGlobal.Y2026.Req59NewlySettled.avgMonthlySalary26 * 2 = 293128 ∧ RsGlobal.Y2026.Req59NewlySettled.avgMonthlySalary26 * 3 = 439692 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zpdg_cl015v_srlaw_5164d0c69d44.md (sha256 530a4ada8e323090, offset 1226), in force: ЗПДГ чл. 15в (register consolidation in force from 1.1.2026, with the 2026 amounts of Сл. гласник РС 115/2025) став 4 тачка 2): under 40 at the signing of the contract: "у моменту закључења уговора о раду са квалификованим послодавцем има мање од 40 година живота". Reviewed. -/
theorem anchor_RsGlobal_Y2026_Req59NewlySettled_maxAgeCategory2 : RsGlobal.Y2026.Req59NewlySettled.maxAgeCategory2 = 40 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zpdg_cl015v_srlaw_5164d0c69d44.md (sha256 530a4ada8e323090, offset 2951), in force: ЗПДГ чл. 15в (register consolidation in force from 1.1.2026, with the 2026 amounts of Сл. гласник РС 115/2025) став 11: the base is reduced by 70 %, so 30 % stays taxable: "Износ умањења у висини од 70% за потребе утврђивања основице на коју се плаћа порез на зараду". Reviewed. -/
theorem anchor_RsGlobal_Y2026_Req59NewlySettled_reductionShareBp : RsGlobal.Y2026.Req59NewlySettled.reductionShareBp = 10000 - 70 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/akt2026_6-14_neoporezivi_srlaw_5164d0c69d44.md (sha256 3215904fc47f97f8, offset 2256), in force: Усклађени динарски неопорезиви износи ЗПДГ (Сл. гласник РС 6/2026, 05 број 43-441/2026), т. 1 4) чл. 21а став 2: 8 677 RSD a month, applied from 1.2.2026 (т. 2): "4) у члану 21а став 2: - премија за добровољно здравствено осигурање и пензијски допринос у добровољни пензијски фонд 8.677". Reviewed. -/
theorem anchor_RsTax26_pensionExemptFebDec_2026 : RsTax26.pensionExemptFebDec = 8677 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/uredba2026_30-3_dd_cl002_srlaw_5164d0c69d44.md (sha256 ae596e2b52f1846c, offset 169), in force: Уредба о номиналним износима ... дечијег додатка (Сл. гласник РС 30/2026), in force from 1.4.2026 чл. 2 ст. 1: census 18 000,00 RSD per family member (model in para): "не прелази цензус од 18.000,00 динара.". Reviewed. -/
theorem anchor_RsTax26_ddCenzusApr26 : RsTax26.ddCenzusApr26 = 18000 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/uredba2026_30-3_dd_cl002_srlaw_5164d0c69d44.md (sha256 ae596e2b52f1846c, offset 370), in force: Уредба о номиналним износима ... дечијег додатка (Сл. гласник РС 30/2026), in force from 1.4.2026 чл. 2 ст. 2: lone-parent census +30 % = 23 400,00 RSD: "увећан за 30% износи 23.400,00 динара.". Reviewed. -/
theorem anchor_RsTax26_ddCenzusSp30Apr26 : RsTax26.ddCenzusSp30Apr26 = 23400 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/uredba2026_30-3_dd_cl002_srlaw_5164d0c69d44.md (sha256 ae596e2b52f1846c, offset 730), in force: Уредба о номиналним износима ... дечијег додатка (Сл. гласник РС 30/2026), in force from 1.4.2026 чл. 2 ст. 3: census +20 % = 21 600,00 RSD: "увећан за 20% износи 21.600,00 динара.". Reviewed. -/
theorem anchor_RsTax26_ddCenzusSp20Apr26 : RsTax26.ddCenzusSp20Apr26 = 21600 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/uredba2026_30-3_dd_cl004_srlaw_5164d0c69d44.md (sha256 ebf1a5b7421fca0a, offset 10), in force: Уредба о номиналним износима ... дечијег додатка (Сл. гласник РС 30/2026), in force from 1.4.2026 чл. 4 ст. 1: 4 415,83 RSD a child a month (model in para): "Дечији додатак за дете за које је остварено право износи 4.415,83 динара.". Reviewed. -/
theorem anchor_RsTax26_ddAmountApr26 : RsTax26.ddAmountApr26 = 441583 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/uredba2026_30-3_dd_cl004_srlaw_5164d0c69d44.md (sha256 ebf1a5b7421fca0a, offset 204), in force: Уредба о номиналним износима ... дечијег додатка (Сл. гласник РС 30/2026), in force from 1.4.2026 чл. 4 ст. 2: +30 % for lone parents = 5 740,56 RSD: "увећан за 30% износи 5.740,56 динара.". Reviewed. -/
theorem anchor_RsTax26_ddAmountSp30Apr26 : RsTax26.ddAmountSp30Apr26 = 574056 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/rs_zpdg_mfin_consolidation_sg80-2026_20261127.txt (sha256 57161cfe9264d57f, offset 149867), in force: Закон о порезу на доходак грађана, editorial consolidation through Службени гласник РС 80/2026 published by the Ministry of Finance (mfin.gov.rs .docx; not the promulgated text itself; copied by A25 from exchange/law/RS + ARCHIVE_INDEX), члан 89: 10 % up to six average annual salaries, 15 % above (bands in multiples of the average salary): "Члан 89. Годишњи порез на доходак грађана плаћа се на основицу из члана 88. овог закона, по следећим стопама:* – на износ до шестоструке просечне годишње зараде – 10%;* – на износ преко шестоструке просечне годишње зараде – 10% на износ до шестоструке просечне годишње зараде + 15% на износ преко шестоструке просечне годишње зараде". Reviewed. -/
theorem anchor_RsTax26_annualRates_a25 : RsTax26.annualRates = [(0, 10 * 100), (6, 15 * 100)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/rs_zpdg_mfin_consolidation_sg80-2026_20261127.txt (sha256 57161cfe9264d57f, offset 119854), in force: Закон о порезу на доходак грађана, editorial consolidation through Службени гласник РС 80/2026 published by the Ministry of Finance (mfin.gov.rs .docx; not the promulgated text itself; copied by A25 from exchange/law/RS + ARCHIVE_INDEX), члан 77: 15 % (3/20): "Члан 77. Стопа пореза на капитални добитак износи 15%". Reviewed. -/
theorem anchor_RsGlobal_F1Gains0_rate26_a25 : RsGlobal.F1Gains0.rate26.bands.map (·.rateNum) = [3] ∧ RsGlobal.F1Gains0.rate26.rateDen = 20 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/akt2026_12-30_akcize_srlaw_5164d0c69d44.md (sha256 0374b480a921060f, offset 718), in force: Влада, Усклађени динарски износи акциза, Сл. гласник РС 12/2026, applied from 15.02.2026 (point 3); also Закон о акцизама чл. 40а-40б (cigarettes 106,90/108,40 дин./пак. per 20, 33 %) for 2026; the 1.1-14.2.2026 rows (SG 10/2025 amounts) are not compared: no text saved: "безоловни бензин (тарифне ознаке номенклатуре ЦТ: 2710 12 41 00, 2710 12 45 00, 2710 12 49 00 и 2710 20 90 11) 72,00 дин/лит". Reviewed. -/
-- provenance: statute (Sl. glasnik RS 12/2026 harmonised amounts from 15.02.2026: petrol 72,00, gas oils 74,04, beer 32,91 din/l, spirits 57.570,84 din per l of pure alcohol, heating oil 8,89 din/l, gas for heating 72,96 din/MWh; ZA cl. 40a/40b cigarettes)
theorem anchor_RsGlobal_Consumption_exciseRules26 : (RsGlobal.Consumption.exciseRules26.filter (fun r => r.validFrom == some (TaxKernel.Global.CalDay.ymd 2026 2 15))).map (fun r => (r.good, r.perUnitNum, r.perUnitDen)) = [(.petrol, 7200, 100), (.diesel, 7404, 100), (.beer, 3291, 100), (.spirits, 5757084, 10000), (.heatingOil, 889, 100), (.gas, 7296, 100000)] ∧ (RsGlobal.Consumption.exciseRules26.filter (fun r => r.good == .cigarettes)).map (fun r => (r.perUnitNum, r.perUnitDen, r.adValoremBp)) = [(10690, 2000, 3300), (10840, 2000, 3300)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zpi_cl030_srlaw_5164d0c69d44.md (sha256 242ccd55704c7dfe, offset 25), in force: Закон о порезима на имовину чл. 30, version in force from 2025-01-01, unchanged in 2026: "Стопа пореза на пренос апсолутних права износи 2,5%.". Reviewed. -/
-- provenance: statute (ZPI cl. 30 2,5 %: 1 234 567 x 2,5 % = 30 864,175 -> 30 864 rounded down)
theorem anchor_RsGlobal_Property_p7prenos : RsGlobal.Property.p7prenos { kind := .realEstate, proceeds := 1234567, cost := 0 } = 30864 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zpdg_cl015v_srlaw_5164d0c69d44.md (sha256 530a4ada8e323090, offset 2521), in force: ЗПДГ чл. 15в, consolidated text in force 2026: "за период од пет година од дана закључења уговора о раду". Reviewed. -/
-- provenance: statute (ZPDG cl. 15v: five years from the employment contract)
theorem anchor_RsGlobal_Y2026_Req59NewlySettled_maxYears : RsGlobal.Y2026.Req59NewlySettled.maxYears = 5 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/rs_zpdg_mfin_consolidation_sg80-2026_20261127.txt (sha256 57161cfe9264d57f, offset 149980), in force: ЗПДГ чл. 87-89 (consolidated to Сл. гласник 80/2026), annual tax for 2026: deductions 40 % / 15 % of A capped at 50 %, 10 % to 6A, 15 % above: "на износ до шестоструке просечне годишње зараде – 10%;". Reviewed. -/
-- provenance: statute (ZPDG cl. 88-89; A=1 234 567, 3A=3 703 701, deps 2: ded 493 827+2x185 185=864 197. (i) earned 9 876 543: forTax 6 172 842, base 5 308 645, 10 % = 530 864,5 -> 530 865. (ii) 20 000 000: forTax 16 296 299, base 15 432 102, 740 740,2 + 15 % x 8 024 700 = 1 944 445,2 -> 1 944 445. (iii) 4 000 000: forTax 296 299, 50 % cap 148 150, base 148 149, 10 % -> 14 815)
theorem anchor_RsTax26_annualTaxSplit : RsTax26.annualTaxSplit 1234567 9876543 0 false 2 = 530865 ∧ RsTax26.annualTaxSplit 1234567 20000000 0 false 2 = 1944445 ∧ RsTax26.annualTaxSplit 1234567 4000000 0 false 2 = 14815 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zpdpl_cl015_srlaw_5164d0c69d44.md (sha256 01deb5afcdf01f5d, offset 51), in force: Закон о порезу на добит правних лица чл. 15 ст. 1 (5 % cap) and чл. 25 ст. 1 (resident-company dividends outside the base; law/zpdpl_cl025_srlaw_5164d0c69d44.md), consolidated text in force 2026: "признају се издаци у збирном износу највише до 5% од укупног прихода". Reviewed. -/
-- provenance: statute (ZPDPL cl. 15(1) cap 5 % of total revenue = 500 bp; cl. 25(1) resident dividends fully exempt = one tier at 10000 bp; foreign dividends no tier)
theorem anchor_RsGlobal_CxeConcepts_params26 : RsGlobal.CxeConcepts.params26.year = 2026 ∧ (RsGlobal.CxeConcepts.params26.don.map (·.capTurnoverBp)) = some 500 ∧ (RsGlobal.CxeConcepts.params26.div.map (·.tiers)) = some [(0, (-1), 0, 10000)] ∧ (RsGlobal.CxeConcepts.params26.fdiv.map (·.tiers)) = some [] := by decide
