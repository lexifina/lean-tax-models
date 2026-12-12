import RsGlobal.Consumption
import RsGlobal.Corporate
import RsGlobal.Property
import RsGlobal.Social
import RsGlobal.Wealth
import RsGlobal.Y2026.Pit.Params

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
