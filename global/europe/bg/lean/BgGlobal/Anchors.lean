import BgGlobal.Consumption
import BgGlobal.Y2026.Pit.Params

/-!
# BgGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x100, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zdbrb2026_act167157_20261211.txt (sha256 df3cc3d2aa20fd4b, offset 222752), in force: ЗДБРБ 2026 (Закон за държавния бюджет на Република България за 2026 г., ДВ бр. 69/2026, parliament.bg act 167157), in force for 2026; ПЗР § 3 (1): "сумата, която се приспада от годишните данъчни основи по чл. 17 от същия закон, е при: 1. едно ненавършило пълнолетие дете – в размер на 3 067,75 евро; 2. две ненавършили пълнолетие деца – в размер на 6 135,50 евро; 3. три и повече ненавършили пълнолетие деца – в размер на 9 203,25 евро.". Reviewed. -/
theorem anchor_BgTax26_childRelief26 : BgTax26.childRelief26 1 = 306775 ∧ BgTax26.childRelief26 2 = 613550 ∧ BgTax26.childRelief26 3 = 920325 ∧ BgTax26.childRelief26 5 = 920325 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zdbrb2026_act167157_20261211.txt (sha256 df3cc3d2aa20fd4b, offset 166845), in force: ЗДБРБ 2026 (Закон за държавния бюджет на Република България за 2026 г., ДВ бр. 69/2026, parliament.bg act 167157), in force for 2026; чл. 61 ал. 2 (month index 7 = August): "(2) Средномесечният доход по чл. 4а, ал. 2, т. 1 от Закона за семейни помощи за деца за 2026 г. е: 1. от 1 януари до 31 юли – 388,58 евро; 2. от 1 август – 415 евро.". Reviewed. -/
theorem anchor_BgTax26_allowanceFullLimit26 : BgTax26.allowanceFullLimit26 0 = 38858 ∧ BgTax26.allowanceFullLimit26 6 = 38858 ∧ BgTax26.allowanceFullLimit26 7 = 41500 ∧ BgTax26.allowanceFullLimit26 11 = 41500 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zdbrb2026_act167157_20261211.txt (sha256 df3cc3d2aa20fd4b, offset 167011), in force: ЗДБРБ 2026 (Закон за държавния бюджет на Република България за 2026 г., ДВ бр. 69/2026, parliament.bg act 167157), in force for 2026; чл. 61 ал. 3: "(3) Средномесечният доход по чл. 4а, ал. 2, т. 2 от Закона за семейни помощи за деца за 2026 г. е: 1. от 1 януари до 31 юли – от 388,59 евро до 439,71 евро включително; 2. от 1 август – от 415,01 евро до 466 евро включително.". Reviewed. -/
theorem anchor_BgTax26_allowancePartLimit26 : BgTax26.allowancePartLimit26 0 = 43971 ∧ BgTax26.allowancePartLimit26 6 = 43971 ∧ BgTax26.allowancePartLimit26 7 = 46600 ∧ BgTax26.allowancePartLimit26 11 = 46600 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zdbrb2026_act167157_20261211.txt (sha256 df3cc3d2aa20fd4b, offset 166845), in force: ЗДБРБ 2026 (Закон за държавния бюджет на Република България за 2026 г., ДВ бр. 69/2026, parliament.bg act 167157), in force for 2026; чл. 61 ал. 2 (2026 branch): "(2) Средномесечният доход по чл. 4а, ал. 2, т. 1 от Закона за семейни помощи за деца за 2026 г. е: 1. от 1 януари до 31 юли – 388,58 евро; 2. от 1 август – 415 евро.". Reviewed. -/
theorem anchor_BgTax26_allowanceFullLimitY_2026 : BgTax26.allowanceFullLimitY 2026 0 = 38858 ∧ BgTax26.allowanceFullLimitY 2026 7 = 41500 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zdbrb2026_act167157_20261211.txt (sha256 df3cc3d2aa20fd4b, offset 167011), in force: ЗДБРБ 2026 (Закон за държавния бюджет на Република България за 2026 г., ДВ бр. 69/2026, parliament.bg act 167157), in force for 2026; чл. 61 ал. 3 (2026 branch): "(3) Средномесечният доход по чл. 4а, ал. 2, т. 2 от Закона за семейни помощи за деца за 2026 г. е: 1. от 1 януари до 31 юли – от 388,59 евро до 439,71 евро включително; 2. от 1 август – от 415,01 евро до 466 евро включително.". Reviewed. -/
theorem anchor_BgTax26_allowancePartLimitY_2026 : BgTax26.allowancePartLimitY 2026 0 = 43971 ∧ BgTax26.allowancePartLimitY 2026 7 = 46600 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zdbrb2026_act167157_20261211.txt (sha256 df3cc3d2aa20fd4b, offset 167499), in force: ЗДБРБ 2026 (Закон за държавния бюджет на Република България за 2026 г., ДВ бр. 69/2026, parliament.bg act 167157), in force for 2026; чл. 61 ал. 4: "1. за семейство с едно дете – 25,57 евро; 2. за семейство с две деца – 56,25 евро; 3. за семейство с три деца – 84,37 евро; 4. за семейство с четири деца – 89,48 евро, като за всяко следващо дете в семейството помощта за семейството расте с 10,23 евро.". Reviewed. -/
theorem anchor_BgTax26_allowanceFull26 : BgTax26.allowanceFull26 1 = 2557 ∧ BgTax26.allowanceFull26 2 = 5625 ∧ BgTax26.allowanceFull26 3 = 8437 ∧ BgTax26.allowanceFull26 4 = 8948 ∧ BgTax26.allowanceFull26 5 = 8948 + 1023 ∧ BgTax26.allowanceFull26 6 = 8948 + 2 * 1023 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zdbrb2026_act167157_20261211.txt (sha256 df3cc3d2aa20fd4b, offset 167957), in force: ЗДБРБ 2026 (Закон за държавния бюджет на Република България за 2026 г., ДВ бр. 69/2026, parliament.bg act 167157), in force for 2026; чл. 61 ал. 5: "съгласно ал. 3 е 80 на сто от размера на помощта, определен в ал. 4." -- text 80 x 100 = 8000. Reviewed. -/
theorem anchor_BgTax26_allowancePartRate : BgTax26.allowancePartRate = 8000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zdbrb2026_act167157_20261211.txt (sha256 df3cc3d2aa20fd4b, offset 171118), in force: ЗДБРБ 2026 (Закон за държавния бюджет на Република България за 2026 г., ДВ бр. 69/2026, parliament.bg act 167157), in force for 2026; чл. 61 ал. 18-19: "(18) Размерът на еднократната помощ за ученици по чл. 10а от Закона за семейни помощи за деца за учебната 2026 – 2027 г. е 153,39 евро. (19) Размерът на еднократната помощ за ученици, записани в осми клас, по чл. 10б от Закона за семейни помощи за деца за учебната 2026 – 2027 г. е 153,39 евро." -- text 153.39 x 100 = 15339. Reviewed. -/
theorem anchor_BgTax26_schoolGrant26 : BgTax26.schoolGrant26 = 15339 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zbdoo2026_act167156_20261211.txt (sha256 a1859321dc14619e, offset 10240), in force: ЗБДОО 2026 (Закон за бюджета на държавното обществено осигуряване за 2026 г., ДВ бр. 68/2026, parliament.bg act 167156), чл. 9, for 2026: "1. от 1 януари до 31 юли: а) минимален месечен размер на осигурителния доход по основни икономически дейности и квалификационни групи професии – съгласно приложение № 1; б) минимален месечен размер на осигурителния доход за самоосигуряващите се лица – 550,66 евро; в) максимален месечен размер на осигурителния доход – 2 111,64 евро; 2. от 1 август до 31 декември: а) минимален месечен размер на осиг". Reviewed. -/
theorem anchor_BgTax26_maxInsurableY_2026 : BgTax26.maxInsurableY 2026 0 = 211164 ∧ BgTax26.maxInsurableY 2026 6 = 211164 ∧ BgTax26.maxInsurableY 2026 7 = 230000 ∧ BgTax26.maxInsurableY 2026 11 = 230000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zbdoo2026_act167156_20261211.txt (sha256 a1859321dc14619e, offset 10240), in force: ЗБДОО 2026 (Закон за бюджета на държавното обществено осигуряване за 2026 г., ДВ бр. 68/2026, parliament.bg act 167156), чл. 9, for 2026: "1. от 1 януари до 31 юли: а) минимален месечен размер на осигурителния доход по основни икономически дейности и квалификационни групи професии – съгласно приложение № 1; б) минимален месечен размер на осигурителния доход за самоосигуряващите се лица – 550,66 евро; в) максимален месечен размер на осигурителния доход – 2 111,64 евро; 2. от 1 август до 31 декември: а) минимален месечен размер на осиг". Reviewed. -/
theorem anchor_BgTax26_minSelfInsuredY_2026 : BgTax26.minSelfInsuredY 2026 0 = 55066 ∧ BgTax26.minSelfInsuredY 2026 6 = 55066 ∧ BgTax26.minSelfInsuredY 2026 7 = 62020 ∧ BgTax26.minSelfInsuredY 2026 11 = 62020 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zdds_gl_20260803.txt (sha256 50b3aa45e1a6656c, offset 162037), in force: ЗДДС (ДВ бр. 63/2006) чл. 66 ал. 1 and чл. 66а т. 1, consolidated text as of ДВ бр. 69/2026, in force 2026-08-03 (Global law bulgaria-law, text source damtn.government.bg https://www.damtn.government.bg/wp-content/uploads/zakoni/zakon-za-danak-varhu-dobavenata-stoinost.pdf); both rates unchanged since 2023: "(1) Стандартната ставка на данъка е 20 на сто за облагаемите доставки с място на изпълнение на територията на страната, освен изрично посочените като облагаеми с намалена или нулева ставка на данъка. (2) Ставката по ал. 1 се прилага и при внос на стоки на територията на страната, и при облагаеми вътреобщностни придобивания на територията на страната, освен изрично посочените като облагаеми с намал". Reviewed. -/
theorem anchor_A11_BgGlobal_Consumption_vat : BgGlobal.Consumption.vat.standard = 20 * 100 ∧ BgGlobal.Consumption.vat.reduced = 9 * 100 := by decide
