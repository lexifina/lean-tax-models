import CzGlobal.Capital
import CzGlobal.Consumption
import CzGlobal.Corporate
import CzGlobal.CxeConcepts
import CzGlobal.Y2026.Capital
import CzGlobal.Y2026.Consumption
import CzGlobal.Y2026.Pit.Household
import CzGlobal.Y2026.Pit.Params
import CzGlobal.Y2026.Pit.Social
import CzGlobal.Y2026.Pit.Tax
import CzGlobal.Y2026.SelfSocial
import CzGlobal.Y2026.Social

/-!
# CzGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zdp_gl_20260101.txt (sha256 c3e0eaac5ffea8cc, offset 141336), in force: ZDP 586/1992 Sb. § 16 odst. 1 písm. a), version in force from 2026-01-01 (Global law czechia-law@11f3df0f, from e-Sbírka eli/cz/sb/1992/586/2026-01-01): "(1) Sazba daně činí a) 15 % pro část základu daně do 36násobku průměrné mzdy a b) 23 % pro část základu daně přesahující 36násobek průměrné mzdy." -- text 15 x 100 = 1500. Reviewed. -/
theorem anchor_CzTax26_rateLow : CzTax26.rateLow = 1500 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zdp_gl_20260101.txt (sha256 c3e0eaac5ffea8cc, offset 141336), in force: ZDP 586/1992 Sb. § 16 odst. 1 písm. b), version in force from 2026-01-01 (Global law czechia-law@11f3df0f, from e-Sbírka eli/cz/sb/1992/586/2026-01-01): "(1) Sazba daně činí a) 15 % pro část základu daně do 36násobku průměrné mzdy a b) 23 % pro část základu daně přesahující 36násobek průměrné mzdy." -- text 23 x 100 = 2300. Reviewed. -/
theorem anchor_CzTax26_rateHigh : CzTax26.rateHigh = 2300 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zdp_gl_20260101.txt (sha256 c3e0eaac5ffea8cc, offset 141336), in force: ZDP § 16 odst. 1 (czechia-law@11f3df0f, in force 2026-01-01): 36 x průměrná mzda 2026; průměrná mzda = VVZ 2024 46 278 Kč x koeficient 1,0581 (NV 365/2025 Sb. § 1, law/nv365-2025_gl_20260101.txt) rounded up to the crown (ZPVZP § 3a odst. 2) = 48 967: "(1) Sazba daně činí a) 15 % pro část základu daně do 36násobku průměrné mzdy a b) 23 % pro část základu daně přesahující 36násobek průměrné mzdy.". Reviewed. -/
theorem anchor_A11_CzTax26_threshold23_2026 : (CzTax26.yearP 2026).threshold23 = 36 * ((46278 * 10581 + 9999) / 10000) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/nv365-2025_gl_20260101.txt (sha256 bffd7eacdeb59b83, offset 1547), in force: NV 365/2025 Sb. § 1 (czechia-law@4ea31b3a, In-force 2026-01-01; e-Sbírka eli/cz/sb/2025/365): průměrná mzda 2026 = 46 278 x 1,0581 = 48 966,75, rounded up to the crown (ZPVZP § 3a odst. 2 'zaokrouhluje na celé koruny nahoru'); the 2026 model reads it from yearP 2026 (the constant avgWage is 2025's): "(1) Výše všeobecného vyměřovacího základu za rok 2024 činí 46 278 Kč. (2) Výše přepočítacího koeficientu pro úpravu všeobecného vyměřovacího základu za rok 2024 činí 1,0581.". Reviewed. -/
theorem anchor_A11_CzTax26_avgWage_2026 : (CzTax26.yearP 2026).avgWage = (46278 * 10581 + 9999) / 10000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sdel356-2025_gl_20250924.txt (sha256 ede5c5af68131607, offset 901), in force: Sdělení MPSV 356/2025 Sb. bod 1, minimální mzda pro rok 2026 (czechia-law@1145b325, as promulgated; e-Sbírka eli/cz/sb/2025/356); ZDP § 21g odst. 1 takes the minimum wage in force on the first day of the period; the 2026 model reads yearP 2026: "Pro stanovenou týdenní pracovní dobu 40 hodin činí měsíční minimální mzda 22 400 Kč a hodinová minimální mzda činí 134,40 Kč;". Reviewed. -/
theorem anchor_A11_CzTax26_minWage_2026 : (CzTax26.yearP 2026).minWage = 22400 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zdp_gl_20260101.txt (sha256 c3e0eaac5ffea8cc, offset 19686), in force: ZDP § 4 odst. 1 písm. h) (czechia-law@11f3df0f, in force 2026-01-01) with the 2026 minimum wage 22 400 Kč (Sdělení 356/2025 Sb., law/sdel356-2025_gl_20250924.txt): "je od daně osvobozena z úhrnu takových příjmů nejvýše částka ve výši 36násobku minimální mzdy, která je platná k 1. lednu kalendářního roku". Reviewed. -/
theorem anchor_A11_CzTax26_pensionExempt_2026 : (CzTax26.yearP 2026).pensionExempt = 36 * 22400 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zdp_gl_20260101.txt (sha256 c3e0eaac5ffea8cc, offset 458182), in force: ZDP § 35ba odst. 1 písm. a), in force 2026-01-01 (czechia-law@11f3df0f): "a) základní slevu ve výši 30 840 Kč na poplatníka," -- text 30840 x 1 = 30840. Reviewed. -/
theorem anchor_CzTax26_slevaPoplatnik : CzTax26.slevaPoplatnik = 30840 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zdp_gl_20260101.txt (sha256 c3e0eaac5ffea8cc, offset 460552), in force: ZDP § 35bb odst. 1, in force 2026-01-01 (czechia-law@11f3df0f): "(1) Výše slevy na manžela činí 24 840 Kč." -- text 24840 x 1 = 24840. Reviewed. -/
theorem anchor_CzTax26_slevaManzel : CzTax26.slevaManzel = 24840 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zdp_gl_20260101.txt (sha256 c3e0eaac5ffea8cc, offset 460895), in force: ZDP § 35bb odst. 2 písm. b), in force 2026-01-01 (czechia-law@11f3df0f): "b) manžel poplatníka nemá vlastní příjem přesahující za zdaňovací období 68 000 Kč." -- text 68000 x 1 = 68000. Reviewed. -/
theorem anchor_CzTax26_spouseIncomeLimit : CzTax26.spouseIncomeLimit = 68000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zdp_gl_20260101.txt (sha256 c3e0eaac5ffea8cc, offset 462599), in force: ZDP § 35c odst. 1, in force 2026-01-01 (czechia-law@11f3df0f): "ve výši 15 204 Kč ročně na jedno dítě, 22 320 Kč ročně na druhé dítě a 27 840 Kč ročně na třetí a každé další dítě". Reviewed. -/
theorem anchor_A11_CzTax26_childCredit : CzTax26.childCredit 0 = 15204 ∧ CzTax26.childCredit 1 = 22320 ∧ CzTax26.childCredit 2 = 27840 ∧ CzTax26.childCredit 5 = 27840 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zdp_gl_20260101.txt (sha256 c3e0eaac5ffea8cc, offset 100901), in force: ZDP § 9 odst. 4, in force 2026-01-01 (czechia-law@11f3df0f): "může je uplatnit ve výši 30 % z příjmů podle odstavce 1, nejvýše však do částky 600 000 Kč." -- text 600000 x 1 = 600000. Reviewed. -/
theorem anchor_CzTax26_rentExpenseCap : CzTax26.rentExpenseCap = 600000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zdp_gl_20260101.txt (sha256 c3e0eaac5ffea8cc, offset 83860), in force: ZDP § 7 odst. 7, in force 2026-01-01 (czechia-law@11f3df0f): "a) 80 % z příjmů ze zemědělské výroby, lesního a vodního hospodářství a z příjmů z živnostenského podnikání řemeslného; nejvýše lze však uplatnit výdaje do částky 1 600 000 Kč, b) 60 % z příjmů ze živnostenského podnikání; nejvýše lze však uplatnit výdaje do částky 1 200 000 Kč, c) 30 % z příjmů z nájmu majetku zařazeného v obchodním majetku; nejvýše lze však uplatnit výdaje do částky 600 000 Kč, ". Reviewed. -/
theorem anchor_A11_CzTax26_expenseCap : CzTax26.expenseCap 80 = 1600000 ∧ CzTax26.expenseCap 60 = 1200000 ∧ CzTax26.expenseCap 30 = 600000 ∧ CzTax26.expenseCap 40 = 800000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zdp_gl_20260101.txt (sha256 c3e0eaac5ffea8cc, offset 125964), in force: ZDP § 15 odst. 4, in force 2026-01-01 (czechia-law@11f3df0f): "o které se snižuje základ daně podle odstavce 3, nesmí překročit 150 000 Kč." -- text 150000 x 1 = 150000. Reviewed. -/
theorem anchor_CzTax26_mortgageCap : CzTax26.mortgageCap = 150000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zdp_gl_20260101.txt (sha256 c3e0eaac5ffea8cc, offset 127815), in force: ZDP § 15 odst. 6, in force 2026-01-01 (czechia-law@11f3df0f): "(6) Od základu daně lze odečíst příspěvky v celkovém úhrnu nejvýše 48 000 Kč" -- text 48000 x 1 = 48000. Reviewed. -/
theorem anchor_CzTax26_retirementCap : CzTax26.retirementCap = 48000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zdp_gl_20260101.txt (sha256 c3e0eaac5ffea8cc, offset 198952), in force: ZDP § 21 odst. 1, in force 2026-01-01 (czechia-law@11f3df0f): "(1) Sazba daně činí 21 %, pokud v odstavcích 2 a 3 není stanoveno jinak." -- text 21 x 100 = 2100. Reviewed. -/
theorem anchor_CzTax26_citRate : CzTax26.citRate = 2100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zdp_gl_20260101.txt (sha256 c3e0eaac5ffea8cc, offset 198952), in force: ZDP § 21 odst. 1, in force 2026-01-01 (czechia-law@11f3df0f): "(1) Sazba daně činí 21 %, pokud v odstavcích 2 a 3 není stanoveno jinak.". Reviewed. -/
theorem anchor_A11_CzGlobal_Corporate_cit : CzGlobal.Corporate.cit.sched = TaxKernel.Schedule.flat 2100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zdp_gl_20260101.txt (sha256 c3e0eaac5ffea8cc, offset 474152), in force: ZDP § 36 odst. 1 písm. b) bod 1 (dividends, interest), in force 2026-01-01 (czechia-law@11f3df0f): "b) 15 %, a to 1\. z příjmů uvedených v § 22 odst. 1 písm. g) bodech 3 a 4" -- text 15 x 100 = 1500. Reviewed. -/
theorem anchor_CzTax26_withholdingRate : CzTax26.withholdingRate = 1500 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zdp_gl_20260101.txt (sha256 c3e0eaac5ffea8cc, offset 474152), in force: ZDP § 36 odst. 1 písm. b) bod 1 (g 3 dividends, g 4 interest) and písm. a) bod 1 (g 1, 2 royalties), in force 2026-01-01 (czechia-law@11f3df0f): "b) 15 %, a to 1\. z příjmů uvedených v § 22 odst. 1 písm. g) bodech 3 a 4". Reviewed. -/
theorem anchor_A11_CzGlobal_Corporate_wht : CzGlobal.Corporate.wht.rules.map (·.rateBp) = [1500, 1500, 1500] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zdp_gl_20260101.txt (sha256 c3e0eaac5ffea8cc, offset 473655), in force: ZDP § 36 odst. 1 písm. a) bod 1 (§ 22 odst. 1 písm. c) services), in force 2026-01-01 (czechia-law@11f3df0f): "činí a) 15 %, a to 1\. z příjmů uvedených v § 22 odst. 1 písm. c), f) a g) bodech 1, 2, 6, 12 až 14". Reviewed. -/
theorem anchor_A11_CzGlobal_Corporate_p8wht2 : CzGlobal.Corporate.p8wht2.rules.map (·.rateBp) = [1500] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zdp_gl_20260101.txt (sha256 c3e0eaac5ffea8cc, offset 587110), in force: ZDP § 38lk odst. 7, in force 2026-01-01 (czechia-law@11f3df0f): "(7) Záloha poplatníka v paušálním režimu na daň z příjmů činí a) 100 Kč pro první pásmo paušálního režimu, b) 4 963 Kč pro druhé pásmo paušálního režimu a c) 9 320 Kč pro třetí pásmo paušálního režimu.". Reviewed. -/
theorem anchor_A11_CzTax26_pausalTax : CzTax26.pausalTax 1 = 100 ∧ CzTax26.pausalTax 2 = 4963 ∧ CzTax26.pausalTax 3 = 9320 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zdp_gl_20260101.txt (sha256 c3e0eaac5ffea8cc, offset 6399), in force: ZDP § 2a odst. 5, in force 2026-01-01 (czechia-law@11f3df0f); ratePct = the expense rate of at least 75 % of receipts: "(5) Rozhodnými příjmy pro a) první pásmo paušálního režimu jsou příjmy ze samostatné činnosti do výše 1\. 1 000 000 Kč, a to bez ohledu na to, z jaké samostatné činnosti plynou, 2\. 1 500 000 Kč, pokud alespoň 75 % příjmů ze samostatné činnosti poplatníka tvoří příjmy, k nimž lze uplatnit výdaje ve výši 80 % z příjmů nebo 60 % z příjmů, a 3\. 2 000 000 Kč, pokud alespoň 75 % příjmů ze samostatné č". Reviewed. -/
theorem anchor_A11_CzTax26_pausalLimit : CzTax26.pausalLimit 1 80 = 2000000 ∧ CzTax26.pausalLimit 1 60 = 1500000 ∧ CzTax26.pausalLimit 1 40 = 1000000 ∧ CzTax26.pausalLimit 2 80 = 2000000 ∧ CzTax26.pausalLimit 2 60 = 2000000 ∧ CzTax26.pausalLimit 2 40 = 1500000 ∧ CzTax26.pausalLimit 3 40 = 2000000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zdp_gl_20260101.txt (sha256 c3e0eaac5ffea8cc, offset 469019), in force: ZDP § 35d odst. 4, in force 2026-01-01 (czechia-law@11f3df0f): "Měsíční daňový bonus lze vyplatit, pokud jeho výše činí alespoň 50 Kč." -- text 50 x 1 = 50. Reviewed. -/
theorem anchor_CzTax26_monthlyBonusMin : CzTax26.monthlyBonusMin = 50 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zdp_gl_20260101.txt (sha256 c3e0eaac5ffea8cc, offset 120600), in force: ZDP § 15 odst. 1, in force 2026-01-01 (czechia-law@11f3df0f); expected values by hand on a base of 1 000 000 Kč: 999 Kč (neither > 2 % nor >= 1 000) -> 0; 1 000 -> 1 000; 21 000 (> 2 %) -> 21 000; 300 000 -> capped at 15 % = 150 000: "pokud úhrnná hodnota bezúplatných plnění ve zdaňovacím období přesáhne 2 % ze základu daně anebo činí alespoň 1000 Kč. Obdobně se postupuje u bezúplatných plnění na financování odstraňování následků živelní pohromy, ke které došlo na území členského státu Evropské unie nebo státu tvořícího Evropský hospodářský prostor. V úhrnu lze odečíst nejvýše 15 % ze základu daně". Reviewed. -/
theorem anchor_A11_CzTax26_giftDeduction : CzTax26.giftDeduction 999 1000000 = 0 ∧ CzTax26.giftDeduction 1000 1000000 = 1000 ∧ CzTax26.giftDeduction 21000 1000000 = 21000 ∧ CzTax26.giftDeduction 300000 1000000 = 150000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zpsz_gl_20260101.txt (sha256 70b010c7c35c4dbd, offset 27837), in force: ZPSZ 589/1992 Sb. § 7 odst. 1 písm. d), in force 2026-01-01 (czechia-law@11f3df0f, e-Sbírka eli/cz/sb/1992/589/2026-01-01); yearP 2026 keeps this rate: "d) u zaměstnance 7,1 % z vyměřovacího základu, z toho 0,6 % na nemocenské pojištění a 6,5 % na důchodové pojištění,". Reviewed. -/
theorem anchor_A11_CzTax26_eeSocialRate_2026 : CzTax26.eeSocialRate = 710 ∧ (CzTax26.yearP 2026).eeSocialRate = 710 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zpsz_gl_20260101.txt (sha256 70b010c7c35c4dbd, offset 25978), in force: ZPSZ § 7 odst. 1 písm. a), in force 2026-01-01 (czechia-law@11f3df0f): "(1) Sazby pojistného činí a) u zaměstnavatele 24,8 % z vyměřovacího základu stanoveného podle § 5a odst. 1 písm. a)" -- text 24.8 x 100 = 2480. Reviewed. -/
theorem anchor_CzTax26_erSocialRate : CzTax26.erSocialRate = 2480 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zpsz_gl_20260101.txt (sha256 70b010c7c35c4dbd, offset 25978), in force: ZPSZ § 7 odst. 1 písm. a), in force 2026-01-01 (czechia-law@11f3df0f): "(1) Sazby pojistného činí a) u zaměstnavatele 24,8 % z vyměřovacího základu stanoveného podle § 5a odst. 1 písm. a)". Reviewed. -/
theorem anchor_A11_CzGlobal_Y2026_Social_c0_rate : CzGlobal.Y2026.Social.c0.sched = TaxKernel.Schedule.flat 2480 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zpsz_gl_20260101.txt (sha256 70b010c7c35c4dbd, offset 77616), in force: ZPSZ § 15a odst. 1, in force 2026-01-01 (czechia-law@11f3df0f): 48 x průměrná mzda 2026 (NV 365/2025 Sb. § 1: 46 278 x 1,0581, rounded up = 48 967): "(1) Maximálním vyměřovacím základem zaměstnance pro placení pojistného je částka ve výši čtyřicetiosminásobku průměrné mzdy.". Reviewed. -/
theorem anchor_A11_CzGlobal_Y2026_Social_c0_ceiling : CzGlobal.Y2026.Social.c0.ceiling = 48 * ((46278 * 10581 + 9999) / 10000) ∧ (CzTax26.yearP 2026).socialCeiling = 48 * ((46278 * 10581 + 9999) / 10000) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zpsz_gl_20260101.txt (sha256 70b010c7c35c4dbd, offset 27953), in force: ZPSZ § 7 odst. 1 písm. e) bod 1, in force 2026-01-01 (czechia-law@11f3df0f): "e) u osoby samostatně výdělečně činné 1\. 29,2 % z vyměřovacího základu stanoveného podle § 5b odst. 1 až 3" -- text 29.2 x 100 = 2920. Reviewed. -/
theorem anchor_CzTax26_seSocialRate : CzTax26.seSocialRate = 2920 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zpsz_gl_20260101.txt (sha256 70b010c7c35c4dbd, offset 15317), in force: ZPSZ § 5b odst. 1, in force 2026-01-01 (czechia-law@11f3df0f); the sentence reads 'nejméně 50 % daňového základu před rokem 2024 a od roku 2024 55 % daňového základu': "55 % daňového základu; daňovým základem se pro účely tohoto zákona rozumí dílčí základ daně z příjmů ze samostatné činnosti" -- text 55 x 100 = 5500. Reviewed. -/
theorem anchor_CzTax26_seSocialShare : CzTax26.seSocialShare = 5500 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zpsz_gl_20260701.txt (sha256 f28b5b1ae69a5086, offset 54838), in force: ZPSZ § 14 odst. 5 as amended by zákon 90/2026 Sb. (czechia-law@1a2bea04, In-force 2026-07-01; e-Sbírka eli/cz/sb/1992/589/2026-07-01); 90/2026 Čl. II bod 2 (law/zak90-2026_gl_20260701.txt) refunds the excess paid at 40 % for January-June 2026, so 35 % holds for 2026; průměrná mzda 48 967 (NV 365/2025 Sb.); monthly base rounded up to the crown: ceil(0,35 x 48 967) = 17 139: "Měsíční vyměřovací základ osoby samostatně výdělečně činné vykonávající hlavní samostatnou výdělečnou činnost činí nejméně 35 % průměrné mzdy.". Reviewed. -/
theorem anchor_A11_CzTax26_seMinBaseMainY_2026 : CzTax26.seMinBaseMainY 2026 = (35 * ((46278 * 10581 + 9999) / 10000) + 99) / 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zpsz_gl_20260101.txt (sha256 70b010c7c35c4dbd, offset 55728), in force: ZPSZ § 14 odst. 5 věta poslední, in force 2026-01-01 (czechia-law@11f3df0f; unchanged by 90/2026 Sb.); průměrná mzda 48 967 (NV 365/2025 Sb.); ceil(0,11 x 48 967) = 5 387: "(§ 13a odst. 7 a 8), činí nejméně 11 % průměrné mzdy.". Reviewed. -/
theorem anchor_A11_CzTax26_seMinBaseSideY_2026 : CzTax26.seMinBaseSideY 2026 = (11 * ((46278 * 10581 + 9999) / 10000) + 99) / 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zdu155_gl_20260101.txt (sha256 7a7c2b0fd5b99523, offset 24301), in force: zákon 155/1995 Sb. § 10 odst. 2, in force 2026-01-01 (czechia-law@11f3df0f, e-Sbírka eli/cz/sb/1995/155/2026-01-01): 2,4 x 46 278 x 1,0581 (NV 365/2025 Sb. § 1) = 117 520,20; whole-crown income reaches it from 117 521: "rozhodná částka činí 2,4násobek částky, která se stanoví jako součin všeobecného vyměřovacího základu (§ 17 odst. 2) za kalendářní rok, který o dva roky předchází kalendářnímu roku, za který se posuzuje účast na pojištění, a přepočítacího koeficientu (§ 17 odst. 4) pro úpravu tohoto všeobecného vyměřovacího základu.". Reviewed. -/
theorem anchor_A11_CzTax26_seSideThresholdY_2026 : CzTax26.seSideThresholdY 2026 = (24 * 46278 * 10581 + 99999) / 100000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zpvzp_gl_20260101.txt (sha256 095e0cb332ba2471, offset 737), in force: ZPVZP 592/1992 Sb. § 2 odst. 1, in force 2026-01-01 (czechia-law@e9ccfe3b, e-Sbírka eli/cz/sb/1992/592/2026-01-01): "(1) Výše pojistného činí 13,5 % z vyměřovacího základu za rozhodné období." -- text 13.5 x 100 = 1350. Reviewed. -/
theorem anchor_CzTax26_healthRate : CzTax26.healthRate = 1350 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zvzp48_gl_20260101.txt (sha256 6d6f4eac7b3980f4, offset 29564), in force: ZVZP 48/1997 Sb. § 9 odst. 2, in force 2026-01-01 (czechia-law@11f3df0f, e-Sbírka eli/cz/sb/1997/48/2026-01-01): 'z jedné třetiny': "(2) Pojistné za zaměstnance hradí z jedné třetiny zaměstnanec, ze dvou třetin zaměstnavatel.". Reviewed. -/
theorem anchor_A11_CzTax26_healthEeDen : CzTax26.healthEeDen = 3 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zvzp48_gl_20260101.txt (sha256 6d6f4eac7b3980f4, offset 29564), in force: ZVZP § 9 odst. 2 (czechia-law@11f3df0f, in force 2026-01-01): employer two thirds of the 13,5 % of ZPVZP § 2 odst. 1 (law/zpvzp_gl_20260101.txt) = 9 %: "(2) Pojistné za zaměstnance hradí z jedné třetiny zaměstnanec, ze dvou třetin zaměstnavatel.". Reviewed. -/
theorem anchor_A11_CzGlobal_Y2026_Social_c1 : CzGlobal.Y2026.Social.c1.sched = TaxKernel.Schedule.flat (1350 * 2 / 3) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zpsz_gl_20260101.txt (sha256 70b010c7c35c4dbd, offset 53564), in force: ZPSZ § 14 odst. 3 písm. b), c), in force 2026-01-01 (czechia-law@11f3df0f); band 1 = minimum base + 15 % is computed in the household from yearP 2026: "b) druhé pásmo paušálního režimu 28 050 Kč a c) třetí pásmo paušálního režimu 42 900 Kč.". Reviewed. -/
theorem anchor_A11_CzTax26_pausalSocialBase : CzTax26.pausalSocialBase 2 = 28050 ∧ CzTax26.pausalSocialBase 3 = 42900 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zpvzp_gl_20260101.txt (sha256 095e0cb332ba2471, offset 10201), in force: ZPVZP § 3a odst. 5 písm. b), c), in force 2026-01-01 (czechia-law@e9ccfe3b): "b) druhé pásmo paušálního režimu částka 319 200 Kč a c) třetí pásmo paušálního režimu částka 470 400 Kč.". Reviewed. -/
theorem anchor_A11_CzTax26_pausalHealthYear : CzTax26.pausalHealthYear 2 = 319200 ∧ CzTax26.pausalHealthYear 3 = 470400 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/znp187_gl_20260101.txt (sha256 a7e003b50c5b2e03, offset 15400), in force: zákon 187/2006 Sb. § 7a odst. 1, in force 2026-01-01 (czechia-law@6d49588c, e-Sbírka eli/cz/sb/2006/187/2026-01-01): 25 % x 48 967 (NV 365/2025 Sb.) = 12 241,75, down to the 500 = 12 000: "byl jim zúčtován započitatelný příjem v částce ve výši aspoň 25 % průměrné mzdy podle § 23b odst. 4 zákona o pojistném na sociální zabezpečení a příspěvku na státní politiku zaměstnanosti, a to po zaokrouhlení na celé pětisetkoruny směrem dolů". Reviewed. -/
theorem anchor_A11_CzTax26_dppLimitY_2026 : CzTax26.dppLimitY 2026 = ((46278 * 10581 + 9999) / 10000 * 25 / 100) / 500 * 500 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/spd_gl_20260101.txt (sha256 6253519441eb61cf, offset 332326), in force: zákon 353/2003 Sb. § 104 odst. 1 table, in force 2026-01-01 (czechia-law@e264a935, e-Sbírka eli/cz/sb/2003/353/2026-01-01): "| cigarety | | 30 % | 2,39 Kč/kus | celkem nejméně však 4,66 Kč/kus |". Reviewed. -/
theorem anchor_A11_CzGlobal_Y2026_excise_cig : ((CzGlobal.Y2026.Consumption.excise.rates.filter (fun r => r.name == "Spotřební daň z tabákových výrobků (cigarety)")).map (fun r => (r.perUnitNum, r.perUnitDen, r.adValoremBp, r.minNum, r.minDen))) = [(239, 100, 30 * 100, 466, 100)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/spd_gl_20260101.txt (sha256 6253519441eb61cf, offset 275196), in force: zákon 353/2003 Sb. § 84 table, in force 2026-01-01 (czechia-law@e264a935); per litre of ethanol = 41 050 / 100: "| 2207 | líh obsažený ve výrobcích uvedených pod kódem nomenklatury 2207 | 41 050 Kč/hl etanolu |". Reviewed. -/
theorem anchor_A11_CzGlobal_Y2026_excise_spirits : ((CzGlobal.Y2026.Consumption.excise.rates.filter (fun r => r.name == "Spotřební daň z lihu")).map (fun r => (r.perUnitNum, r.perUnitDen))) = [(41050, 100)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/spd_gl_20260101.txt (sha256 6253519441eb61cf, offset 205173), in force: zákon 353/2003 Sb. § 48 odst. 1 table, in force 2026-01-01 (czechia-law@e264a935): "s obsahem olova do 0,013 g/l včetně | 12 840 Kč/1 000 l | | motorové benziny, ostatní benziny a letecké pohonné hmoty benzinového typu podle § 45 odst. 1 písm. a) s obsahem olova nad 0,013 g/l | 13 710 Kč/1 000 l | | střední oleje a těžké plynové oleje podle § 45 odst. 1 písm. b) | 9 950 Kč/1 000 l |". Reviewed. -/
theorem anchor_A11_CzGlobal_Y2026_excise_oils : ((CzGlobal.Y2026.Consumption.excise.rates.filter (fun r => r.name == "Spotřební daň z minerálních olejů (benzin)" || r.name == "Spotřební daň z minerálních olejů (nafta)")).map (fun r => (r.perUnitNum, r.perUnitDen))) = [(12840, 1000), (9950, 1000)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dph_gl_20260101.txt (sha256 0ad5a860eb079a8e, offset 166993), in force: zákon 235/2004 Sb. § 47 odst. 1, in force 2026-01-01 (czechia-law@9ff93809, e-Sbírka eli/cz/sb/2004/235/2026-01-01): "(1) U zdanitelného plnění nebo přijaté úplaty se uplatňuje a) základní sazba daně ve výši 21 %, nebo b) snížená sazba daně ve výši 12 %.". Reviewed. -/
theorem anchor_A11_CzGlobal_Consumption_vat_rates : CzGlobal.Consumption.vat.standard = 21 * 100 ∧ CzGlobal.Consumption.vat.reduced = 12 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dph_gl_20260101.txt (sha256 0ad5a860eb079a8e, offset 20945), in force: zákon 235/2004 Sb. § 6 odst. 1, in force 2026-01-01 (czechia-law@9ff93809): "ve kterém její obrat v tuzemsku překročil částku 2 000 000 Kč.". Reviewed. -/
theorem anchor_A11_CzGlobal_Consumption_vat_threshold : CzGlobal.Consumption.vat.threshold = 2000000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/nv361-2025_gl_20251001.txt (sha256 22b2064d51785ee0, offset 465), in force: NV 361/2025 Sb. §§ 1-2 (o stanovení částek životního minima a existenčního minima), in force 2025-10-01 to 2026-09-30 (§ 4; repealed from 2026-10-01), Global law czechia-law@9c39c7de, e-Sbírka eli/cz/sb/2025/361; used by 151/2025 § 13 odst. 1 for January-September 2026: "Částka životního minima jednotlivce činí měsíčně 4 860 Kč.". Reviewed.Q. -/
theorem anchor_MQ_CzTax26_zmSdp2026_jan_sep_single : ∀ m : Fin 9, (CzTax26.zmSdp2026 (m.val + 1)).single = 4860 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/nv361-2025_gl_20251001.txt (sha256 22b2064d51785ee0, offset 534), in force: NV 361/2025 Sb. §§ 1-2 (o stanovení částek životního minima a existenčního minima), in force 2025-10-01 to 2026-09-30 (§ 4; repealed from 2026-10-01), Global law czechia-law@9c39c7de, e-Sbírka eli/cz/sb/2025/361; used by 151/2025 § 13 odst. 1 for January-September 2026: "(1) Částka životního minima osoby, která je posuzována jako první v pořadí, činí měsíčně 4 470 Kč.". Reviewed.Q. -/
theorem anchor_MQ_CzTax26_zmSdp2026_jan_sep_first : ∀ m : Fin 9, (CzTax26.zmSdp2026 (m.val + 1)).first = 4470 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/nv361-2025_gl_20251001.txt (sha256 22b2064d51785ee0, offset 735), in force: NV 361/2025 Sb. §§ 1-2 (o stanovení částek životního minima a existenčního minima), in force 2025-10-01 to 2026-09-30 (§ 4; repealed from 2026-10-01), Global law czechia-law@9c39c7de, e-Sbírka eli/cz/sb/2025/361; used by 151/2025 § 13 odst. 1 for January-September 2026: "a) 4 040 Kč u osoby od 15 let věku, která není nezaopatřeným dítětem,". Reviewed.Q. -/
theorem anchor_MQ_CzTax26_zmSdp2026_jan_sep_adult : ∀ m : Fin 9, (CzTax26.zmSdp2026 (m.val + 1)).adult = 4040 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/nv361-2025_gl_20251001.txt (sha256 22b2064d51785ee0, offset 806), in force: NV 361/2025 Sb. §§ 1-2 (o stanovení částek životního minima a existenčního minima), in force 2025-10-01 to 2026-09-30 (§ 4; repealed from 2026-10-01), Global law czechia-law@9c39c7de, e-Sbírka eli/cz/sb/2025/361; used by 151/2025 § 13 odst. 1 for January-September 2026: "b) 3 490 Kč u nezaopatřeného dítěte od 15 do 26 let věku,". Reviewed.Q. -/
theorem anchor_MQ_CzTax26_zmSdp2026_jan_sep_c15 : ∀ m : Fin 9, (CzTax26.zmSdp2026 (m.val + 1)).c15 = 3490 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/nv361-2025_gl_20251001.txt (sha256 22b2064d51785ee0, offset 865), in force: NV 361/2025 Sb. §§ 1-2 (o stanovení částek životního minima a existenčního minima), in force 2025-10-01 to 2026-09-30 (§ 4; repealed from 2026-10-01), Global law czechia-law@9c39c7de, e-Sbírka eli/cz/sb/2025/361; used by 151/2025 § 13 odst. 1 for January-September 2026: "c) 3 050 Kč u nezaopatřeného dítěte od 6 do 15 let věku,". Reviewed.Q. -/
theorem anchor_MQ_CzTax26_zmSdp2026_jan_sep_c6 : ∀ m : Fin 9, (CzTax26.zmSdp2026 (m.val + 1)).c6 = 3050 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/nv361-2025_gl_20251001.txt (sha256 22b2064d51785ee0, offset 923), in force: NV 361/2025 Sb. §§ 1-2 (o stanovení částek životního minima a existenčního minima), in force 2025-10-01 to 2026-09-30 (§ 4; repealed from 2026-10-01), Global law czechia-law@9c39c7de, e-Sbírka eli/cz/sb/2025/361; used by 151/2025 § 13 odst. 1 for January-September 2026: "d) 2 480 Kč u nezaopatřeného dítěte do 6 let věku.". Reviewed.Q. -/
theorem anchor_MQ_CzTax26_zmSdp2026_jan_sep_c0 : ∀ m : Fin 9, (CzTax26.zmSdp2026 (m.val + 1)).c0 = 2480 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zm152-2025_gl_20251001.txt (sha256 cae826e4ecec17a9, offset 82239), in force: zákon 152/2025 Sb. čl. XLVIII body 1-3 (new § 2, § 3 odst. 2-3 of 110/2006), in force from 2026-10-01 (čl. LXIII písm. h)) (Global law czechia-law, e-Sbírka eli/cz/sb/2025/152): "Částka životního minima jednotlivce činí měsíčně 5 500 Kč.". Reviewed.Q. -/
theorem anchor_MQ_CzTax26_zmSdp2026_oct_dec_single : ∀ m : Fin 3, (CzTax26.zmSdp2026 (m.val + 10)).single = 5500 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zm152-2025_gl_20251001.txt (sha256 cae826e4ecec17a9, offset 82462), in force: zákon 152/2025 Sb. čl. XLVIII body 1-3 (new § 2, § 3 odst. 2-3 of 110/2006), in force from 2026-10-01 (čl. LXIII písm. h)) (Global law czechia-law, e-Sbírka eli/cz/sb/2025/152): "Částka životního minima osoby, která je posuzována jako první v pořadí, činí měsíčně 5 000 Kč.". Reviewed.Q. -/
theorem anchor_MQ_CzTax26_zmSdp2026_oct_dec_first : ∀ m : Fin 3, (CzTax26.zmSdp2026 (m.val + 10)).first = 5000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zm152-2025_gl_20251001.txt (sha256 cae826e4ecec17a9, offset 82659), in force: zákon 152/2025 Sb. čl. XLVIII body 1-3 (new § 2, § 3 odst. 2-3 of 110/2006), in force from 2026-10-01 (čl. LXIII písm. h)) (Global law czechia-law, e-Sbírka eli/cz/sb/2025/152): "a) 3 750 Kč u osoby od 15 let věku, která není nezaopatřeným dítětem,". Reviewed.Q. -/
theorem anchor_MQ_CzTax26_zmSdp2026_oct_dec_adult : ∀ m : Fin 3, (CzTax26.zmSdp2026 (m.val + 10)).adult = 3750 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zm152-2025_gl_20251001.txt (sha256 cae826e4ecec17a9, offset 82730), in force: zákon 152/2025 Sb. čl. XLVIII body 1-3 (new § 2, § 3 odst. 2-3 of 110/2006), in force from 2026-10-01 (čl. LXIII písm. h)) (Global law czechia-law, e-Sbírka eli/cz/sb/2025/152): "b) 3 490 Kč u nezaopatřeného dítěte od 15 do 26 let věku,". Reviewed.Q. -/
theorem anchor_MQ_CzTax26_zmSdp2026_oct_dec_c15 : ∀ m : Fin 3, (CzTax26.zmSdp2026 (m.val + 10)).c15 = 3490 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zm152-2025_gl_20251001.txt (sha256 cae826e4ecec17a9, offset 82789), in force: zákon 152/2025 Sb. čl. XLVIII body 1-3 (new § 2, § 3 odst. 2-3 of 110/2006), in force from 2026-10-01 (čl. LXIII písm. h)) (Global law czechia-law, e-Sbírka eli/cz/sb/2025/152): "c) 3 050 Kč u nezaopatřeného dítěte od 6 do 15 let věku,". Reviewed.Q. -/
theorem anchor_MQ_CzTax26_zmSdp2026_oct_dec_c6 : ∀ m : Fin 3, (CzTax26.zmSdp2026 (m.val + 10)).c6 = 3050 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zm152-2025_gl_20251001.txt (sha256 cae826e4ecec17a9, offset 82847), in force: zákon 152/2025 Sb. čl. XLVIII body 1-3 (new § 2, § 3 odst. 2-3 of 110/2006), in force from 2026-10-01 (čl. LXIII písm. h)) (Global law czechia-law, e-Sbírka eli/cz/sb/2025/152): "d) 2 480 Kč u nezaopatřeného dítěte do 6 let věku.“.". Reviewed.Q. -/
theorem anchor_MQ_CzTax26_zmSdp2026_oct_dec_c0 : ∀ m : Fin 3, (CzTax26.zmSdp2026 (m.val + 10)).c0 = 2480 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zm152-2025_gl_20251001.txt (sha256 cae826e4ecec17a9, offset 44001), in force: zákon 152/2025 Sb. čl. XIV bod 1 písm. a), in force 2025-10-01 (June = month 6): "a) do 30. června 2026, je-li do 31. prosince 2025 některým z příjemců uvedených dávek nebo některou ze společně posuzovaných osob s těmito příjemci podána žádost o dávku státní sociální pomoci, nebo". Reviewed.Q. -/
theorem anchor_MQ_CzTax26_pridavekLastMonth2026 : CzTax26.pridavekLastMonth2026 = 6 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sdp151-2025_gl_20251001.txt (sha256 4f71f1d62d494543, offset 102710), in force: zákon 151/2025 Sb. § 91 odst. 1, in force 2025-10-01 (July = month 7): "vzniká nárok na dávku při splnění podmínek stanovených tímto zákonem nejdříve od 1. července 2026.". Reviewed.Q. -/
theorem anchor_MQ_CzTax26_sdpFirstMonthAfterPridavek2026 : CzTax26.sdpFirstMonthAfterPridavek2026 = 7 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sdel356-2025_gl_20250924.txt (sha256 ede5c5af68131607, offset 995), in force: Sdělení MPSV 356/2025 Sb. bod 1, minimální mzda pro rok 2026 (134,40 Kč = 13 440 haléřů): "hodinová minimální mzda činí 134,40 Kč". Reviewed.Q. -/
theorem anchor_MQ_CzTax26_minHourlyWage2026Hal : CzTax26.minHourlyWage2026Hal = 13440 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sdp151-2025_gl_20251001.txt (sha256 4f71f1d62d494543, offset 20445), in force: zákon 151/2025 Sb. § 14 odst. 1 písm. a), in force 2025-10-01, at the 2026 minimum hourly wage 134,40 Kč (sdělení 356/2025 Sb. bod 1): "a) v základním pracovněprávním vztahu, služebním poměru nebo jiném obdobném vztahu alespoň v rozsahu 30 hodin měsíčně,". Reviewed.Q. -/
theorem anchor_MQ_CzTax26_sdpActiveMonthlyPay2026 : CzTax26.sdpActiveMonthlyPay2026 = 30 * 13440 / 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/spd_gl_20260101.txt (sha256 6253519441eb61cf, offset 332326), in force: Global law czechia-law@e264a93 (e-Sbírka consolidated zákon 353/2003 Sb. o spotřebních daních, version from 1.1.2026; saved by A11 as cz/law/spd_gl_20260101.txt): § 104 (1) cigarettes 30 % of the price + 2,39 Kč a stick, at least 4,66 Kč a stick in total (the tax is rounded up to whole Kč, daňový řád § 146, not part of this text): "| cigarety | | 30 % | 2,39 Kč/kus | celkem nejméně však 4,66 Kč/kus |". Reviewed. -/
theorem anchor_CzGlobal_Y2026_Consumption_cigaretteDue2026_a21 : CzGlobal.Y2026.Consumption.cigaretteDue2026 { good := .cigarettes, amount := 200, quantity := 20000 } = (20 * 239 + 200 * 30 + 99) / 100 ∧ CzGlobal.Y2026.Consumption.cigaretteDue2026 { good := .cigarettes, amount := 150, quantity := 20000 } = max ((20 * 239 + 150 * 30 + 99) / 100) ((20 * 466 + 99) / 100) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/spd_gl_20260101.txt (sha256 6253519441eb61cf, offset 275196), in force: Global law czechia-law@e264a93 (e-Sbírka consolidated zákon 353/2003 Sb. o spotřebních daních, version from 1.1.2026; saved by A11 as cz/law/spd_gl_20260101.txt): § 70 (1) spirits 41 050 Kč per hl of ethanol (§ 68: quantities below 0,005 hl rounded to 3 decimals; tax rounded up to whole Kč): "| 2207 | líh obsažený ve výrobcích uvedených pod kódem nomenklatury 2207 | 41 050 Kč/hl etanolu |". Reviewed. -/
theorem anchor_CzGlobal_Y2026_Consumption_spiritsCharges_a21 : ((CzGlobal.Y2026.Consumption.spiritsCharges { id := "", year := 2026, household := default, raw := Lean.Json.null, consumption := [{ good := .spirits, amount := 0, quantity := 10000, abvBp := 4000 }] }).map (·.due)) = [(10 * 40 * 41050 + 9999) / 10000] ∧ ((CzGlobal.Y2026.Consumption.spiritsCharges { id := "", year := 2026, household := default, raw := Lean.Json.null, consumption := [{ good := .spirits, amount := 0, quantity := 700, abvBp := 4000 }] }).map (·.due)) = [(3 * 41050 + 999) / 1000] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/spd_gl_20260101.txt (sha256 6253519441eb61cf, offset 332396), in force: zákon 353/2003 Sb. § 104 (1) as in force from 1.1.2026 (zákon 349/2023 Sb.; e-Sbírka via Global law czechia-law@e264a93; the 2026-01-01 commit changes 2,65 -> 2,78 Kč/kus, 3 470 -> 3 650 and 623 -> 654 Kč/kg): doutníky, cigarillos 2,78 Kč/kus (per thousandth of a piece 278/100000), tabák ke kouření 3 650 Kč/kg and tabák do vodní dýmky 654 Kč/kg (per gram 3650/1000, 654/1000): "| doutníky, cigarillos | | | 2,78 Kč/kus | | | tabák ke kouření | základní sazba | | 3 650 Kč/kg | | | snížená sazba pro tabák do vodní dýmky | | 654 Kč/kg". Reviewed.Q4. -/
theorem anchor_CzGlobal_Y2026_Consumption_tobaccoOtherRate2026_mq4 : CzGlobal.Y2026.Consumption.tobaccoOtherRate2026? "cigar" = some (278, 100 * 1000) ∧ CzGlobal.Y2026.Consumption.tobaccoOtherRate2026? "cigarillo" = some (278, 100 * 1000) ∧ CzGlobal.Y2026.Consumption.tobaccoOtherRate2026? "smokingTobacco" = some (3650, 1000) ∧ CzGlobal.Y2026.Consumption.tobaccoOtherRate2026? "waterPipeTobacco" = some (654, 1000) ∧ CzGlobal.Y2026.Consumption.tobaccoOtherDue2026 "cigar" 10000 = (10 * 278 + 99) / 100 ∧ CzGlobal.Y2026.Consumption.tobaccoOtherDue2026 "smokingTobacco" 1000 = 3650 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/spd_gl_20260101.txt (sha256 6253519441eb61cf, offset 366414), in force: zákon 353/2003 Sb. § 130c (1) as in force from 1.1.2026 (zákon 349/2023 Sb.; 3,97 -> 4,57 Kč/g in the czechia-law 2026-01-01 commit), base § 130b (1) grams of filling: heatedTobacco 457/100 Kč per gram: "(1) Sazba daně ze zahřívaných tabákových výrobků se stanoví ve výši 4,57 Kč/g.". Reviewed.Q4. -/
theorem anchor_CzGlobal_Y2026_Consumption_tobaccoOtherRate2026_heated_mq4 : CzGlobal.Y2026.Consumption.tobaccoOtherRate2026? "heatedTobacco" = some (457, 100) ∧ CzGlobal.Y2026.Consumption.tobaccoOtherDue2026 "heatedTobacco" 6 = (6 * 457 + 99) / 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cz_zdp_586-1992_v2026-08-01_esbirka_p2_20261128.txt (sha256 e6c993d637f54fec, offset 50661), in force: zákon č. 586/1992 Sb., o daních z příjmů, znění od 1. 8. 2026 (e-Sbírka fragmenty page 2, decompressed by A24 from exchange/law/CZ + ARCHIVE_INDEX): § 36 odst. 1 písm. c): 35 % on the income of a) and b) for recipients not resident in an EU / EEA state or a state with an implemented treaty or information-exchange agreement (dividends, interest, royalties): "[§ 36 odst. 1 písm. c) zákona České národní rady č. 586/1992 Sb., o daních z příjmů] c) 35 % z příjmů uvedených v písmenech a) a b), a to pro poplatníky, kteří nejsou daňovými rezidenty [§ 36 odst. 1 písm. c) bod 1 zákona České národní rady č. 586/1992 Sb., o daních z příjmů] 1. jiného členského státu Evropské unie nebo dalšího státu tvořícího Evropský hospodářský prostor, nebo [§ 36 odst. 1 písm.". Reviewed. -/
theorem anchor_CzGlobal_Corporate_p10czSw_a24 : (CzGlobal.Corporate.p10czSw.rules.take 3).map (·.rule.rateBp) = [35 * 100, 35 * 100, 35 * 100] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cz_zdp_586-1992_v2026-08-01_esbirka_p2_20261128.txt (sha256 e6c993d637f54fec, offset 50661), in force: zákon č. 586/1992 Sb., o daních z příjmů, znění od 1. 8. 2026 (e-Sbírka fragmenty page 2, decompressed by A24 from exchange/law/CZ + ARCHIVE_INDEX): § 36 odst. 1 písm. c): 35 % on the income of a) and b) for recipients not resident in an EU / EEA state or a state with an implemented treaty or information-exchange agreement (services): "[§ 36 odst. 1 písm. c) zákona České národní rady č. 586/1992 Sb., o daních z příjmů] c) 35 % z příjmů uvedených v písmenech a) a b), a to pro poplatníky, kteří nejsou daňovými rezidenty [§ 36 odst. 1 písm. c) bod 1 zákona České národní rady č. 586/1992 Sb., o daních z příjmů] 1. jiného členského státu Evropské unie nebo dalšího státu tvořícího Evropský hospodářský prostor, nebo [§ 36 odst. 1 písm.". Reviewed. -/
theorem anchor_CzGlobal_Corporate_p10czSw2_a24 : (CzGlobal.Corporate.p10czSw2.rules.take 1).map (·.rule.rateBp) = [35 * 100] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cz_zdp_586-1992_v2026-01-01_esbirka_p2_20261126.txt (sha256 9fac29e3bfbd3193, offset 60419), in force: Zákon č. 586/1992 Sb., znění k 1. 1. 2026 (e-Sbírka fragmenty strana 2, fetched 26.11.2026; copied by A25 from exchange/law/CZ + ARCHIVE_INDEX), § 35c odst. 1: 15 204 Kč na jedno dítě, 22 320 Kč na druhé, 27 840 Kč na třetí a každé další; odst. 6 b): a dependent child at most until 26 (one claimant: three children 15 204 + 22 320 + 27 840; a child of 30 listed first takes no place): "(1) Poplatník uvedený v § 2 má nárok na daňové zvýhodnění na vyživované dítě žijící s ním ve společně hospodařící domácnosti na území členského státu Evropské unie nebo státu tvořícího Evropský hospodářský prostor (dále jen „daňové zvýhodnění“) ve výši 15 204 Kč ročně na jedno dítě, 22 320 Kč ročně na druhé dítě a 27 840 Kč ročně na třetí a každé další dítě". Reviewed. -/
theorem anchor_CzTax26_childCreditsFor_a25 : CzTax26.childCreditsFor { year := 2026, adults := [default], children := [{ age := 5 }, { age := 7 }, { age := 9 }] } 0 = 15204 + 22320 + 27840 ∧ CzTax26.childCreditsFor { year := 2026, adults := [default], children := [{ age := 30 }, { age := 5 }, { age := 7 }] } 0 = 15204 + 22320 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/nv361-2025_gl_20251001.txt (sha256 22b2064d51785ee0, offset 457), in force: NV 361/2025 Sb. § 1, in force 2025-10-01 (applies throughout 2026 until 2026-09-30): "Částka životního minima jednotlivce činí měsíčně 4 860 Kč." -- text 4860 x 1 = 4860. Reviewed. -/
theorem anchor_CzTax26_zmSingle : CzTax26.zmSingle = 4860 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/nv361-2025_gl_20251001.txt (sha256 22b2064d51785ee0, offset 524), in force: NV 361/2025 Sb. § 2 odst. 1, in force 2025-10-01: "(1) Částka životního minima osoby, která je posuzována jako první v pořadí, činí měsíčně 4 470 Kč." -- text 4470 x 1 = 4470. Reviewed. -/
theorem anchor_CzTax26_zmFirst : CzTax26.zmFirst = 4470 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/nv361-2025_gl_20251001.txt (sha256 22b2064d51785ee0, offset 723), in force: NV 361/2025 Sb. § 2 odst. 2 písm. a), in force 2025-10-01: "a) 4 040 Kč u osoby od 15 let věku, která není nezaopatřeným dítětem," -- text 4040 x 1 = 4040. Reviewed. -/
theorem anchor_CzTax26_zmAdult : CzTax26.zmAdult = 4040 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dpsz427_gl_20260801.txt (sha256 6194c0baf42682fe, offset 16451), in force: zákon 427/2011 Sb. § 14 odst. 2 písm. b), unchanged by 176/2025 and 324/2025 (in force 2026-01-01); ZDP § 15 odst. 6 refers to this amount: "b) 1 700 a více Kč, činí výše měsíčního státního příspěvku částku 340 Kč." -- text 1700 x 1 = 1700. Reviewed. -/
theorem anchor_CzTax26_dpsMonthlyFloor : CzTax26.dpsMonthlyFloor = 1700 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zssp117_gl_20250701.txt (sha256 4090b0af322b7a4f, offset 39590), in force: zákon 117/1995 Sb. § 17 (version to 2025-09-30), applied in 2026 by zákon 152/2025 Sb. čl. XIV bod 1 (transitional payment in the same amount until 2026-06-30); model stores 3,40 x 100: "Nárok na přídavek na dítě má nezaopatřené dítě, jestliže rozhodný příjem v rodině nepřevyšuje součin částky životního minima rodiny a koeficientu 3,40.". Reviewed. -/
theorem anchor_pridavekCoefPct : CzTax26.pridavekCoefPct = 340 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zdp_gl_20260101.txt (sha256 c3e0eaac5ffea8cc, offset 36515), in force: ZDP § 4 odst. 3 version in force 2026-01-01 (cap on § 4 odst. 1 písm. zk) crypto-asset exemption; model applies the cap only for years other than 2026): "přesahuje 40 000 000 Kč ve zdaňovacím období" -- text 40000000 x 1 = 40000000. Reviewed. -/
theorem anchor_CzTax26_shareExemptCap : CzTax26.shareExemptCap = 40000000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zpvzp_gl_20260101.txt (sha256 095e0cb332ba2471, offset 8476), in force: ZPVZP 592/1992 Sb. § 3a odst. 2, version in force 2026-01-01; průměrná mzda 2026 = 46 278 x 1,0581 rounded up = 48 967 Kč (NV 365/2025 Sb.): "Minimálním vyměřovacím základem se rozumí dvanáctinásobek 50 % průměrné mzdy". Reviewed. -/
theorem anchor_O7_CzTax26_seHealthMinAnnualY_2026 : CzTax26.seHealthMinAnnualY 2026 = 12 * (50 * ((46278 * 10581 + 9999) / 10000)) / 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zdp_gl_20260101.txt (sha256 c3e0eaac5ffea8cc, offset 34441), in force: ZDP 586/1992 Sb. § 4 odst. 1 písm. zj), version in force 2026-01-01: "pokud jejich úhrn u poplatníka nepřesáhne ve zdaňovacím období částku 100 000 Kč; osvobození se nevztahuje na příjmy z kapitálového majetku a na příjmy z úplatného převodu kryptoaktiva" -- text 100000 x 1 = 100000. Reviewed. -/
theorem anchor_CzGlobal_Y2026_Capital_cryptoProceedsCap : CzGlobal.Y2026.Capital.cryptoProceedsCap = 100000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zdp_gl_20260101.txt (sha256 c3e0eaac5ffea8cc, offset 34760), in force: ZDP § 4 odst. 1 písm. zk), version in force 2026-01-01 (exempt when held more than 3 years = from month 37): "zk) příjem z úplatného převodu kryptoaktiva, přesáhne-li doba mezi nabytím a úplatným převodem tohoto kryptoaktiva při jeho úplatném převodu dobu 3 let". Reviewed. -/
theorem anchor_O7_CzGlobal_Y2026_Capital_crypto26 : CzGlobal.Y2026.Capital.crypto26.gainRule.exemptAfterMonths = 3 * 12 + 1 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zdp_gl_20260101.txt (sha256 c3e0eaac5ffea8cc, offset 27751), in force: ZDP § 4 odst. 1 písm. u), version in force 2026-01-01 (more than 3 years = from month 37): "přesáhne-li doba mezi nabytím a úplatným převodem tohoto cenného papíru při jeho úplatném převodu dobu 3 let". Reviewed. -/
theorem anchor_O7_CzGlobal_Capital_p10czSec : CzGlobal.Capital.p10czSec.gainRule.exemptAfterMonths = 3 * 12 + 1 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zdp_gl_20260101.txt (sha256 c3e0eaac5ffea8cc, offset 14522), in force: ZDP § 4 odst. 1 písm. b), version in force 2026-01-01 (more than 10 years = from month 121): "neosvobozený podle písmene a), přesáhne-li doba mezi nabytím vlastnického práva k těmto nemovitým věcem a jejich prodejem nebo vypořádáním spoluvlastnictví k nim dobu 10 let". Reviewed. -/
theorem anchor_O7_CzGlobal_Capital_p10czRe : CzGlobal.Capital.p10czRe.gainRule.exemptAfterMonths = 10 * 12 + 1 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zdp_gl_20260101.txt (sha256 c3e0eaac5ffea8cc, offset 23649), in force: ZDP § 4 odst. 1 písm. q)/r), version in force 2026-01-01 (more than 5 years = from month 61): "příjem z úplatného převodu podílu v obchodní korporaci s výjimkou příjmu z úplatného převodu cenného papíru, přesahuje-li doba mezi jeho nabytím a úplatným převodem dobu 5 let". Reviewed. -/
theorem anchor_O7_CzGlobal_Capital_p10czShare : CzGlobal.Capital.p10czShare.gainRule.exemptAfterMonths = 5 * 12 + 1 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zpsz_gl_20260101.txt (sha256 70b010c7c35c4dbd, offset 54993), in force: ZPSZ 589/1992 Sb. § 14 odst. 5, version in force 2026-01-01: "35 % průměrné mzdy v roce 2025 a 40 % průměrné mzdy od roku 2026" -- text 40 x 1 = 40. Reviewed. -/
theorem anchor_CzGlobal_Y2026_SelfSocial_minBaseMainPct2026 : CzGlobal.Y2026.SelfSocial.minBaseMainPct2026 = 40 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zpsz_gl_20260101.txt (sha256 70b010c7c35c4dbd, offset 15286), in force: ZPSZ 589/1992 Sb. § 5b odst. 1, version in force 2026-01-01 (number check by theorem: the text '2024 55 %' joins two numbers for the number scanner): "před rokem 2024 a od roku 2024 55 % daňového základu". Reviewed. -/
theorem anchor_O7_CzGlobal_Y2026_SelfSocial_taxBaseSharePct : CzGlobal.Y2026.SelfSocial.taxBaseSharePct = 55 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zak360-2025_esbirka_p0.txt (sha256 97881690a28a20eb, offset 61850), in force: zákon 360/2025 Sb. (amending ZDP § 34a), účinnost 2026-01-01; § 34a odst. 1 písm. a) '150 % části výdajů vynaložených v období na výzkum a vývoj': "Limit pro použití zvýšené sazby odpočtu podle odstavce 1 písm. a) činí 50 000 000 Kč.". Reviewed. -/
theorem anchor_O7_CzGlobal_CxeConcepts_params26_rd : (CzGlobal.CxeConcepts.params26.rd.map (·.extra)) = some [(50000000, 150 * 100), ((-1), 100 * 100)] := by decide
