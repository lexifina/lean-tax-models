import EeGlobal.Capital
import EeGlobal.Consumption
import EeGlobal.Corporate
import EeGlobal.Other
import EeGlobal.Social
import EeGlobal.Y2026.Consumption

/-!
# EeGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x100, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/rt_kms_130062026129.txt (sha256 604d8584dde6dd22, offset 71127), in force: Käibemaksuseadus § 15 (1), (1^1), (2), Riigi Teataja redaktsioon RT I 30.06.2026, 129 (kehtiv 1.10.2026-31.12.2026); 24 % since 1.7.2025: "§15(1) Käibemaksumäär on 24 protsenti maksustatavast väärtusest, välja arvatud käesoleva paragrahvi lõigetes 1^1–4 sätestatud juhtudel. [RT I 2025-01-02 2 102012025002 2025-07-01] §15(1^1) Käibemaksumäär on 13 protsenti majutuse või majutuse koos hommikusöögiga maksustatavast väärtusest, välja arvatud selle teenusega kaasneva kauba või teenuse puhul. [RT I 2023-07-01 2 101072023002 2025-01-01] §15". Reviewed. -/
theorem anchor_EeGlobal_Consumption_vat : EeGlobal.Consumption.vat.standard = 24 * 100 ∧ EeGlobal.Consumption.vat.reduced = 13 * 100 ∧ EeGlobal.Consumption.vat.reduced2 = 9 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/rt_atkeas_112072025003.txt (sha256 cc33e8939f7274a4, offset 178284), in force: ATKEAS terviktekst RT I 112072025003, kehtiv 2026-01-01..2026-04-30 (§ 46 unchanged in 129042026012 from 1.5.2026), § 46 (1) beer 15,40 EUR per hl and % vol, (4) wine above 6 % vol 179,27 EUR per hl, (6) other alcohol 22,81 EUR per hl and % vol, as worded by RT I 2025-01-02 1 from 1.1.2026; model in EUR per litre (of pure alcohol): "Õlle aktsiisimäär on 15,40 eurot õlle etanoolisisalduse ühe mahuprotsendi kohta hektoliitris. RT I 2025-01-02 1 102012025001 2026-01-01 1 1 ) Väikeõlletootja toodetud õlle aktsiisimäär on 50 protsenti käesoleva paragrahvi lõikes 1 nimetatud määrast, kui aktsiisimäära kohaldamisele eelnenud kalendriaastal toodeti õlut kuni 15 000 (kaasa arvatud) hektoliitrit. Õlletootmise alustamisel kohaldatakse s". Reviewed. -/
theorem anchor_EeGlobal_Y2026_Consumption_excise : ((EeGlobal.Y2026.Consumption.excise.rateFor .beer).map fun r => decide (r.perUnitNum * 100 = 1540 * r.perUnitDen) && r.onPureAlcohol) = some true ∧ ((EeGlobal.Y2026.Consumption.excise.rateFor .wine).map fun r => decide (r.perUnitNum * 10000 = 17927 * r.perUnitDen) && !r.onPureAlcohol) = some true ∧ ((EeGlobal.Y2026.Consumption.excise.rateFor .spirits).map fun r => decide (r.perUnitNum * 100 = 2281 * r.perUnitDen) && r.onPureAlcohol) = some true := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/rt_tums_118122025017.txt (sha256 f72f24b9a262d6e3, offset 17156), in force: TuMS terviktekst RT I 118122025017, kehtiv 2026-01-01..2026-04-24, § 4 (1) as worded by RT I, 30.06.2023, 107 (in force 01.01.2025): 22 %: "(1) Tulumaksu määr, välja arvatud lõigetes 2 ja 5 ning § 43 lõikes 4 nimetatud juhtudel, on 22%.". Reviewed. -/
theorem anchor_EeGlobal_Capital_p6cgSecTax : EeGlobal.Capital.p6cgSecTax 1000000 = 22 * 1000000 / 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/rt_tums_118122025017.txt (sha256 f72f24b9a262d6e3, offset 17156), in force: TuMS terviktekst RT I 118122025017, kehtiv 2026-01-01..2026-04-24, § 4 (1) as worded by RT I, 30.06.2023, 107 (in force 01.01.2025): 22 %: "(1) Tulumaksu määr, välja arvatud lõigetes 2 ja 5 ning § 43 lõikes 4 nimetatud juhtudel, on 22%.". Reviewed. -/
theorem anchor_EeGlobal_Capital_p6cgReTax : EeGlobal.Capital.p6cgReTax 1000000 = 22 * 1000000 / 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/rt_tums_118122025017.txt (sha256 f72f24b9a262d6e3, offset 17326), in force: TuMS terviktekst RT I 118122025017, kehtiv 2026-01-01..2026-04-24, § 4 (1) as worded by RT I, 30.06.2023, 107 (in force 01.01.2025), § 4 (1¹): the taxable amount is divided by 0,78 (points 78 and 7 800): "Paragrahvi 1 lõigetes 2, 3, 4 ja 6‒8 nimetatud maksuobjekti puhul jagatakse maksustatav summa enne maksumääraga korrutamist arvuga 0,78". Reviewed. -/
theorem anchor_EeGlobal_Corporate_grossedBase : EeGlobal.Corporate.grossedBase 78 = 100 ∧ EeGlobal.Corporate.grossedBase 7800 = 7800 * 100 / 78 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/rt_tums_118122025017.txt (sha256 f72f24b9a262d6e3, offset 17156), in force: TuMS terviktekst RT I 118122025017, kehtiv 2026-01-01..2026-04-24, § 4 (1) as worded by RT I, 30.06.2023, 107 (in force 01.01.2025) and § 4 (1¹): 22 % of the amount divided by 0,78 (a distribution of 78 000 bears 22 000): "(1) Tulumaksu määr, välja arvatud lõigetes 2 ja 5 ning § 43 lõikes 4 nimetatud juhtudel, on 22%. [ RT I, 30.06.2023, 107 - jõust. 01.01.2025] balance history link (1 1 ) Paragrahvi 1 lõigetes 2, 3, 4 ja 6‒8 nimetatud maksuobjekti puhul jagatakse maksustatav summa enne maksumääraga korrutamist arvuga 0,78". Reviewed. -/
theorem anchor_EeGlobal_Corporate_citOnDistribution : EeGlobal.Corporate.citOnDistribution 78000 = 22 * (78000 * 100 / 78) / 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/rt_res2026_118122025022.txt (sha256 f7d5410cb5c1bcd3, offset 3560), in force: 2026. aasta riigieelarve seadus (RT I 118122025022) § 2 (6): sotsiaalmaksu kuumäär 886 eurot for 2026: "§2(6) Sotsiaalmaksuseaduse § 2^1 alusel kehtestatav sotsiaalmaksu maksmise aluseks olev kuumäär on 886 eurot.". Reviewed. -/
theorem anchor_EeGlobal_Social_kuumaarMonthly : EeGlobal.Social.kuumaarMonthly 2026 = 886 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ee_msms_para-014_gl_20261212.md (sha256 4f5a547d52795103, offset 46), in force: Mootorsõidukimaksu seadus § 14 (1) (Riigi Teataja terviktekst in force from 1.1.2026, § 14 unchanged since 1.1.2025; Global law estonia-law@35709bb, law/ee_msms_para-014_gl_20261212.md + ARCHIVE_INDEX): 0,92 from 5 years ... 0,18 from 14, 0,1 from 15, 0 from 20: "(1) M1-kategooria ja N1-kategooria mootorsõiduki maksumäär korrutatakse mootorsõiduki vanusest sõltuva kordajaga, mis on: - 1) 0,92, kui mootorsõiduki esmase registreerimise kuupäevast on maksustamisperioodi alguse kuupäevaks möödunud vähemalt 5 aastat; - 2) 0,84, kui mootorsõiduki esmase registreerimise kuupäevast on maksustamisperioodi alguse kuupäevaks möödunud vähemalt 6 aastat; - 3) 0,75, kui". Reviewed. -/
theorem anchor_EeGlobal_Other_mvtAge_a22 : EeGlobal.Other.mvtAge = [(5, 92 * 100), (6, 84 * 100), (7, 75 * 100), (8, 67 * 100), (9, 59 * 100), (10, 51 * 100), (11, 43 * 100), (12, 35 * 100), (13, 26 * 100), (14, 18 * 100), (15, 10 * 100), (20, 0)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/rt_sms_121112026038.txt (sha256 6eb66a65d84a6b67, offset 34154), in force: Sotsiaalmaksuseadus § 7 (1), RT I 21.11.2026, 38 (same wording throughout 2026): "Sotsiaalmaksu määr on 33 protsenti maksustatavalt summalt.". Reviewed. -/
theorem anchor_EeGlobal_Social_c0_o7 : EeGlobal.Social.c0.sched = TaxKernel.Schedule.flat (33 * 100) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/rt_reg_124092024004.txt (sha256 773fb2d4d65fb767, offset 748), in force: VV määrus RT I 24.09.2024, 4 (TKindlS § 41 (4)) § 1 (2), in force 1.1.2025, rates for 2025-2028: employer 0,8 %: "Tööandja töötuskindlustusmakse määr aastatel 2025–2028 on 0,8 protsenti". Reviewed. -/
theorem anchor_EeGlobal_Social_c1_o7 : EeGlobal.Social.c1.sched = TaxKernel.Schedule.flat 80 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/rt_atkeas_129042026012.txt (sha256 4edca187054fc558, offset 220228), in force: ATKEAS § 56 (1), (1^1) as amended by RT I 02.01.2025, 1, in force from 1.1.2026 (redaktsioon RT I 29.04.2026, 12): "Fikseeritud määr on 123,50 eurot ja proportsionaalne määr 30 protsenti sigarettide maksimaalsest jaehinnast. RT I 2025-01-02 1 102012025001 2026-01-01 1 1 ) Sigarettidelt makstakse aktsiisi käesoleva paragrahvi lõikes 1 sätestatud määra alusel, kuid mitte vähem kui 209,95 eurot 1000 sigareti kohta.". Reviewed. -/
theorem anchor_EeGlobal_Y2026_cig26_o7 : EeGlobal.Y2026.Consumption.cig26.perUnitNum = 12350 ∧ EeGlobal.Y2026.Consumption.cig26.minNum = 20995 ∧ EeGlobal.Y2026.Consumption.cig26.perUnitDen = 100000 ∧ EeGlobal.Y2026.Consumption.cig26.minDen = 100000 ∧ EeGlobal.Y2026.Consumption.cig26.adValoremBp = 30 * 100 := by decide
