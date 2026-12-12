import DeGlobal.Basic
import DeGlobal.Consumption
import DeGlobal.Corporate
import DeGlobal.Other
import DeGlobal.Social
import DeGlobal.Y2026.Consumption
import DeGlobal.Y2026.Pit.Assess
import DeGlobal.Y2026.Pit.Params
import DeGlobal.Y2026.Pit.Tariff
import DeGlobal.Y2026.Pit.Years
import DeGlobal.Y2026.PitLine
import DeGlobal.Y2026.Social

/-!
# DeGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/estg___32a_20261211.txt (sha256 983132f7b60fd7c9, offset 246), in force: EStG § 32a (1) Satz 2, ab VZ 2026 (gesetze-im-internet.de, fetched 2026-12-11): "Sie beträgt ab dem Veranlagungszeitraum 2026 vorbehaltlich der §§ 32b, 32d, 34, 34a, 34b und 34c jeweils in Euro für zu versteuernde Einkommen 1. bis 12 348 Euro (Grundfreibetrag): 0; 2. von 12 349 Euro bis 17 799 Euro: (914,51 • y + 1 400) • y; 3. von 17 800 Euro bis 69 878 Euro: (173,10 • z + 2 397) • z + 1 034,87; 4. von 69 879 Euro bis 277 825 Euro: 0,42 • x – 11 135,63; 5. von 277 826 Euro an". Reviewed. -/
theorem anchor_DeTax26_t2026 : DeTax26.t2026.gfb = 12348 ∧ DeTax26.t2026.e2 = 17799 ∧ DeTax26.t2026.e3 = 69878 ∧ DeTax26.t2026.e4 = 277826 - 1 ∧ DeTax26.t2026.a2 = 91451 ∧ DeTax26.t2026.b2 = 1400 ∧ DeTax26.t2026.a3 = 17310 ∧ DeTax26.t2026.b3 = 2397 ∧ DeTax26.t2026.c3 = 103487 ∧ DeTax26.t2026.r4 = 42 ∧ DeTax26.t2026.c4 = 1113563 ∧ DeTax26.t2026.r5 = 45 ∧ DeTax26.t2026.c5 = 1947038 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/estg___32_20261211.txt (sha256 504cf7ef9651ad11, offset 4978), in force: EStG § 32 (6) Satz 1, VZ 2026 (gesetze-im-internet.de, fetched 2026-12-11): "für jedes zu berücksichtigende Kind des Steuerpflichtigen ein Freibetrag von 3 414 Euro für das sächliche Existenzminimum des Kindes (Kinderfreibetrag) sowie ein Freibetrag von 1 464 Euro für den Betreuungs- und Erziehungs- oder Ausbildungsbedarf des Kindes". Reviewed. -/
theorem anchor_DeTax26_y2026_kinderfreibetrag : DeTax26.y2026.kinderfreibetrag = 3414 ∧ DeTax26.y2026.bea = 1464 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/estg___66_20261211.txt (sha256 1a17bf99b7f61066, offset 146), in force: EStG § 66 (1), in force 2026 (gesetze-im-internet.de, fetched 2026-12-11): "(1) Das Kindergeld beträgt monatlich für jedes Kind 259 Euro.". Reviewed. -/
theorem anchor_DeTax26_y2026_kindergeld : DeTax26.y2026.kindergeldMonat = 259 ∧ DeTax26.y2026.kgRank 1 = 259 ∧ DeTax26.y2026.kgRank 4 = 259 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/solzg_1995___3_20261211.txt (sha256 0eee98ea38668f34, offset 3534), in force: SolZG 1995 § 3 (3), VZ 2026 (gesetze-im-internet.de, fetched 2026-12-11): "1. in den Fällen des § 32a Absatz 5 und 6 des Einkommensteuergesetzes 40 700 Euro, 2. in anderen Fällen 20 350 Euro". Reviewed. -/
theorem anchor_DeTax26_soliFreigrenze2026 : DeTax26.soliFreigrenze2026 true = 40700 ∧ DeTax26.soliFreigrenze2026 false = 20350 ∧ DeTax26.y2026.soliFreigrenze true = 40700 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/svbezgrv_2026_20261211.txt (sha256 f0067410fd612cb0, offset 1595), in force: Sozialversicherungs-Rechengrößenverordnung 2026 §§ 1, 2 (2), 4 (1) (gesetze-im-internet.de, fetched 2026-12-11): "§ 1 Bezugsgröße in der Sozialversicherung Die Bezugsgröße nach § 18 des Vierten Buches Sozialgesetzbuch für das Jahr 2026 beträgt 47 460 Euro. Umgerechnet auf den Monat ergeben sich 3 955 Euro. Nichtamtliches Inhaltsverzeichnis § 2 Jahresarbeitsentgeltgrenzen in der Krankenversicherung (1) Die Jahresarbeitsentgeltgrenze nach § 6 Absatz 6 des Fünften Buches Sozialgesetzbuch wird für das Jahr 2026 a". Reviewed. -/
theorem anchor_DeTax26_y2026_svbezgr : DeTax26.y2026.bezugsgroesseMonat = 3955 ∧ DeTax26.y2026.bbgKV = 69750 ∧ DeTax26.y2026.bbgRV = 101400 ∧ DeTax26.y2026.hb10_3 = (2470 * 124800 + 9999) / 10000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sgb_5___241_20261211.txt (sha256 be9ebe2cc5389564, offset 244), in force: SGB V § 241 (employee half: § 249 (1)), in force 2026 (gesetze-im-internet.de, fetched 2026-12-11): "Der allgemeine Beitragssatz beträgt 14,6 Prozent der beitragspflichtigen Einnahmen der Mit". Reviewed. -/
theorem anchor_DeTax26_P_kvEmployeeBp : DeTax26.P.kvEmployeeBp * 2 = 1460 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sgb_3___341_20261211.txt (sha256 696e105bba254f85, offset 344), in force: SGB III § 341 (2) (employee half: § 346 (1)), in force 2026 (gesetze-im-internet.de, fetched 2026-12-11): "(2) Der Beitragssatz beträgt 2,6 Prozent". Reviewed. -/
theorem anchor_DeTax26_P_avEmployeeBp : DeTax26.P.avEmployeeBp * 2 = 260 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/kstg_1977___23_20261211.txt (sha256 cb67bbcb5e35b59f, offset 120), in force: KStG § 23 (1) Nr. 1 (VZ bis 2027: 15 %), gesetze-im-internet.de, fetched 2026-12-11: "(1) Die Körperschaftsteuer beträgt für 1. Veranlagungszeiträume bis 2027 15 Prozent,". Reviewed. -/
theorem anchor_DeGlobal_kst : DeGlobal.kst.sched = TaxKernel.Schedule.flat 1500 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ustg_1980___12_20261211.txt (sha256 d602b3cb79dd2258, offset 115), in force: UStG § 12 (1), (2), in force 2026 (gesetze-im-internet.de, fetched 2026-12-11): "(1) Die Steuer beträgt für jeden steuerpflichtigen Umsatz 19 Prozent der Bemessungsgrundlage (§§ 10, 11, 25 Abs. 3 und § 25a Abs. 3 und 4). (2) Die Steuer ermäßigt sich auf sieben Prozent". Reviewed. -/
theorem anchor_DeGlobal_ust : DeGlobal.ust.standard = 1900 ∧ DeGlobal.ust.reduced = 700 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/estg___33b_20261211.txt (sha256 869401c1fd7e7066, offset 954), in force: EStG § 33b Abs. 3 Sätze 2-3, gesetze-im-internet.de text fetched 2026-12-11 (in force for 2026): "2 Als Pauschbetrag werden gewährt bei einem Grad der Behinderung von mindestens: 20 384 Euro, 30 620 Euro, 40 860 Euro, 50 1 140 Euro, 60 1 440 Euro, 70 1 780 Euro, 80 2 120 Euro, 90 2 460 Euro, 100 2 840 Euro. 3 Menschen, die hilflos im Sinne des Satzes 4 sind, Blinde und Taubblinde erhalten einen Pauschbetrag von 7 400 Euro". Reviewed. -/
theorem anchor_DeTax26_behindertenPauschbetrag33b : DeTax26.behindertenPauschbetrag33b 20 = 384 ∧ DeTax26.behindertenPauschbetrag33b 30 = 620 ∧ DeTax26.behindertenPauschbetrag33b 40 = 860 ∧ DeTax26.behindertenPauschbetrag33b 50 = 1140 ∧ DeTax26.behindertenPauschbetrag33b 60 = 1440 ∧ DeTax26.behindertenPauschbetrag33b 70 = 1780 ∧ DeTax26.behindertenPauschbetrag33b 80 = 2120 ∧ DeTax26.behindertenPauschbetrag33b 90 = 2460 ∧ DeTax26.behindertenPauschbetrag33b 100 = 2840 ∧ DeTax26.behindertenPauschbetrag33b 35 = 620 ∧ DeTax26.behindertenPauschbetrag33b 0 true = 7400 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/estg___19_20261211.txt (sha256 ab54b01fcd70217b, offset 5595), in force: EStG § 19 Abs. 2 Satz 3, table, gesetze-im-internet.de text fetched 2026-12-11 (in force for 2026): "Jahr des Versorgungsbeginns Versorgungsfreibetrag Zuschlag zum Versorgungsfreibetrag in Euro in % der Versorgungsbezüge Höchstbetrag in Euro bis 2005 40,0 3 000 900 ab 2006 38,4 2 880 864 2007 36,8 2 760 828 2008 35,2 2 640 792 2009 33,6 2 520 756 2010 32,0 2 400 720 2011 30,4 2 280 684 2012 28,8 2 160 648 2013 27,2 2 040 612 2014 25,6 1 920 576 2015 24,0 1 800 540 2016 22,4 1 680 504 2017 20,8 1 ". Reviewed. -/
theorem anchor_DeTax26_vfbRow : DeTax26.vfbRow 2005 = (400, 3000, 900) ∧ DeTax26.vfbRow 2006 = (384, 2880, 864) ∧ DeTax26.vfbRow 2020 = (160, 1200, 360) ∧ DeTax26.vfbRow 2021 = (152, 1140, 342) ∧ DeTax26.vfbRow 2022 = (144, 1080, 324) ∧ DeTax26.vfbRow 2025 = (132, 990, 297) ∧ DeTax26.vfbRow 2026 = (128, 960, 288) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/estg___22_20261211.txt (sha256 06967b5af2332818, offset 1644), in force: EStG § 22 Nr. 1 Satz 3 Buchstabe a Doppelbuchstabe aa, table (tenths of a per cent), gesetze-im-internet.de text fetched 2026-12-11 (in force for 2026): "Jahr des Rentenbeginns Besteuerungsanteil in % Jahr des Rentenbeginns Besteuerungsanteil in % bis 2005 50,0 2032 87,0 ab 2006 52,0 2033 87,5 2007 54,0 2034 88,0 2008 56,0 2035 88,5 2009 58,0 2036 89,0 2010 60,0 2037 89,5 2011 62,0 2038 90,0 2012 64,0 2039 90,5 2013 66,0 2040 91,0 2014 68,0 2041 91,5 2015 70,0 2042 92,0 2016 72,0 2043 92,5 2017 74,0 2044 93,0 2018 76,0 2045 93,5 2019 78,0 2046 94,0". Reviewed. -/
theorem anchor_DeTax26_P_besteuerungsanteil : DeTax26.P.besteuerungsanteil 2005 = 500 ∧ DeTax26.P.besteuerungsanteil 2006 = 520 ∧ DeTax26.P.besteuerungsanteil 2020 = 800 ∧ DeTax26.P.besteuerungsanteil 2021 = 810 ∧ DeTax26.P.besteuerungsanteil 2022 = 820 ∧ DeTax26.P.besteuerungsanteil 2023 = 825 ∧ DeTax26.P.besteuerungsanteil 2025 = 835 ∧ DeTax26.P.besteuerungsanteil 2026 = 840 ∧ DeTax26.P.besteuerungsanteil 2032 = 870 ∧ DeTax26.P.besteuerungsanteil 2053 = 975 ∧ DeTax26.P.besteuerungsanteil 2058 = 1000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/estg___24a_20261211.txt (sha256 606af1905f16b6f3, offset 1194), in force: EStG § 24a Satz 5, table (tenths of a per cent, euros), gesetze-im-internet.de text fetched 2026-12-11 (in force for 2026): "Das auf die Vollendung des 64. Lebensjahres folgende Kalenderjahr Altersentlastungsbetrag in % der Einkünfte Höchstbetrag in Euro 2005 40,0 1 900 2006 38,4 1 824 2007 36,8 1 748 2008 35,2 1 672 2009 33,6 1 596 2010 32,0 1 520 2011 30,4 1 444 2012 28,8 1 368 2013 27,2 1 292 2014 25,6 1 216 2015 24,0 1 140 2016 22,4 1 064 2017 20,8 988 2018 19,2 912 2019 17,6 836 2020 16,0 760 2021 15,2 722 2022 14,". Reviewed. -/
theorem anchor_DeTax26_P_altersentlastung : DeTax26.P.altersentlastung 2005 = (400, 1900) ∧ DeTax26.P.altersentlastung 2006 = (384, 1824) ∧ DeTax26.P.altersentlastung 2015 = (240, 1140) ∧ DeTax26.P.altersentlastung 2025 = (132, 627) ∧ DeTax26.P.altersentlastung 2026 = (128, 608) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/svbezgrv_2026_20261211.txt (sha256 f0067410fd612cb0, offset 2983), in force: Sozialversicherungsrechengrößen-Verordnung 2026, gesetze-im-internet.de text fetched 2026-12-11 § 2 Abs. 1 Nr. 1 (BBG allgemeine RV): "101 400 Euro jährlich; umgerechnet auf den Monat ergeben sich 8 450 Euro". Reviewed. -/
theorem anchor_DeGlobal_Y2026_Social_c0 : DeGlobal.Y2026.Social.c0.ceiling = 101400 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/svbezgrv_2026_20261211.txt (sha256 f0067410fd612cb0, offset 2190), in force: Sozialversicherungsrechengrößen-Verordnung 2026, gesetze-im-internet.de text fetched 2026-12-11 § 4 (BBG KV/PV); the rate 8,75 % = half of 14,6 % (SGB V § 241) + half of the durchschnittlicher Zusatzbeitragssatz 2,9 % (BMG, BAnz AT 10.11.2025 B7, not saved) is not checked here: "69 750 Euro festgesetzt. Umgerechnet auf den Monat ergeben sich 5 812,50 Euro.". Reviewed. -/
theorem anchor_DeGlobal_Y2026_Social_c1 : DeGlobal.Y2026.Social.c1.ceiling = 69750 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/svbezgrv_2026_20261211.txt (sha256 f0067410fd612cb0, offset 2190), in force: Sozialversicherungsrechengrößen-Verordnung 2026, gesetze-im-internet.de text fetched 2026-12-11 § 4 (BBG PV): "69 750 Euro festgesetzt. Umgerechnet auf den Monat ergeben sich 5 812,50 Euro.". Reviewed. -/
theorem anchor_DeGlobal_Y2026_Social_c2 : DeGlobal.Y2026.Social.c2.ceiling = 69750 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/svbezgrv_2026_20261211.txt (sha256 f0067410fd612cb0, offset 2983), in force: Sozialversicherungsrechengrößen-Verordnung 2026, gesetze-im-internet.de text fetched 2026-12-11 § 2 Abs. 1 Nr. 1 (BBG AV = RV): "101 400 Euro jährlich; umgerechnet auf den Monat ergeben sich 8 450 Euro". Reviewed. -/
theorem anchor_DeGlobal_Y2026_Social_c3 : DeGlobal.Y2026.Social.c3.ceiling = 101400 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/svbezgrv_2026_20261211.txt (sha256 f0067410fd612cb0, offset 2983), in force: Sozialversicherungsrechengrößen-Verordnung 2026, gesetze-im-internet.de text fetched 2026-12-11 § 2 Abs. 1 Nr. 1 (Umlage on the RV ceiling): "101 400 Euro jährlich; umgerechnet auf den Monat ergeben sich 8 450 Euro". Reviewed. -/
theorem anchor_DeGlobal_Y2026_Social_c4 : DeGlobal.Y2026.Social.c4.ceiling = 101400 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/estg___32a_20261211.txt (sha256 983132f7b60fd7c9, offset 396), in force: EStG § 32a Abs. 1 Satz 2 Nr. 1 (2026), gesetze-im-internet.de text fetched 2026-12-11 (in force for 2026): "12 348 Euro (Grundfreibetrag): 0". Reviewed. -/
theorem anchor_DeGlobal_Y2026_gfb2026 : DeGlobal.Y2026.gfb2026 = 12348 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tabstg___2_20261211.txt (sha256 c903942a71e2a655, offset 389), in force: TabStG § 2 Abs. 1 Nr. 1 Buchst. b (1.1.2026-31.12.2026), gesetze-im-internet.de text fetched 2026-12-11: "12,28 Cent je Stück und 19,84 Prozent des Kleinverkaufspreises, mindestens jedoch 25,106 Cent je Stück". Reviewed. -/
theorem anchor_DeGlobal_Y2026_Consumption_cigarettes26 : DeGlobal.Y2026.Consumption.cigarettes26.perUnitNum = 1228 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/erbstg_1974___19_20261211.txt (sha256 5f67eb2bfd4f7c48, offset 210), in force: ErbStG § 19 Abs. 1 (Steuerklasse I; used for 2026: Y2026 Model .same), gesetze-im-internet.de text fetched 2026-12-11: "Wert des steuerpflichtigen Erwerbs (§ 10) bis einschließlich … Euro Prozentsatz in der Steuerklasse I II III 75 000 7 15 30 300 000 11 20 30 600 000 15 25 30 6 000 000 19 30 30 13 000 000 23 35 50 26 000 000 27 40 50 über 26 000 000 30 43 50". Reviewed. -/
theorem anchor_DeGlobal_rowsI : DeGlobal.rowsI = [(75000, 7 * 100), (300000, 11 * 100), (600000, 15 * 100), (6000000, 19 * 100), (13000000, 23 * 100), (26000000, 27 * 100)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/erbstg_1974___19_20261211.txt (sha256 5f67eb2bfd4f7c48, offset 210), in force: ErbStG § 19 Abs. 1 (Steuerklasse II), gesetze-im-internet.de text fetched 2026-12-11: "Wert des steuerpflichtigen Erwerbs (§ 10) bis einschließlich … Euro Prozentsatz in der Steuerklasse I II III 75 000 7 15 30 300 000 11 20 30 600 000 15 25 30 6 000 000 19 30 30 13 000 000 23 35 50 26 000 000 27 40 50 über 26 000 000 30 43 50". Reviewed. -/
theorem anchor_DeGlobal_rowsII : DeGlobal.rowsII = [(75000, 15 * 100), (300000, 20 * 100), (600000, 25 * 100), (6000000, 30 * 100), (13000000, 35 * 100), (26000000, 40 * 100)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/erbstg_1974___19_20261211.txt (sha256 5f67eb2bfd4f7c48, offset 210), in force: ErbStG § 19 Abs. 1 (Steuerklasse III), gesetze-im-internet.de text fetched 2026-12-11: "Wert des steuerpflichtigen Erwerbs (§ 10) bis einschließlich … Euro Prozentsatz in der Steuerklasse I II III 75 000 7 15 30 300 000 11 20 30 600 000 15 25 30 6 000 000 19 30 30 13 000 000 23 35 50 26 000 000 27 40 50 über 26 000 000 30 43 50". Reviewed. -/
theorem anchor_DeGlobal_rowsIII : DeGlobal.rowsIII = [(75000, 30 * 100), (300000, 30 * 100), (600000, 30 * 100), (6000000, 30 * 100), (13000000, 50 * 100), (26000000, 50 * 100)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/erbstg_1974___16_20261211.txt (sha256 8f5d4657298922d6, offset 247), in force: ErbStG § 16 Abs. 1 (allowances by class; tops of § 19: 30 / 43 / 50 %), gesetze-im-internet.de text fetched 2026-12-11: "1. des Ehegatten und des Lebenspartners in Höhe von 500 000 Euro; 2. der Kinder im Sinne der Steuerklasse I Nr. 2 und der Kinder verstorbener Kinder im Sinne der Steuerklasse I Nr. 2 in Höhe von 400 000 Euro; 3. der Kinder der Kinder im Sinne der Steuerklasse I Nr. 2 in Höhe von 200 000 Euro; 4. der übrigen Personen der Steuerklasse I in Höhe von 100 000 Euro; 5. der Personen der Steuerklasse II i". Reviewed. -/
theorem anchor_DeGlobal_erbst : ((DeGlobal.erbst false).classes.map (·.allowance)) = [500000, 400000, 200000, 100000, 20000, 20000] ∧ ((DeGlobal.erbst false).classes.map (·.slabTop)) = [30 * 100, 30 * 100, 30 * 100, 30 * 100, 43 * 100, 50 * 100] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/gewstg___11_20261211.txt (sha256 0cfb52ac51c9c63f, offset 793), in force: GewStG § 11 Abs. 1 Satz 3 (abrunden auf volle 100 Euro), Abs. 2 (3,5 %), gesetze-im-internet.de text fetched 2026-12-11: "(2) Die Steuermesszahl für den Gewerbeertrag beträgt 3,5 Prozent.". Reviewed. -/
theorem anchor_DeGlobal_gewerbesteuerBase : DeGlobal.gewerbesteuerBase 400 100000 = 100000 * 35 / 1000 * 400 / 100 ∧ DeGlobal.gewerbesteuerBase 400 100099 = 100000 * 35 / 1000 * 400 / 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/alkstg___2_20261211.txt (sha256 b631c774ba367266, offset 325), in force: AlkStG § 2 Abs. 1 (Regelsatz per hl Alkohol; used for 2026 by Y2026.Consumption), gesetze-im-internet.de text fetched 2026-12-11: "1 303 Euro.". Reviewed. -/
theorem anchor_DeGlobal_Consumption_spirits : DeGlobal.Consumption.spirits.perUnitNum = 1303 ∧ DeGlobal.Consumption.spirits.perUnitDen = 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/kraftstg___9_20261211.txt (sha256 d49e3fd0f320f03c, offset 4012), in force: KraftStG § 9 Abs. 1 Nr. 2 c (first registration from 2021), gesetze-im-internet.de text fetched 2026-12-11: "vom Emissionswert über 95 g/km bis zu 115 g/km 2,00 EUR, über 115 g/km bis zu 135 g/km 2,20 EUR, über 135 g/km bis zu 155 g/km 2,50 EUR, über 155 g/km bis zu 175 g/km 2,90 EUR, über 175 g/km bis zu 195 g/km 3,40 EUR, über 195 g/km 4,00 EUR.". Reviewed. -/
theorem anchor_DeGlobal_Other_p9deCo2c : (DeGlobal.Other.p9deCo2c == ({ steps := [(95, 200), (115, 220), (135, 250), (155, 290), (175, 340), (195, 400)], den := 100 } : TaxKernel.Global.QtyTable)) = true := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/kraftstg___9_20261211.txt (sha256 d49e3fd0f320f03c, offset 2658), in force: KraftStG § 9 Abs. 1 Nr. 2 c (per started 100 cm³), gesetze-im-internet.de text fetched 2026-12-11: "2 Euro für Fremdzündungsmotoren und 9,50 Euro für Selbstzündungsmotoren". Reviewed. -/
theorem anchor_DeGlobal_Other_p9deCcmD : (DeGlobal.Other.p9deCcmD == ({ step := 100, steps := [(0, 950)], den := 10000 } : TaxKernel.Global.QtyTable)) = true := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sgb_3___341_20261211.txt (sha256 696e105bba254f85, offset 344), in force: SGB III § 341 Abs. 2 (half each, § 346 (1)); inherited by Y2026.Social.c3, gesetze-im-internet.de text fetched 2026-12-11: "(2) Der Beitragssatz beträgt 2,6 Prozent.". Reviewed. -/
theorem anchor_DeGlobal_Social_c3 : DeGlobal.Social.c3.sched = TaxKernel.Schedule.flat (260 / 2) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sgb_5___241_20261211.txt (sha256 be9ebe2cc5389564, offset 280), in force: SGB V § 241 (allgemeiner Beitragssatz, half each § 249 (1)); the 2026 employer rate with half the average Zusatzbeitrag is Y2026.Social.c1, gesetze-im-internet.de text fetched 2026-12-11: "14,6 Prozent der beitragspflichtigen Einnahmen der Mitglieder.". Reviewed. -/
theorem anchor_DeGlobal_Social_c1 : DeGlobal.Social.c1.sched = TaxKernel.Schedule.flat (1460 / 2) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/estg___43a_20261211.txt (sha256 c2719376f1933342, offset 142), in force: EStG § 43a (1) Satz 1 Nr. 1 (family carried to 2026: .same), gesetze-im-internet.de, fetched 2026-12-11: "(1) 1 Die Kapitalertragsteuer beträgt 1. in den Fällen des § 43 Absatz 1 Satz 1 Nummer 1 bis 7a und 8 bis 12 sowie Satz 2: 25 Prozent des Kapitalertrags". Reviewed. -/
theorem anchor_DeGlobal_Corporate_p8wht : (DeGlobal.Corporate.p8wht.rules.map (·.rateBp)).head? = some (25 * 100) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/energiestg___2_20261211.txt (sha256 ef5fd1e148633afe, offset 371), in force: EnergieStG § 2 (1) Nr. 1 b) Benzin 654,50 EUR / 1 000 l; reused by the 2026 consumption family, gesetze-im-internet.de, fetched 2026-12-11: "654,50 EUR". Reviewed. -/
theorem anchor_DeGlobal_energie_a : (DeGlobal.energie.rates.map (·.perUnitNum)).take 1 = [65450] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/energiestg___2_20261211.txt (sha256 ef5fd1e148633afe, offset 884), in force: EnergieStG § 2 (1) Nr. 4 b) Gasöle 470,40 EUR / 1 000 l, gesetze-im-internet.de, fetched 2026-12-11: "470,40 EUR, 5. für 1 000 kg Heizöle". Reviewed. -/
theorem anchor_DeGlobal_energie_b : ((DeGlobal.energie.rates.map (·.perUnitNum)).drop 1).take 1 = [47040] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sgb_6___172_20261211.txt (sha256 9bd922daa3d8509f, offset 1224), in force: SGB VI § 172 (3); used by the 2026 employer family (Y2026/Social.lean), gesetze-im-internet.de, fetched 2026-12-11: "tragen die Arbeitgeber einen Beitragsanteil in Höhe von 15 vom Hundert des Arbeitsentgelts". Reviewed. -/
theorem anchor_DeGlobal_Social_m0 : DeGlobal.Social.m0.sched = TaxKernel.Schedule.flat (15 * 100) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sgb_5___249b_20261211.txt (sha256 3e0676015363ba62, offset 462), in force: SGB V § 249b Satz 1; used by the 2026 employer family, gesetze-im-internet.de, fetched 2026-12-11: "einen Beitrag in Höhe von 13 vom Hundert des Arbeitsentgelts dieser Beschäftigung zu tragen". Reviewed. -/
theorem anchor_DeGlobal_Social_m1 : DeGlobal.Social.m1.sched = TaxKernel.Schedule.flat (13 * 100) := by decide
