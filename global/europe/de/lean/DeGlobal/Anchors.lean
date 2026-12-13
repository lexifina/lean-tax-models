import DeGlobal.AssessedEstate
import DeGlobal.Basic
import DeGlobal.Consumption
import DeGlobal.Corporate
import DeGlobal.Cover
import DeGlobal.CxeConcepts
import DeGlobal.EstateBusinessExtra
import DeGlobal.EstateComponents
import DeGlobal.Other
import DeGlobal.Social
import DeGlobal.TradeLosses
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
/-- law/pbav_2025___1_gl_20261213.md (sha256 2a4c2d4a59c2d430, offset 160), in force: Pflegeversicherungs-Beitragssatzanpassungsverordnung 2025 (PBAV 2025) § 1, in force from 1.1.2025 and still in force 2026 (no later PBAV); SGB XI § 55 (1) rate set at 3,6 % = 360 bp: "auf 3,6 Prozent der beitragspflichtigen Einnahmen der Mitglieder festgesetzt". Reviewed. -/
theorem anchor_DeTax26_P_pvBp_o8 : DeTax26.P.pvBp = 360 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/rvbeitrsbek_2026_gl_20261213.md (sha256 772b379d1f1ab9bf, offset 264), in force: Bekanntmachung des Beitragssatzes in der allgemeinen Rentenversicherung für das Jahr 2026; 18,6 % general scheme, borne half by the employee (SGB VI § 168 (1) Nr. 1): 2 x 930 bp = 1860 bp: "in der allgemeinen Rentenversicherung 18,6 Prozent". Reviewed. -/
theorem anchor_DeTax26_P_rvEmployeeBp_o8 : 2 * DeTax26.P.rvEmployeeBp = 1860 := by decide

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

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/erbstg_1974___19_20261211.txt (sha256 5f67eb2bfd4f7c48, offset 143), in force: ErbStG § 19 (1) (classes I / II / III, 7-30 / 15-43 / 30-50 %) and (3) (Härteausgleich: half, or three quarters above 30 %), gesetze-im-internet.de consolidated text fetched 2026-12-11: "(1) Die Erbschaftsteuer wird nach folgenden Prozentsätzen erhoben: Wert des steuerpflichtigen Erwerbs (§ 10) bis einschließlich … Euro Prozentsatz in der Steuerklasse I II III 75 000 7 15 30 300 000 11 20 30 600 000 15 25 30 6 000 000 19 30 30 13 000 000 23 35 50 26 000 000 27 40 50 über 26 000 000 30 43 50 . (2) Ist im Falle des § 2 Absatz 1 Nummer 1 ein Teil des Vermögens der inländischen Besteu". Reviewed. -/
theorem anchor_DeGlobal_AssessedEstate_tax : DeGlobal.AssessedEstate.tax 1 75000 = 75000 * 7 / 100 ∧ DeGlobal.AssessedEstate.tax 1 300000 = 300000 * 11 / 100 ∧ DeGlobal.AssessedEstate.tax 1 600000 = 600000 * 15 / 100 ∧ DeGlobal.AssessedEstate.tax 1 6000000 = 6000000 * 19 / 100 ∧ DeGlobal.AssessedEstate.tax 1 13000000 = 13000000 * 23 / 100 ∧ DeGlobal.AssessedEstate.tax 1 26000000 = 26000000 * 27 / 100 ∧ DeGlobal.AssessedEstate.tax 1 30000000 = 30000000 * 30 / 100 ∧ DeGlobal.AssessedEstate.tax 1 310000 = 300000 * 11 / 100 + (310000 - 300000) / 2 ∧ DeGlobal.AssessedEstate.tax 2 75000 = 75000 * 15 / 100 ∧ DeGlobal.AssessedEstate.tax 2 600000 = 600000 * 25 / 100 ∧ DeGlobal.AssessedEstate.tax 2 26000000 = 26000000 * 40 / 100 ∧ DeGlobal.AssessedEstate.tax 3 75000 = 75000 * 30 / 100 ∧ DeGlobal.AssessedEstate.tax 3 6000000 = 6000000 * 30 / 100 ∧ DeGlobal.AssessedEstate.tax 3 13000000 = 13000000 * 50 / 100 ∧ DeGlobal.AssessedEstate.tax 3 6100000 = 6000000 * 30 / 100 + (6100000 - 6000000) * 3 / 4 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/erbstg_1974___10.txt (sha256 30ac38156b314238, offset 3051), in force: ErbStG § 10 (5) Nr. 3 S. 2 (Erbfallkostenpauschale 15 000 Euro, deaths from 2023), gesetze-im-internet.de consolidated text fetched 2026-11-21: "Für diese Kosten wird insgesamt ein Betrag von 15 000 Euro ohne Nachweis abgezogen.". Reviewed. -/
theorem anchor_DeGlobal_EstateComponents_estateCosts : DeGlobal.EstateComponents.estateCosts (Lean.Json.mkObj []) = 15000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/estg___23.txt (sha256 a96348d6b553b7d6, offset 367), in force: EStG § 23 (1) S. 1 Nr. 1 (land: not more than ten years) and Nr. 2 (other assets: not more than one year), gesetze-im-internet.de consolidated text fetched 2026-11-21: "bei denen der Zeitraum zwischen Anschaffung und Veräußerung nicht mehr als zehn Jahre beträgt. 2 Gebäude und Außenanlagen sind einzubeziehen, soweit sie innerhalb dieses Zeitraums errichtet, ausgebaut oder erweitert werden; dies gilt entsprechend für Gebäudeteile, die selbständige unbewegliche Wirtschaftsgüter sind, sowie für Eigentumswohnungen und im Teileigentum stehende Räume. 3 Ausgenommen sin". Reviewed. -/
theorem anchor_DeGlobal_isPrivateSale : DeGlobal.isPrivateSale ({ kind := .realEstate, proceeds := 0, cost := 0, heldMonths := 120 } : TaxKernel.Global.Disposal) = true ∧ DeGlobal.isPrivateSale ({ kind := .realEstate, proceeds := 0, cost := 0, heldMonths := 121 } : TaxKernel.Global.Disposal) = false ∧ DeGlobal.isPrivateSale ({ kind := .other, proceeds := 0, cost := 0, heldMonths := 12 } : TaxKernel.Global.Disposal) = true ∧ DeGlobal.isPrivateSale ({ kind := .other, proceeds := 0, cost := 0, heldMonths := 13 } : TaxKernel.Global.Disposal) = false := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/estg___17.txt (sha256 b7f8e0c24023c8a6, offset 4412), in force: EStG § 17 (3) (allowance 9 060 Euro x share, reduced by the gain above 36 100 Euro x share), gesetze-im-internet.de consolidated text fetched 2026-11-21; 60 % taxed under § 3 Nr. 40 (next anchor): "(3) 1 Der Veräußerungsgewinn wird zur Einkommensteuer nur herangezogen, soweit er den Teil von 9 060 Euro übersteigt, der dem veräußerten Anteil an der Kapitalgesellschaft entspricht. 2 Der Freibetrag ermäßigt sich um den Betrag, um den der Veräußerungsgewinn den Teil von 36 100 Euro übersteigt". Reviewed. -/
theorem anchor_DeGlobal_Cover_s17Gain_17 : DeGlobal.Cover.s17Gain ({ kind := .unlistedShares, proceeds := 20000, cost := 0, stakeBp := 10000 } : TaxKernel.Global.Disposal) = (20000 - 9060) * 60 / 100 ∧ DeGlobal.Cover.s17Gain ({ kind := .unlistedShares, proceeds := 50000, cost := 0, stakeBp := 10000 } : TaxKernel.Global.Disposal) = 50000 * 60 / 100 ∧ DeGlobal.Cover.s17Gain ({ kind := .unlistedShares, proceeds := 3758, cost := 0, stakeBp := 1000 } : TaxKernel.Global.Disposal) = (3758 - (9060 / 10 - (3758 - 36100 / 10))) * 60 / 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/estg___3.txt (sha256 7be69803cfb79b62, offset 25744), in force: EStG § 3 Nr. 40 (40 % of the gain exempt: Teileinkünfteverfahren), gesetze-im-internet.de consolidated text fetched 2026-11-21: "40. 40 Prozent". Reviewed. -/
theorem anchor_DeGlobal_Cover_s17Gain_3 : DeGlobal.Cover.s17Gain ({ kind := .unlistedShares, proceeds := 20000, cost := 0, stakeBp := 10000 } : TaxKernel.Global.Disposal) = (20000 - 9060) * 60 / 100 ∧ DeGlobal.Cover.s17Gain ({ kind := .unlistedShares, proceeds := 50000, cost := 0, stakeBp := 10000 } : TaxKernel.Global.Disposal) = 50000 * 60 / 100 ∧ DeGlobal.Cover.s17Gain ({ kind := .unlistedShares, proceeds := 3758, cost := 0, stakeBp := 1000 } : TaxKernel.Global.Disposal) = (3758 - (9060 / 10 - (3758 - 36100 / 10))) * 60 / 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/kstg_1977___8b_gl_20261212.md (sha256 79778631e2091d84, offset 2902), in force: KStG § 8b (2), (3) S. 1 and (2) S. 3 (liquidation gains), Global law lexifina/germany-law at 4ac4188e (gesetze-im-internet consolidation, in force 2026); 100 % - 5 % = 95 % of the gain left out: "Von dem jeweiligen Gewinn im Sinne des Absatzes 2 Satz 1, 3 und 6 gelten 5 Prozent als Ausgaben, die nicht als Betriebsausgaben abgezogen werden dürfen.". Reviewed. -/
theorem anchor_DeGlobal_CxeConcepts_params26 : (DeGlobal.CxeConcepts.params26.gain.map (·.tiers)) = some [(0, -1, 0, (100 - 5) * 100)] ∧ (DeGlobal.CxeConcepts.params26.liq.map (·.tiers)) = some [(0, -1, 0, (100 - 5) * 100)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/estg___5a_gl_20261212.md (sha256 e0fc1027b46642d1, offset 476), in force: EStG § 5a (1) S. 2, Global law lexifina/germany-law at 4ac4188e (gesetze-im-internet consolidation, in force 2026) (EUR 0,92 / 0,69 / 0,46 / 0,23 per 100 net tons and day; model in cents): "Der im Wirtschaftsjahr erzielte Gewinn beträgt pro Tag des Betriebs für jedes im internationalen Verkehr betriebene Handelsschiff für jeweils volle 100 Nettotonnen (Nettoraumzahl) | 0,92 Euro | bei einer Tonnage bis zu 1 000 Nettotonnen, | | 0,69 Euro | für die 1 000 Nettotonnen übersteigende Tonnage bis zu 10 000 Nettotonnen, | | 0,46 Euro | für die 10 000 Nettotonnen übersteigende Tonnage bis zu". Reviewed. -/
theorem anchor_DeGlobal_CxeConcepts_params26_ton : (DeGlobal.CxeConcepts.params26.ton.map (·.bands)) = some [(1000, 92), (10000, 69), (25000, 46), (-1, 23)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/kstg_1977___14_gl_20261212.md (sha256 3d5a44ef23d24795, offset 850), in force: KStG § 14 (1) S. 1 Nr. 1, Global law lexifina/germany-law at 4ac4188e (gesetze-im-internet consolidation, in force 2026) (majority of the voting rights: more than 50 %, 5001 bp): "die Mehrheit der Stimmrechte aus den Anteilen an der Organgesellschaft zusteht". Reviewed. -/
theorem anchor_DeGlobal_CxeConcepts_params26_grp : (DeGlobal.CxeConcepts.params26.grp.map (·.minStakeBp)) = some (50 * 100 + 1) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/fzulg___3_gl_20261212.md (sha256 463415a52896bab9, offset 5944), in force: FZulG § 3 (5) S. 2 Nr. 4, Global law lexifina/germany-law at 4ac4188e (gesetze-im-internet consolidation, in force 2026) (base at most EUR 12 000 000 for expenses after 31.12.2025): "4. nach dem 31. Dezember 2025 entstandene förderfähige Aufwendungen 12 000 000 Euro.". Reviewed. -/
theorem anchor_DeGlobal_CxeConcepts_params26_rd_cap : (DeGlobal.CxeConcepts.params26.rd.map (·.creditBaseCap)) = some 12000000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/fzulg___4_gl_20261212.md (sha256 73f03800d1db3ea8, offset 36), in force: FZulG § 4 (1) S. 1, Global law lexifina/germany-law at 4ac4188e (gesetze-im-internet consolidation, in force 2026) (25 %; the SME 10-point increase is not modelled): "Die Forschungszulage beträgt 25 Prozent der Bemessungsgrundlage nach § 3 Absatz 5.". Reviewed. -/
theorem anchor_DeGlobal_CxeConcepts_params26_rd_rate : (DeGlobal.CxeConcepts.params26.rd.map (·.creditBp)) = some (25 * 100) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/reitg___13_gl_20261212.md (sha256 481cb7221335f83e, offset 128), in force: REITG § 13 (1), Global law lexifina/germany-law at 4ac4188e (gesetze-im-internet consolidation, in force 2026): "mindestens 90 Prozent ihres handelsrechtlichen Jahresüberschusses". Reviewed. -/
theorem anchor_DeGlobal_CxeConcepts_params26_reit : (DeGlobal.CxeConcepts.params26.reit.map (·.minDistBp)) = some (90 * 100) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/kstg_1977___9_gl_20261212.md (sha256 411f7cb34e8d87d4, offset 536), in force: KStG § 9 (1) Nr. 2 S. 1, Global law lexifina/germany-law at 4ac4188e (gesetze-im-internet consolidation, in force 2026) (20 % of income or 4 per mille of turnover plus wages; 4 per mille = 40 bp): "a) 20 Prozent des Einkommens oder b) 4 Promille der Summe der gesamten Umsätze und der im Kalenderjahr aufgewendeten Löhne und Gehälter.". Reviewed. -/
theorem anchor_DeGlobal_CxeConcepts_params26_don : (DeGlobal.CxeConcepts.params26.don.map (·.capProfitBp)) = some (20 * 100) ∧ (DeGlobal.CxeConcepts.params26.don.map (·.capTurnoverBp)) = some (4 * 10) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/estg___9a_20261211.txt (sha256 deb4df40343d32cd, offset 373), in force: EStG § 9a Satz 1 Nr. 1 Buchstabe a (gesetze-im-internet.de capture of 2026-12-11 in law/, never compared for this definition; the value flows unchanged into DeTax26.y2026 = { y2025 with ... }): "ein Arbeitnehmer-Pauschbetrag von 1 230 Euro". Reviewed. -/
theorem anchor_DeTax26_P_arbeitnehmerPausch_a22 : DeTax26.P.arbeitnehmerPausch = 1230 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/estg___9a_20261211.txt (sha256 deb4df40343d32cd, offset 591), in force: EStG § 9a Satz 1 Nr. 3 (gesetze-im-internet.de capture of 2026-12-11 in law/, never compared for this definition; the value flows unchanged into DeTax26.y2026 = { y2025 with ... }): "3. von den Einnahmen im Sinne des § 22 Nummer 1, 1a und 5: ein Pauschbetrag von insgesamt 102 Euro.". Reviewed. -/
theorem anchor_DeTax26_P_wkPausch22_a22 : DeTax26.P.wkPausch22 = 102 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/estg___10_20261211.txt (sha256 c0f40078eee31097, offset 21793), in force: EStG § 10 (4) Satz 1 (gesetze-im-internet.de capture of 2026-12-11 in law/, never compared for this definition; the value flows unchanged into DeTax26.y2026 = { y2025 with ... }): "Vorsorgeaufwendungen im Sinne des Absatzes 1 Nummer 3 und 3a können je Kalenderjahr insgesamt bis 2 800 Euro abgezogen werden.". Reviewed. -/
theorem anchor_DeTax26_P_hb10_4_a22 : DeTax26.P.hb10_4 = 2800 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/estg___10_20261211.txt (sha256 c0f40078eee31097, offset 4286), in force: EStG § 10 (1) Nr. 3 Buchstabe a Satz 4 (gesetze-im-internet.de capture of 2026-12-11 in law/, never compared for this definition; the value flows unchanged into DeTax26.y2026 = { y2025 with ... }): "ist der jeweilige Beitrag um 4 Prozent zu vermindern". Reviewed. -/
theorem anchor_DeTax26_P_kvKrankengeldCutBp_a22 : DeTax26.P.kvKrankengeldCutBp = 4 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/estg___24b_20261211.txt (sha256 c364e18c3e413bed, offset 1384), in force: EStG § 24b (2) Satz 1 (gesetze-im-internet.de capture of 2026-12-11 in law/, never compared for this definition; the value flows unchanged into DeTax26.y2026 = { y2025 with ... }): "beträgt der Entlastungsbetrag im Kalenderjahr 4 260 Euro.". Reviewed. -/
theorem anchor_DeTax26_P_entlastungAE_a22 : DeTax26.P.entlastungAE = 4260 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/estg___24b_20261211.txt (sha256 c364e18c3e413bed, offset 1491), in force: EStG § 24b (2) Satz 2 (gesetze-im-internet.de capture of 2026-12-11 in law/, never compared for this definition; the value flows unchanged into DeTax26.y2026 = { y2025 with ... }): "erhöht sich der Betrag nach Satz 1 um 240 Euro je weiterem Kind.". Reviewed. -/
theorem anchor_DeTax26_P_entlastungAEWeiteres_a22 : DeTax26.P.entlastungAEWeiteres = 240 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/estg___32_20261211.txt (sha256 504cf7ef9651ad11, offset 5130), in force: EStG § 32 (6) Satz 1 (version for VZ 2026: Kinderfreibetrag 3 414, BEA 1 464 unchanged) (gesetze-im-internet.de capture of 2026-12-11 in law/, never compared for this definition; the value flows unchanged into DeTax26.y2026 = { y2025 with ... }): "sowie ein Freibetrag von 1 464 Euro für den Betreuungs- und Erziehungs- oder Ausbildungsbedarf des Kindes". Reviewed. -/
theorem anchor_DeTax26_P_bea_a22 : DeTax26.P.bea = 1464 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/estg___32d.txt (sha256 bff72cf31994c0d4, offset 172), in force: EStG § 32d (1) Satz 1 (gesetze-im-internet.de capture in law/, never compared for this definition; unchanged wording in force 2026): "Die Einkommensteuer für Einkünfte aus Kapitalvermögen, die nicht unter § 20 Absatz 8 fallen, beträgt 25 Prozent.". Reviewed. -/
theorem anchor_DeTax26_P_abgeltungBp_a22 : DeTax26.P.abgeltungBp = 25 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/solzg_1995___4_20261211.txt (sha256 d9cbef911ea7f106, offset 139), in force: SolZG 1995 § 4 Satz 1 (tenths of a per cent) (gesetze-im-internet.de capture of 2026-12-11 in law/, never compared for this definition; the value flows unchanged into DeTax26.y2026 = { y2025 with ... }): "Der Solidaritätszuschlag beträgt 5,5 Prozent der Bemessungsgrundlage.". Reviewed. -/
theorem anchor_DeTax26_P_soliRate_a22 : DeTax26.P.soliRate = 55 * 10 / 10 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/solzg_1995___4_20261211.txt (sha256 d9cbef911ea7f106, offset 209), in force: SolZG 1995 § 4 Satz 2 (tenths of a per cent) (gesetze-im-internet.de capture of 2026-12-11 in law/, never compared for this definition; the value flows unchanged into DeTax26.y2026 = { y2025 with ... }): "Er beträgt nicht mehr als 11,9 Prozent des Unterschiedsbetrages". Reviewed. -/
theorem anchor_DeTax26_P_soliMilderung_a22 : DeTax26.P.soliMilderung = 119 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sgb_11___55_20261211.txt (sha256 1deae8585b8dc4e7, offset 2540), in force: SGB XI § 55 (3) (gesetze-im-internet.de capture of 2026-12-11 in law/, never compared for this definition; the value flows unchanged into DeTax26.y2026 = { y2025 with ... }): "für jedes Kind ab dem zweiten Kind bis zum fünften Kind um jeweils einen Abschlag in Höhe von 0,25 Beitragssatzpunkten". Reviewed. -/
theorem anchor_DeTax26_P_pvAbschlagBp_a22 : DeTax26.P.pvAbschlagBp = 25 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ssc_pbav_2025.txt (sha256 ca42c1b6cce7b4a5, offset 1057), in force: PBAV 2025 § 1 (1) (gesetze-im-internet.de capture in law/; no later Beitragssatz ordinance, so 3,6 % also for 2026), half borne by the employee under SGB XI § 58 (1) (law/ssc_sgb_11___58.txt): "wird zum 1. Januar 2025 auf 3,6 Prozent der beitragspflichtigen Einnahmen der Mitglieder festgesetzt.". Reviewed. -/
theorem anchor_DeTax26_P_pvEmployeeBp_a22 : DeTax26.P.pvEmployeeBp = 36 * 10 / 2 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/estg___10c_gl_20261212.md (sha256 7210e6d95aaba3da, offset 127), in force: EStG § 10c Satz 1 (Global law germany-law@6a45b0e, current consolidated text; law/*_gl_20261212.md + ARCHIVE_INDEX): "wird ein Pauschbetrag von 36 Euro abgezogen (Sonderausgaben-Pauschbetrag)". Reviewed. -/
theorem anchor_DeTax26_P_sonderausgabenPausch_a22 : DeTax26.P.sonderausgabenPausch = 36 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sgb_5___243_gl_20261212.md (sha256 a940bff959408e12, offset 189), in force: SGB V § 243 Satz 3 (Global law germany-law@6a45b0e, current consolidated text; law/*_gl_20261212.md + ARCHIVE_INDEX): "Der ermäßigte Beitragssatz beträgt 14,0 Prozent der beitragspflichtigen Einnahmen der Mitglieder.". Reviewed. -/
theorem anchor_DeTax26_P_kvErmaessigtBp_a22 : DeTax26.P.kvErmaessigtBp = 14 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/gewstg___10a_gl_20261212.md (sha256 6c1e469c437b816b, offset 24), in force: GewStG § 10a Sätze 1-2: losses offset in full up to 1 Million Euro, above it up to 60 % of the excess (Global law germany-law@6a45b0e, current consolidated text; law/*_gl_20261212.md + ARCHIVE_INDEX): "Der maßgebende Gewerbeertrag wird bis zu einem Betrag in Höhe von 1 Million Euro um die Fehlbeträge gekürzt, die sich bei der Ermittlung des maßgebenden Gewerbeertrags für die vorangegangenen Erhebungszeiträume nach den Vorschriften der §§ 7 bis 10 ergeben haben, soweit die Fehlbeträge nicht bei der Ermittlung des Gewerbeertrags für die vorangegangenen Erhebungszeiträume berücksichtigt worden sind". Reviewed. -/
theorem anchor_DeGlobal_TradeLosses_offset_a22 : DeGlobal.TradeLosses.offset 5000000 9000000 = 1000000 + (5000000 - 1000000) * 60 / 100 ∧ DeGlobal.TradeLosses.offset 800000 9000000 = 800000 ∧ DeGlobal.TradeLosses.offset 5000000 100 = 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/erbstg_1974___13a_gl_20261212.md (sha256 cfd19e17f765ca58, offset 1157), in force: ErbStG § 13a (1) Satz 1 (85 % Verschonungsabschlag) and (2) (Abzugsbetrag 150 000 Euro, reduced by 50 % of the excess) (Global law germany-law@4ac4188, law/erbstg_1974___13a_gl_20261212.md, saved earlier but never compared for this definition): "Der nach Anwendung des Absatzes 1 verbleibende Teil des begünstigten Vermögens bleibt außer Ansatz, soweit der Wert dieses Vermögens insgesamt 150 000 Euro nicht übersteigt (Abzugsbetrag). Der Abzugsbetrag von 150 000 Euro verringert sich, soweit der Wert dieses Vermögens insgesamt die Wertgrenze von 150 000 Euro übersteigt, um 50 Prozent de". Reviewed. -/
theorem anchor_DeGlobal_EstateBusinessExtra_eligibleAfterRelief_a22 : DeGlobal.EstateBusinessExtra.eligibleAfterRelief 1000000 = 0 ∧ DeGlobal.EstateBusinessExtra.eligibleAfterRelief 2000000 = (2000000 * 15 / 100) - (150000 - (2000000 * 15 / 100 - 150000) / 2) ∧ DeGlobal.EstateBusinessExtra.eligibleAfterRelief 10000000 = 10000000 * 15 / 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sgb_2___11b_gl_20261212.md (sha256 d6254fa1ac420020, offset 1886), in force: SGB II § 11b (2) Satz 1 (100 Euro) and (3) (20 % from 100 to 520, 30 % to 1 000, 10 % to 1 200 or 1 500 Euro with a minor child), whole euros a month (Global law germany-law@6a45b0e, current consolidated text; law/*_gl_20261212.md + ARCHIVE_INDEX): "ein Betrag von insgesamt 100 Euro monatlich von dem Einkommen aus Erwerbstätigkeit abzusetzen. Beträgt das monatliche Einkommen aus Erwerbstätigkeit mehr als 400 Euro, gilt Satz 1 nicht, wenn die oder der erwerbsfähige Leistungsberechtigte nachweist, dass die Summe der Beträge nach Absatz 1 Satz 1 Nummer 3 bis 5 den Betrag von 100 Euro übersteigt. (2a) § 82a des Zwölften Buches gilt entsprechend. ". Reviewed. -/
theorem anchor_DeGlobal_Cover_freibetrag_a22 : DeGlobal.Cover.freibetrag 300 false = 100 + (300 - 100) * 20 / 100 ∧ DeGlobal.Cover.freibetrag 1500 false = 100 + 420 * 20 / 100 + 480 * 30 / 100 + 200 * 10 / 100 ∧ DeGlobal.Cover.freibetrag 1500 true = 100 + 420 * 20 / 100 + 480 * 30 / 100 + 500 * 10 / 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sgb_2___11b_gl_20261212.md (sha256 d6254fa1ac420020, offset 1886), in force: SGB II § 11b (2) Satz 1 and (3), in cents (Global law germany-law@6a45b0e, current consolidated text; law/*_gl_20261212.md + ARCHIVE_INDEX): "ein Betrag von insgesamt 100 Euro monatlich von dem Einkommen aus Erwerbstätigkeit abzusetzen. Beträgt das monatliche Einkommen aus Erwerbstätigkeit mehr als 400 Euro, gilt Satz 1 nicht, wenn die oder der erwerbsfähige Leistungsberechtigte nachweist, dass die Summe der Beträge nach Absatz 1 Satz 1 Nummer 3 bis 5 den Betrag von 100 Euro übersteigt. (2a) § 82a des Zwölften Buches gilt entsprechend. ". Reviewed. -/
theorem anchor_DeGlobal_Cover_freibetragC_a22 : DeGlobal.Cover.freibetragC 30000 false = (100 + (300 - 100) * 20 / 100) * 100 ∧ DeGlobal.Cover.freibetragC 150000 false = (100 + 420 * 20 / 100 + 480 * 30 / 100 + 200 * 10 / 100) * 100 ∧ DeGlobal.Cover.freibetragC 150000 true = (100 + 420 * 20 / 100 + 480 * 30 / 100 + 500 * 10 / 100) * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sgb_2___7a_gl_20261212.md (sha256 15acfa7fee81380a, offset 20), in force: SGB II § 7a: 65 years before 1947; 1947-1958 one month a cohort, 1959-1963 two, from 1964 67 years (Global law germany-law@6a45b0e, current consolidated text; law/*_gl_20261212.md + ARCHIVE_INDEX): "Personen, die vor dem 1. Januar 1947 geboren sind, erreichen die Altersgrenze mit Ablauf des Monats, in dem sie das 65. Lebensjahr vollenden. Für Personen, die nach dem 31. Dezember 1946 geboren sind, wird die Altersgrenze wie folgt angehoben: | für den Geburtsjahrgang | erfolgt eine Anhebung um Monate | auf den Ablauf des Monats, in dem ein Lebensalter vollendet wird von | | 1947 | 1 | 65 Jahren ". Reviewed. -/
theorem anchor_DeGlobal_Cover_basicSupportAgeLimitMonths_a22 : DeGlobal.Cover.basicSupportAgeLimitMonths 1946 = 65 * 12 ∧ DeGlobal.Cover.basicSupportAgeLimitMonths 1947 = 65 * 12 + 1 ∧ DeGlobal.Cover.basicSupportAgeLimitMonths 1958 = 66 * 12 ∧ DeGlobal.Cover.basicSupportAgeLimitMonths 1959 = 66 * 12 + 2 ∧ DeGlobal.Cover.basicSupportAgeLimitMonths 1963 = 66 * 12 + 10 ∧ DeGlobal.Cover.basicSupportAgeLimitMonths 1964 = 67 * 12 ∧ DeGlobal.Cover.basicSupportAgeLimitMonths 1975 = 67 * 12 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sgb_3___360_gl_20261212.md (sha256 cd6f4274729e35e2, offset 19), in force: SGB III § 360, Global law germany-law@6a45b0e (gesetze-im-internet.de mirror, read with gh api on the laptop; saved by A26 + ARCHIVE_INDEX); no Insolvenzgeldumlagesatzverordnung after InsoGeldFestV 2024 in germany-law bund/gesetze, so the statutory 0,15 % applies in 2025 and 2026 (Y2026.Social.c4 = c4 with the 2026 ceiling): "Der Umlagesatz beträgt 0,15 Prozent.". Reviewed. -/
theorem anchor_DeGlobal_Social_c4_a26 : DeGlobal.Social.c4.sched = TaxKernel.Schedule.flat 15 ∧ DeGlobal.Y2026.Social.c4.sched = TaxKernel.Schedule.flat 15 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/milov5___1_gl_20261212.md (sha256 d50109fded285651, offset 28), in force: MiLoV5 § 1 Nr. 1 (13,90 Euro ab 1.1.2026), Global law germany-law@6a45b0e (gesetze-im-internet.de mirror, read with gh api on the laptop; saved by A26 + ARCHIVE_INDEX); SGB IV § 8 (1a) (law/sgb_4___8_20261211.txt): Mindestlohn x 130 / 3, auf volle Euro aufgerundet: 13,90 x 130 / 3 = 602,33 -> 603: "Der Mindestlohn beträgt | 1. | ab 1. Januar 2026 | 13,90 Euro brutto je Zeitstunde". Reviewed. -/
theorem anchor_DeTax26_y2026_minijobMonat_a26 : DeTax26.y2026.minijobMonat = (1390 * 130 + 299) / 300 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/rbsfv_2026___2_gl_20261212.md (sha256 3cc561d13dc65392, offset 72), in force: Regelbedarfsstufen-Fortschreibungsverordnung 2026 § 2 (and § 1 (2): the 2025 amounts continue), Global law germany-law@6a45b0e (gesetze-im-internet.de mirror, read with gh api on the laptop; saved by A26 + ARCHIVE_INDEX): RBS 6 357 (to age 5), RBS 5 390 (6-13), RBS 4 471 (14-17), RBS 3 451 (adult child in the household; RBEG § 8 (1)): "Regelbedarfsstufen nach § 28 in Euro | gültig ab | Regel- bedarfsstufe 1 | Regel- bedarfsstufe 2 | Regel- bedarfsstufe 3 | Regel- bedarfsstufe 4 | Regel- bedarfsstufe 5 | Regel- bedarfsstufe 6 | | 1. Januar 2026 | 563 | 506 | 451 | 471 | 390 | 357 |". Reviewed. -/
theorem anchor_DeGlobal_Cover_kidRb_a26 : DeGlobal.Cover.kidRb 0 = 357 ∧ DeGlobal.Cover.kidRb 5 = 357 ∧ DeGlobal.Cover.kidRb 6 = 390 ∧ DeGlobal.Cover.kidRb 13 = 390 ∧ DeGlobal.Cover.kidRb 14 = 471 ∧ DeGlobal.Cover.kidRb 17 = 471 ∧ DeGlobal.Cover.kidRb 18 = 451 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/erbstg_1974___13a_gl_20261212.md (sha256 cfd19e17f765ca58, offset 227), in force: ErbStG § 13a Abs. 1 S. 1 (Fassung 2026, germany-law mirror 2026-12-12): "zu 85 Prozent steuerfrei (Verschonungsabschlag)". Reviewed. -/
theorem anchor_DeGlobal_Cover_verschonungRegelBp_o8 : DeGlobal.Cover.verschonungRegelBp = 8500 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/erbstg_1974___13a_gl_20261212.md (sha256 cfd19e17f765ca58, offset 16984), in force: ErbStG § 13a Abs. 10 S. 1 Nr. 1 (Fassung 2026, germany-law mirror 2026-12-12): "Verschonungsabschlag von 100 Prozent". Reviewed. -/
theorem anchor_DeGlobal_Cover_verschonungOptionBp_o8 : DeGlobal.Cover.verschonungOptionBp = 10000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/erbstg_1974___13a_gl_20261212.md (sha256 cfd19e17f765ca58, offset 17762), in force: ErbStG § 13a Abs. 10 S. 2 (Fassung 2026, germany-law mirror 2026-12-12): "nicht zu mehr als 20 Prozent aus Verwaltungsvermögen". Reviewed. -/
theorem anchor_DeGlobal_Cover_optionVvMaxBp_o8 : DeGlobal.Cover.optionVvMaxBp = 2000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/erbstg_1974___13a_gl_20261212.md (sha256 cfd19e17f765ca58, offset 391), in force: ErbStG § 13a Abs. 1 S. 1 (Fassung 2026, germany-law mirror 2026-12-12): "insgesamt 26 Millionen Euro nicht übersteigt". Reviewed. -/
theorem anchor_DeGlobal_Cover_grossErwerbGrenze_o8 : DeGlobal.Cover.grossErwerbGrenze = 26000000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/erbstg_1974___13c_gl_20261212.md (sha256 b44595646c206a40, offset 362), in force: ErbStG § 13c Abs. 1 S. 1 (Fassung 2026, germany-law mirror 2026-12-12): "jede vollen 750 000 Euro". Reviewed. -/
theorem anchor_DeGlobal_Cover_abschmelzSchritt_o8 : DeGlobal.Cover.abschmelzSchritt = 750000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/erbstg_1974___13a_gl_20261212.md (sha256 cfd19e17f765ca58, offset 1321), in force: ErbStG § 13a Abs. 2 S. 1 (Fassung 2026, germany-law mirror 2026-12-12): "insgesamt 150 000 Euro nicht übersteigt (Abzugsbetrag)". Reviewed. -/
theorem anchor_DeGlobal_Cover_abzugsbetrag_o8 : DeGlobal.Cover.abzugsbetrag = 150000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/erbstg_1974___13b_gl_20261212.md (sha256 64205d1772c2bc7b, offset 2932), in force: ErbStG § 13b Abs. 2 S. 2 (Fassung 2026, germany-law mirror 2026-12-12): "mindestens 90 Prozent des gemeinen Werts". Reviewed. -/
theorem anchor_DeGlobal_Cover_vvAusschlussBp_o8 : DeGlobal.Cover.vvAusschlussBp = 9000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/erbstg_1974___13b_gl_20261212.md (sha256 64205d1772c2bc7b, offset 9396), in force: ErbStG § 13b Abs. 4 Nr. 5 S. 1 (Fassung 2026, germany-law mirror 2026-12-12): "soweit er 15 Prozent des anzusetzenden Werts". Reviewed. -/
theorem anchor_DeGlobal_Cover_finanzmittelSockelBp_o8 : DeGlobal.Cover.finanzmittelSockelBp = 1500 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/erbstg_1974___13b_gl_20261212.md (sha256 64205d1772c2bc7b, offset 13807), in force: ErbStG § 13b Abs. 7 S. 1 (Fassung 2026, germany-law mirror 2026-12-12): "soweit er 10 Prozent des um den Nettowert". Reviewed. -/
theorem anchor_DeGlobal_Cover_unschaedlichBp_o8 : DeGlobal.Cover.unschaedlichBp = 1000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/erbstg_1974___13a_gl_20261212.md (sha256 cfd19e17f765ca58, offset 227), in force: ErbStG § 13a Abs. 1, 10; § 13c Abs. 1 (Fassung 2026); literals lifted into named defs: "zu 85 Prozent steuerfrei (Verschonungsabschlag)". Reviewed. -/
theorem anchor_DeGlobal_Cover_abschlagBp_o8 : DeGlobal.Cover.verschonungRegelBp = 8500 ∧ DeGlobal.Cover.verschonungOptionBp = 10000 ∧ DeGlobal.Cover.optionVvMaxBp = 2000 ∧ DeGlobal.Cover.grossErwerbGrenze = 26000000 ∧ DeGlobal.Cover.abschmelzSchritt = 750000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/erbstg_1974___13a_gl_20261212.md (sha256 cfd19e17f765ca58, offset 1518), in force: ErbStG § 13a Abs. 2 S. 2 (150 000 Euro, 50 Prozent) (Fassung 2026); literals lifted into named defs: "um 50 Prozent des diese Wertgrenze übersteigenden Betrags". Reviewed. -/
theorem anchor_DeGlobal_Cover_exemptPart_o8 : DeGlobal.Cover.abzugsbetrag = 150000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/erbstg_1974___13b_gl_20261212.md (sha256 64205d1772c2bc7b, offset 2932), in force: ErbStG § 13b Abs. 2, 4 Nr. 5, 7 (Fassung 2026); literals lifted into named defs: "mindestens 90 Prozent des gemeinen Werts". Reviewed. -/
theorem anchor_DeGlobal_Cover_beguenstigt_o8 : DeGlobal.Cover.vvAusschlussBp = 9000 ∧ DeGlobal.Cover.finanzmittelSockelBp = 1500 ∧ DeGlobal.Cover.unschaedlichBp = 1000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/erbstg_1974___13d_gl_20261213.md (sha256 1879475573edc4d1, offset 111), in force: ErbStG § 13d (1), in force 2026 (unchanged since ErbStRG 2009): let-out residential property counted at 90 %: "mit 90 Prozent ihres Werts anzusetzen". Reviewed. -/
theorem anchor_De_wohnAnsatzPct13d_o8 : DeGlobal.EstateComponents.wohnAnsatzPct13d = 90 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/erbstg_1974___13c_gl_20261212.md (sha256 b44595646c206a40, offset 155), in force: ErbStG § 13c (1) / § 13a (1) Satz 1, in force 2026 (version of 4.11.2016): 26 000 000 EUR: "die Grenze des § 13a Absatz 1 Satz 1 von 26 Millionen Euro". Reviewed. -/
theorem anchor_De_grenze13c_o8 : DeGlobal.EstateComponents.grenze13c = 26000000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/erbstg_1974___13c_gl_20261212.md (sha256 b44595646c206a40, offset 316), in force: ErbStG § 13c (1), in force 2026: one point per full 750 000 EUR above the limit: "um jeweils einen Prozentpunkt für jede vollen 750 000 Euro". Reviewed. -/
theorem anchor_De_schritt13c_o8 : DeGlobal.EstateComponents.schritt13c = 750000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/erbstg_1974___13c_gl_20261212.md (sha256 b44595646c206a40, offset 592), in force: ErbStG § 13c (1) Satz 2, in force 2026: no relief from 90 000 000 EUR (option case): "in Höhe von 90 Millionen Euro ein Verschonungsabschlag nicht mehr gewährt". Reviewed. -/
theorem anchor_De_optionEnde13c_o8 : DeGlobal.EstateComponents.optionEnde13c = 90000000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/erbstg_1974___13a_gl_20261212.md (sha256 cfd19e17f765ca58, offset 219), in force: ErbStG § 13a (1) Satz 1, in force 2026: 85 % Verschonungsabschlag: "zu 85 Prozent steuerfrei". Reviewed. -/
theorem anchor_De_regelPct13a_o8 : DeGlobal.EstateComponents.regelPct13a = 85 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/erbstg_1974___13a_gl_20261212.md (sha256 cfd19e17f765ca58, offset 16617), in force: ErbStG § 13a (10) Nr. 1, in force 2026: option for 100 % Verschonungsabschlag: "ein Verschonungsabschlag von 100 Prozent". Reviewed. -/
theorem anchor_De_optionPct13a_o8 : DeGlobal.EstateComponents.optionPct13a = 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/estg___36a_gl_20261213.md (sha256 7f80520ae6df6264, offset 3145), in force: EStG § 36a (5) Nr. 1, in force since 1.1.2016 and in 2026: rule not applied up to 20 000 EUR: "im Veranlagungszeitraum nicht mehr als 20 000 Euro betragen". Reviewed. -/
theorem anchor_De_kapBagatell36a_o8 : DeGlobal.Cover.kapBagatell36a = 20000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/estg___36a_gl_20261213.md (sha256 7f80520ae6df6264, offset 1199), in force: EStG § 36a (2) Satz 1, in force 2026: 45 days: "Die Mindesthaltedauer umfasst 45 Tage". Reviewed. -/
theorem anchor_De_kapHaltetage36a_o8 : DeGlobal.Cover.kapHaltetage36a = 45 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/estg___36a_gl_20261213.md (sha256 7f80520ae6df6264, offset 1687), in force: EStG § 36a (3), in force 2026: at least 70 % value-change risk = 7000 bp: "im Umfang von mindestens 70 Prozent". Reviewed. -/
theorem anchor_De_kapRisikoBp36a_o8 : DeGlobal.Cover.kapRisikoBp36a = 7000 := by decide
