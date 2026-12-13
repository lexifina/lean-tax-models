import AtGlobal.Capital
import AtGlobal.Consumption
import AtGlobal.Corporate
import AtGlobal.HouseholdConcepts
import AtGlobal.Other
import AtGlobal.Property
import AtGlobal.Social
import AtGlobal.Y2026.Pit.Household
import AtGlobal.Y2026.Pit.Params
import AtGlobal.Y2026.Pit.Social
import AtGlobal.Y2026.Social
import AtGlobal.Y2026.Tobacco

/-!
# AtGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x100, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ustg_2026-07-01.txt (sha256 4c8c458c0f218c73, offset 133178), in force: UStG 1994 § 10 (1), RIS Fassung vom 01.07.2026; (2) 10 %, (3) 13 % in the same file; (1a) 4,9 % on Anlage 3 from 1.7.2026 is flagged by the model, not separated in the basket: "Die Steuer beträgt für jeden steuerpflichtigen Umsatz 20% der Bemessungsgrundlage (§§ 4 und 5).". Reviewed. -/
theorem anchor_AtGlobal_Consumption_vat : AtGlobal.Consumption.vat.standard = 2000 ∧ AtGlobal.Consumption.vat.reduced = 1000 ∧ AtGlobal.Consumption.vat.reduced2 = 1300 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/kstg_2026-07-01.txt (sha256 c96e3a64ee00fedc, offset 209607), in force: KStG 1988 § 22 (1), RIS Fassung vom 01.07.2026 (the year joins the rate in the number scanner: no text_values): "beträgt für das Kalenderjahr 2023 24% und für die Kalenderjahre ab 2024 23%". Reviewed. -/
theorem anchor_AtGlobal_Corporate_cit : AtGlobal.Corporate.cit.sched = TaxKernel.Schedule.flat 2300 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/estg_2026-07-01.txt (sha256 a58fc9bf0a24eab3, offset 551892), in force: EStG 1988, RIS Fassung vom 01.07.2026 (body = 2026 amounts; Anm. = 2027), § 33 Abs. 1: "Die Einkommensteuer beträgt jährlich für die ersten 13 539 Euro 0% für Einkommensteile über 13 539 Euro bis 21 992 Euro 20% für Einkommensteile über 21 992 Euro bis 36 458 Euro 30% für Einkommensteile über 36 458 Euro bis 70 365 Euro 40% für Einkommensteile über 70 365 Euro bis 104 859 Euro 48% für Einkommensteile über 104 859 Euro 50% Für Einkommensteile über eine Million Euro beträgt der Steuers". Reviewed. -/
theorem anchor_AtTax26_yp2026_tariff : AtTax26.yp2026.tariff = TaxKernel.Schedule.ofList [(0, 0), (1353900, 2000), (2199200, 3000), (3645800, 4000), (7036500, 4800), (10485900, 5000), (100000000, 5500)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/estg_2026-07-01.txt (sha256 a58fc9bf0a24eab3, offset 564260), in force: EStG 1988, RIS Fassung vom 01.07.2026 (body = 2026 amounts; Anm. = 2027), § 33 Abs. 4 Z 1-2: "bei einem Kind (§ 106 Abs. 1) 612 Euro, bei einem Kind (Paragraph 106, Absatz eins,) 612 Euro, – Strichaufzählung bei zwei Kindern (§ 106 Abs. 1) 828 Euro. bei zwei Kindern (Paragraph 106, Absatz eins,) 828 Euro. Dieser Betrag erhöht sich für das dritte und jedes weitere Kind (§ 106 Abs. 1) um jeweils 273 Euro jährlich.". Reviewed. -/
theorem anchor_AtTax26_yp2026_avab : AtTax26.yp2026.avab1 = 61200 ∧ AtTax26.yp2026.avab2 = 82800 ∧ AtTax26.yp2026.avabMore = 27300 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/estg_2026-07-01.txt (sha256 a58fc9bf0a24eab3, offset 565242), in force: EStG 1988, RIS Fassung vom 01.07.2026 (body = 2026 amounts; Anm. = 2027), § 33 Abs. 4 Z 1: "Voraussetzung ist, dass der (Ehe-)Partner (§ 106 Abs. 3) Einkünfte von höchstens 7 411 Euro jährlich erzielt". Reviewed. -/
theorem anchor_AtTax26_yp2026_avabPartnerLimit : AtTax26.yp2026.avabPartnerLimit = 741100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/estg_2026-07-01.txt (sha256 a58fc9bf0a24eab3, offset 570283), in force: EStG 1988, RIS Fassung vom 01.07.2026 (body = 2026 amounts; Anm. = 2027), § 33 Abs. 5 Z 1: "Ein Verkehrsabsetzbetrag von 496 Euro jährlich". Reviewed. -/
theorem anchor_AtTax26_yp2026_vab : AtTax26.yp2026.vab = 49600 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/estg_2026-07-01.txt (sha256 a58fc9bf0a24eab3, offset 571052), in force: EStG 1988, RIS Fassung vom 01.07.2026 (body = 2026 amounts; Anm. = 2027), § 33 Abs. 5 Z 3: "Der Verkehrsabsetzbetrag gemäß Z 1 oder 2 erhöht sich um 804 Euro (Zuschlag), wenn das Einkommen des Steuerpflichtigen 19 761 Euro im Kalenderjahr nicht übersteigt. Der Zuschlag vermindert sich zwischen Einkommen von 19 761 Euro und 30 259 Euro gleichmäßig einschleifend auf null.". Reviewed. -/
theorem anchor_AtTax26_yp2026_zuschlag : AtTax26.yp2026.zuschlag.full = 80400 ∧ AtTax26.yp2026.zuschlag.start = 1976100 ∧ AtTax26.yp2026.zuschlag.num = 80400 ∧ AtTax26.yp2026.zuschlag.den = 3025900 - 1976100 ∧ AtTax26.yp2026.zuschlagEnd = 3025900 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/estg_2026-07-01.txt (sha256 a58fc9bf0a24eab3, offset 574706), in force: EStG 1988, RIS Fassung vom 01.07.2026 (body = 2026 amounts; Anm. = 2027), § 33 Abs. 6 Z 3: "beträgt der Pensionistenabsetzbetrag 1 020 Euro. Dieser Absetzbetrag vermindert sich gleichmäßig einschleifend zwischen zu versteuernden laufenden Pensionseinkünften von 21 614 Euro und 31 494 Euro auf null.". Reviewed. -/
theorem anchor_AtTax26_yp2026_pab : AtTax26.yp2026.pab.full = 102000 ∧ AtTax26.yp2026.pab.start = 2161400 ∧ AtTax26.yp2026.pab.den = 3149400 - 2161400 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/estg_2026-07-01.txt (sha256 a58fc9bf0a24eab3, offset 574277), in force: EStG 1988, RIS Fassung vom 01.07.2026 (body = 2026 amounts; Anm. = 2027), § 33 Abs. 6 Z 2: "Der erhöhte Pensionistenabsetzbetrag beträgt 1 502 Euro, wenn die laufenden Pensionseinkünfte des Steuerpflichtigen 24 616 Euro im Kalenderjahr nicht übersteigen. Dieser Absetzbetrag vermindert sich gleichmäßig einschleifend zwischen zu versteuernden laufenden Pensionseinkünften von 24 616 Euro und 31 494 Euro auf null.". Reviewed. -/
theorem anchor_AtTax26_yp2026_pabHigh : AtTax26.yp2026.pabHigh.full = 150200 ∧ AtTax26.yp2026.pabHigh.start = 2461600 ∧ AtTax26.yp2026.pabHigh.den = 3149400 - 2461600 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/estg_2026-07-01.txt (sha256 a58fc9bf0a24eab3, offset 573918), in force: EStG 1988, RIS Fassung vom 01.07.2026 (body = 2026 amounts; Anm. = 2027), § 33 Abs. 6 Z 1: "der (Ehe-)Partner (§ 106 Abs. 3) Einkünfte im Sinne des Abs. 4 Z 1 von höchstens 2 720 Euro jährlich erzielt". Reviewed. -/
theorem anchor_AtTax26_yp2026_pabPartnerLimit : AtTax26.yp2026.pabPartnerLimit = 272000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/estg_2026-07-01.txt (sha256 a58fc9bf0a24eab3, offset 578188), in force: EStG 1988, RIS Fassung vom 01.07.2026 (body = 2026 amounts; Anm. = 2027), § 33 Abs. 8 Z 2: "höchstens aber 496 Euro jährlich rückzuerstatten (SV-Rückerstattung). Bei Steuerpflichtigen, die Anspruch auf ein Pendlerpauschale gemäß § 16 Abs. 1 Z 6 haben, sind höchstens 750 Euro rückzuerstatten. Bei Steuerpflichtigen, die Anspruch auf den Zuschlag gemäß Abs. 5 Z 3 haben, ist der maximale Betrag der SV-Rückerstattung um 804 Euro zu erhöhen (SV-Bonus).". Reviewed. -/
theorem anchor_AtTax26_yp2026_svr : AtTax26.yp2026.svrMax = 49600 ∧ AtTax26.yp2026.svBonus = 80400 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/estg_2026-07-01.txt (sha256 a58fc9bf0a24eab3, offset 579411), in force: EStG 1988, RIS Fassung vom 01.07.2026 (body = 2026 amounts; Anm. = 2027), § 33 Abs. 8 Z 3: "sind 80% der Werbungskosten im Sinne des § 16 Abs. 1 Z 4, höchstens aber 723 Euro jährlich, rückzuerstatten". Reviewed. -/
theorem anchor_AtTax26_yp2026_svrPen : AtTax26.yp2026.svrPenMax = 72300 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/estg_2026-07-01.txt (sha256 a58fc9bf0a24eab3, offset 641142), in force: EStG 1988, RIS Fassung vom 01.07.2026 (body = 2026 amounts; Anm. = 2027), § 41 Abs. 4 (Freigrenze for the Jahressechstel, same amount as § 67 Abs. 1): "ist aber gemäß § 67 Abs. 1 und 2 neu zu berechnen, wenn diese sonstigen Bezüge 2 615 Euro (Anm. 1) übersteigen". Reviewed. -/
theorem anchor_AtTax26_yp2026_szFreigrenze : AtTax26.yp2026.szFreigrenze = 261500 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/estg_2026-07-01.txt (sha256 a58fc9bf0a24eab3, offset 641638), in force: EStG 1988, RIS Fassung vom 01.07.2026 (body = 2026 amounts; Anm. = 2027), § 41 Abs. 4: "jedoch höchstens 30% der 2 490 Euro (Anm. 2) übersteigenden Bemessungsgrundlage". Reviewed. -/
theorem anchor_AtTax26_yp2026_szGlideStart : AtTax26.yp2026.szGlideStart = 249000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/estg_2026-07-01.txt (sha256 a58fc9bf0a24eab3, offset 238780), in force: EStG 1988, RIS Fassung vom 01.07.2026 (body = 2026 amounts; Anm. = 2027), § 10 Abs. 1 Z 3 (Grundfreibetrag unchanged for 2026): "Bis zu einer Bemessungsgrundlage von 33 000 Euro, höchstens daher mit 4 950 Euro, steht der Gewinnfreibetrag dem Steuerpflichtigen für jedes Veranlagungsjahr einmal ohne Investitionserfordernis zu (Grundfreibetrag)". Reviewed. -/
theorem anchor_AtTax26_yp2026_gfb : AtTax26.yp2026.gfbBase = 3300000 ∧ AtTax26.gfbRate = 1500 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/estg_2026-07-01.txt (sha256 a58fc9bf0a24eab3, offset 1552197), in force: EStG 1988, RIS Fassung vom 01.07.2026 (body = 2026 amounts; Anm. = 2027), § 124b Z 475: no valorisation of the Kinderabsetzbetrag in 2026, so the 2025 amount 70,9 € (§ 33 Abs. 3 Anm.: BGBl. II Nr. 314/2024) stays: "§ 33 Abs. 3 Z 2 in der Fassung des Bundesgesetzes BGBl. I Nr. 174/2022 ist für die Kalenderjahre 2026 und 2027 nicht anzuwenden". Reviewed. -/
theorem anchor_AtTax26_yp2026_kab : AtTax26.yp2026.kabMonth = 7090 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/asvg_2026-07-01.txt (sha256 b2ae33236e3965a2, offset 919918), in force: ASVG, RIS Fassung vom 01.07.2026, § 108 Abs. 3 Anm. (tägliche Höchstbeitragsgrundlage 2026); § 45 Abs. 1: monthly = 30 x daily; § 54 Abs. 1: Sonderzahlungen 60 x daily: "gemäß BGBl. II Nr. 263/2025 für 2026: 231,00 €)". Reviewed. -/
theorem anchor_AtTax26_yp2026_hbgl : AtTax26.yp2026.hbglDay = 23100 ∧ AtTax26.yp2026.hbglMonth = 30 * 23100 ∧ AtTax26.yp2026.szCeiling = 60 * 23100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/asvg_2026-07-01.txt (sha256 b2ae33236e3965a2, offset 734390), in force: ASVG, RIS Fassung vom 01.07.2026, § 73 Abs. 1 Z 1 (6 % all of 2026): "bei Personen nach den §§ 8 Abs. 1 Z 1 lit. a, 572 Abs. 4 oder 600 Abs. 5 in der Höhe von 6%". Reviewed. -/
theorem anchor_AtTax26_yp2026_kvPen : AtTax26.yp2026.kvPenOld = 600 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/flag_2026-07-01.txt (sha256 842fe920587470ca, offset 68766), in force: FLAG 1967, RIS Fassung vom 01.07.2026 ("ab 1. Jänner 2026"), § 8 Abs. 2: "Die Familienbeihilfe beträgt monatlich ab 1. Jänner 2026 a) Litera a 138,4 € für jedes Kind ab Beginn des Kalendermonats der Geburt, b) Litera b 148 € für jedes Kind ab Beginn des Kalendermonats, in dem es das 3. Lebensjahr vollendet, c) Litera c 171,8 € für jedes Kind ab Beginn des Kalendermonats, in dem es das 10. Lebensjahr vollendet, d) Litera d 200,4 € für jedes Kind". Reviewed. -/
theorem anchor_AtTax26_yp2026_fb : AtTax26.yp2026.fb0 = 13840 ∧ AtTax26.yp2026.fb3 = 14800 ∧ AtTax26.yp2026.fb10 = 17180 ∧ AtTax26.yp2026.fb19 = 20040 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/flag_2026-07-01.txt (sha256 842fe920587470ca, offset 69311), in force: FLAG 1967, RIS Fassung vom 01.07.2026 ("ab 1. Jänner 2026"), § 8 Abs. 3: "a) Litera a für zwei Kinder gewährt wird, um 8,6 €, b) Litera b für drei Kinder gewährt wird, um 21,1 €, c) Litera c für vier Kinder gewährt wird, um 32,1 €, d) Litera d für fünf Kinder gewährt wird, um 38,9 €, e) Litera e für sechs Kinder gewährt wird, um 43,4 €, f) Litera f für sieben und mehr Kinder gewährt wird, um 63,1 €". Reviewed. -/
theorem anchor_AtTax26_yp2026_gs : AtTax26.yp2026.gs2 = 860 ∧ AtTax26.yp2026.gs3 = 2110 ∧ AtTax26.yp2026.gs4 = 3210 ∧ AtTax26.yp2026.gs5 = 3890 ∧ AtTax26.yp2026.gs6 = 4340 ∧ AtTax26.yp2026.gs7 = 6310 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/flag_2026-07-01.txt (sha256 842fe920587470ca, offset 76728), in force: FLAG 1967, RIS Fassung vom 01.07.2026 ("ab 1. Jänner 2026"), § 9: "Ab 1. Jänner 2026 beträgt der Mehrkindzuschlag 24,4 € monatlich für das dritte und jedes weitere Kind". Reviewed. -/
theorem anchor_AtTax26_yp2026_mkz : AtTax26.yp2026.mkzMonth = 2440 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/estg_2026-07-01.txt (sha256 a58fc9bf0a24eab3, offset 557425), in force: EStG 1988, RIS Fassung vom 01.07.2026 (body = 2026 amounts; Anm. = 2027), § 33 Abs. 3a Z 1: "für jeden Kalendermonat 166,68 Euro, b) Litera b nach Ablauf des Monats, in dem das Kind das 18. Lebensjahr vollendet, für jeden Kalendermonat 58,34 Euro". Reviewed. -/
theorem anchor_AtTax26_yp2026_fbp : AtTax26.yp2026.fbpU18 = 16668 ∧ AtTax26.yp2026.fbp18 = 5834 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/estg_2026-07-01.txt (sha256 a58fc9bf0a24eab3, offset 578059), in force: EStG 1988, RIS Fassung vom 01.07.2026 (body = 2026 amounts; Anm. = 2027), § 33 Abs. 8 Z 2 (Z 3: 80 % for pensioners): "sind 55% der Werbungskosten im Sinne des § 16 Abs. 1 Z 3 lit. a (ausgenommen Betriebsratsumlagen) und des § 16 Abs. 1 Z 4 und 5, höchstens aber 496 Euro jährlich". Reviewed. -/
theorem anchor_AtTax26_yp2026_svrRates : AtTax26.yp2026.svrRate = 5500 ∧ AtTax26.yp2026.svrPenRate = 8000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/estg_2026-07-01.txt (sha256 a58fc9bf0a24eab3, offset 576129), in force: EStG 1988, RIS Fassung vom 01.07.2026 (body = 2026 amounts; Anm. = 2027), § 33 Abs. 7: "Die Differenz zwischen 700 Euro und der Einkommensteuer nach Abs. 1 ist als Kindermehrbetrag zu erstatten". Reviewed. -/
theorem anchor_AtTax26_yp2026_kmb : AtTax26.yp2026.kmbPerChild = 70000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/asvg_2026-07-01.txt (sha256 b2ae33236e3965a2, offset 3512212), in force: ASVG § 810 (3) (BGBl. I Nr. 25/2025): the 2025 amount 551,1 € (§ 5 (2) Anm. 1) stays for 2026: "Der Betrag nach § 5 Abs. 2 erster Satz ist abweichend von § 5 Abs. 2 zweiter Satz für das Kalenderjahr 2026 nicht zu vervielfachen.". Reviewed. -/
theorem anchor_AtTax26_yp2026_geringfuegig_o8 : AtTax26.yp2026.geringfuegig = 55110 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/asvg_2026-07-01.txt (sha256 b2ae33236e3965a2, offset 3512212), in force: ASVG § 810 (3) (BGBl. I Nr. 25/2025): the 2025 amount 551,1 € (§ 5 (2) Anm. 1) stays for 2026: "Der Betrag nach § 5 Abs. 2 erster Satz ist abweichend von § 5 Abs. 2 zweiter Satz für das Kalenderjahr 2026 nicht zu vervielfachen.". Reviewed. -/
theorem anchor_AtTax26_geringfuegig_o8 : AtTax26.geringfuegig = 55110 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/estg_2026-07-01.txt (sha256 a58fc9bf0a24eab3, offset 641523), in force: EStG 1988, RIS Fassung vom 01.07.2026 (body = 2026 amounts; Anm. = 2027), § 41 Abs. 4: "Bis zu einem Jahressechstel von 25 000 Euro beträgt die Steuer 6% der 620 Euro übersteigenden Bemessungsgrundlage" -- text 25000 x 100 = 2500000. Reviewed. -/
theorem anchor_AtTax26_szGlideMaxSixth : AtTax26.szGlideMaxSixth = 2500000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/estg_2026-07-01.txt (sha256 a58fc9bf0a24eab3, offset 641523), in force: EStG 1988, RIS Fassung vom 01.07.2026 (body = 2026 amounts; Anm. = 2027), § 41 Abs. 4 (= § 67 Abs. 1): "Bis zu einem Jahressechstel von 25 000 Euro beträgt die Steuer 6% der 620 Euro übersteigenden Bemessungsgrundlage" -- text 620 x 100 = 62000. Reviewed. -/
theorem anchor_AtTax26_szFreibetrag : AtTax26.szFreibetrag = 62000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/estg_2026-07-01.txt (sha256 a58fc9bf0a24eab3, offset 641523), in force: EStG 1988, RIS Fassung vom 01.07.2026 (body = 2026 amounts; Anm. = 2027), § 41 Abs. 4 (= § 67 Abs. 1): "Bis zu einem Jahressechstel von 25 000 Euro beträgt die Steuer 6% der 620 Euro übersteigenden Bemessungsgrundlage" -- text 6 x 100 = 600. Reviewed. -/
theorem anchor_AtTax26_szRate : AtTax26.szRate = 600 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/estg_2026-07-01.txt (sha256 a58fc9bf0a24eab3, offset 629451), in force: EStG 1988, RIS Fassung vom 01.07.2026 (body = 2026 amounts; Anm. = 2027), § 39 Abs. 5 / § 41 Abs. 3: "ist von den nicht lohnsteuerpflichtigen Einkünften ein Veranlagungsfreibetrag bis zu 730 Euro abzuziehen" -- text 730 x 100 = 73000. Reviewed. -/
theorem anchor_AtTax26_vfb : AtTax26.vfb = 73000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/estg_2026-07-01.txt (sha256 a58fc9bf0a24eab3, offset 342648), in force: EStG 1988, RIS Fassung vom 01.07.2026 (body = 2026 amounts; Anm. = 2027), § 18 Abs. 1 Z 7: "insgesamt 10% des sich nach Verlustausgleich ergebenden Gesamtbetrages der Einkünfte". Reviewed. -/
theorem anchor_AtTax26_spendenCap : AtTax26.spendenCap = 10 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/estg_2026-07-01.txt (sha256 a58fc9bf0a24eab3, offset 477871), in force: EStG 1988, RIS Fassung vom 01.07.2026 (body = 2026 amounts; Anm. = 2027), § 27a Abs. 1 Z 1: "ausgenommen Ausgleichzahlungen und Leihgebühren gemäß § 27 Abs. 5 Z 4, einem besonderen Steuersatz von 25%" -- text 25 x 100 = 2500. Reviewed. -/
theorem anchor_AtTax26_kestBank : AtTax26.kestBank = 2500 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/estg_2026-07-01.txt (sha256 a58fc9bf0a24eab3, offset 478212), in force: EStG 1988, RIS Fassung vom 01.07.2026 (body = 2026 amounts; Anm. = 2027), § 27a Abs. 1 Z 2: "in allen anderen Fällen einem besonderen Steuersatz von 27,5%" -- text 27.5 x 100 = 2750. Reviewed. -/
theorem anchor_AtTax26_kestOther : AtTax26.kestOther = 2750 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/asvg_2026-07-01.txt (sha256 b2ae33236e3965a2, offset 599810), in force: ASVG, RIS Fassung vom 01.07.2026, § 51 Abs. 3 Z 1: "beläuft sich der Beitragsteil des/der Versicherten auf 3,87%" -- text 3.87 x 100 = 387. Reviewed. -/
theorem anchor_AtTax26_kvRate : AtTax26.kvRate = 387 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/asvg_2026-07-01.txt (sha256 b2ae33236e3965a2, offset 601429), in force: ASVG, RIS Fassung vom 01.07.2026, § 51 Abs. 3 Z 2: "in der Pensionsversicherung beläuft sich der Beitragsteil des (der) Versicherten auf 10,25%" -- text 10.25 x 100 = 1025. Reviewed. -/
theorem anchor_AtTax26_pvRate : AtTax26.pvRate = 1025 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/asvg_2026-07-01.txt (sha256 b2ae33236e3965a2, offset 734390), in force: ASVG, RIS Fassung vom 01.07.2026, § 73 Abs. 1 Z 1: "bei Personen nach den §§ 8 Abs. 1 Z 1 lit. a, 572 Abs. 4 oder 600 Abs. 5 in der Höhe von 6%" -- text 6 x 100 = 600. Reviewed. -/
theorem anchor_AtTax26_kvPenNew : AtTax26.kvPenNew = 600 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ampfg_2026-07-01.txt (sha256 e7d981bae7d5147e, offset 16592), in force: AMPFG, RIS Fassung vom 01.07.2026, § 2 Abs. 1; Abs. 3: employer and employee bear equal parts (5,9 / 2): "Der Arbeitslosenversicherungsbeitrag beträgt für Lehrlinge 2,3 vH und für die übrigen Versicherten 5,9 vH der Beitragsgrundlage". Reviewed. -/
theorem anchor_AtTax26_avRateFull : AtTax26.avRateFull * 2 = 590 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/estg_2026-07-01.txt (sha256 a58fc9bf0a24eab3, offset 707988), in force: EStG 1988, RIS Fassung vom 01.07.2026 (fetched by A1), in force 2026; § 67 Abs. 1: "1. Ziffer eins für die ersten 620 Euro 0%, 2. Ziffer 2 für die nächsten 24 380 Euro 6%, 3. Ziffer 3 für die nächsten 25 000 Euro 27%, 4. Ziffer 4 für die nächsten 33 333 Euro 35,75%.". Reviewed. -/
theorem anchor_AtTax26_szSchedule : AtTax26.szSchedule = TaxKernel.Schedule.ofList [(0, 0), (62000, 600), (2500000, 2700), (5000000, 3575)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/estg_2026-07-01.txt (sha256 a58fc9bf0a24eab3, offset 952897), in force: EStG 1988, RIS Fassung vom 01.07.2026 (fetched by A1), in force 2026; § 102 Abs. 3 (2026 amount): "dass dem Einkommen ein Betrag von 11 077 Euro (Anm. 1) hinzuzurechnen ist.". Reviewed. -/
theorem anchor_AtTax26_nrAddOf_2026 : AtTax26.nrAddOf { id := "a", year := 2026, raw := Lean.Json.mkObj [("adults", Lean.Json.arr #[Lean.Json.mkObj [("resident", Lean.Json.bool false)]])] } 0 false 100000 = 1107700 := by decide +kernel

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/flag_2026-07-01.txt (sha256 842fe920587470ca, offset 12622), in force: FLAG 1967, RIS Fassung vom 01.07.2026, § 2 Abs. 1 lit. a-b: "a) Litera a für minderjährige Kinder, b) Litera b für volljährige Kinder, die das 24. Lebensjahr noch nicht vollendet haben und die für einen Beruf ausgebildet". Reviewed. -/
theorem anchor_AtTax26_fbChildren : AtTax26.fbChildren { id := "a", children := [{ age := 17 }, { age := 18 }] } = [17] ∧ AtTax26.fbChildren { id := "a", children := [{ age := 23 }, { age := 24 }], raw := Lean.Json.mkObj [("atChildrenInEducation", Lean.Json.bool true)] } = [23] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tabstg_2026-07-01_20261211.txt (sha256 c5d94f577696d25a, offset 15542), in force: Tabaksteuergesetz 2022, RIS Fassung vom 01.07.2026, § 4 Abs. 1 Z 1 lit. e (1.2.2026-31.1.2027): "e)Litera e wenn die Tabaksteuerschuld nach dem 31. Jänner 2026 und vor dem 1. Februar 2027 entsteht, 32% des Kleinverkaufspreises und 85,50 Euro je 1 000 Stück;". Reviewed. -/
theorem anchor_AtGlobal_Y2026_Tobacco_cig26 : AtGlobal.Y2026.Tobacco.cig26.rates.map (fun r => (r.perUnitNum, r.perUnitDen, r.adValoremBp)) = [(855, 10000, 3200)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/estg_2026-07-01.txt (sha256 a58fc9bf0a24eab3, offset 478200), in force: EStG 1988, RIS Fassung vom 01.07.2026, § 27a Abs. 1 Z 2: "2. Ziffer 2 in allen anderen Fällen einem besonderen Steuersatz von 27,5% und sind bei der Berechnung der Einkommensteuer". Reviewed. -/
theorem anchor_AtGlobal_Capital_kest : AtGlobal.Capital.kest 10000 = 2750 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/estg_2026-07-01.txt (sha256 a58fc9bf0a24eab3, offset 524102), in force: EStG 1988, RIS Fassung vom 01.07.2026, § 30a Abs. 1: "(1) Absatz eins, Einkünfte aus der Veräußerung von Grundstücken im Sinne des § 30 unterliegen einem besonderen Steuersatz von 30%". Reviewed. -/
theorem anchor_AtGlobal_Capital_immoESt : AtGlobal.Capital.immoESt 10000 = 3000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/versstg_2026-07-01_20261211.txt (sha256 9b1a29382c41b0c1, offset 43890), in force: VersStG 1953 as in force on 1.7.2026 (RIS consolidated, saved by A6; § 6 last changed by BGBl. I Nr. 7/2025 from 1.4.2025, per Global law austria-law history): § 6 (1) Z 2 lit. a: per kW of the power less 45 kW, 0,25 / 0,35 / 0,45 EUR a month for the first 35 / next 25 / further kW, at least 10 kW (a year in cents): "a)Litera a rein elektrischem Antrieb je Kilowatt der um 45 Kilowatt verringerten Leistung des Elektromotors in Kilowatt –Strichaufzählung für die ersten 35 Kilowatt 0,25 Euro, –Strichaufzählung für die nächsten 25 Kilowatt 0,35 Euro, –Strichaufzählung und für die darüber hinausgehenden Kilowatt 0,45 Euro; es sind aber mindestens 10 Kilowatt anzusetzen;". Reviewed. -/
theorem anchor_AtGlobal_Other_p10atEvKw_a21 : AtGlobal.Other.p10atEvKw.amount 50 = 10 * 25 * 12 ∧ AtGlobal.Other.p10atEvKw.amount 60 = 15 * 25 * 12 ∧ AtGlobal.Other.p10atEvKw.amount 100 = (35 * 25 + 20 * 35) * 12 ∧ AtGlobal.Other.p10atEvKw.amount 150 = (35 * 25 + 25 * 35 + 45 * 45) * 12 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/versstg_2026-07-01_20261211.txt (sha256 9b1a29382c41b0c1, offset 44245), in force: VersStG 1953 as in force on 1.7.2026 (RIS consolidated, saved by A6; § 6 last changed by BGBl. I Nr. 7/2025 from 1.4.2025, per Global law austria-law history): § 6 (1) Z 2 lit. a: per kg of the own weight less 900 kg, 0,015 / 0,030 / 0,045 EUR a month for the first 500 / next 700 / further kg, at least 200 kg (a year in cents): "sowie je Kilogramm des um 900 Kilogramm verringerten Eigengewichts in Kilogramm –Strichaufzählung für die ersten 500 Kilogramm 0,015 Euro, –Strichaufzählung für die nächsten 700 Kilogramm 0,030 Euro, –Strichaufzählung und für die darüber hinausgehenden Kilogramm 0,045 Euro; es sind aber mindestens 200 Kilogramm anzusetzen;". Reviewed. -/
theorem anchor_AtGlobal_Other_p10atEvKg_a21 : AtGlobal.Other.p10atEvKg.amount 1000 = 200 * 15 * 12 / 10 ∧ AtGlobal.Other.p10atEvKg.amount 1400 = 500 * 15 * 12 / 10 ∧ AtGlobal.Other.p10atEvKg.amount 2500 = (500 * 15 + 700 * 30 + 400 * 45) * 12 / 10 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/versstg_2026-07-01_20261211.txt (sha256 9b1a29382c41b0c1, offset 44570), in force: VersStG 1953 as in force on 1.7.2026 (RIS consolidated, saved by A6; § 6 last changed by BGBl. I Nr. 7/2025 from 1.4.2025, per Global law austria-law history): § 6 (1) Z 2 lit. b: first registered before 1.10.2020, per kW of the power less 24 kW: 0,62 EUR for the first 66, 0,66 EUR for the further 20, 0,75 EUR above (a year in cents; the 6,20 EUR minimum is the VehicleTax minAmount 74, not part of this table): "b)Litera b anderem Antrieb, die vor dem 1. Oktober 2020 erstmalig zugelassen wurden, je Kilowatt der um 24 Kilowatt verringerten Leistung des Verbrennungsmotors in Kilowatt –Strichaufzählung für die ersten 66 Kilowatt 0,62 Euro, –Strichaufzählung für die weiteren 20 Kilowatt 0,66 Euro, –Strichaufzählung und für die darüber hinausgehenden Kilowatt 0,75 Euro, aber mindestens 6,20 Euro;". Reviewed. -/
theorem anchor_AtGlobal_Other_p10atOld_a21 : AtGlobal.Other.p10atOld.amount 100 = (66 * 62 + 10 * 66) * 12 ∧ AtGlobal.Other.p10atOld.amount 150 = (66 * 62 + 20 * 66 + 40 * 75) * 12 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/versstg_2026-07-01_20261211.txt (sha256 9b1a29382c41b0c1, offset 45276), in force: VersStG 1953 as in force on 1.7.2026 (RIS consolidated, saved by A6; § 6 last changed by BGBl. I Nr. 7/2025 from 1.4.2025, per Global law austria-law history): § 6 (1) Z 2 lit. c: 0,72 EUR a month per kW (or g CO2/km) above the deduction, at least 5 units (a year in cents); deduction 59 kW for first registration in 2026 (lit. c sublit. cc table): "aa)Sub-Litera, a, a extern aufladbarem Hybridelektroantrieb –Strichaufzählung 0,72 Euro je Kilowatt der um einen Abzugsbetrag gemäß sublit. cc erster Teilstrich verringerten Leistung des Verbrennungsmotors in Kilowatt sowie0,72 Euro je Kilowatt der um einen Abzugsbetrag gemäß Sub-Litera, c, c, erster Teilstrich verringerten Leistung des Verbrennungsmotors in Kilowatt sowie –Strichaufzählung 0,72 E". Reviewed. -/
theorem anchor_AtGlobal_Other_p10atMin5_a21 : (AtGlobal.Other.p10atMin5 59).amount 59 = 5 * 72 * 12 ∧ (AtGlobal.Other.p10atMin5 59).amount 62 = 5 * 72 * 12 ∧ (AtGlobal.Other.p10atMin5 59).amount 100 = (100 - 59) * 72 * 12 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/grestg1987_par7_gl_20261212.md (sha256 291e9c5850591e9c, offset 2999), in force: Global law austria-law@b35ce57 (RIS consolidated GrEStG 1987, version from 1.4.2026): § 7 (1) Z 3: 3,5 % in all other (entgeltliche) cases: "- 3. In allen übrigen Fällen beträgt die Steuer 3,5%.". Reviewed. -/
theorem anchor_AtGlobal_Property_d0_a21 : AtGlobal.Property.d0.sched = TaxKernel.Schedule.flat (35 * 10) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/grstg1955_par19_gl_20261212.md (sha256 8406ad7d16d65cd2, offset 256), in force: Global law austria-law@b35ce57 (RIS consolidated GrStG 1955, § 19 last changed by BGBl. I Nr. 59/2001): § 19 Z 2 general 2 per mille; lit. a one-family houses 0,5 / 1 per mille for the first 3 650 / next 7 300 EUR; lit. b rental and mixed 1 / 1,5 per mille for the first / next 3 650 EUR; lit. c other 1 per mille for the first 3 650 EUR (bp: 10 = 1 per mille): "2. bei Grundstücken (§ 1 Abs. 2 Z 2) allgemein 2 vom Tausend; diese Steuermeßzahl ermäßigt sich - a) bei Einfamilienhäusern für die ersten angefangenen oder vollen 3 650 Euro des Einheitswertes auf 0.5 vom Tausend, für die folgenden angefangenen oder vollen 7 300 Euro des Einheitswertes auf 1 vom Tausend, - b) bei Mietwohngrundstücken und bei gemischtgenutzten Grundstücken für die ersten angefange". Reviewed. -/
theorem anchor_AtGlobal_Property_messzahlWien_a21 : AtGlobal.Property.messzahlWien .home = ⟨[⟨0, 5⟩, ⟨3650, 10⟩, ⟨3650 + 7300, 20⟩]⟩ ∧ AtGlobal.Property.messzahlWien .realEstate = ⟨[⟨0, 10⟩, ⟨3650, 15⟩, ⟨3650 + 3650, 20⟩]⟩ ∧ AtGlobal.Property.messzahlWien .land = ⟨[⟨0, 10⟩, ⟨3650, 20⟩]⟩ := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/at_bgbl2025-ii-263_aufwertung2026_ris_20261127.txt (sha256 ef60bf4ef8d8f64a, offset 1630), in force: BGBl. II Nr. 263/2025 (Kundmachung of 28.11.2025, Aufwertung und Anpassung für das Kalenderjahr 2026; RIS authentic PDF, copied by A25 from exchange/law/AT + ARCHIVE_INDEX) § 1 Z 2: tägliche Höchstbeitragsgrundlage (§ 108 Abs. 3 ASVG) 231,00 € for 2026; ASVG § 45 Abs. 1 (at/law/asvg_2026-07-01.txt): a full calendar month counts as 30 days (6 930 €, the monthly figure § 7 prints for the B-KUVG); special payments up to 60 daily amounts a year (13 860 €, ASVG § 54 Abs. 1): "2. die tägliche Höchstbeitragsgrundlage auf Grund des § 108 Abs. 3 ASVG mit 231,00 €". Reviewed. -/
theorem anchor_AtGlobal_Y2026_Social_hbgl26_a25 : AtGlobal.Y2026.Social.hbgl26 = 12 * (30 * 231) + 60 * 231 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/at_bgbl2025-ii-263_aufwertung2026_ris_20261127.txt (sha256 ef60bf4ef8d8f64a, offset 1630), in force: BGBl. II Nr. 263/2025 (Kundmachung of 28.11.2025, Aufwertung und Anpassung für das Kalenderjahr 2026; RIS authentic PDF, copied by A25 from exchange/law/AT + ARCHIVE_INDEX) § 1 Z 2: tägliche Höchstbeitragsgrundlage (§ 108 Abs. 3 ASVG) 231,00 € for 2026; ASVG § 45 Abs. 1 (at/law/asvg_2026-07-01.txt): a full calendar month counts as 30 days (6 930 €, the monthly figure § 7 prints for the B-KUVG); special payments up to 60 daily amounts a year (13 860 €, ASVG § 54 Abs. 1); Wohnbauförderungsbeitrag ceiling 12 monthly HBGL (no special payments): "2. die tägliche Höchstbeitragsgrundlage auf Grund des § 108 Abs. 3 ASVG mit 231,00 €". Reviewed. -/
theorem anchor_AtGlobal_Y2026_Social_cWBF_a25 : AtGlobal.Y2026.Social.cWBF.ceiling = 12 * (30 * 231) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/asvg_2026-07-01.txt (sha256 b2ae33236e3965a2, offset 599810), in force: ASVG § 51 (3) Z 1 lit. a, RIS Fassung vom 01.07.2026 (the ceiling 90300 of this 2025 key is the 2025 Höchstbeitragsgrundlage and is not anchored here): "beläuft sich der Beitragsteil des/der Versicherten auf 3,87%, des Dienstgebers/der Dienstgeberin auf 3,78%". Reviewed. -/
theorem anchor_AtGlobal_Social_c0_a28 : AtGlobal.Social.c0.sched = TaxKernel.Schedule.flat 378 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/asvg_2026-07-01.txt (sha256 b2ae33236e3965a2, offset 601429), in force: ASVG § 51 (3) Z 2, RIS Fassung vom 01.07.2026 (the ceiling 90300 of this 2025 key is the 2025 Höchstbeitragsgrundlage and is not anchored here): "in der Pensionsversicherung beläuft sich der Beitragsteil des (der) Versicherten auf 10,25%, des Dienstgebers auf 12,55%". Reviewed. -/
theorem anchor_AtGlobal_Social_c1_a28 : AtGlobal.Social.c1.sched = TaxKernel.Schedule.flat 1255 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/flag_2026-07-01.txt (sha256 842fe920587470ca, offset 226873), in force: FLAG 1967 § 41 (5), RIS Fassung vom 01.07.2026: "Ab dem Kalenderjahr 2025 beträgt der Beitrag 3,7 v.H. der Beitragsgrundlage". Reviewed. -/
theorem anchor_AtGlobal_Social_c2_a28 : AtGlobal.Social.c2.sched = TaxKernel.Schedule.flat 370 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ampfg_2026-07-01.txt (sha256 e7d981bae7d5147e, offset 16662), in force: AMPFG § 2 (1) and (3) (employer half of 5,9 vH), RIS Fassung vom 01.07.2026 (the ceiling 90300 of this 2025 key is the 2025 Höchstbeitragsgrundlage and is not anchored here): "für die übrigen Versicherten 5,9 vH der Beitragsgrundlage. Die Beitragsgrundlage für Pflichtversicherte entspricht der nach dem Allgemeinen Sozialversicherungsgesetz (ASVG), BGBl. Nr. 189/1955 , geltenden allgemeinen Beitragsgrundlage bis zur Höhe der gemäß § 45 ASVG festgelegten Höchstbeitragsgrundlage. Beitragsgrundlage für gemäß § 3 Abs. 1 AlVG versicherte Personen ist nach Wahl der versicherte". Reviewed. -/
theorem anchor_AtGlobal_Social_c3_a28 : AtGlobal.Social.c3.sched = TaxKernel.Schedule.flat 295 ∧ 2 * 295 = 590 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/asvg_2026-07-01.txt (sha256 b2ae33236e3965a2, offset 598687), in force: ASVG § 51 (1) Z 2, RIS Fassung vom 01.07.2026 (the ceiling 90300 of this 2025 key is the 2025 Höchstbeitragsgrundlage and is not anchored here): "in der Unfallversicherung 1,1% der allgemeinen Beitragsgrundlage". Reviewed. -/
theorem anchor_AtGlobal_Social_cUV_a28 : AtGlobal.Social.cUV.sched = TaxKernel.Schedule.flat 110 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/at_bgbl2025-ii-263_aufwertung2026_ris_20261127.txt (sha256 ef60bf4ef8d8f64a, offset 10908), in force: BGBl. II Nr. 263/2025 (Kundmachung 28.11.2025, Kalenderjahr 2026) § 3: Höchstbeitragsgrundlage § 48 GSVG 8 085,00 € a month: "Höchstbeitragsgrundlage nach § 48 GSVG mit 8 085,00 €". Reviewed. -/
theorem anchor_AtTax26_yp2026_gsvgMax_o8 : AtTax26.yp2026.gsvgMaxMonth = 808500 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/at_bgbl2025-ii-263_aufwertung2026_ris_20261127.txt (sha256 ef60bf4ef8d8f64a, offset 6904), in force: BGBl. II Nr. 263/2025 Art. 1 § 1 (feste Beträge nach § 108 Abs. 6 ASVG) Z 10: § 74 Abs. 1 Z 1 ASVG 12,95 € for 2026 (UV Beitrag of self-employed, applied via GSVG): "im § 74 Abs. 1 Z 1 statt 12,07 € mit 12,95 €". Reviewed. -/
theorem anchor_AtTax26_yp2026_gsvgUv_o8 : AtTax26.yp2026.gsvgUvMonth = 1295 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/asvg_2026-07-01.txt (sha256 b2ae33236e3965a2, offset 762628), in force: ASVG § 73 Abs. 1 Z 1 (RIS Fassung vom 01.07.2026): KV-Beitrag von Pensionen 6 % for all 2026 months (yp2026 kvPenOld = kvPenNew = 600 bp): "in der Höhe von 6%, bei Personen nach den Paragraphen 8". Reviewed. -/
theorem anchor_AtTax26_kvPension_o8 : AtTax26.yp2026.kvPenOld = 600 ∧ AtTax26.yp2026.kvPenNew = 600 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sachbezugswertevo_par4_gl_20261213.md (sha256 cc4ee2059ba1e2b4, offset 830), in force: Sachbezugswerteverordnung § 4 (BGBl. II 416/2001 as amended, last BGBl. II 70/2023 era), in force 2026: "von 141 Gramm pro Kilometer gilt im Kalenderjahr 2020". Reviewed. -/
theorem anchor_At_atCo2Base_o8 : AtGlobal.HouseholdConcepts.atCo2Base = 141 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sachbezugswertevo_par4_gl_20261213.md (sha256 cc4ee2059ba1e2b4, offset 1029), in force: Sachbezugswerteverordnung § 4 (BGBl. II 416/2001 as amended, last BGBl. II 70/2023 era), in force 2026: "um jährlich 3 Gramm". Reviewed. -/
theorem anchor_At_atCo2Step_o8 : AtGlobal.HouseholdConcepts.atCo2Step = 3 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sachbezugswertevo_par4_gl_20261213.md (sha256 cc4ee2059ba1e2b4, offset 323), in force: Sachbezugswerteverordnung § 4 (BGBl. II 416/2001 as amended, last BGBl. II 70/2023 era), in force 2026: "ein Sachbezug von 2% der tatsächlichen Anschaffungskosten". Reviewed. -/
theorem anchor_At_atCarPctHigh_o8 : AtGlobal.HouseholdConcepts.atCarPctHigh = 200 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sachbezugswertevo_par4_gl_20261213.md (sha256 cc4ee2059ba1e2b4, offset 457), in force: Sachbezugswerteverordnung § 4 (BGBl. II 416/2001 as amended, last BGBl. II 70/2023 era), in force 2026: "maximal 960 Euro monatlich". Reviewed. -/
theorem anchor_At_atCarCapHigh_o8 : AtGlobal.HouseholdConcepts.atCarCapHigh = 960 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sachbezugswertevo_par4_gl_20261213.md (sha256 cc4ee2059ba1e2b4, offset 615), in force: Sachbezugswerteverordnung § 4 (BGBl. II 416/2001 as amended, last BGBl. II 70/2023 era), in force 2026: "ein Sachbezug von 1,5% der tatsächlichen Anschaffungskosten". Reviewed. -/
theorem anchor_At_atCarPctLow_o8 : AtGlobal.HouseholdConcepts.atCarPctLow = 150 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sachbezugswertevo_par4_gl_20261213.md (sha256 cc4ee2059ba1e2b4, offset 751), in force: Sachbezugswerteverordnung § 4 (BGBl. II 416/2001 as amended, last BGBl. II 70/2023 era), in force 2026: "maximal 720 Euro monatlich". Reviewed. -/
theorem anchor_At_atCarCapLow_o8 : AtGlobal.HouseholdConcepts.atCarCapLow = 720 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sachbezugswertevo_par4_gl_20261213.md (sha256 cc4ee2059ba1e2b4, offset 3430), in force: Sachbezugswerteverordnung § 4 (BGBl. II 416/2001 as amended, last BGBl. II 70/2023 era), in force 2026: "nicht mehr als 500 km". Reviewed. -/
theorem anchor_At_atCarHalfKmMonth_o8 : AtGlobal.HouseholdConcepts.atCarHalfKmMonth = 500 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/at_bgbl2025-ii-263_aufwertung2026_ris_20261127.txt (sha256 ef60bf4ef8d8f64a, offset 1633), in force: BGBl. II Nr. 263/2025 § 1 Z 2, for calendar year 2026: "die tägliche Höchstbeitragsgrundlage auf Grund des § 108 Abs. 3 ASVG mit 231,00 €". Reviewed. -/
theorem anchor_At_hbglDay26_o8 : AtGlobal.Y2026.Social.hbglDay26 = 231 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/asvg_2026-07-01.txt (sha256 b2ae33236e3965a2, offset 3512212), in force: ASVG § 810 (3) (BGBl. I Nr. 25/2025): the 2025 amount 551,1 € (§ 5 (2) Anm. 1) stays for 2026: "Der Betrag nach § 5 Abs. 2 erster Satz ist abweichend von § 5 Abs. 2 zweiter Satz für das Kalenderjahr 2026 nicht zu vervielfachen.". Reviewed. -/
theorem anchor_At_geringfuegigMonth_o8 : AtGlobal.Social.geringfuegigMonth = 55110 := by decide
