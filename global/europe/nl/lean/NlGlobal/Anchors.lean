import NlGlobal.Consumption
import NlGlobal.Corporate
import NlGlobal.CxxConcepts
import NlGlobal.Property
import NlGlobal.PurchaseValue
import NlGlobal.Social
import NlGlobal.Y2026.Consumption
import NlGlobal.Y2026.MrbAuthority
import NlGlobal.Y2026.Other
import NlGlobal.Y2026.Pit.Household
import NlGlobal.Y2026.Pit.Params
import NlGlobal.Y2026.Pit.Years
import NlGlobal.Y2026.Property
import NlGlobal.Y2026.Social
import NlGlobal.Y2026.Transfers

/-!
# NlGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x100, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/wetob_bwb_2026-01-01_0.txt (sha256 15090a7608c63203, offset 51956), in force: Wet op de omzetbelasting 1968 (BWBR0002629) art. 9 lid 1-2, BWB toestand 2026-01-01_0: "Artikel 9 1 De belasting bedraagt 21 percent. 2 In afwijking van het eerste lid bedraagt de belasting: a. 9 percent voor leveringen van goederen en diensten, genoemd in de bij deze wet behorende tabel I". Reviewed. -/
theorem anchor_NlGlobal_Consumption_vat_2026 : (NlGlobal.Consumption.vatForYear 2026).standard = 2100 ∧ (NlGlobal.Consumption.vatForYear 2026).reduced = 900 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/vpb_bwb_2026-01-01_0.txt (sha256 f5b933a66d8c3215, offset 354278), in force: Wet Vpb 1969 (BWBR0002672) art. 22 lid 1, BWB toestand 2026-01-01_0 (rates join the amounts in the number scanner: text_values are the amounts; 38 000 = 19 % x 200 000): "I II III IV – € 200.000 – 19% € 200.000 – € 38.000 25,8%". Reviewed. -/
theorem anchor_NlGlobal_Corporate_cit : NlGlobal.Corporate.cit.sched = TaxKernel.Schedule.ofList [(0, 1900), (200000, 2580)] ∧ 19 * 200000 / 100 = 38000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ib2001_bwb_2026-02-21_0.txt (sha256 6d4f7fc57bcafd25, offset 29766), in force: Wet IB 2001 (BWBR0011353), BWB toestand 2026-02-21_0 (official KOOP repository), amounts from 1.1.2026 (Stcrt. 2025, 40487), art. 2.10 lid 1 (text_values: the isolated cells; adjacent cells join in the number scanner): "I II III IV - € 38.883 – 8,10% € 38.883 € 78.426 € 3.149 37,56% € 78.426 – € 18.001 49,50%". Reviewed. -/
theorem anchor_NLTax26_y2026_t210 : NLTax26.y2026.t210.b1 = 3888300 ∧ NLTax26.y2026.t210.b2 = 7842600 ∧ NLTax26.y2026.t210.c2 = 314900 ∧ NLTax26.y2026.t210.c3 = 1800100 ∧ NLTax26.y2026.t210.r1 = 810 ∧ NLTax26.y2026.t210.r2 = 3756 ∧ NLTax26.y2026.t210.r3 = 4950 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ib2001_bwb_2026-02-21_0.txt (sha256 6d4f7fc57bcafd25, offset 32127), in force: Wet IB 2001 (BWBR0011353), BWB toestand 2026-02-21_0 (official KOOP repository), amounts from 1.1.2026 (Stcrt. 2025, 40487), art. 2.10a lid 1: "I II III IV - € 41.123 – 8,10% € 41.123 € 78.426 € 3.330 37,56% € 78.426 – € 17.341 49,50%". Reviewed. -/
theorem anchor_NLTax26_y2026_t210a : NLTax26.y2026.t210a.b1 = 4112300 ∧ NLTax26.y2026.t210a.b2 = 7842600 ∧ NLTax26.y2026.t210a.c2 = 333000 ∧ NLTax26.y2026.t210a.c3 = 1734100 ∧ NLTax26.y2026.t210a.r1 = 810 ∧ NLTax26.y2026.t210a.r2 = 3756 ∧ NLTax26.y2026.t210a.r3 = 4950 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ib2001_bwb_2026-02-21_0.txt (sha256 6d4f7fc57bcafd25, offset 30113), in force: Wet IB 2001 (BWBR0011353), BWB toestand 2026-02-21_0 (official KOOP repository), amounts from 1.1.2026 (Stcrt. 2025, 40487), art. 2.10 lid 2: "het op basis van het eerste lid bepaalde bedrag vermeerderd met 11,94% van het bedrag". Reviewed. -/
theorem anchor_NLTax26_y2026_grondslagRate : NLTax26.y2026.grondslagRate = 1194 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ib2001_bwb_2026-02-21_0.txt (sha256 6d4f7fc57bcafd25, offset 36090), in force: Wet IB 2001 (BWBR0011353), BWB toestand 2026-02-21_0 (official KOOP repository), amounts from 1.1.2026 (Stcrt. 2025, 40487), art. 2.12: "I II III IV – € 68.843 – 24,5% € 68.843 – € 16.866 31%". Reviewed. -/
theorem anchor_NLTax26_y2026_box2 : NLTax26.y2026.box2B1 = 6884300 ∧ NLTax26.y2026.box2C2 = 1686600 ∧ NLTax26.y2026.box2R1 = 2450 ∧ NLTax26.y2026.box2R2 = 3100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ib2001_bwb_2026-02-21_0.txt (sha256 6d4f7fc57bcafd25, offset 36378), in force: Wet IB 2001 (BWBR0011353), BWB toestand 2026-02-21_0 (official KOOP repository), amounts from 1.1.2026 (Stcrt. 2025, 40487), art. 2.13: "( afdeling 5.1 respectievelijk afdeling 7.4 ) bedraagt 36%". Reviewed. -/
theorem anchor_NLTax26_y2026_box3Rate : NLTax26.y2026.box3Rate = 3600 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ib2001_bwb_2026-02-21_0.txt (sha256 6d4f7fc57bcafd25, offset 483557), in force: Wet IB 2001 (BWBR0011353), BWB toestand 2026-02-21_0 (official KOOP repository), amounts from 1.1.2026 (Stcrt. 2025, 40487), art. 5.2 lid 2 (from 2026-02-21; bank rate 1,37 % there is the 2025 definitive rate, the 2026 bank rate is set after the year, art. 10.6ter): "en 6% van de waarde van de overige bezittingen op de peildatum, verminderd met 2,70% van de waarde van de schulden". Reviewed. -/
theorem anchor_NLTax26_y2026_box3Other : NLTax26.y2026.box3Other = 600 ∧ NLTax26.y2026.box3Debt = 270 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ib2001_bwb_2026-02-21_0.txt (sha256 6d4f7fc57bcafd25, offset 494805), in force: Wet IB 2001 (BWBR0011353), BWB toestand 2026-02-21_0 (official KOOP repository), amounts from 1.1.2026 (Stcrt. 2025, 40487), art. 5.5: "Het heffingvrije vermogen bedraagt € 59.357". Reviewed. -/
theorem anchor_NLTax26_y2026_hvv : NLTax26.y2026.hvv = 5935700 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ib2001_bwb_2026-02-21_0.txt (sha256 6d4f7fc57bcafd25, offset 489614), in force: Wet IB 2001 (BWBR0011353), BWB toestand 2026-02-21_0 (official KOOP repository), amounts from 1.1.2026 (Stcrt. 2025, 40487), art. 5.3 lid 3 f: "alleen in aanmerking worden genomen voorzover de gezamenlijke waarde daarvan meer bedraagt dan € 3.800". Reviewed. -/
theorem anchor_NLTax26_y2026_debtThreshold : NLTax26.y2026.debtThreshold = 380000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ib2001_bwb_2026-02-21_0.txt (sha256 6d4f7fc57bcafd25, offset 626420), in force: Wet IB 2001 (BWBR0011353), BWB toestand 2026-02-21_0 (official KOOP repository), amounts from 1.1.2026 (Stcrt. 2025, 40487), art. 8.10 lid 2 (reduced on the verzamelinkomen): "De algemene heffingskorting bedraagt € 3.115, verminderd, doch niet verder dan tot nihil, met 6,398% van het gedeelte van het verzamelinkomen dat meer bedraagt dan € 29.736". Reviewed. -/
theorem anchor_NLTax26_y2026_ahk : NLTax26.y2026.ahkMax = 311500 ∧ NLTax26.y2026.ahkRate = 6398 ∧ NLTax26.y2026.ahkStart = 2973600 ∧ NLTax26.y2026.ahkOnVi = true := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ib2001_bwb_2026-02-21_0.txt (sha256 6d4f7fc57bcafd25, offset 626841), in force: Wet IB 2001 (BWBR0011353), BWB toestand 2026-02-21_0 (official KOOP repository), amounts from 1.1.2026 (Stcrt. 2025, 40487), art. 8.11 lid 2 (pcm = 1/1000 %): "a. 8,324% van het arbeidsinkomen met een maximum van € 996, vermeerderd met: b. 31,009% van het arbeidsinkomen voor zover dat meer bedraagt dan € 11.965, waarbij de som van de bedragen berekend op de voet van de onderdelen a en b niet meer bedraagt dan € 5.300, alsmede vermeerderd met: c. 1,950% van het arbeidsinkomen voor zover dat meer bedraagt dan € 25.845, waarbij de som van de bedragen bereke". Reviewed. -/
theorem anchor_NLTax26_y2026_ak : NLTax26.y2026.akRateA = 8324 ∧ NLTax26.y2026.akCapA = 99600 ∧ NLTax26.y2026.akRateB = 31009 ∧ NLTax26.y2026.akStartB = 1196500 ∧ NLTax26.y2026.akCapB = 530000 ∧ NLTax26.y2026.akRateC = 1950 ∧ NLTax26.y2026.akStartC = 2584500 ∧ NLTax26.y2026.akCapC = 568500 ∧ NLTax26.y2026.akRateD = 6510 ∧ NLTax26.y2026.akStartD = 4559200 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ib2001_bwb_2026-02-21_0.txt (sha256 6d4f7fc57bcafd25, offset 629420), in force: Wet IB 2001 (BWBR0011353), BWB toestand 2026-02-21_0 (official KOOP repository), amounts from 1.1.2026 (Stcrt. 2025, 40487), art. 8.14a lid 2: "De inkomensafhankelijke combinatiekorting bedraagt 11,45% van het arbeidsinkomen , voor zover dat bij de belastingplichtige meer beloopt dan € 6.239, doch niet meer dan € 3.032". Reviewed. -/
theorem anchor_NLTax26_y2026_iack : NLTax26.y2026.iackRate = 11450 ∧ NLTax26.y2026.iackStart = 623900 ∧ NLTax26.y2026.iackMax = 303200 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ib2001_bwb_2026-02-21_0.txt (sha256 6d4f7fc57bcafd25, offset 631921), in force: Wet IB 2001 (BWBR0011353), BWB toestand 2026-02-21_0 (official KOOP repository), amounts from 1.1.2026 (Stcrt. 2025, 40487), art. 8.17 lid 2: "De ouderenkorting bedraagt € 2.067, verminderd, doch niet verder dan tot nihil, met 15% van het verzamelinkomen voor zover dat meer bedraagt dan € 46.002". Reviewed. -/
theorem anchor_NLTax26_y2026_ok : NLTax26.y2026.okMax = 206700 ∧ NLTax26.y2026.okRate = 15000 ∧ NLTax26.y2026.okStart = 4600200 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ib2001_bwb_2026-02-21_0.txt (sha256 6d4f7fc57bcafd25, offset 632595), in force: Wet IB 2001 (BWBR0011353), BWB toestand 2026-02-21_0 (official KOOP repository), amounts from 1.1.2026 (Stcrt. 2025, 40487), art. 8.18 lid 2: "De alleenstaande ouderenkorting bedraagt € 540". Reviewed. -/
theorem anchor_NLTax26_y2026_aok : NLTax26.y2026.aokAmount = 54000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/wkb_bwb_2026-07-01_0.txt (sha256 0d06f150704a9c3b, offset 3512), in force: Wet op het kindgebonden budget (BWBR0022751), BWB toestand 2026-07-01_0, art. 2 lid 2, 4, 5: "a. indien de ouder aanspraak heeft voor een kind: € 2.580; b. indien de ouder aanspraak heeft voor twee of meer kinderen: € 2.580 per kind voor het tweede of volgende kind. 3 Een ouder heeft aanspraak op een verhoging van het kindgebonden budget in een berekeningsjaar voor een kind met ingang van de kalendermaand na de maand waarin dat kind de leeftijd van 12 jaar heeft bereikt. 4 Voor een kind da". Reviewed. -/
theorem anchor_NLTax26_y2026_kgb : NLTax26.y2026.kgbBase 1 = 258000 ∧ NLTax26.y2026.kgbBase 3 = 3 * 258000 ∧ NLTax26.y2026.kgb12 = 72400 ∧ NLTax26.y2026.kgb16 = 96400 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/wkb_bwb_2026-07-01_0.txt (sha256 0d06f150704a9c3b, offset 4217), in force: Wet op het kindgebonden budget (BWBR0022751), BWB toestand 2026-07-01_0, art. 2 lid 6-8 (rate in pcm): "De ouder die geen partner heeft, heeft aanspraak op een verhoging van het kindgebonden budget van € 3.416. 7 Bij een toetsingsinkomen van de ouder die geen partner heeft, van meer dan het drempelinkomen wordt de som van de bedragen waarop recht bestaat op grond van het tweede, vierde, vijfde en zesde lid verminderd met 7,60% van het verschil tussen het toetsingsinkomen en het drempelinkomen. 8 Bij". Reviewed. -/
theorem anchor_NLTax26_y2026_kgbAlo : NLTax26.y2026.kgbAlo = 341600 ∧ NLTax26.y2026.kgbRate = 7600 ∧ NLTax26.y2026.kgbPartnerExtra = 940500 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/wkb_bwb_2026-07-01_0.txt (sha256 0d06f150704a9c3b, offset 2019), in force: Wet op het kindgebonden budget (BWBR0022751), BWB toestand 2026-07-01_0, art. 1 lid 4: "meer bedraagt dan € 146.011 of, indien de ouder het gehele berekeningsjaar dezelfde partner heeft, de gezamenlijke rendementsgrondslag, bedoeld in artikel 5.3 van de Wet inkomstenbelasting 2001, van de ouder en zijn partner aan het begin van het berekeningsjaar meer bedraagt dan € 184.633". Reviewed. -/
theorem anchor_NLTax26_y2026_kgbWealth : NLTax26.y2026.kgbWealthSingle = 14601100 ∧ NLTax26.y2026.kgbWealthPartners = 18463300 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/wml_bwb_2026-01-01_0.txt (sha256 4a9e230783ee6d60, offset 11699), in force: Wet minimumloon (BWBR0002638) art. 8 lid 1 b, toestand 2026-01-01_0; Wkb art. 1 lid 1 d: drempelinkomen = 108 % x 12 x that amount (tenths of a cent): "per 1 januari 2026: € 2.294,40". Reviewed. -/
theorem anchor_NLTax26_y2026_kgbDrempel : NLTax26.y2026.kgbDrempelMilli = 108 * 12 * 229440 / 10 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/akw_bwb_2026-01-01_0.txt (sha256 74d0c96faaec827d, offset 20797), in force: AKW (BWBR0002368) art. 12 lid 3, toestand 2026-01-01_0 (quarters 1-2): "a. jonger is dan 6 jaar: € 295,07 b. 6 jaar of ouder, maar jonger is dan 12 jaar: € 358,30 en c. 12 jaar en ouder, maar jonger is dan 18 jaar: € 421,53". Reviewed. -/
theorem anchor_NLTax26_y2026_kbQ1 : NLTax26.y2026.kbQ1 0 = 29507 ∧ NLTax26.y2026.kbQ1 5 = 29507 ∧ NLTax26.y2026.kbQ1 6 = 35830 ∧ NLTax26.y2026.kbQ1 11 = 35830 ∧ NLTax26.y2026.kbQ1 12 = 42153 ∧ NLTax26.y2026.kbQ1 17 = 42153 ∧ NLTax26.y2026.kbQ1 18 = 0 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/akw_bwb_2026-07-01_0.txt (sha256 9ddac0252cab189f, offset 20797), in force: AKW (BWBR0002368) art. 12 lid 3, toestand 2026-07-01_0 (quarters 3-4): "a. jonger is dan 6 jaar: € 298,40 b. 6 jaar of ouder, maar jonger is dan 12 jaar: € 362,35 en c. 12 jaar en ouder, maar jonger is dan 18 jaar: € 426,29". Reviewed. -/
theorem anchor_NLTax26_y2026_kbQ3 : NLTax26.y2026.kbQ3 0 = 29840 ∧ NLTax26.y2026.kbQ3 5 = 29840 ∧ NLTax26.y2026.kbQ3 6 = 36235 ∧ NLTax26.y2026.kbQ3 11 = 36235 ∧ NLTax26.y2026.kbQ3 12 = 42629 ∧ NLTax26.y2026.kbQ3 17 = 42629 ∧ NLTax26.y2026.kbQ3 18 = 0 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ib2001_bwb_2026-02-21_0.txt (sha256 6d4f7fc57bcafd25, offset 210009), in force: Wet IB 2001 (BWBR0011353), BWB toestand 2026-02-21_0 (official KOOP repository), amounts from 1.1.2026 (Stcrt. 2025, 40487), art. 3.79a (rate in pcm, 12,7 % = 12 700): "De MKB-winstvrijstelling bedraagt 12,7%". Reviewed. -/
theorem anchor_NLTax26_mkbRate : NLTax26.mkbRate = 12700 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ib2001_bwb_2026-02-21_0.txt (sha256 6d4f7fc57bcafd25, offset 582141), in force: Wet IB 2001 (BWBR0011353), BWB toestand 2026-02-21_0 (official KOOP repository), amounts from 1.1.2026 (Stcrt. 2025, 40487), art. 6.39 lid 1: "voor zover zij samen zowel € 60 als 1% van het verzamelinkomen" -- text 60 x 100 = 6000. Reviewed. -/
theorem anchor_NLTax26_giftFloor : NLTax26.giftFloor = 6000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ib2001_bwb_2026-02-21_0.txt (sha256 6d4f7fc57bcafd25, offset 632001), in force: Wet IB 2001 (BWBR0011353), BWB toestand 2026-02-21_0 (official KOOP repository), amounts from 1.1.2026 (Stcrt. 2025, 40487), art. 8.17 lid 2 (pcm): "met 15% van het verzamelinkomen voor zover dat meer bedraagt dan € 46.002". Reviewed. -/
theorem anchor_NLTax26_okRate : NLTax26.okRate = 15 * 1000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/akw_bwb_2026-01-01_0.txt (sha256 74d0c96faaec827d, offset 20797), in force: Algemene Kinderbijslagwet art. 12 lid 3, BWBR0002368 versie 2026-01-01 (KOOP repository): "a. jonger is dan 6 jaar: € 295,07 b. 6 jaar of ouder, maar jonger is dan 12 jaar: € 358,30 en c. 12 jaar en ouder, maar jonger is dan 18 jaar: € 421,53". Reviewed. -/
theorem anchor_NLTax26_kb2026Q1 : NLTax26.kb2026Q1 0 = 29507 ∧ NLTax26.kb2026Q1 5 = 29507 ∧ NLTax26.kb2026Q1 6 = 35830 ∧ NLTax26.kb2026Q1 11 = 35830 ∧ NLTax26.kb2026Q1 12 = 42153 ∧ NLTax26.kb2026Q1 17 = 42153 ∧ NLTax26.kb2026Q1 18 = 0 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/akw_bwb_2026-07-01_0.txt (sha256 9ddac0252cab189f, offset 20797), in force: Algemene Kinderbijslagwet art. 12 lid 3, BWBR0002368 versie 2026-07-01 (KOOP repository): "a. jonger is dan 6 jaar: € 298,40 b. 6 jaar of ouder, maar jonger is dan 12 jaar: € 362,35 en c. 12 jaar en ouder, maar jonger is dan 18 jaar: € 426,29". Reviewed. -/
theorem anchor_NLTax26_kb2026Q3 : NLTax26.kb2026Q3 0 = 29840 ∧ NLTax26.kb2026Q3 5 = 29840 ∧ NLTax26.kb2026Q3 6 = 36235 ∧ NLTax26.kb2026Q3 11 = 36235 ∧ NLTax26.kb2026Q3 12 = 42629 ∧ NLTax26.kb2026Q3 17 = 42629 ∧ NLTax26.kb2026Q3 18 = 0 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/wkb_bwb_2026-07-01_0.txt (sha256 0d06f150704a9c3b, offset 3512), in force: Wet op het kindgebonden budget art. 2 lid 2, BWBR0019150? (KOOP repository versie 2026-07-01; same amount since 1.1.2026): "a. indien de ouder aanspraak heeft voor een kind: € 2.580; b. indien de ouder aanspraak heeft voor twee of meer kinderen: € 2.580 per kind voor het tweede of volgende kind.". Reviewed. -/
theorem anchor_NLTax26_kgbBase2026 : NLTax26.kgbBase2026 1 = 258000 ∧ NLTax26.kgbBase2026 2 = 2 * 258000 ∧ NLTax26.kgbBase2026 4 = 4 * 258000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zorgtoeslag_bwb_2026-01-01_0_20261211.txt (sha256 066125cf3e48bed7, offset 4975), in force: Wet op de zorgtoeslag art. 3 lid 1, BWBR0018451 versie 2026-01-01 (KOOP repository); the art. 2 lid 3 percentages 1,912 / 4,289 / 13,730 % are in the same text, the standaardpremie 2.119 EUR (Regeling 2026) is not saved: "bestaat geen aanspraak op een zorgtoeslag indien de rendementsgrondslag, bedoeld in artikel 5.3 van de Wet inkomstenbelasting 2001, van de verzekerde aan het begin van het berekeningsjaar meer bedraagt dan € 146.011 of, indien de verzekerde het gehele berekeningsjaar dezelfde partner heeft, de gezamenlijke rendementsgrondslag, bedoeld in artikel 5.3, van de Wet inkomstenbelasting 2001, van de verz". Reviewed. -/
theorem anchor_NLTax26_zorgtoeslag26_wealth : 0 < NLTax26.zorgtoeslag26 false 2500000 14601100 ∧ NLTax26.zorgtoeslag26 false 2500000 14601200 = 0 ∧ 0 < NLTax26.zorgtoeslag26 true 2500000 18463300 ∧ NLTax26.zorgtoeslag26 true 2500000 18463400 = 0 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/belastingdienst_mrb_tarieven_20261211.js (sha256 b3f1f517623242ac, offset 229769), in force: Belastingdienst motorrijtuigenbelasting-tarieven.js 2026 (sha256 b3f1f517...), parsed by the build tools "dataNH[0]="1#33#117#23#33#131"". Reviewed. -/
theorem anchor_NlGlobal_Y2026_MrbAuthority_tableNHPetrol_A4 : NlGlobal.Y2026.MrbAuthority.tableNHPetrol.bands = NlTableAnchors.expectedNHPetrol := NlGlobal.Y2026.MrbAuthority.tableNH_matches_source.1

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/belastingdienst_mrb_tarieven_20261211.js (sha256 b3f1f517623242ac, offset 229769), in force: Belastingdienst motorrijtuigenbelasting-tarieven.js 2026 (sha256 b3f1f517...), parsed by the build tools "dataNH[0]="1#33#117#23#33#131"". Reviewed. -/
theorem anchor_NlGlobal_Y2026_MrbAuthority_tableNHDiesel_A4 : NlGlobal.Y2026.MrbAuthority.tableNHDiesel.bands = NlTableAnchors.expectedNHDiesel := NlGlobal.Y2026.MrbAuthority.tableNH_matches_source.2.2.1

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/belastingdienst_mrb_tarieven_20261211.js (sha256 b3f1f517623242ac, offset 240517), in force: Belastingdienst motorrijtuigenbelasting-tarieven.js 2026 (sha256 b3f1f517...), parsed by the build tools "dataOV[0]="1#33#117#23#33#131"". Reviewed. -/
theorem anchor_NlGlobal_Y2026_MrbAuthority_tableOVPetrol_A4 : NlGlobal.Y2026.MrbAuthority.tableOVPetrol.bands = NlTableAnchors.expectedOVPetrol := NlGlobal.Y2026.MrbAuthority.tableOV_matches_source.1

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/belastingdienst_mrb_tarieven_20261211.js (sha256 b3f1f517623242ac, offset 240517), in force: Belastingdienst motorrijtuigenbelasting-tarieven.js 2026 (sha256 b3f1f517...), parsed by the build tools "dataOV[0]="1#33#117#23#33#131"". Reviewed. -/
theorem anchor_NlGlobal_Y2026_MrbAuthority_tableOVDiesel_A4 : NlGlobal.Y2026.MrbAuthority.tableOVDiesel.bands = NlTableAnchors.expectedOVDiesel := NlGlobal.Y2026.MrbAuthority.tableOV_matches_source.2.2.1

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/belastingdienst_mrb_tarieven_20261211.js (sha256 b3f1f517623242ac, offset 195017), in force: Belastingdienst motorrijtuigenbelasting-tarieven.js 2026 (sha256 b3f1f517...), parsed by the build tools "dataFL[0]="1#33#117#23#33#132"". Reviewed. -/
theorem anchor_NlGlobal_Y2026_MrbAuthority_tableFLPetrol_A4 : NlGlobal.Y2026.MrbAuthority.tableFLPetrol.bands = NlTableAnchors.expectedFLPetrol := NlGlobal.Y2026.MrbAuthority.tableFL_matches_source.1

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/belastingdienst_mrb_tarieven_20261211.js (sha256 b3f1f517623242ac, offset 195017), in force: Belastingdienst motorrijtuigenbelasting-tarieven.js 2026 (sha256 b3f1f517...), parsed by the build tools "dataFL[0]="1#33#117#23#33#132"". Reviewed. -/
theorem anchor_NlGlobal_Y2026_MrbAuthority_tableFLDiesel_A4 : NlGlobal.Y2026.MrbAuthority.tableFLDiesel.bands = NlTableAnchors.expectedFLDiesel := NlGlobal.Y2026.MrbAuthority.tableFL_matches_source.2.2.1

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/belastingdienst_mrb_tarieven_20261211.js (sha256 b3f1f517623242ac, offset 242089), in force: Belastingdienst motorrijtuigenbelasting-tarieven.js 2026 (sha256 b3f1f517...), parsed by the build tools "dataUT[0]="1#33#117#23#33#132"". Reviewed. -/
theorem anchor_NlGlobal_Y2026_MrbAuthority_tableUTPetrol_A4 : NlGlobal.Y2026.MrbAuthority.tableUTPetrol.bands = NlTableAnchors.expectedUTPetrol := NlGlobal.Y2026.MrbAuthority.tableUT_matches_source.1

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/belastingdienst_mrb_tarieven_20261211.js (sha256 b3f1f517623242ac, offset 242089), in force: Belastingdienst motorrijtuigenbelasting-tarieven.js 2026 (sha256 b3f1f517...), parsed by the build tools "dataUT[0]="1#33#117#23#33#132"". Reviewed. -/
theorem anchor_NlGlobal_Y2026_MrbAuthority_tableUTDiesel_A4 : NlGlobal.Y2026.MrbAuthority.tableUTDiesel.bands = NlTableAnchors.expectedUTDiesel := NlGlobal.Y2026.MrbAuthority.tableUT_matches_source.2.2.1

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/belastingdienst_mrb_tarieven_20261211.js (sha256 b3f1f517623242ac, offset 254426), in force: Belastingdienst motorrijtuigenbelasting-tarieven.js 2026 (sha256 b3f1f517...), parsed by the build tools "dataZL[0]="1#33#117#23#33#132"". Reviewed. -/
theorem anchor_NlGlobal_Y2026_MrbAuthority_tableZLPetrol_A4 : NlGlobal.Y2026.MrbAuthority.tableZLPetrol.bands = NlTableAnchors.expectedZLPetrol := NlGlobal.Y2026.MrbAuthority.tableZL_matches_source.1

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/belastingdienst_mrb_tarieven_20261211.js (sha256 b3f1f517623242ac, offset 254426), in force: Belastingdienst motorrijtuigenbelasting-tarieven.js 2026 (sha256 b3f1f517...), parsed by the build tools "dataZL[0]="1#33#117#23#33#132"". Reviewed. -/
theorem anchor_NlGlobal_Y2026_MrbAuthority_tableZLDiesel_A4 : NlGlobal.Y2026.MrbAuthority.tableZLDiesel.bands = NlTableAnchors.expectedZLDiesel := NlGlobal.Y2026.MrbAuthority.tableZL_matches_source.2.2.1

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/belastingdienst_mrb_tarieven_20261211.js (sha256 b3f1f517623242ac, offset 223606), in force: Belastingdienst motorrijtuigenbelasting-tarieven.js 2026 (sha256 b3f1f517...), parsed by the build tools "dataNB[0]="1#33#118#23#33#132"". Reviewed. -/
theorem anchor_NlGlobal_Y2026_MrbAuthority_tableNBPetrol_A4 : NlGlobal.Y2026.MrbAuthority.tableNBPetrol.bands = NlTableAnchors.expectedNBPetrol := NlGlobal.Y2026.MrbAuthority.tableNB_matches_source.1

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/belastingdienst_mrb_tarieven_20261211.js (sha256 b3f1f517623242ac, offset 223606), in force: Belastingdienst motorrijtuigenbelasting-tarieven.js 2026 (sha256 b3f1f517...), parsed by the build tools "dataNB[0]="1#33#118#23#33#132"". Reviewed. -/
theorem anchor_NlGlobal_Y2026_MrbAuthority_tableNBDiesel_A4 : NlGlobal.Y2026.MrbAuthority.tableNBDiesel.bands = NlTableAnchors.expectedNBDiesel := NlGlobal.Y2026.MrbAuthority.tableNB_matches_source.2.2.1

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/belastingdienst_mrb_tarieven_20261211.js (sha256 b3f1f517623242ac, offset 217443), in force: Belastingdienst motorrijtuigenbelasting-tarieven.js 2026 (sha256 b3f1f517...), parsed by the build tools "dataLI[0]="1#34#118#23#34#132"". Reviewed. -/
theorem anchor_NlGlobal_Y2026_MrbAuthority_tableLIPetrol_A4 : NlGlobal.Y2026.MrbAuthority.tableLIPetrol.bands = NlTableAnchors.expectedLIPetrol := NlGlobal.Y2026.MrbAuthority.tableLI_matches_source.1

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/belastingdienst_mrb_tarieven_20261211.js (sha256 b3f1f517623242ac, offset 217443), in force: Belastingdienst motorrijtuigenbelasting-tarieven.js 2026 (sha256 b3f1f517...), parsed by the build tools "dataLI[0]="1#34#118#23#34#132"". Reviewed. -/
theorem anchor_NlGlobal_Y2026_MrbAuthority_tableLIDiesel_A4 : NlGlobal.Y2026.MrbAuthority.tableLIDiesel.bands = NlTableAnchors.expectedLIDiesel := NlGlobal.Y2026.MrbAuthority.tableLI_matches_source.2.2.1

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/belastingdienst_mrb_tarieven_20261211.js (sha256 b3f1f517623242ac, offset 186604), in force: Belastingdienst motorrijtuigenbelasting-tarieven.js 2026 (sha256 b3f1f517...), parsed by the build tools "dataDR[0]="1#34#118#24#34#133"". Reviewed. -/
theorem anchor_NlGlobal_Y2026_MrbAuthority_tableDRPetrol_A4 : NlGlobal.Y2026.MrbAuthority.tableDRPetrol.bands = NlTableAnchors.expectedDRPetrol := NlGlobal.Y2026.MrbAuthority.tableDR_matches_source.1

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/belastingdienst_mrb_tarieven_20261211.js (sha256 b3f1f517623242ac, offset 186604), in force: Belastingdienst motorrijtuigenbelasting-tarieven.js 2026 (sha256 b3f1f517...), parsed by the build tools "dataDR[0]="1#34#118#24#34#133"". Reviewed. -/
theorem anchor_NlGlobal_Y2026_MrbAuthority_tableDRDiesel_A4 : NlGlobal.Y2026.MrbAuthority.tableDRDiesel.bands = NlTableAnchors.expectedDRDiesel := NlGlobal.Y2026.MrbAuthority.tableDR_matches_source.2.2.1

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/belastingdienst_mrb_tarieven_20261211.js (sha256 b3f1f517623242ac, offset 198934), in force: Belastingdienst motorrijtuigenbelasting-tarieven.js 2026 (sha256 b3f1f517...), parsed by the build tools "dataFR[0]="1#34#118#24#34#133"". Reviewed. -/
theorem anchor_NlGlobal_Y2026_MrbAuthority_tableFRPetrol_A4 : NlGlobal.Y2026.MrbAuthority.tableFRPetrol.bands = NlTableAnchors.expectedFRPetrol := NlGlobal.Y2026.MrbAuthority.tableFR_matches_source.1

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/belastingdienst_mrb_tarieven_20261211.js (sha256 b3f1f517623242ac, offset 198934), in force: Belastingdienst motorrijtuigenbelasting-tarieven.js 2026 (sha256 b3f1f517...), parsed by the build tools "dataFR[0]="1#34#118#24#34#133"". Reviewed. -/
theorem anchor_NlGlobal_Y2026_MrbAuthority_tableFRDiesel_A4 : NlGlobal.Y2026.MrbAuthority.tableFRDiesel.bands = NlTableAnchors.expectedFRDiesel := NlGlobal.Y2026.MrbAuthority.tableFR_matches_source.2.2.1

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/belastingdienst_mrb_tarieven_20261211.js (sha256 b3f1f517623242ac, offset 211273), in force: Belastingdienst motorrijtuigenbelasting-tarieven.js 2026 (sha256 b3f1f517...), parsed by the build tools "dataGR[0]="1#35#119#24#35#133"". Reviewed. -/
theorem anchor_NlGlobal_Y2026_MrbAuthority_tableGRPetrol_A4 : NlGlobal.Y2026.MrbAuthority.tableGRPetrol.bands = NlTableAnchors.expectedGRPetrol := NlGlobal.Y2026.MrbAuthority.tableGR_matches_source.1

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/belastingdienst_mrb_tarieven_20261211.js (sha256 b3f1f517623242ac, offset 211273), in force: Belastingdienst motorrijtuigenbelasting-tarieven.js 2026 (sha256 b3f1f517...), parsed by the build tools "dataGR[0]="1#35#119#24#35#133"". Reviewed. -/
theorem anchor_NlGlobal_Y2026_MrbAuthority_tableGRDiesel_A4 : NlGlobal.Y2026.MrbAuthority.tableGRDiesel.bands = NlTableAnchors.expectedGRDiesel := NlGlobal.Y2026.MrbAuthority.tableGR_matches_source.2.2.1

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/belastingdienst_mrb_tarieven_20261211.js (sha256 b3f1f517623242ac, offset 205102), in force: Belastingdienst motorrijtuigenbelasting-tarieven.js 2026 (sha256 b3f1f517...), parsed by the build tools "dataGL[0]="1#35#119#24#35#134"". Reviewed. -/
theorem anchor_NlGlobal_Y2026_MrbAuthority_tableGLPetrol_A4 : NlGlobal.Y2026.MrbAuthority.tableGLPetrol.bands = NlTableAnchors.expectedGLPetrol := NlGlobal.Y2026.MrbAuthority.tableGL_matches_source.1

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/belastingdienst_mrb_tarieven_20261211.js (sha256 b3f1f517623242ac, offset 205102), in force: Belastingdienst motorrijtuigenbelasting-tarieven.js 2026 (sha256 b3f1f517...), parsed by the build tools "dataGL[0]="1#35#119#24#35#134"". Reviewed. -/
theorem anchor_NlGlobal_Y2026_MrbAuthority_tableGLDiesel_A4 : NlGlobal.Y2026.MrbAuthority.tableGLDiesel.bands = NlTableAnchors.expectedGLDiesel := NlGlobal.Y2026.MrbAuthority.tableGL_matches_source.2.2.1

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/belastingdienst_mrb_tarieven_20261211.js (sha256 b3f1f517623242ac, offset 248252), in force: Belastingdienst motorrijtuigenbelasting-tarieven.js 2026 (sha256 b3f1f517...), parsed by the build tools "dataZH[0]="1#36#120#25#36#135"". Reviewed. -/
theorem anchor_NlGlobal_Y2026_MrbAuthority_tableZHPetrol_A4 : NlGlobal.Y2026.MrbAuthority.tableZHPetrol.bands = NlTableAnchors.expectedZHPetrol := NlGlobal.Y2026.MrbAuthority.tableZH_matches_source.1

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/belastingdienst_mrb_tarieven_20261211.js (sha256 b3f1f517623242ac, offset 248252), in force: Belastingdienst motorrijtuigenbelasting-tarieven.js 2026 (sha256 b3f1f517...), parsed by the build tools "dataZH[0]="1#36#120#25#36#135"". Reviewed. -/
theorem anchor_NlGlobal_Y2026_MrbAuthority_tableZHDiesel_A4 : NlGlobal.Y2026.MrbAuthority.tableZHDiesel.bands = NlTableAnchors.expectedZHDiesel := NlGlobal.Y2026.MrbAuthority.tableZH_matches_source.2.2.1

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sw1956_bwb_2026-01-01_0_20261211.txt (sha256 3a235f79dad38f00, offset 43012), in force: Successiewet 1956, BWBR0002226 versie 2026-01-01 (KOOP repository); art. 24 lid 1 column I: "I. indien verkregen door partner of afstammelingen in de rechte lijn1) II. in overige gevallen € 0 € 158.669 10% 30% € 158.669 en hoger 20% 40% 1 Voor afstammelingen in de tweede of verdere graad bedraagt de belasting het ingevolge deze kolom verschuldigde, vermeerderd met 80% daarvan.". Reviewed. -/
theorem anchor_NlGlobal_Y2026_Transfers_tariefI26 : NlGlobal.Y2026.Transfers.tariefI26 = TaxKernel.Schedule.ofList [(0, 1000), (158669, 2000)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sw1956_bwb_2026-01-01_0_20261211.txt (sha256 3a235f79dad38f00, offset 43012), in force: Successiewet 1956, BWBR0002226 versie 2026-01-01 (KOOP repository); art. 24 lid 1 column II: "I. indien verkregen door partner of afstammelingen in de rechte lijn1) II. in overige gevallen € 0 € 158.669 10% 30% € 158.669 en hoger 20% 40% 1 Voor afstammelingen in de tweede of verdere graad bedraagt de belasting het ingevolge deze kolom verschuldigde, vermeerderd met 80% daarvan.". Reviewed. -/
theorem anchor_NlGlobal_Y2026_Transfers_tariefII26 : NlGlobal.Y2026.Transfers.tariefII26 = TaxKernel.Schedule.ofList [(0, 3000), (158669, 4000)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sw1956_bwb_2026-01-01_0_20261211.txt (sha256 3a235f79dad38f00, offset 43012), in force: Successiewet 1956, BWBR0002226 versie 2026-01-01 (KOOP repository); art. 24 lid 1 note 1 (grandchildren: column I + 80 %: 18 % / 36 %): "I. indien verkregen door partner of afstammelingen in de rechte lijn1) II. in overige gevallen € 0 € 158.669 10% 30% € 158.669 en hoger 20% 40% 1 Voor afstammelingen in de tweede of verdere graad bedraagt de belasting het ingevolge deze kolom verschuldigde, vermeerderd met 80% daarvan.". Reviewed. -/
theorem anchor_NlGlobal_Y2026_Transfers_tariefKleinkind26 : NlGlobal.Y2026.Transfers.tariefKleinkind26 = TaxKernel.Schedule.ofList [(0, 1000 * 18 / 10), (158669, 2000 * 18 / 10)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sw1956_bwb_2026-01-01_0_20261211.txt (sha256 3a235f79dad38f00, offset 50190), in force: Successiewet 1956, BWBR0002226 versie 2026-01-01 (KOOP repository); art. 32 lid 1 4° a, c-f: "4°. door de hierna genoemde personen tot de daarachter vermelde bedragen: a. partner: € 828.035; b. kinderen die grotendeels op kosten van de overledene werden onderhouden en die ten gevolge van ziekte of gebreken vermoedelijk in de eerstkomende drie jaren buiten staat zullen zijn om met arbeid die voor hun kracht berekend is, de helft te verdienen van hetgeen lichamelijk en geestelijk gezonde per". Reviewed. -/
theorem anchor_NlGlobal_Y2026_Transfers_erfbelasting26 : NlGlobal.Y2026.Transfers.erfbelasting26.classes.map (·.allowance) = [828035, 26230, 26230, 62110, 2769] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sw1956_bwb_2026-01-01_0_20261211.txt (sha256 3a235f79dad38f00, offset 55250), in force: Successiewet 1956, BWBR0002226 versie 2026-01-01 (KOOP repository); art. 33 5° (7°: in alle andere gevallen € 2.769): "5°. door een kind van de ouders, tot een bedrag van € 6.908, met dien verstande". Reviewed. -/
theorem anchor_NlGlobal_Y2026_Transfers_schenkbelasting26 : NlGlobal.Y2026.Transfers.schenkbelasting26.classes.map (·.allowance) = [2769, 6908, 2769, 2769, 2769] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sw1956_bwb_2026-01-01_0_20261211.txt (sha256 3a235f79dad38f00, offset 60147), in force: Successiewet 1956, BWBR0002226 versie 2026-01-01 (KOOP repository); art. 35b lid 1 a and b 2°-3° (75 % above 1.543.500): "a. indien de totale waarde van het ondernemingsvermogen van de objectieve onderneming waarop de verkrijging betrekking heeft € 1.543.500 niet te boven gaat: 100%;". Reviewed. -/
theorem anchor_NlGlobal_Y2026_Transfers_borExempt : NlGlobal.Y2026.Transfers.borExempt 1543500 = 1543500 ∧ NlGlobal.Y2026.Transfers.borExempt 2543500 = 1543500 + 750000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/bpm_bwb_2026-01-01_0_20261211.txt (sha256 c85051a11bfdfe6d, offset 14746), in force: Wet BPM 1992, BWBR0005806 versie 2026-01-01 (KOOP repository), art. 9 lid 1 (marginal form: column IV per g/km; column III = 687 + the marginal sum, checked: 841, 2.727, 9.786, 14.538): "I II III IV 0 gram/km 77 € 687 € 2 77 gram/km 100 € 841 € 82 100 gram/km 139 € 2.727 € 181 139 gram/km 155 € 9.786 € 297 155 gram/km – € 14.538 € 594". Reviewed. -/
theorem anchor_NlGlobal_Y2026_Other_bpm26 : NlGlobal.Y2026.Other.bpm26.steps = [(0, 200), (77, 8200), (100, 18100), (139, 29700), (155, 59400)] ∧ NlGlobal.Y2026.Other.bpm26.den = 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/bpm_bwb_2026-01-01_0_20261211.txt (sha256 c85051a11bfdfe6d, offset 15088), in force: Wet BPM 1992, BWBR0005806 versie 2026-01-01 (KOOP repository), art. 9 lid 1 (diesel surcharge): "vermeerderd met een bedrag van € 114,83 per gram/km CO2-uitstoot boven de 69 gram/km CO2-uitstoot.". Reviewed. -/
theorem anchor_NlGlobal_Y2026_Other_bpmDiesel26 : NlGlobal.Y2026.Other.bpmDiesel26.steps = [(69, 11483)] ∧ NlGlobal.Y2026.Other.bpmDiesel26.den = 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mrb_bwb_2026-01-01_0_20261211.txt (sha256 49397f5f0ec0193d, offset 23584), in force: Wet op de motorrijtuigenbelasting 1994, BWBR0006324 versie 2026-01-01 (KOOP repository), art. 23 (per three months, cents) lid 1: "500 of minder € 21,46 600 € 29,12 700 € 37,00 800 € 48,30 900 tot en met 3200 € 64,24 € 17,27 900 kg 3300 en meer € 474,12 € 12,00 3 300 kg". Reviewed. -/
theorem anchor_NlGlobal_Y2026_Other_base26 : NlGlobal.Y2026.Other.base26 500 = 2146 ∧ NlGlobal.Y2026.Other.base26 600 = 2912 ∧ NlGlobal.Y2026.Other.base26 700 = 3700 ∧ NlGlobal.Y2026.Other.base26 800 = 4830 ∧ NlGlobal.Y2026.Other.base26 900 = 6424 ∧ NlGlobal.Y2026.Other.base26 1000 = 6424 + 1727 ∧ NlGlobal.Y2026.Other.base26 3200 = 6424 + 23 * 1727 ∧ NlGlobal.Y2026.Other.base26 3300 = 47412 ∧ NlGlobal.Y2026.Other.base26 3400 = 47412 + 1200 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mrb_bwb_2026-01-01_0_20261211.txt (sha256 49397f5f0ec0193d, offset 24152), in force: Wet op de motorrijtuigenbelasting 1994, BWBR0006324 versie 2026-01-01 (KOOP repository), art. 23 (per three months, cents) lid 2 a: "a. wordt ontleend aan dieselolie of een product dat ingevolge artikel 28 van de Wet op de accijns gelijkwaardig is aan gasolie of een combinatie van deze brandstoffen: € 84,14 bij een eigen massa van 500 kg of minder; € 99,59 bij een eigen massa van 600 kg; € 115,03 bij een eigen massa van 700 kg; € 130,76 bij een eigen massa van 800 kg; € 153,00 bij een eigen massa van 900 kg of meer, vermeerderd". Reviewed. -/
theorem anchor_NlGlobal_Y2026_Other_diesel26 : NlGlobal.Y2026.Other.diesel26 500 = 8414 ∧ NlGlobal.Y2026.Other.diesel26 600 = 9959 ∧ NlGlobal.Y2026.Other.diesel26 700 = 11503 ∧ NlGlobal.Y2026.Other.diesel26 800 = 13076 ∧ NlGlobal.Y2026.Other.diesel26 900 = 15300 ∧ NlGlobal.Y2026.Other.diesel26 1100 = 15300 + 2 * 1657 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mrb_bwb_2026-01-01_0_20261211.txt (sha256 49397f5f0ec0193d, offset 24602), in force: Wet op de motorrijtuigenbelasting 1994, BWBR0006324 versie 2026-01-01 (KOOP repository), art. 23 (per three months, cents) lid 2 b: "b. niet uitsluitend wordt ontleend aan een motorbrandstof als bedoeld in de aanhef of in onderdeel a: € 98,71 bij een eigen massa van 500 kg of minder; € 118,32 bij een eigen massa van 600 kg; € 137,95 bij een eigen massa van 700 kg; € 157,54 bij een eigen massa van 800 kg; € 172,08 bij een eigen massa van 900 kg of meer, vermeerderd met € 18,22 per 100 kg eigen massa boven 900 kg.". Reviewed. -/
theorem anchor_NlGlobal_Y2026_Other_other26 : NlGlobal.Y2026.Other.other26 500 = 9871 ∧ NlGlobal.Y2026.Other.other26 600 = 11832 ∧ NlGlobal.Y2026.Other.other26 700 = 13795 ∧ NlGlobal.Y2026.Other.other26 800 = 15754 ∧ NlGlobal.Y2026.Other.other26 900 = 17208 ∧ NlGlobal.Y2026.Other.other26 1100 = 17208 + 2 * 1822 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mrb_bwb_2026-01-01_0_20261211.txt (sha256 49397f5f0ec0193d, offset 25214), in force: Wet op de motorrijtuigenbelasting 1994, BWBR0006324 versie 2026-01-01 (KOOP repository), art. 23 (per three months, cents) lid 3: "nihil bij een eigen massa van 800 kg of minder en € 19,05 bij een eigen massa van 900 kg of meer, vermeerderd met € 19,05 per 100 kg eigen massa boven 900 kg". Reviewed. -/
theorem anchor_NlGlobal_Y2026_Other_gas26 : NlGlobal.Y2026.Other.gas26 800 = 0 ∧ NlGlobal.Y2026.Other.gas26 900 = 1905 ∧ NlGlobal.Y2026.Other.gas26 1100 = 1905 + 2 * 1905 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/wetob_bwb_2026-01-01_0.txt (sha256 15090a7608c63203, offset 51956), in force: Wet OB 1968 art. 9 (1)-(2)(a), BWBR0002629 version 2026-01-01: "Artikel 9 1 De belasting bedraagt 21 percent. 2 In afwijking van het eerste lid bedraagt de belasting: a. 9 percent voor leveringen van goederen en diensten". Reviewed. -/
theorem anchor_NlGlobal_Consumption_vat : NlGlobal.Consumption.vat.standard = 2100 ∧ NlGlobal.Consumption.vat.reduced = 900 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/wbr_bwb_2026-01-01_0_20261211.txt (sha256 ae854238b6c7e841, offset 25845), in force: Wet op belastingen van rechtsverkeer art. 14, BWBR0002740 version 2026-01-01 lid 1: "Artikel 14 1 De belasting bedraagt 10,4 percent. 2 In afwijking van het eerste lid bedraagt de belasting 8 percent voor de verkrijging van een woning". Reviewed. -/
theorem anchor_NlGlobal_Property_d1 : NlGlobal.Property.d1.sched = TaxKernel.Schedule.flat 1040 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/wbr_bwb_2026-01-01_0_20261211.txt (sha256 ae854238b6c7e841, offset 26279), in force: Wet op belastingen van rechtsverkeer art. 14, BWBR0002740 version 2026-01-01 lid 3: "3 In afwijking van het tweede lid bedraagt de belasting 2 percent voor de verkrijging door een natuurlijk persoon van een woning". Reviewed. -/
theorem anchor_NlGlobal_Property_d0 : NlGlobal.Property.d0.sched = TaxKernel.Schedule.flat 200 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/wbr_bwb_2026-01-01_0_20261211.txt (sha256 ae854238b6c7e841, offset 25845), in force: Wet op belastingen van rechtsverkeer art. 14, BWBR0002740 version 2026-01-01 lid 2 (8 % on a dwelling, 2026): "Artikel 14 1 De belasting bedraagt 10,4 percent. 2 In afwijking van het eerste lid bedraagt de belasting 8 percent voor de verkrijging van een woning". Reviewed. -/
theorem anchor_NlGlobal_PurchaseValue_companyDuty : (NlGlobal.PurchaseValue.companyDuty 2026).sched = TaxKernel.Schedule.flat 800 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ib2001_bwb_2026-01-01_1.txt (sha256 88a1166e6bbfd92f, offset 36254), in force: Wet IB 2001 (BWBR0011353) version 2026-01-01_1 from the KOOP repository (law/ib2001_bwb_2026-01-01_1.txt, saved earlier, not compared for these): art. 2.13 box 3 rate 36 % (bp): "Artikel 2.13 Tarief belastbaar inkomen uit sparen en beleggen De belasting op het belastbare inkomen uit sparen en beleggen ( afdeling 5.1 respectievelijk afdeling 7.4 ) bedraagt 36%.". Reviewed. -/
theorem anchor_NLTax26_box3Rate_a21 : NLTax26.box3Rate = 36 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ib2001_bwb_2026-01-01_1.txt (sha256 88a1166e6bbfd92f, offset 489785), in force: Wet IB 2001 (BWBR0011353) version 2026-01-01_1 from the KOOP repository (law/ib2001_bwb_2026-01-01_1.txt, saved earlier, not compared for these): art. 5.3 lid 3 onderdeel f: debts count above € 3.800 (cents): "f. verplichtingen, niet zijnde verplichtingen als bedoeld in de onderdelen a, b en c, en het vierde lid, alleen in aanmerking worden genomen voorzover de gezamenlijke waarde daarvan meer bedraagt dan € 3.800.". Reviewed. -/
theorem anchor_NLTax26_debtThreshold_a21 : NLTax26.debtThreshold = 3800 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/wbrv_art14_gl_20261212.md (sha256 7c1582eaf3b10c59, offset 52), in force: Global law netherlands-law (wetten.overheid.nl consolidations): Wet BRV art. 14 lid 2-3, version from 1.1.2026: dwellings 8 %, own main residence 2 % (the model: 2 % plus 6 % for an additional home): "2. In afwijking van het eerste lid bedraagt de belasting 8 percent voor de verkrijging van een woning of van rechten waaraan deze zijn onderworpen, alsmede voor de verkrijging van aandelen of rechten van lidmaatschap als bedoeld in artikel 4, eerste lid, voor zover deze aandelen, onderscheidenlijk de laatstgenoemde rechten, middellijk of onmiddellijk betrekking hebben op een woning. 3. In afwijkin". Reviewed. -/
theorem anchor_NlGlobal_Y2026_Property_d0_26_rates_a21 : NlGlobal.Y2026.Property.d0_26.sched = TaxKernel.Schedule.flat (2 * 100) ∧ NlGlobal.Y2026.Property.d0_26.additionalBp = (8 - 2) * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/wbrv_art15_gl_20261212.md (sha256 baa85ae73c7ba6b6, offset 9860), in force: Global law netherlands-law (wetten.overheid.nl consolidations): Wet BRV art. 15 lid 1 onderdeel p 4°, version from 1.1.2026: starters exemption up to € 555.000 (EUR, as the model stores it): "4°. het totaal van de waarde van de woning of rechten waaraan deze is onderworpen en tot die woning behorende aanhorigheden niet uitkomt boven € 555.000;". Reviewed. -/
theorem anchor_NlGlobal_Y2026_Property_d0_26_cap_a21 : NlGlobal.Y2026.Property.d0_26.firstHomeCap = 555000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/accijns_art27_gl_20261212.md (sha256 a5b007b54d1acfbe, offset 42), in force: Global law netherlands-law (wetten.overheid.nl consolidations): Wet op de accijns art. 27 lid 1 a-b, last changed 1.1.2026: unleaded light oil € 844,69, gas oil € 552,29 per 1000 L (EUR per litre as num / den): "a. lichte olie, per 1000 L bij een temperatuur van 15°C € 1.115,94 indien het gelode lichte olie betreft en € 844,69 indien het ongelode lichte olie betreft; b. halfzware olie, per 1000 L bij een temperatuur van 15°C, € 654,33 en gasolie, per 1000 L bij een temperatuur van 15°C, € 552,29;". Reviewed. -/
theorem anchor_NlGlobal_Y2026_Consumption_excise26_a21 : (NlGlobal.Y2026.Consumption.excise26.rates.filter (·.good == .petrol)).map (fun r => r.perUnitNum * 1000 * 100 / r.perUnitDen) = [84469] ∧ (NlGlobal.Y2026.Consumption.excise26.rates.filter (·.good == .diesel)).map (fun r => r.perUnitNum * 1000 * 100 / r.perUnitDen) = [55229] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/divbel1965_art5_gl_20261212.md (sha256 4cd336082da71586, offset 12), in force: Global law netherlands-law (wetten.overheid.nl consolidations): Wet op de dividendbelasting 1965 art. 5 (unchanged since 2007): 15 %: "De belasting bedraagt 15% van de opbrengst.". Reviewed. -/
theorem anchor_NlGlobal_Corporate_wht_a21 : NlGlobal.Corporate.wht.rules.map (·.rateBp) = [15 * 100] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/nl_stcrt_2025_40487_bijstellingsregeling_2026_20261127.txt (sha256 aa9ab7f10e222a97, offset 16321), in force: Bijstellingsregeling directe belastingen 2026, Stcrt. 2025, 40487 (officielebekendmakingen.nl; copied by A25 from exchange/law/NL + ARCHIVE_INDEX) art. X B: Uitvoeringsbesluit LB 1965 art. 10eb lid 1 € 46.660 replaced by € 48.013 from 2026: "B. Artikel 10eb wordt als volgt gewijzigd: 1. In het eerste lid wordt ‘€ 46.660’ vervangen door ‘€ 48.013’". Reviewed. -/
theorem anchor_NlGlobal_CxxConcepts_norm_a25 : NlGlobal.CxxConcepts.norm "2026" = 48013 ∧ NlGlobal.CxxConcepts.norm "2025" = 46660 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/nl_handboek_loonheffingen_2026_okt2026_20261127.txt (sha256 58d30b621c8c1588, offset 938880), in force: Belastingdienst, Handboek Loonheffingen 2026 (oktober 2026; copied by A25 from exchange/law/NL + ARCHIVE_INDEX), expatregeling, aftopping: WNT-norm 2026 € 262.000 (the 2025 branch, € 246.000, not compared here): "De maximumgrondslag is de norm uit de Wet normering topinkomens (WNT-norm). Voor 2026 bedraagt de WNT-norm € 262.000.". Reviewed. -/
theorem anchor_NlGlobal_CxxConcepts_wnt_a25 : NlGlobal.CxxConcepts.wnt "2026" = 262000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/nl_handboek_loonheffingen_2026_okt2026_20261127.txt (sha256 58d30b621c8c1588, offset 1581791), in force: Belastingdienst, Handboek Loonheffingen 2026 (October 2026 edition, download.belastingdienst.nl, ARCHIVE_INDEX line 64-65), tarieven 2026, composition of schijf 1 under the AOW age: premie AOW 17,90 %, Anw 0,10 %, Wlz 9,65 % (Wfsv premium percentages for 2026); the def is read directly by the premium computation of every year (Pit/Tax.lean), so it is a 2026 parameter, not only a 2025 one: "premie AOW 17,90%" -- text 17.90 x 100 = 1790. Reviewed. -/
theorem anchor_NLTax26_pAOW : NLTax26.pAOW = 1790 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/nl_handboek_loonheffingen_2026_okt2026_20261127.txt (sha256 58d30b621c8c1588, offset 1581834), in force: Belastingdienst, Handboek Loonheffingen 2026 (October 2026 edition, download.belastingdienst.nl, ARCHIVE_INDEX line 64-65), tarieven 2026, composition of schijf 1 under the AOW age: premie AOW 17,90 %, Anw 0,10 %, Wlz 9,65 % (Wfsv premium percentages for 2026); the def is read directly by the premium computation of every year (Pit/Tax.lean), so it is a 2026 parameter, not only a 2025 one: "premie Wlz 9,65%" -- text 9.65 x 100 = 965. Reviewed. -/
theorem anchor_NLTax26_pWlz : NLTax26.pWlz = 965 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/wbr_bwb_2026-01-01_0_20261211.txt (sha256 ae854238b6c7e841, offset 37969), in force: Wet op belastingen van rechtsverkeer, toestand 1.1.2026 (BWB, wetten.overheid.nl), art. 15 lid 1 onderdeel p 1°: an adult (18) younger than 35; fixtures: first adult 34 -> starter, 35 -> not, 17 -> not: "de verkrijger een meerderjarig natuurlijk persoon jonger dan vijfendertig jaar is". Reviewed. -/
theorem anchor_NlGlobal_Y2026_Property_starterAge_a27 : NlGlobal.Y2026.Property.starterAge { id := "a27", year := 2026, household := { id := "a27", year := 2026, adults := [{ age := 34 }] } } = true ∧ NlGlobal.Y2026.Property.starterAge { id := "a27", year := 2026, household := { id := "a27", year := 2026, adults := [{ age := 35 }] } } = false ∧ NlGlobal.Y2026.Property.starterAge { id := "a27", year := 2026, household := { id := "a27", year := 2026, adults := [{ age := 17 }] } } = false := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/nl_handboek_loonheffingen_2026_okt2026_20261127.txt (sha256 58d30b621c8c1588, offset 613335), in force: Belastingdienst Handboek Loonheffingen 2026 (Oct 2026) §8.2.1, Zvw werkgeversheffing for 2026 (Zvw art. 42-43; rate and maximum from the 2026 Zvw regeling, not saved); whole euros, bp: "De hoofdregel is dat u een werkgeversheffing Zvw van 6,10% moet betalen over het loon uit tegenwoordige dienstbetrekking van uw werknemer tot een maximumbijdrageloon van € 79.409.". Reviewed. -/
theorem anchor_NlGlobal_Y2026_Social_c0 : NlGlobal.Y2026.Social.c0.sched = TaxKernel.Schedule.flat (6 * 100 + 10) ∧ NlGlobal.Y2026.Social.c0.ceiling = 79409 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/nl_stcrt_2025_42324_premies_2026.txt (sha256 35cd9a8791ffed99, offset 3448), in force: Regeling SZW Stcrt. 2025, 42324 (zoek.officielebekendmakingen.nl/stcrt-2025-42324.html), art. IX: in force 1 January 2026; figures for the year 2026. Social module money in whole euros (kernel whole units), rates in bp: "Het bedrag, bedoeld in artikel 17, eerste lid, eerste zin, van de Wet financiering sociale verzekeringen, bedraagt voor het jaar 2026 voor een loontijdvak van een jaar € 79.409. Artikel IV Premiepercentages Algemeen Werkloosheidsfonds 1. Het lage premiepercentage, bedoeld in artikel 27, eerste, tweede en derde lid, van de Wet financiering sociale verzekeringen is voor het jaar 2026 2,74%.". Reviewed. -/
theorem anchor_NlGlobal_Y2026_Social_c1 : NlGlobal.Y2026.Social.c1.sched = TaxKernel.Schedule.flat (2 * 100 + 74) ∧ NlGlobal.Y2026.Social.c1.ceiling = 79409 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/nl_stcrt_2025_42324_premies_2026.txt (sha256 35cd9a8791ffed99, offset 3448), in force: Regeling SZW Stcrt. 2025, 42324 (zoek.officielebekendmakingen.nl/stcrt-2025-42324.html), art. IX: in force 1 January 2026; figures for the year 2026. Social module money in whole euros (kernel whole units), rates in bp: "Het bedrag, bedoeld in artikel 17, eerste lid, eerste zin, van de Wet financiering sociale verzekeringen, bedraagt voor het jaar 2026 voor een loontijdvak van een jaar € 79.409. Artikel IV Premiepercentages Algemeen Werkloosheidsfonds 1. Het lage premiepercentage, bedoeld in artikel 27, eerste, tweede en derde lid, van de Wet financiering sociale verzekeringen is voor het jaar 2026 2,74%. 2. Het h". Reviewed. -/
theorem anchor_NlGlobal_Y2026_Social_c2 : NlGlobal.Y2026.Social.c2.sched = TaxKernel.Schedule.flat (7 * 100 + 63) ∧ NlGlobal.Y2026.Social.c2.ceiling = 79409 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/nl_stcrt_2025_42324_premies_2026.txt (sha256 35cd9a8791ffed99, offset 4571), in force: Regeling SZW Stcrt. 2025, 42324 (zoek.officielebekendmakingen.nl/stcrt-2025-42324.html), art. IX: in force 1 January 2026; figures for the year 2026. Social module money in whole euros (kernel whole units), rates in bp; ceiling Wfsv art.17 (art. III) € 79.409 as for the Aof premium it is levied on: "De premieopslag, bedoeld in artikel 1.10, eerste lid, van de Wet kinderopvang, is voor het jaar 2026 0,50%.". Reviewed. -/
theorem anchor_NlGlobal_Y2026_Social_c3 : NlGlobal.Y2026.Social.c3.sched = TaxKernel.Schedule.flat (0 * 100 + 50) ∧ NlGlobal.Y2026.Social.c3.ceiling = 79409 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/nl_stcrt_2025_42324_premies_2026.txt (sha256 35cd9a8791ffed99, offset 3851), in force: Regeling SZW Stcrt. 2025, 42324 (zoek.officielebekendmakingen.nl/stcrt-2025-42324.html), art. IX: in force 1 January 2026; figures for the year 2026. Social module money in whole euros (kernel whole units), rates in bp: "Het hoge premiepercentage, bedoeld in artikel 27, eerste lid, van de Wet financiering sociale verzekeringen, is voor het jaar 2026 7,74%.". Reviewed. -/
theorem anchor_NlGlobal_Y2026_Social_awfHighBp : NlGlobal.Y2026.Social.awfHighBp = 7 * 100 + 74 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/nl_stcrt_2025_42324_premies_2026.txt (sha256 35cd9a8791ffed99, offset 4379), in force: Regeling SZW Stcrt. 2025, 42324 (zoek.officielebekendmakingen.nl/stcrt-2025-42324.html), art. IX: in force 1 January 2026; figures for the year 2026. Social module money in whole euros (kernel whole units), rates in bp: "Het lage premiepercentage, bedoeld in artikel 36, eerste lid, van de Wet financiering sociale verzekeringen, is voor het jaar 2026 6,27%.". Reviewed. -/
theorem anchor_NlGlobal_Y2026_Social_aofLowBp : NlGlobal.Y2026.Social.aofLowBp = 6 * 100 + 27 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/stcrt-2024-38722.txt (sha256 3eeba425a2dca7d9, offset 3667), in force: Regeling SZW Stcrt. 2024, 38722, figures for the year 2025 (base record reused by the 2026 key for c1/c3 rates). Whole euros, bp; maximum: bedraagt voor het jaar 2025 voor een loontijdvak van een jaar € 75.864.: "Het lage premiepercentage, bedoeld in artikel 27, eerste, tweede en derde lid, van de Wet financiering sociale verzekeringen is voor het jaar 2025 2,74%.". Reviewed. -/
theorem anchor_NlGlobal_Social_c1 : NlGlobal.Social.c1.sched = TaxKernel.Schedule.flat (2 * 100 + 74) ∧ NlGlobal.Social.c1.ceiling = 75864 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/stcrt-2024-38722.txt (sha256 3eeba425a2dca7d9, offset 4205), in force: Regeling SZW Stcrt. 2024, 38722, figures for the year 2025 (base record reused by the 2026 key for c1/c3 rates). Whole euros, bp; maximum: bedraagt voor het jaar 2025 voor een loontijdvak van een jaar € 75.864.: "Het hoge premiepercentage, bedoeld in artikel 36, eerste lid, van de Wet financiering sociale verzekeringen, is voor het jaar 2025 7,64%.". Reviewed. -/
theorem anchor_NlGlobal_Social_c2 : NlGlobal.Social.c2.sched = TaxKernel.Schedule.flat (7 * 100 + 64) ∧ NlGlobal.Social.c2.ceiling = 75864 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/stcrt-2024-38722.txt (sha256 3eeba425a2dca7d9, offset 4537), in force: Regeling SZW Stcrt. 2024, 38722, figures for the year 2025 (base record reused by the 2026 key for c1/c3 rates). Whole euros, bp; maximum: bedraagt voor het jaar 2025 voor een loontijdvak van een jaar € 75.864.: "De premieopslag, bedoeld in artikel 1.10, eerste lid, van de Wet kinderopvang, is voor het jaar 2025 0,50%.". Reviewed. -/
theorem anchor_NlGlobal_Social_c3 : NlGlobal.Social.c3.sched = TaxKernel.Schedule.flat (0 * 100 + 50) ∧ NlGlobal.Social.c3.ceiling = 75864 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/stcrt-2024-38722.txt (sha256 3eeba425a2dca7d9, offset 3533), in force: Regeling SZW Stcrt. 2024, 38722, figures for the year 2025 (base record reused by the 2026 key for c1/c3 rates). Whole euros, bp: "bedraagt voor het jaar 2025 voor een loontijdvak van een jaar € 75.864.". Reviewed. -/
theorem anchor_NlGlobal_Social_c1_max : NlGlobal.Social.c1.ceiling = 75864 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/nl_handboek_loonheffingen_2026_okt2026_20261127.txt (sha256 58d30b621c8c1588, offset 133858), in force: Handboek Loonheffingen 2026 (Belastingdienst, okt 2026): AOW age 67 for 2024-2027 (AOW art. 7a): "De AOW-leeftijd is voor 2024 tot en met 2027 vastgesteld op 67 jaar.". Reviewed. -/
theorem anchor_NLTax26_aowAge : NLTax26.aowAge = 67 := by decide
