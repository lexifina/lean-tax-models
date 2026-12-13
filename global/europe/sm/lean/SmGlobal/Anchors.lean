import SmGlobal.Corporate
import SmGlobal.Y2026.Corporate
import SmGlobal.Y2026.Pit.Basic
import SmGlobal.Y2026.Pit.Params
import SmGlobal.Y2026.Social

/-!
# SmGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x100, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/igr_166_2013_coord_connote.txt (sha256 f846cbbd7f358698, offset 668991), in force: Legge 16 dicembre 2013 n. 166 (IGR), testo coordinato aggiornato al 12.12.2025 incl. Legge 141/2025 (Consiglio Grande e Generale), in force 2026; Allegato C art. C1 c. 1: "Scaglioni di reddito Aliquota d’imposta sino a €10.000,00 9% da €10.000,01 a €18.000,00 13% da €18.000,01 a €28.000,00 17% da €28.000,01 a €38.000,00 21% da €38.000,01 a €50.000,00 25% da €50.000,01 a €65.000,00 28% da €65.000,01 a €80.000,00 31% Oltre €80.000,00 35% 2. Gli scaglioni sono adeguati automaticamente". Reviewed. -/
theorem anchor_SmTax26_tariff : SmTax26.tariff = TaxKernel.Schedule.ofList [(0, 900), (1000000, 1300), (1800000, 1700), (2800000, 2100), (3800000, 2500), (5000000, 2800), (6500000, 3100), (8000000, 3500)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/igr_166_2013_coord_connote.txt (sha256 f846cbbd7f358698, offset 113581), in force: Legge 16 dicembre 2013 n. 166 (IGR), testo coordinato aggiornato al 12.12.2025 incl. Legge 141/2025 (Consiglio Grande e Generale), in force 2026; art. 24 c. 4: "al netto dei contributi previdenziali ed assistenziali obbligatori a carico del lavoratore dipendente e di un abbattimento forfettario pari al 7% e sino ad un massimo di €2.800,00" -- text 7 x 100 = 700. Reviewed. -/
theorem anchor_SmTax26_empAbatementRate : SmTax26.empAbatementRate = 700 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/igr_166_2013_coord_connote.txt (sha256 f846cbbd7f358698, offset 113581), in force: Legge 16 dicembre 2013 n. 166 (IGR), testo coordinato aggiornato al 12.12.2025 incl. Legge 141/2025 (Consiglio Grande e Generale), in force 2026; art. 24 c. 4: "al netto dei contributi previdenziali ed assistenziali obbligatori a carico del lavoratore dipendente e di un abbattimento forfettario pari al 7% e sino ad un massimo di €2.800,00" -- text 2800 x 100 = 280000. Reviewed. -/
theorem anchor_SmTax26_empAbatementCapC : SmTax26.empAbatementCapC = 280000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/igr_166_2013_coord_connote.txt (sha256 f846cbbd7f358698, offset 122206), in force: Legge 16 dicembre 2013 n. 166 (IGR), testo coordinato aggiornato al 12.12.2025 incl. Legge 141/2025 (Consiglio Grande e Generale), in force 2026; art. 26 c. 1: "Art. 26 (Redditi da pensione) 1. I redditi da pensione percepiti da soggetti residenti sono imponibili al netto di un abbattimento forfettario pari a: a) 20% per i redditi fino a 13.000,00 euro; b) 12% per la parte eccedente i 13.000,01 euro fino ai 19.500,00 euro; c) 9% per la parte eccedente i 19.500,01 euro fino ai 26.000,00 euro; d) 7% oltre i 26.000,00 euro.". Reviewed. -/
theorem anchor_SmTax26_pensionAbatement : SmTax26.pensionAbatement = TaxKernel.Schedule.ofList [(0, 2000), (1300000, 1200), (1950000, 900), (2600000, 700)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/igr_166_2013_coord_connote.txt (sha256 f846cbbd7f358698, offset 64182), in force: Legge 16 dicembre 2013 n. 166 (IGR), testo coordinato aggiornato al 12.12.2025 incl. Legge 141/2025 (Consiglio Grande e Generale), in force 2026; art. 16 c. 1 a) (250 EUR in every version): "a) euro 250,00 (duecentocinquanta/00) per il coniuge a carico non legalmente ed effettivamente separato; b) euro 250,00 (duecentocinquanta/00) per ogni figlio a carico;" -- text 250 x 100 = 25000. Reviewed. -/
theorem anchor_SmTax26_spouseCreditC : SmTax26.spouseCreditC = 25000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/igr_166_2013_coord_connote.txt (sha256 f846cbbd7f358698, offset 64182), in force: Legge 16 dicembre 2013 n. 166 (IGR), testo coordinato aggiornato al 12.12.2025 incl. Legge 141/2025 (Consiglio Grande e Generale), in force 2026; art. 16 c. 1 b): "a) euro 250,00 (duecentocinquanta/00) per il coniuge a carico non legalmente ed effettivamente separato; b) euro 250,00 (duecentocinquanta/00) per ogni figlio a carico;" -- text 250 x 100 = 25000. Reviewed. -/
theorem anchor_SmTax26_childCreditC : SmTax26.childCreditC = 25000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/igr_166_2013_coord_connote.txt (sha256 f846cbbd7f358698, offset 696566), in force: Legge 16 dicembre 2013 n. 166 (IGR), testo coordinato aggiornato al 12.12.2025 incl. Legge 141/2025 (Consiglio Grande e Generale), in force 2026; Allegato E art. E3 c. 2 (Legge 141/2025), from the 2026 tax period: "2. Sui redditi imponibili di cui al comma 1, di importo fino ad euro 8.360,00 (ottomilatrecentosessanta/00), è riconosciuta, senza oneri di documentazione delle spese SMaC, una detrazione d’imposta massima, denominata “Quota detrazione no SMaC” di euro 752,40 (settecentocinquantadue/40). La predetta detrazione diminuisce proporzionalmente all’aumentare del reddito imponibile fino ad euro 16.720,00". Reviewed. -/
theorem anchor_SmTax26_e3Credit_noSmac : SmTax26.e3Credit 836000 0 = 75240 ∧ SmTax26.e3Credit 1254000 0 = 37620 ∧ SmTax26.e3Credit 1672000 0 = 0 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/igr_166_2013_coord_connote.txt (sha256 f846cbbd7f358698, offset 699129), in force: Legge 16 dicembre 2013 n. 166 (IGR), testo coordinato aggiornato al 12.12.2025 incl. Legge 141/2025 (Consiglio Grande e Generale), in force 2026; Allegato E art. E3 Tabella 1, last rows (Legge 141/2025): "37.970,01 42.500,00 1.900,00 1.900,00 10.000,00 19,00% 42.500,01 1.900,00 1.900,00 10.000,00 19,00%". Reviewed. -/
theorem anchor_SmTax26_e3Credit_top : SmTax26.e3Credit 4500000 1000000 = 190000 ∧ SmTax26.e3Credit 4500000 2000000 = 190000 ∧ SmTax26.e3Credit 4500000 0 = 0 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/igr_166_2013_coord_connote.txt (sha256 f846cbbd7f358698, offset -1), in force: Legge 16 dicembre 2013 n. 166 (IGR), testo coordinato aggiornato al 12.12.2025 incl. Legge 141/2025, in force 2026; Allegato E art. E3 Tabella 1, all eleven bands (upper limit, quota detrazione no SMaC, limite spese SMaC, percentuale, quota detrazione SMaC; cents and 1/100 %); the 500,00/1.125,00 band uses the 1.125,00 limit per the table note '* considerando il valore limite spese SMaC di euro 1.125,00': "0,00 8.360,00 752,40 752,40 - 8.360,01 10.450,00 925,00 564,30 360,70 500,00/1.125,00 32,06%* 10.450,01 12.540,00 1.000,00 376,20 623,80 1.750,00 35,65% 12.540,01 14.630,00 1.075,00 188,10 886,90 2.375,00 37,34% 14.630,01 16.720,00 1.150,00 - 1.150,00 3.000,00 38,33% 16.720,01 20.900,00 1.300,00 1.300,00 4.250,00 30,59% 20.900,01 25.080,00 1.450,00 1.450,00 5.500,00 26,36% 25.080,01 29.260,00 1.60". Reviewed. -/
theorem anchor_SmTax26_e3Table : SmTax26.e3Table = [(836000, 75240, 0, 0, 0), (1045000, 56430, 112500, 3206, 36070), (1254000, 37620, 175000, 3565, 62380), (1463000, 18810, 237500, 3734, 88690), (1672000, 0, 300000, 3833, 115000), (2090000, 0, 425000, 3059, 130000), (2508000, 0, 550000, 2636, 145000), (2926000, 0, 675000, 2370, 160000), (3344000, 0, 800000, 2125, 170000), (3797000, 0, 925000, 1946, 180000), (4250000, 0, 1000000, 1900, 190000)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sm_l157-2022_art021_smlaw_f0f66c15.md (sha256 c5395b4b358d83c3, offset 1446), in force: Legge 157/2022 art. 21 c. 4 table, column 2026 = 17,60 % (fourth value); lexifina/san-marino-law @f0f66c15 (Archivio Leggi text); no later amendment of these provisions found in the mirror (lawgrep of 2023-2026 acts citing L. 157/2022 art. 21 / L. 73/2010); in force 2026: "a carico del datore 16,60% 17,10% 17,60% 17,60%". Reviewed. -/
theorem anchor_SmGlobal_Y2026_Social_cPension_o8 : SmGlobal.Y2026.Social.cPension.sched = TaxKernel.Schedule.flat 1760 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sm_l157-2022_art021_smlaw_f0f66c15.md (sha256 c5395b4b358d83c3, offset 545), in force: Legge 157/2022 art. 21 c. 2 (from 1.1.2023) applied to the 4 % of Legge 73/2010 art. 33 c. 1 ("a carico dei datori di lavoro privati è pari al 4%", law/sm_l73-2010_art033_smlaw_f0f66c15.md): 4,00 - 0,40 = 3,60 %; lexifina/san-marino-law @f0f66c15 (Archivio Leggi text); no later amendment of these provisions found in the mirror (lawgrep of 2023-2026 acts citing L. 157/2022 art. 21 / L. 73/2010); in force 2026: "il contributo per il Fondo malattie in carico al datore di lavoro è diminuito dello 0,40%". Reviewed. -/
theorem anchor_SmGlobal_Y2026_Social_cSickness_o8 : SmGlobal.Y2026.Social.cSickness.sched = TaxKernel.Schedule.flat (400 - 40) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sm_l73-2010_art009_smlaw_f0f66c15.md (sha256 0319475a975a94d3, offset 631), in force: Legge 73/2010 art. 9 c. 1 a); lexifina/san-marino-law @f0f66c15 (Archivio Leggi text); no later amendment of these provisions found in the mirror (lawgrep of 2023-2026 acts citing L. 157/2022 art. 21 / L. 73/2010); in force 2026: "a) a carico di tutti i datori di lavoro nella misura del 1,9%;". Reviewed. -/
theorem anchor_SmGlobal_Y2026_Social_cUnemp_o8 : SmGlobal.Y2026.Social.cUnemp.sched = TaxKernel.Schedule.flat 190 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sm_l157-2022_art021_smlaw_f0f66c15.md (sha256 c5395b4b358d83c3, offset 667), in force: Legge 157/2022 art. 21 c. 2 (from 1.1.2024) applied to the 2,4 % of Legge 73/2010 art. 33 c. 2 ("della Cassa assegni familiari ... è pari al 2,4%", law/sm_l73-2010_art033_smlaw_f0f66c15.md): 2,40 - 0,60 = 1,80 %; lexifina/san-marino-law @f0f66c15 (Archivio Leggi text); no later amendment of these provisions found in the mirror (lawgrep of 2023-2026 acts citing L. 157/2022 art. 21 / L. 73/2010); in force 2026: "il contributo per il Fondo Assegni Familiari è diminuito dello 0,60%". Reviewed. -/
theorem anchor_SmGlobal_Y2026_Social_cFamily_o8 : SmGlobal.Y2026.Social.cFamily.sched = TaxKernel.Schedule.flat (240 - 60) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sm_l157-2022_art021_smlaw_f0f66c15.md (sha256 c5395b4b358d83c3, offset 1678), in force: Legge 157/2022 art. 21 c. 3 b) and c. 4 FONDISS table, column 2026 = 2,50 % (fourth value); lexifina/san-marino-law @f0f66c15 (Archivio Leggi text); no later amendment of these provisions found in the mirror (lawgrep of 2023-2026 acts citing L. 157/2022 art. 21 / L. 73/2010); in force 2026: "a carico del datore 2,00% 2,00% 2,00% 2,50% 3,00%". Reviewed. -/
theorem anchor_SmGlobal_Y2026_Social_cFondiss_o8 : SmGlobal.Y2026.Social.cFondiss.sched = TaxKernel.Schedule.flat 250 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/igr_166_2013_coord_connote.txt (sha256 f846cbbd7f358698, offset 54440), in force: Legge 16 dicembre 2013 n. 166 (IGR), testo coordinato aggiornato al 12.12.2025 incl. Legge 141/2025 (Consiglio Grande e Generale), in force 2026; Legge 141/2025 art. 54 c. 6 (18 % instead of 17 % for 2026-2030): "è determinata applicando l’aliquota proporzionale nella misura del 18 per cento, in luogo del 17 per cento.". Reviewed. -/
theorem anchor_SmGlobal_Y2026_Corporate_cit26 : SmGlobal.Y2026.Corporate.cit26.sched = TaxKernel.Schedule.flat 1800 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/igr_166_2013_coord_connote.txt (sha256 f846cbbd7f358698, offset 390719), in force: Legge 16 dicembre 2013 n. 166 (Imposta generale sui redditi), testo coordinato aggiornato al 12.12.2025 (Consiglio Grande e Generale, law/igr_166_2013_coord_connote.txt, saved earlier, not compared): art. 103 c. 6: profits to individuals 5 %, none to other recipients that declare they do not act for an individual: "6. Gli utili distribuiti e corrisposti a persone fisiche dalle società di capitali residenti sono assoggettati a ritenuta alla fonte del 5% a titolo d’imposta. Gli utili distribuiti e corrisposti dalle società di capitali residenti a soggetti diversi dalle persone fisiche non sono assoggettati alla ritenuta a condizione che il soggetto percipiente dichiari alla società che distribuisce gli utili d". Reviewed. -/
theorem anchor_SmGlobal_p9wht_div_a21 : (SmGlobal.Corporate.p9wht.rules.filter (·.kind == .dividend)).map (·.rateBp) = [0, 5 * 100] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/igr_166_2013_coord_connote.txt (sha256 f846cbbd7f358698, offset 384713), in force: Legge 16 dicembre 2013 n. 166 (Imposta generale sui redditi), testo coordinato aggiornato al 12.12.2025 (Consiglio Grande e Generale, law/igr_166_2013_coord_connote.txt, saved earlier, not compared): art. 103 c. 1: capital income 13 %: "Art. 103 61 (Redditi di capitale) 1. Fatto salvo quanto previsto al comma 2, tutti gli operatori economici, le imprese agricole, lo Stato e gli enti pubblici e privati, che corrispondano redditi di capitali a soggetti diversi dalle banche, dalle società finanziarie e dalle società di gestione sammarinesi di cui alla Legge n.165/2005 e successive modifiche, devono operare una ritenuta, a titolo d’i". Reviewed. -/
theorem anchor_SmGlobal_p9wht_int_a21 : (SmGlobal.Corporate.p9wht.rules.filter (·.kind == .interest)).map (·.rateBp) = [13 * 100] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/igr_166_2013_coord_connote.txt (sha256 f846cbbd7f358698, offset 380843), in force: Legge 16 dicembre 2013 n. 166 (Imposta generale sui redditi), testo coordinato aggiornato al 12.12.2025 (Consiglio Grande e Generale, law/igr_166_2013_coord_connote.txt, saved earlier, not compared): art. 102 c. 1: fees for self-employed and assimilated services to non-residents 20 %: "Art. 102 59 (Redditi da lavoro autonomo ed assimilati) 1. Tutti gli operatori economici, le imprese agricole, lo Stato e gli enti pubblici e privati, che corrispondano, anche occasionalmente, compensi in denaro o natura o comunque denominati per prestazioni di lavoro autonomo o assimilate, così come definite dall’articolo 27, a soggetti residenti all’estero, anche quando le prestazioni siano effet". Reviewed. -/
theorem anchor_SmGlobal_p9wht_svc_a21 : (SmGlobal.Corporate.p9wht.rules.filter (·.kind == .services)).map (·.rateBp) = [20 * 100] := by decide
