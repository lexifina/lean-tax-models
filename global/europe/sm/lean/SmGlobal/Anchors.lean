import SmGlobal.Y2026.Corporate
import SmGlobal.Y2026.Pit.Basic
import SmGlobal.Y2026.Pit.Params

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
/-- law/igr_166_2013_coord_connote.txt (sha256 f846cbbd7f358698, offset 54440), in force: Legge 16 dicembre 2013 n. 166 (IGR), testo coordinato aggiornato al 12.12.2025 incl. Legge 141/2025 (Consiglio Grande e Generale), in force 2026; Legge 141/2025 art. 54 c. 6 (18 % instead of 17 % for 2026-2030): "è determinata applicando l’aliquota proporzionale nella misura del 18 per cento, in luogo del 17 per cento.". Reviewed. -/
theorem anchor_SmGlobal_Y2026_Corporate_cit26 : SmGlobal.Y2026.Corporate.cit26.sched = TaxKernel.Schedule.flat 1800 := by decide
