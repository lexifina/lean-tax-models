import ITTax.Params

/-!
# ITTax: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x100, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tuir917_akn20250701.txt (sha256 be2a2b81c6be0bb4, offset 234609), in force: TUIR art. 13 c. 1 a), testo vigente al 2025-07-01 (2025 model, vendored ITTax 1.x) (Normattiva AKN): "pari a: a) ((1.955 euro)) , se il reddito complessivo non supera 15.000 euro" -- text 1955 x 100 = 195500. Reviewed. -/
theorem anchor_ITTax_dipA : ITTax.dipA = 195500 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tuir917_akn20250701.txt (sha256 be2a2b81c6be0bb4, offset 234925), in force: TUIR art. 13 c. 1 b), testo vigente al 2025-07-01 (2025 model, vendored ITTax 1.x): "b) 1.910 euro, aumentata del prodotto tra 1.190 euro e l'importo corrispondente al rapporto tra 28.000 euro" -- text 1910 x 100 = 191000. Reviewed. -/
theorem anchor_ITTax_dipB : ITTax.dipB = 191000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tuir917_akn20250701.txt (sha256 be2a2b81c6be0bb4, offset 234925), in force: TUIR art. 13 c. 1 b), testo vigente al 2025-07-01 (2025 model, vendored ITTax 1.x): "b) 1.910 euro, aumentata del prodotto tra 1.190 euro e l'importo corrispondente al rapporto tra 28.000 euro" -- text 1190 x 100 = 119000. Reviewed. -/
theorem anchor_ITTax_dipBInc : ITTax.dipBInc = 119000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tuir917_akn20250701.txt (sha256 be2a2b81c6be0bb4, offset 235416), in force: TUIR art. 13 c. 1.1, testo vigente al 2025-07-01 (2025 model, vendored ITTax 1.x): "1.1. La detrazione spettante ai sensi del comma 1 e' aumentata di un importo pari a 65 euro" -- text 65 x 100 = 6500. Reviewed. -/
theorem anchor_ITTax_dipBonus : ITTax.dipBonus = 6500 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tuir917_akn20250701.txt (sha256 be2a2b81c6be0bb4, offset 235990), in force: TUIR art. 13 c. 3 a), testo vigente al 2025-07-01 (2025 model, vendored ITTax 1.x): "a) 1.955 euro, se il reddito complessivo non supera 8.500 euro" -- text 1955 x 100 = 195500. Reviewed. -/
theorem anchor_ITTax_penA : ITTax.penA = 195500 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tuir917_akn20250701.txt (sha256 be2a2b81c6be0bb4, offset 236146), in force: TUIR art. 13 c. 3 b), testo vigente al 2025-07-01 (2025 model, vendored ITTax 1.x): "b) 700 euro, aumentata del prodotto fra 1.255 euro" -- text 700 x 100 = 70000. Reviewed. -/
theorem anchor_ITTax_penB : ITTax.penB = 70000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tuir917_akn20250701.txt (sha256 be2a2b81c6be0bb4, offset 236146), in force: TUIR art. 13 c. 3 b), testo vigente al 2025-07-01 (2025 model, vendored ITTax 1.x): "b) 700 euro, aumentata del prodotto fra 1.255 euro" -- text 1255 x 100 = 125500. Reviewed. -/
theorem anchor_ITTax_penBInc : ITTax.penBInc = 125500 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tuir917_akn20250701.txt (sha256 be2a2b81c6be0bb4, offset 236632), in force: TUIR art. 13 c. 3-bis, testo vigente al 2025-07-01 (2025 model, vendored ITTax 1.x): "3-bis. La detrazione spettante ai sensi del comma 3 e' aumentata di un importo pari a 50 euro" -- text 50 x 100 = 5000. Reviewed. -/
theorem anchor_ITTax_penBonus : ITTax.penBonus = 5000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tuir917_akn20250701.txt (sha256 be2a2b81c6be0bb4, offset 237304), in force: TUIR art. 13 c. 5 a), testo vigente al 2025-07-01 (2025 model, vendored ITTax 1.x): "a) 1.265 euro, se il reddito complessivo non supera 5.500 euro" -- text 1265 x 100 = 126500. Reviewed. -/
theorem anchor_ITTax_autA : ITTax.autA = 126500 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tuir917_akn20250701.txt (sha256 be2a2b81c6be0bb4, offset 237368), in force: TUIR art. 13 c. 5 b), testo vigente al 2025-07-01 (2025 model, vendored ITTax 1.x): "b) 500 euro, aumentata del prodotto fra 765 euro" -- text 500 x 100 = 50000. Reviewed. -/
theorem anchor_ITTax_autB : ITTax.autB = 50000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tuir917_akn20250701.txt (sha256 be2a2b81c6be0bb4, offset 237368), in force: TUIR art. 13 c. 5 b), testo vigente al 2025-07-01 (2025 model, vendored ITTax 1.x): "b) 500 euro, aumentata del prodotto fra 765 euro" -- text 765 x 100 = 76500. Reviewed. -/
theorem anchor_ITTax_autBInc : ITTax.autBInc = 76500 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tuir917_akn20250701.txt (sha256 be2a2b81c6be0bb4, offset 238227), in force: TUIR art. 13 c. 5-ter, testo vigente al 2025-07-01 (2025 model, vendored ITTax 1.x): "5-ter. La detrazione spettante ai sensi del comma 5 e' aumentata di un importo pari a 50 euro" -- text 50 x 100 = 5000. Reviewed. -/
theorem anchor_ITTax_autBonus : ITTax.autBonus = 5000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tuir917_akn20250701.txt (sha256 be2a2b81c6be0bb4, offset 227738), in force: TUIR art. 12 c. 1 a) 1), testo vigente al 2025-07-01 (2025 model, vendored ITTax 1.x): "1) 800 euro, diminuiti del prodotto tra 110 euro" -- text 800 x 100 = 80000. Reviewed. -/
theorem anchor_ITTax_conA : ITTax.conA = 80000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tuir917_akn20250701.txt (sha256 be2a2b81c6be0bb4, offset 227738), in force: TUIR art. 12 c. 1 a) 1), testo vigente al 2025-07-01 (2025 model, vendored ITTax 1.x): "1) 800 euro, diminuiti del prodotto tra 110 euro" -- text 110 x 100 = 11000. Reviewed. -/
theorem anchor_ITTax_conAMinus : ITTax.conAMinus = 11000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tuir917_akn20250701.txt (sha256 be2a2b81c6be0bb4, offset 227915), in force: TUIR art. 12 c. 1 a) 2), testo vigente al 2025-07-01 (2025 model, vendored ITTax 1.x): "2) 690 euro, se il reddito complessivo e' superiore a 15.000 euro ma non a 40.000 euro" -- text 690 x 100 = 69000. Reviewed. -/
theorem anchor_ITTax_conB : ITTax.conB = 69000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tuir917_akn20250701.txt (sha256 be2a2b81c6be0bb4, offset 229360), in force: TUIR art. 12 c. 1 c), testo vigente al 2025-07-01 (2025 model, vendored ITTax 1.x): "rapporto tra l'importo di 95.000 euro, diminuito del reddito complessivo, e 95.000 euro" -- text 95000 x 100 = 9500000. Reviewed. -/
theorem anchor_ITTax_figlioBase : ITTax.figlioBase = 9500000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tuir917_akn20250701.txt (sha256 be2a2b81c6be0bb4, offset 229510), in force: TUIR art. 12 c. 1 c), testo vigente al 2025-07-01 (2025 model, vendored ITTax 1.x): "l'importo di 95.000 euro e' aumentato per tutti di 15.000 euro per ogni figlio successivo al primo" -- text 15000 x 100 = 1500000. Reviewed. -/
theorem anchor_ITTax_figlioStep : ITTax.figlioStep = 1500000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tuir917_akn20250701.txt (sha256 be2a2b81c6be0bb4, offset 231963), in force: TUIR art. 12 c. 2, testo vigente al 2025-07-01 (2025 model, vendored ITTax 1.x): "non superiore a 2.840,51 euro, al lordo degli oneri deducibili" -- text 2840.51 x 100 = 284051. Reviewed. -/
theorem anchor_ITTax_caricoLimit : ITTax.caricoLimit = 284051 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/l207_2024_vig20250701.txt (sha256 7ef078cc06f89106, offset 4679), in force: L. 207/2024 art. 1 c. 4, testo vigente al 2025-07-01 (2025 model, vendored ITTax 1.x): "che hanno un reddito complessivo non superiore a 20.000 euro è riconosciuta una somma" -- text 20000 x 100 = 2000000. Reviewed. -/
theorem anchor_ITTax_cuneoLimit : ITTax.cuneoLimit = 2000000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/l207_2024_vig20250701.txt (sha256 7ef078cc06f89106, offset 4935), in force: L. 207/2024 art. 1 c. 4 a), testo vigente al 2025-07-01 (2025 model, vendored ITTax 1.x): "a) 7,1 per cento, se il reddito di lavoro dipendente non è superiore a 8.500 euro" -- text 8500 x 100 = 850000. Reviewed. -/
theorem anchor_ITTax_cuneoA : ITTax.cuneoA = 850000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/l207_2024_vig20250701.txt (sha256 7ef078cc06f89106, offset 5018), in force: L. 207/2024 art. 1 c. 4 b), testo vigente al 2025-07-01 (2025 model, vendored ITTax 1.x): "b) 5,3 per cento, se il reddito di lavoro dipendente è superiore a 8.500 euro ma non a 15.000 euro" -- text 15000 x 100 = 1500000. Reviewed. -/
theorem anchor_ITTax_cuneoB : ITTax.cuneoB = 1500000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/l207_2024_vig20250701.txt (sha256 7ef078cc06f89106, offset 4935), in force: L. 207/2024 art. 1 c. 4 a), testo vigente al 2025-07-01 (2025 model, vendored ITTax 1.x): "a) 7,1 per cento, se il reddito di lavoro dipendente non è superiore a 8.500 euro" -- text 7.1 x 100 = 710. Reviewed. -/
theorem anchor_ITTax_cuneoRateA : ITTax.cuneoRateA = 710 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/l207_2024_vig20250701.txt (sha256 7ef078cc06f89106, offset 5018), in force: L. 207/2024 art. 1 c. 4 b), testo vigente al 2025-07-01 (2025 model, vendored ITTax 1.x): "b) 5,3 per cento, se il reddito di lavoro dipendente è superiore a 8.500 euro ma non a 15.000 euro" -- text 5.3 x 100 = 530. Reviewed. -/
theorem anchor_ITTax_cuneoRateB : ITTax.cuneoRateB = 530 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/l207_2024_vig20250701.txt (sha256 7ef078cc06f89106, offset 5118), in force: L. 207/2024 art. 1 c. 4 c), testo vigente al 2025-07-01 (2025 model, vendored ITTax 1.x): "c) 4,8 per cento, se il reddito di lavoro dipendente è superiore a 15.000 euro" -- text 4.8 x 100 = 480. Reviewed. -/
theorem anchor_ITTax_cuneoRateC : ITTax.cuneoRateC = 480 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/l207_2024_vig20250701.txt (sha256 7ef078cc06f89106, offset 5783), in force: L. 207/2024 art. 1 c. 6 a), testo vigente al 2025-07-01 (2025 model, vendored ITTax 1.x): "a) a 1.000 euro, se l'ammontare del reddito complessivo è superiore a 20.000 euro ma non a 32.000 euro" -- text 1000 x 100 = 100000. Reviewed. -/
theorem anchor_ITTax_ulterioreFull : ITTax.ulterioreFull = 100000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tuir917_akn20261201.txt (sha256 d3f38fbdb3d42d14, offset 202421), in force: TUIR art. 12 c. 1 b), testo vigente al 2026-12-01 (A3: ITTax holds the same definition as ITTax26): "1) 10 euro, se il reddito complessivo e' superiore a 29.000 euro ma non a 29.200 euro; 2) 20 euro, se il reddito complessivo e' superiore a 29.200 euro ma non a 34.700 euro; 3) 30 euro, se il reddito complessivo e' superiore a 34.700 euro ma non a 35.000 euro; 4) 20 euro, se il reddito complessivo e' superiore a 35.000 euro ma non a 35.100 euro; 5) 10 euro, se il reddito complessivo e' superiore a". Reviewed. -/
theorem anchor_ITTax_conSupp_2026 : ITTax.conSupp = [(2900000, 2920000, 1000), (2920000, 3470000, 2000), (3470000, 3500000, 3000), (3500000, 3510000, 2000), (3510000, 3520000, 1000)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tuir917_akn20261201.txt (sha256 d3f38fbdb3d42d14, offset 296887), in force: TUIR art. 16-ter c. 2, testo vigente al 2026-12-01 (A3: ITTax holds the same definition as ITTax26): "a) 14.000 euro, se il reddito complessivo del contribuente e' superiore a 75.000 euro e non superiore a 100.000 euro; b) 8.000 euro, se il reddito complessivo del contribuente e' superiore a 100.000 euro". Reviewed. -/
theorem anchor_ITTax_capBase_bounds : ITTax.capBase 7500000 = -1 ∧ ITTax.capBase 7500001 = 1400000 ∧ ITTax.capBase 10000000 = 1400000 ∧ ITTax.capBase 10000001 = 800000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tuir917_akn20261201.txt (sha256 d3f38fbdb3d42d14, offset 297157), in force: TUIR art. 16-ter c. 3 a)-d), testo vigente al 2026-12-01 (0,50; 0,70; 0,85; 1) (A3: ITTax holds the same definition as ITTax26): "a) 0,50, se nel nucleo familiare non sono presenti figli". Reviewed. -/
theorem anchor_ITTax_capCoeff : ITTax.capCoeff 0 = 50 ∧ ITTax.capCoeff 1 = 70 ∧ ITTax.capCoeff 2 = 85 ∧ ITTax.capCoeff 3 = 100 ∧ ITTax.capCoeff 7 = 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dlgs23_2011_art3_vig20261201.txt (sha256 9a48705cf2a85d9b, offset 2543), in force: D.Lgs. 23/2011 art. 3 c. 2, testo vigente al 2026-12-01 (A3: ITTax holds the same definition as ITTax26): "la cedolare secca si applica in ragione di un'aliquota del 21 per cento". Reviewed. -/
theorem anchor_ITTax_cedolare : ITTax.cedolare = 21 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tuir917_akn20261201.txt (sha256 d3f38fbdb3d42d14, offset 367661), in force: TUIR art. 37 c. 4-bis, testo vigente al 2026-12-01 (share counted = 100 % - 5 %) (A3: ITTax holds the same definition as ITTax26): "ridotto forfetariamente del ((5 per cento))". Reviewed. -/
theorem anchor_ITTax_rentIrpefShare : ITTax.rentIrpefShare = 10000 - 5 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dlgs230_2021_art4_vig20261201.txt (sha256 c10f8f9ff010b8e5, offset 2051), in force: D.Lgs. 230/2021 art. 4 c. 1, testo vigente al 2026-12-01 (2022 terms) (A3: ITTax holds the same definition as ITTax26): "è previsto un importo pari a 175 euro mensili. Tale importo spetta in misura piena per un ISEE pari o inferiore a 15.000 euro. Per livelli di ISEE superiori, esso si riduce gradualmente secondo gli importi indicati nella tabella 1 fino a raggiungere un valore pari a 50 euro". Reviewed. -/
theorem anchor_ITTax_auuMinor : ITTax.auuMinor = (17500, 5000) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dlgs230_2021_art4_vig20261201.txt (sha256 c10f8f9ff010b8e5, offset 2909), in force: D.Lgs. 230/2021 art. 4 c. 2, testo vigente al 2026-12-01 (2022 terms) (A3: ITTax holds the same definition as ITTax26): "di età è previsto un importo pari a 85 euro mensili. Tale importo spetta in misura piena per un ISEE pari o inferiore a 15.000 euro. Per livelli di ISEE superiori, esso si riduce gradualmente secondo gli importi indicati nella tabella 1 fino a raggiungere un valore pari a 25 euro". Reviewed. -/
theorem anchor_ITTax_auuAdult : ITTax.auuAdult = (8500, 2500) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dlgs230_2021_art4_vig20261201.txt (sha256 c10f8f9ff010b8e5, offset 3343), in force: D.Lgs. 230/2021 art. 4 c. 3, testo vigente al 2026-12-01 (2022 terms) (A3: ITTax holds the same definition as ITTax26): "al secondo è prevista una maggiorazione dell'importo pari a 85 euro mensili. Tale importo spetta in misura piena per un ISEE pari o inferiore a 15.000 euro. Per livelli di ISEE superiori, esso si riduce gradualmente secondo gli importi indicati nella tabella 1 fino a raggiungere un valore pari a 15 euro". Reviewed. -/
theorem anchor_ITTax_auuThird : ITTax.auuThird = (8500, 1500) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dlgs230_2021_art4_vig20261201.txt (sha256 c10f8f9ff010b8e5, offset 4578), in force: D.Lgs. 230/2021 art. 4 c. 8, testo vigente al 2026-12-01 (2022 terms; 'fino ad annullarsi' = 0) (A3: ITTax holds the same definition as ITTax26): "re pari a 30 euro mensili. Tale importo spetta in misura piena per un ISEE pari o inferiore a 15.000 euro. Per livelli di ISEE superiori, esso si riduce gradualmente secondo gli importi indicati nella tabella 1 fino ad annullarsi". Reviewed. -/
theorem anchor_ITTax_auuBothWork : ITTax.auuBothWork = (3000, 0) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dl3_2020_art1_vig20261201.txt (sha256 8e37c41b023a8df7, offset 3176), in force: DL 3/2020 art. 1 c. 1, testo vigente al 2026-12-01 (A3: the vendored ITTax holds the same value; checked by decide): "a 1.200 euro a decorrere dall'anno 2021, se il reddito complessivo non è superiore a 15.000 euro" -- text 1200 x 100 = 120000. Reviewed. -/
theorem anchor_ITTax_tiFull : ITTax.tiFull = 120000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dl3_2020_art1_vig20261201.txt (sha256 8e37c41b023a8df7, offset 2942), in force: DL 3/2020 art. 1 c. 1 (as amended by L. 207/2024 c. 3), testo vigente al 2026-12-01 (A3: the vendored ITTax holds the same value; checked by decide): "((diminuita dell'importo di 75 euro rapportato al periodo di lavoro nell'anno,))" -- text 75 x 100 = 7500. Reviewed. -/
theorem anchor_ITTax_tiMinus : ITTax.tiMinus = 7500 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dlgs117_2017_art83_vig20261201.txt (sha256 c8275f77806cccb8, offset 3403), in force: D.Lgs. 117/2017 art. 83 c. 1, testo vigente al 2026-12-01 (A3: the vendored ITTax holds the same value; checked by decide): "si detrae un importo pari al 30 per cento degli oneri sostenuti dal contribuente per le erogazioni liberali" -- text 30 x 100 = 3000. Reviewed. -/
theorem anchor_ITTax_charityRate : ITTax.charityRate = 3000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dlgs117_2017_art83_vig20261201.txt (sha256 c8275f77806cccb8, offset 3609), in force: D.Lgs. 117/2017 art. 83 c. 1, testo vigente al 2026-12-01 (A3: the vendored ITTax holds the same value; checked by decide): "per un importo complessivo in ciascun periodo d'imposta non superiore a 30.000 euro" -- text 30000 x 100 = 3000000. Reviewed. -/
theorem anchor_ITTax_charityCap : ITTax.charityCap = 3000000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dl66_2014_art3_vig20261201.txt (sha256 9248e3c11d995340, offset 3299), in force: DL 66/2014 art. 3 c. 1, testo vigente al 2026-12-01 (A3: the vendored ITTax holds the same value; checked by decide): "sono stabilite nella misura del 26 per cento" -- text 26 x 100 = 2600. Reviewed. -/
theorem anchor_ITTax_sostitutiva : ITTax.sostitutiva = 2600 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dlgs230_2021_art4_vig20261201.txt (sha256 c10f8f9ff010b8e5, offset 2051), in force: D.Lgs. 230/2021 art. 4 c. 1, testo vigente al 2026-12-01 (2022 terms, revalued by c. 11) (A3: the vendored ITTax holds the same value; checked by decide): "è previsto un importo pari a 175 euro mensili. Tale importo spetta in misura piena per un ISEE pari o inferiore a 15.000 euro" -- text 15000 x 100 = 1500000. Reviewed. -/
theorem anchor_ITTax_auuLo : ITTax.auuLo = 1500000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dlgs230_2021_art4_vig20261201.txt (sha256 c10f8f9ff010b8e5, offset 2282), in force: D.Lgs. 230/2021 art. 4 c. 1, testo vigente al 2026-12-01 (2022 terms) (A3: the vendored ITTax holds the same value; checked by decide): "fino a raggiungere un valore pari a 50 euro in corrispondenza di un ISEE pari a 40.000 euro" -- text 40000 x 100 = 4000000. Reviewed. -/
theorem anchor_ITTax_auuHi : ITTax.auuHi = 4000000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tuir917_akn20250701.txt (sha256 be2a2b81c6be0bb4, offset 4857), in force: TUIR art. 12 c. 1 c) as in force 1.7.2025 (normattiva AKN): 950 euro per child aged 21-29: "((950 euro per ciascun figlio, compresi i figli nati fuori del matrimonio riconosciuti, i figli adottivi, affiliati o affidati, e i figli conviventi del coniuge deceduto, di eta' pari o superiore a 21 anni ma inferiore a 30 anni". Reviewed. -/
theorem anchor_ITTax_figlio_2025 : ITTax.figlio = 950 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/inps_circ26_2025.txt (sha256 aac18e8985fa07f0, offset 17217), in force: INPS circolare n. 26 del 30.1.2025: the first pensionable band 2025 55.448,00 euro (the +1 % of DL 384/1992 art. 3-ter above it) and the massimale of L. 335/1995 art. 2 c. 18 for 2025, 120.607,00 euro: "Posto che la prima fascia di retribuzione pensionabile è stata determinata, per l'anno 2025, in 55.448,00 euro, l'aliquota aggiuntiva dell’1% deve essere applicata sulla quota di retribuzione eccedente il predetto tetto retributivo che, rapportato a dodici mesi, è pari a 4.621,00 euro. Si rammenta, infatti, che ai fini del versamento del contributo aggiuntivo in questione deve essere osservato il ". Reviewed. -/
theorem anchor_ITTax_inpsBandMax_2025 : ITTax.inpsBand = 55448 * 100 ∧ ITTax.inpsMax = 120607 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/inps_circ88_2023.txt (sha256 261db700f88faa16, offset 36343), in force: INPS circolare n. 88/2023 restating the employee share of the AGO (FPLD) IVS rate for employees, 9,19 % (D.Lgs. 166/1997 art. 1 cc. 1-2), unchanged in 2025; plus the 0,30 % CIGS employee share of D.Lgs. 148/2015 art. 23 c. 1 (next record): 9,49 %: "è suddivisa con la medesima ripartizione operata presso l’Assicurazione Generale Obbligatoria per i lavoratori dipendenti (cfr. l’art. 1, commi 1 e 2, del D.lgs n. 166/1997): 23,81 per cento a carico del datore di lavoro (o committente) e 9,19 per cento a carico del lavoratore". Reviewed. -/
theorem anchor_ITTax_inpsRate_2025 : ITTax.inpsRate = 919 + 30 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dlgs148_2015_art23_vig20261201.txt (sha256 50b23e6062fc5e38, offset 2523), in force: D.Lgs. 148/2015 art. 23 c. 1 (normattiva, vig. 2026-12-01; c. 1 carries no amendment marker, in force since 2015; c. 1-bis from 1.1.2022 extends it to employers with more than 15 employees): the CIGS contribution 0,90 % of which 0,30 % on the worker; with the AGO 9,19 %: inpsRate 9,49 %: "nella misura dello 0,90 per cento della retribuzione imponibile ai fini previdenziali dei lavoratori per i quali trova applicazione la disciplina delle integrazioni salariali straordinarie, di cui 0,60 per cento a carico dell'impresa o del partito politico e 0,30 per cento a carico del lavoratore.". Reviewed. -/
theorem anchor_ITTax_inpsRate_cigs_2025 : ITTax.inpsRate - 919 = 30 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dlgs252_2005_art8_vig20261201.txt (sha256 7d3ccf9fc20d36fc, offset 5145), in force: D.Lgs. 252/2005 art. 8 c. 4 (normattiva vig. 2026-12-01, the same figure since 2007): contributions to complementary pension forms deductible up to 5.164,57 euro (2025): "sono deducibili, ai sensi dell' articolo 10 del TUIR , dal reddito complessivo per un importo non superiore ad euro 5.164,57". Reviewed. -/
theorem anchor_ITTax_pensionCap_2025 : ITTax.pensionCap = 516457 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lazio_lr22_2024_20261212.txt (sha256 c60a9973e4aa1e27, offset 2316), in force: L.R. Lazio 30.12.2024 n. 22 (Legge di stabilità regionale 2025, BURL n. 105 suppl. 1) art. 2 cc. 2-3: no maggiorazione up to 28.000,00 euro of taxable income (2025-26); for 2025 a detrazione of 60,00 euro between 28.001 and 35.000,00 euro: "2. Per gli anni di imposta 2025 e 2026, la maggiorazione dell’aliquota dell’addizionale regionale all’IRPEF di cui all’articolo 2, comma 1, della l.r. 1/2023, non trova applicazione nei confronti dei soggetti con un reddito imponibile, ai fini dell’addizionale regionale all’IRPEF, fino a 28.000,00 euro. 3. Per l’anno di imposta 2025, è disposta una detrazione dall’addizionale regionale all’IRPEF p". Reviewed. -/
theorem anchor_ITTax_lazio_2025 : ITTax.lazioNoMagg = 28000 * 100 ∧ ITTax.lazioDetr = 60 * 100 ∧ ITTax.lazioDetrLo = 28001 * 100 ∧ ITTax.lazioDetrHi = 35000 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mef_addcomirpef_H501_20261212.txt (sha256 3622303e891592bd, offset 5314), in force: MEF Dipartimento delle Finanze, addizionale comunale IRPEF register, Roma (H501), anno 2025: delibera n. 186 del 19.12.2024 (published 24.1.2025): exemption for taxable income up to 14.000,00 euro, single rate 0,9 %: "Anno 2025 Num. delibera Data delibera Data pubblicazione Note 186 19-12-2024 24-01-2025 modifica Aliquota Fascia di applicazione 0 Esenzione per redditi imponibili fino a euro 14.000,00 0,9 Aliquota unica". Reviewed. -/
theorem anchor_ITTax_roma_2025 : ITTax.romaRate = 9 * 100 / 10 ∧ ITTax.romaExempt = 14000 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/l190_2014_art1_vig20250701_20261212.txt (sha256 eb92f37e0d232a13, offset 40877), in force: L. 190/2014 art. 1 c. 54 a) as in force 1.7.2025 (normattiva): entry for revenue or fees of the previous year not above 85.000 euro: "hanno conseguito ricavi ovvero hanno percepito compensi, ragguagliati ad anno, non superiori a euro 85.000". Reviewed. -/
theorem anchor_ITTax_forfettarioEntry_2025 : ITTax.forfettarioEntryLimit = 85000 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/l190_2014_art1_vig20250701_20261212.txt (sha256 eb92f37e0d232a13, offset 51233), in force: L. 190/2014 art. 1 c. 64 as in force 1.7.2025: imposta sostitutiva 15 % on the taxable income (the 5 % start-up rate of c. 65 not used here): "Sul reddito imponibile si applica un'imposta sostitutiva dell'imposta sui redditi, delle addizionali regionali e comunali e dell'imposta regionale sulle attività produttive di cui al decreto legislativo 15 dicembre 1997, n. 446 , pari al 15 per cento.". Reviewed. -/
theorem anchor_ITTax_forfettarioRate_2025 : ITTax.forfettarioRateBp = 15 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/l190_2014_art1_vig20250701_20261212.txt (sha256 eb92f37e0d232a13, offset 56583), in force: L. 190/2014 art. 1 c. 71 as in force 1.7.2025: the regime ends in the same year when revenue or fees exceed 100.000 euro: "Il regime forfetario cessa di avere applicazione dall'anno stesso in cui i ricavi o i compensi percepiti sono superiori a 100.000 euro.". Reviewed. -/
theorem anchor_ITTax_forfettarioExit_2025 : ITTax.forfettarioExitLimit = 100000 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dlgs209_2023_art5_vig20250701_20261212.txt (sha256 c4b08f40e6f40cec, offset 3272), in force: D.Lgs. 209/2023 art. 5 c. 1 as in force 1.7.2025 (normattiva): impatriate workers' income counts towards the reddito complessivo for 50 % (within 600.000 euro a year): "entro il limite annuo di 600.000 euro concorrono alla formazione del reddito complessivo limitatamente al 50 per cento del loro ammontare". Reviewed. -/
theorem anchor_ITTax_impatriati_2025 : ITTax.impatriatiExemptBp = 100 * 100 - 50 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/l190_2014_allegato4_italy-law_3249e7d0724a.md (sha256 a3fb9db0d4b7cb1b, offset 743), in force: L. 190/2014 allegato 4 (art. 1 c. 64) as replaced by L. 208/2015 art. 1 c. 111, in force from 1.1.2016 and in 2025 (normattiva consolidated text via Global law italy-law): professional activities, coefficiente di redditivita 78 %: "((Attivita' professionali, scientifiche, tecniche, sanitarie, di istruzione, servizi finanziari e assicurativi)) (( (64-65-66) - (69-70-71-72-73-74-75) - (85) - (86-87-88) )) ((78%))" -- text 78 x 100 = 7800. Reviewed. -/
theorem anchor_ITTax_forfettarioCoeffProfBp : ITTax.forfettarioCoeffProfBp = 7800 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/l207_2024_art1_italy-law_3249e7d0724a.md (sha256 8255b68c1df802ed, offset 274979), in force: L. 207/2024 art. 1 c. 385, in force 1.1.2025: 5 % imposta sostitutiva on premi di produttivita paid in 2025: "Per i premi e le somme erogati nell'anno 2025 l'aliquota dell'imposta sostitutiva sui premi di produttivita', di cui all'articolo 1, comma 182, della legge 28 dicembre 2015, n. 208, e' ridotta al 5 per cento." -- text 5 x 100 = 500. Reviewed. -/
theorem anchor_ITTax_premioRateBp2025 : ITTax.premioRateBp2025 = 500 := by decide
