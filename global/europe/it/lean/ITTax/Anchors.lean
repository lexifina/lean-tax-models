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
