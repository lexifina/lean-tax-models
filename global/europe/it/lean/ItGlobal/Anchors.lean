import ItGlobal.Consumption
import ItGlobal.Corporate
import ItGlobal.HouseholdConcepts
import ItGlobal.Property
import ItGlobal.Social
import ItGlobal.Y2026.Consumption
import ItGlobal.Y2026.Irap
import ItGlobal.Y2026.Pit.Irpef
import ItGlobal.Y2026.Pit.Params

/-!
# ItGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x100, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dpr633_art16_vig20261201.txt (sha256 214e92c54d72308d, offset 3450), in force: DPR 633/1972 art. 16, Normattiva testo vigente al 2026-12-01 (rates in words: ventidue / quattro, cinque, dieci per cento; no text_values): "((L'aliquota dell'imposta è stabilita nella misura del ventidue per cento della base imponibile dell'operazione)) . ((171)) ((L'aliquota è ridotta al quattro, al cinque e al dieci per cento". Reviewed. -/
theorem anchor_ItGlobal_Consumption_vat : ItGlobal.Consumption.vat.standard = 22 * 100 ∧ ItGlobal.Consumption.vat.reduced = 10 * 100 ∧ ItGlobal.Consumption.vat.reduced2 = 5 * 100 ∧ ItGlobal.Consumption.vat.superReduced = 4 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tuir917_akn20261201.txt (sha256 d3f38fbdb3d42d14, offset 562888), in force: TUIR art. 77 c. 1, testo vigente al 2026-12-01 (IRES, unchanged for 2026): "Art. 77. Aliquota dell'imposta 1. L'imposta e' commisurata al reddito complessivo netto con l'aliquota del 24 per cento.". Reviewed. -/
theorem anchor_ItGlobal_Corporate_cit_ires : ItGlobal.Corporate.cit.sched = TaxKernel.Schedule.flat 2400 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tuir917_akn20261201.txt (sha256 d3f38fbdb3d42d14, offset 209820), in force: TUIR art. 13 c. 1 a), testo vigente al 2026-12-01 (Normattiva AKN): "pari a: a) ((1.955 euro)) , se il reddito complessivo non supera 15.000 euro" -- text 1955 x 100 = 195500. Reviewed. -/
theorem anchor_ITTax26_dipA : ITTax26.dipA = 195500 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tuir917_akn20261201.txt (sha256 d3f38fbdb3d42d14, offset 210136), in force: TUIR art. 13 c. 1 b), testo vigente al 2026-12-01: "b) 1.910 euro, aumentata del prodotto tra 1.190 euro e l'importo corrispondente al rapporto tra 28.000 euro" -- text 1910 x 100 = 191000. Reviewed. -/
theorem anchor_ITTax26_dipB : ITTax26.dipB = 191000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tuir917_akn20261201.txt (sha256 d3f38fbdb3d42d14, offset 210136), in force: TUIR art. 13 c. 1 b), testo vigente al 2026-12-01: "b) 1.910 euro, aumentata del prodotto tra 1.190 euro e l'importo corrispondente al rapporto tra 28.000 euro" -- text 1190 x 100 = 119000. Reviewed. -/
theorem anchor_ITTax26_dipBInc : ITTax26.dipBInc = 119000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tuir917_akn20261201.txt (sha256 d3f38fbdb3d42d14, offset 210627), in force: TUIR art. 13 c. 1.1, testo vigente al 2026-12-01: "1.1. La detrazione spettante ai sensi del comma 1 e' aumentata di un importo pari a 65 euro" -- text 65 x 100 = 6500. Reviewed. -/
theorem anchor_ITTax26_dipBonus : ITTax26.dipBonus = 6500 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tuir917_akn20261201.txt (sha256 d3f38fbdb3d42d14, offset 211201), in force: TUIR art. 13 c. 3 a), testo vigente al 2026-12-01: "a) 1.955 euro, se il reddito complessivo non supera 8.500 euro" -- text 1955 x 100 = 195500. Reviewed. -/
theorem anchor_ITTax26_penA : ITTax26.penA = 195500 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tuir917_akn20261201.txt (sha256 d3f38fbdb3d42d14, offset 211357), in force: TUIR art. 13 c. 3 b), testo vigente al 2026-12-01: "b) 700 euro, aumentata del prodotto fra 1.255 euro" -- text 700 x 100 = 70000. Reviewed. -/
theorem anchor_ITTax26_penB : ITTax26.penB = 70000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tuir917_akn20261201.txt (sha256 d3f38fbdb3d42d14, offset 211357), in force: TUIR art. 13 c. 3 b), testo vigente al 2026-12-01: "b) 700 euro, aumentata del prodotto fra 1.255 euro" -- text 1255 x 100 = 125500. Reviewed. -/
theorem anchor_ITTax26_penBInc : ITTax26.penBInc = 125500 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tuir917_akn20261201.txt (sha256 d3f38fbdb3d42d14, offset 211843), in force: TUIR art. 13 c. 3-bis, testo vigente al 2026-12-01: "3-bis. La detrazione spettante ai sensi del comma 3 e' aumentata di un importo pari a 50 euro" -- text 50 x 100 = 5000. Reviewed. -/
theorem anchor_ITTax26_penBonus : ITTax26.penBonus = 5000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tuir917_akn20261201.txt (sha256 d3f38fbdb3d42d14, offset 212515), in force: TUIR art. 13 c. 5 a), testo vigente al 2026-12-01: "a) 1.265 euro, se il reddito complessivo non supera 5.500 euro" -- text 1265 x 100 = 126500. Reviewed. -/
theorem anchor_ITTax26_autA : ITTax26.autA = 126500 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tuir917_akn20261201.txt (sha256 d3f38fbdb3d42d14, offset 212579), in force: TUIR art. 13 c. 5 b), testo vigente al 2026-12-01: "b) 500 euro, aumentata del prodotto fra 765 euro" -- text 500 x 100 = 50000. Reviewed. -/
theorem anchor_ITTax26_autB : ITTax26.autB = 50000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tuir917_akn20261201.txt (sha256 d3f38fbdb3d42d14, offset 212579), in force: TUIR art. 13 c. 5 b), testo vigente al 2026-12-01: "b) 500 euro, aumentata del prodotto fra 765 euro" -- text 765 x 100 = 76500. Reviewed. -/
theorem anchor_ITTax26_autBInc : ITTax26.autBInc = 76500 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tuir917_akn20261201.txt (sha256 d3f38fbdb3d42d14, offset 213438), in force: TUIR art. 13 c. 5-ter, testo vigente al 2026-12-01: "5-ter. La detrazione spettante ai sensi del comma 5 e' aumentata di un importo pari a 50 euro" -- text 50 x 100 = 5000. Reviewed. -/
theorem anchor_ITTax26_autBonus : ITTax26.autBonus = 5000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tuir917_akn20261201.txt (sha256 d3f38fbdb3d42d14, offset 201839), in force: TUIR art. 12 c. 1 a) 1), testo vigente al 2026-12-01: "1) 800 euro, diminuiti del prodotto tra 110 euro" -- text 800 x 100 = 80000. Reviewed. -/
theorem anchor_ITTax26_conA : ITTax26.conA = 80000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tuir917_akn20261201.txt (sha256 d3f38fbdb3d42d14, offset 201839), in force: TUIR art. 12 c. 1 a) 1), testo vigente al 2026-12-01: "1) 800 euro, diminuiti del prodotto tra 110 euro" -- text 110 x 100 = 11000. Reviewed. -/
theorem anchor_ITTax26_conAMinus : ITTax26.conAMinus = 11000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tuir917_akn20261201.txt (sha256 d3f38fbdb3d42d14, offset 202016), in force: TUIR art. 12 c. 1 a) 2), testo vigente al 2026-12-01: "2) 690 euro, se il reddito complessivo e' superiore a 15.000 euro ma non a 40.000 euro" -- text 690 x 100 = 69000. Reviewed. -/
theorem anchor_ITTax26_conB : ITTax26.conB = 69000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tuir917_akn20261201.txt (sha256 d3f38fbdb3d42d14, offset 202421), in force: TUIR art. 12 c. 1 b), testo vigente al 2026-12-01: "1) 10 euro, se il reddito complessivo e' superiore a 29.000 euro ma non a 29.200 euro; 2) 20 euro, se il reddito complessivo e' superiore a 29.200 euro ma non a 34.700 euro; 3) 30 euro, se il reddito complessivo e' superiore a 34.700 euro ma non a 35.000 euro; 4) 20 euro, se il reddito complessivo e' superiore a 35.000 euro ma non a 35.100 euro; 5) 10 euro, se il reddito complessivo e' superiore a". Reviewed. -/
theorem anchor_ITTax26_conSupp_2026 : ITTax26.conSupp = [(2900000, 2920000, 1000), (2920000, 3470000, 2000), (3470000, 3500000, 3000), (3500000, 3510000, 2000), (3510000, 3520000, 1000)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tuir917_akn20261201.txt (sha256 d3f38fbdb3d42d14, offset 202856), in force: TUIR art. 12 c. 1 c), testo vigente al 2026-12-01: "c) 950 euro per ciascun figlio" -- text 950 x 100 = 95000. Reviewed. -/
theorem anchor_ITTax26_figlio : ITTax26.figlio = 95000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tuir917_akn20261201.txt (sha256 d3f38fbdb3d42d14, offset 203459), in force: TUIR art. 12 c. 1 c), testo vigente al 2026-12-01: "rapporto tra l'importo di 95.000 euro, diminuito del reddito complessivo, e 95.000 euro" -- text 95000 x 100 = 9500000. Reviewed. -/
theorem anchor_ITTax26_figlioBase : ITTax26.figlioBase = 9500000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tuir917_akn20261201.txt (sha256 d3f38fbdb3d42d14, offset 203609), in force: TUIR art. 12 c. 1 c), testo vigente al 2026-12-01: "l'importo di 95.000 euro e' aumentato per tutti di 15.000 euro per ogni figlio successivo al primo" -- text 15000 x 100 = 1500000. Reviewed. -/
theorem anchor_ITTax26_figlioStep : ITTax26.figlioStep = 1500000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tuir917_akn20261201.txt (sha256 d3f38fbdb3d42d14, offset 206058), in force: TUIR art. 12 c. 2, testo vigente al 2026-12-01: "non superiore a 2.840,51 euro, al lordo degli oneri deducibili" -- text 2840.51 x 100 = 284051. Reviewed. -/
theorem anchor_ITTax26_caricoLimit : ITTax26.caricoLimit = 284051 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tuir917_akn20261201.txt (sha256 d3f38fbdb3d42d14, offset 296887), in force: TUIR art. 16-ter c. 2, testo vigente al 2026-12-01: "a) 14.000 euro, se il reddito complessivo del contribuente e' superiore a 75.000 euro e non superiore a 100.000 euro; b) 8.000 euro, se il reddito complessivo del contribuente e' superiore a 100.000 euro". Reviewed. -/
theorem anchor_ITTax26_capBase_bounds : ITTax26.capBase 7500000 = -1 ∧ ITTax26.capBase 7500001 = 1400000 ∧ ITTax26.capBase 10000000 = 1400000 ∧ ITTax26.capBase 10000001 = 800000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tuir917_akn20261201.txt (sha256 d3f38fbdb3d42d14, offset 297157), in force: TUIR art. 16-ter c. 3 a)-d), testo vigente al 2026-12-01 (0,50; 0,70; 0,85; 1): "a) 0,50, se nel nucleo familiare non sono presenti figli". Reviewed. -/
theorem anchor_ITTax26_capCoeff : ITTax26.capCoeff 0 = 50 ∧ ITTax26.capCoeff 1 = 70 ∧ ITTax26.capCoeff 2 = 85 ∧ ITTax26.capCoeff 3 = 100 ∧ ITTax26.capCoeff 7 = 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tuir917_akn20261201.txt (sha256 d3f38fbdb3d42d14, offset 199064), in force: TUIR art. 11 c. 1 (b) as amended by L. 199/2025 art. 1 c. 3), testo vigente al 2026-12-01: "e fino a 50.000 euro, ((33 per cento)) ; c) oltre 50.000 euro, 43 per cento". Reviewed. -/
theorem anchor_ITTax26_irpefSchedY_2026 : ITTax26.irpefSchedY 2026 = TaxKernel.Schedule.ofList [(0, 2300), (2800000, 3300), (5000000, 4300)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/l207_2024_vig20261201.txt (sha256 aa25cc0489cc31d6, offset 4662), in force: L. 207/2024 art. 1 c. 4, testo vigente al 2026-12-01: "che hanno un reddito complessivo non superiore a 20.000 euro è riconosciuta una somma" -- text 20000 x 100 = 2000000. Reviewed. -/
theorem anchor_ITTax26_cuneoLimit : ITTax26.cuneoLimit = 2000000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/l207_2024_vig20261201.txt (sha256 aa25cc0489cc31d6, offset 4918), in force: L. 207/2024 art. 1 c. 4 a), testo vigente al 2026-12-01: "a) 7,1 per cento, se il reddito di lavoro dipendente non è superiore a 8.500 euro" -- text 8500 x 100 = 850000. Reviewed. -/
theorem anchor_ITTax26_cuneoA : ITTax26.cuneoA = 850000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/l207_2024_vig20261201.txt (sha256 aa25cc0489cc31d6, offset 4918), in force: L. 207/2024 art. 1 c. 4 a), testo vigente al 2026-12-01: "a) 7,1 per cento, se il reddito di lavoro dipendente non è superiore a 8.500 euro" -- text 7.1 x 100 = 710. Reviewed. -/
theorem anchor_ITTax26_cuneoRateA : ITTax26.cuneoRateA = 710 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/l207_2024_vig20261201.txt (sha256 aa25cc0489cc31d6, offset 5001), in force: L. 207/2024 art. 1 c. 4 b), testo vigente al 2026-12-01: "b) 5,3 per cento, se il reddito di lavoro dipendente è superiore a 8.500 euro ma non a 15.000 euro" -- text 15000 x 100 = 1500000. Reviewed. -/
theorem anchor_ITTax26_cuneoB : ITTax26.cuneoB = 1500000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/l207_2024_vig20261201.txt (sha256 aa25cc0489cc31d6, offset 5001), in force: L. 207/2024 art. 1 c. 4 b), testo vigente al 2026-12-01: "b) 5,3 per cento, se il reddito di lavoro dipendente è superiore a 8.500 euro ma non a 15.000 euro" -- text 5.3 x 100 = 530. Reviewed. -/
theorem anchor_ITTax26_cuneoRateB : ITTax26.cuneoRateB = 530 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/l207_2024_vig20261201.txt (sha256 aa25cc0489cc31d6, offset 5101), in force: L. 207/2024 art. 1 c. 4 c), testo vigente al 2026-12-01: "c) 4,8 per cento, se il reddito di lavoro dipendente è superiore a 15.000 euro" -- text 4.8 x 100 = 480. Reviewed. -/
theorem anchor_ITTax26_cuneoRateC : ITTax26.cuneoRateC = 480 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/l207_2024_vig20261201.txt (sha256 aa25cc0489cc31d6, offset 5766), in force: L. 207/2024 art. 1 c. 6 a), testo vigente al 2026-12-01: "a) a 1.000 euro, se l'ammontare del reddito complessivo è superiore a 20.000 euro ma non a 32.000 euro" -- text 1000 x 100 = 100000. Reviewed. -/
theorem anchor_ITTax26_ulterioreFull : ITTax26.ulterioreFull = 100000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dl3_2020_art1_vig20261201.txt (sha256 8e37c41b023a8df7, offset 3176), in force: DL 3/2020 art. 1 c. 1, testo vigente al 2026-12-01: "a 1.200 euro a decorrere dall'anno 2021, se il reddito complessivo non è superiore a 15.000 euro" -- text 1200 x 100 = 120000. Reviewed. -/
theorem anchor_ITTax26_tiFull : ITTax26.tiFull = 120000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dl3_2020_art1_vig20261201.txt (sha256 8e37c41b023a8df7, offset 2942), in force: DL 3/2020 art. 1 c. 1 (as amended by L. 207/2024 c. 3), testo vigente al 2026-12-01: "((diminuita dell'importo di 75 euro rapportato al periodo di lavoro nell'anno,))" -- text 75 x 100 = 7500. Reviewed. -/
theorem anchor_ITTax26_tiMinus : ITTax26.tiMinus = 7500 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dlgs252_2005_art8_vig20261201.txt (sha256 7d3ccf9fc20d36fc, offset 5756), in force: D.Lgs. 252/2005 art. 8 c. 4, testo vigente al 2026-12-01 (from periodo d'imposta 2026): "((A decorrere dal periodo d'imposta 2026, il limite di cui al primo periodo è innalzato a euro 5.300))" -- text 5300 x 100 = 530000. Reviewed. -/
theorem anchor_ITTax26_pensionCap : ITTax26.pensionCap = 530000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dlgs117_2017_art83_vig20261201.txt (sha256 c8275f77806cccb8, offset 3403), in force: D.Lgs. 117/2017 art. 83 c. 1, testo vigente al 2026-12-01: "si detrae un importo pari al 30 per cento degli oneri sostenuti dal contribuente per le erogazioni liberali" -- text 30 x 100 = 3000. Reviewed. -/
theorem anchor_ITTax26_charityRate : ITTax26.charityRate = 3000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dlgs117_2017_art83_vig20261201.txt (sha256 c8275f77806cccb8, offset 3609), in force: D.Lgs. 117/2017 art. 83 c. 1, testo vigente al 2026-12-01: "per un importo complessivo in ciascun periodo d'imposta non superiore a 30.000 euro" -- text 30000 x 100 = 3000000. Reviewed. -/
theorem anchor_ITTax26_charityCap : ITTax26.charityCap = 3000000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dl66_2014_art3_vig20261201.txt (sha256 9248e3c11d995340, offset 3299), in force: DL 66/2014 art. 3 c. 1, testo vigente al 2026-12-01: "sono stabilite nella misura del 26 per cento" -- text 26 x 100 = 2600. Reviewed. -/
theorem anchor_ITTax26_sostitutiva : ITTax26.sostitutiva = 2600 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dlgs23_2011_art3_vig20261201.txt (sha256 9a48705cf2a85d9b, offset 2543), in force: D.Lgs. 23/2011 art. 3 c. 2, testo vigente al 2026-12-01: "la cedolare secca si applica in ragione di un'aliquota del 21 per cento". Reviewed. -/
theorem anchor_ITTax26_cedolare : ITTax26.cedolare = 21 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tuir917_akn20261201.txt (sha256 d3f38fbdb3d42d14, offset 367661), in force: TUIR art. 37 c. 4-bis, testo vigente al 2026-12-01 (share counted = 100 % - 5 %): "ridotto forfetariamente del ((5 per cento))". Reviewed. -/
theorem anchor_ITTax26_rentIrpefShare : ITTax26.rentIrpefShare = 10000 - 5 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dlgs230_2021_art4_vig20261201.txt (sha256 c10f8f9ff010b8e5, offset 2051), in force: D.Lgs. 230/2021 art. 4 c. 1, testo vigente al 2026-12-01 (2022 terms, revalued by c. 11): "è previsto un importo pari a 175 euro mensili. Tale importo spetta in misura piena per un ISEE pari o inferiore a 15.000 euro" -- text 15000 x 100 = 1500000. Reviewed. -/
theorem anchor_ITTax26_auuLo : ITTax26.auuLo = 1500000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dlgs230_2021_art4_vig20261201.txt (sha256 c10f8f9ff010b8e5, offset 2282), in force: D.Lgs. 230/2021 art. 4 c. 1, testo vigente al 2026-12-01 (2022 terms): "fino a raggiungere un valore pari a 50 euro in corrispondenza di un ISEE pari a 40.000 euro" -- text 40000 x 100 = 4000000. Reviewed. -/
theorem anchor_ITTax26_auuHi : ITTax26.auuHi = 4000000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dlgs230_2021_art4_vig20261201.txt (sha256 c10f8f9ff010b8e5, offset 2051), in force: D.Lgs. 230/2021 art. 4 c. 1, testo vigente al 2026-12-01 (2022 terms): "è previsto un importo pari a 175 euro mensili. Tale importo spetta in misura piena per un ISEE pari o inferiore a 15.000 euro. Per livelli di ISEE superiori, esso si riduce gradualmente secondo gli importi indicati nella tabella 1 fino a raggiungere un valore pari a 50 euro". Reviewed. -/
theorem anchor_ITTax26_auuMinor : ITTax26.auuMinor = (17500, 5000) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dlgs230_2021_art4_vig20261201.txt (sha256 c10f8f9ff010b8e5, offset 2909), in force: D.Lgs. 230/2021 art. 4 c. 2, testo vigente al 2026-12-01 (2022 terms): "di età è previsto un importo pari a 85 euro mensili. Tale importo spetta in misura piena per un ISEE pari o inferiore a 15.000 euro. Per livelli di ISEE superiori, esso si riduce gradualmente secondo gli importi indicati nella tabella 1 fino a raggiungere un valore pari a 25 euro". Reviewed. -/
theorem anchor_ITTax26_auuAdult : ITTax26.auuAdult = (8500, 2500) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dlgs230_2021_art4_vig20261201.txt (sha256 c10f8f9ff010b8e5, offset 3343), in force: D.Lgs. 230/2021 art. 4 c. 3, testo vigente al 2026-12-01 (2022 terms): "al secondo è prevista una maggiorazione dell'importo pari a 85 euro mensili. Tale importo spetta in misura piena per un ISEE pari o inferiore a 15.000 euro. Per livelli di ISEE superiori, esso si riduce gradualmente secondo gli importi indicati nella tabella 1 fino a raggiungere un valore pari a 15 euro". Reviewed. -/
theorem anchor_ITTax26_auuThird : ITTax26.auuThird = (8500, 1500) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dlgs230_2021_art4_vig20261201.txt (sha256 c10f8f9ff010b8e5, offset 4578), in force: D.Lgs. 230/2021 art. 4 c. 8, testo vigente al 2026-12-01 (2022 terms; 'fino ad annullarsi' = 0): "re pari a 30 euro mensili. Tale importo spetta in misura piena per un ISEE pari o inferiore a 15.000 euro. Per livelli di ISEE superiori, esso si riduce gradualmente secondo gli importi indicati nella tabella 1 fino ad annullarsi". Reviewed. -/
theorem anchor_ITTax26_auuBothWork : ITTax26.auuBothWork = (3000, 0) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dlgs148_2015_art23_vig20261201.txt (sha256 50b23e6062fc5e38, offset 2415), in force: D.Lgs. 148/2015 art. 23 c. 1, testo vigente al 2026-12-01: "di cui 0,60 per cento a carico dell'impresa". Reviewed. -/
theorem anchor_ItGlobal_Social_c1_rate : ItGlobal.Social.c1.sched = TaxKernel.Schedule.flat 60 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dlgs148_2015_art13_vig20261201.txt (sha256 1c0f61782426e727, offset 2411), in force: D.Lgs. 148/2015 art. 13 c. 1 b), testo vigente al 2026-12-01: "b) 2,00 per cento della retribuzione imponibile ai fini previdenziali per i d". Reviewed. -/
theorem anchor_ItGlobal_Social_c2_rate : ItGlobal.Social.c2.sched = TaxKernel.Schedule.flat 200 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tua504_akn20261201.txt (sha256 0eead3dc727c5646, offset 580021), in force: L. 234/2021 art. 1 c. 986 as amended by L. 199/2025 (TUA All. I birra), Normattiva TUA testo vigente al 2026-12-01, AGGIORNAMENTO (133): "dal 1° gennaio 2026 al 31 dicembre 2027, in euro 2,98 per ettolitro e per grado-Plato". Reviewed. -/
theorem anchor_ItGlobal_Y2026_Consumption_beer26 : ItGlobal.Y2026.Consumption.beer26.perPlatoNum = 298 ∧ ItGlobal.Y2026.Consumption.beer26.perPlatoDen = 10000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tur131_akn20261201.txt (sha256 ea2ff1d475182689, offset 162053), in force: DPR 131/1986 Tariffa parte I art. 1, testo vigente al 2026-12-01: "i provvedimenti di espropriazione per pubblica utilita' e i trasferimenti coattivi 9 per cento". Reviewed. -/
theorem anchor_ItGlobal_Property_p6reg_rate : ItGlobal.Property.p6reg.sched = TaxKernel.Schedule.flat 900 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/roma_imu_2025_delibera182.txt (sha256 72d37309bbcd3d2e, offset 960), in force: Roma Capitale, prospetto IMU 2025 (Deliberazione A.C. 182/2024), applying in 2026 under L. 160/2019 art. 1 c. 767 (no 2026 prospetto in the MEF register): "1,14% Altri fabbricati" -- text 1.14 x 100 = 114. Reviewed. -/
theorem anchor_ItGlobal_Property_aliquotaAltriRoma : ItGlobal.Property.aliquotaAltriRoma = 114 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tuir917_akn20261201.txt (sha256 d3f38fbdb3d42d14, offset 199006), in force: TUIR (DPR 917/1986), Normattiva testo vigente al 2026-12-01 (A1), in force 2026; art. 11 c. 1 as amended by L. 199/2025 art. 1 c. 3: "a) fino a 28.000 euro, 23 per cento; b) oltre 28.000 euro e fino a 50.000 euro, ((33 per cento)) ; c) oltre 50.000 euro, 43 per cento.". Reviewed. -/
theorem anchor_ITTax26_irpefSched2026 : ITTax26.irpefSched2026 = TaxKernel.Schedule.ofList [(0, 2300), (2800000, 3300), (5000000, 4300)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tuir917_akn20261201.txt (sha256 d3f38fbdb3d42d14, offset 209820), in force: TUIR (DPR 917/1986), Normattiva testo vigente al 2026-12-01 (A1), in force 2026; art. 13 c. 1 a)-c) and c. 1.1 (2026 branch: dipAY 2026 = 1.955): "pari a: a) ((1.955 euro)) , se il reddito complessivo non supera 15.000 euro. L'ammontare della detrazione effettivamente spettante non puo' essere inferiore a 690 euro. Per i rapporti di lavoro a tempo determinato, l'ammontare della detrazione effettivamente spettante non puo' essere inferiore a 1.380 euro; (229) b) 1.910 euro, aumentata del prodotto tra 1.190 euro e l'importo corrispondente al r". Reviewed. -/
theorem anchor_ITTax26_detrDip_2026 : ITTax26.detrDip 1500000 2026 = 195500 ∧ ITTax26.detrDip 2800000 2026 = 191000 + 6500 ∧ ITTax26.detrDip 3900000 2026 = 95500 ∧ ITTax26.detrDip 5000000 2026 = 0 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tuir917_akn20261201.txt (sha256 d3f38fbdb3d42d14, offset 211193), in force: TUIR (DPR 917/1986), Normattiva testo vigente al 2026-12-01 (A1), in force 2026; art. 13 c. 3 a)-c) and c. 3-bis: "pari a: a) 1.955 euro, se il reddito complessivo non supera 8.500 euro. L'ammontare della detrazione effettivamente spettante non puo' essere inferiore a 713 euro; b) 700 euro, aumentata del prodotto fra 1.255 euro e l'importo corrispondente al rapporto fra 28.000 euro, diminuito del reddito complessivo, e 19.500 euro, se l'ammontare del reddito complessivo e' superiore a 8.500 euro ma non a 28.00". Reviewed. -/
theorem anchor_ITTax26_detrPen_2026 : ITTax26.detrPen 850000 = 195500 ∧ ITTax26.detrPen 2800000 = 70000 + 5000 ∧ ITTax26.detrPen 3900000 = 35000 ∧ ITTax26.detrPen 5000000 = 0 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tuir917_akn20261201.txt (sha256 d3f38fbdb3d42d14, offset 213438), in force: TUIR (DPR 917/1986), Normattiva testo vigente al 2026-12-01 (A1), in force 2026; art. 13 c. 5 (1.265 / 500 + 765 x (28.000 - r) / 22.500 / 500 x (50.000 - r) / 22.000, amounts anchored by A1 as autA/autB/autBInc) and c. 5-ter: "5-ter. La detrazione spettante ai sensi del comma 5 e' aumentata di un importo pari a 50 euro, se il reddito complessivo e' superiore a 11.000 euro ma non a 17.000 euro.". Reviewed. -/
theorem anchor_ITTax26_detrAut_2026 : ITTax26.detrAut 550000 = 126500 ∧ ITTax26.detrAut 2800000 = 50000 ∧ ITTax26.detrAut 3900000 = 25000 ∧ ITTax26.detrAut 5000000 = 0 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tuir917_akn20261201.txt (sha256 d3f38fbdb3d42d14, offset 201839), in force: TUIR (DPR 917/1986), Normattiva testo vigente al 2026-12-01 (A1), in force 2026; art. 12 c. 1 a) (b) maggiorazioni anchored by A1 as conSupp): "1) 800 euro, diminuiti del prodotto tra 110 euro e l'importo corrispondente al rapporto fra reddito complessivo e 15.000 euro, se il reddito complessivo non supera 15.000 euro; 2) 690 euro, se il reddito complessivo e' superiore a 15.000 euro ma non a 40.000 euro; 3) 690 euro, se il reddito complessivo e' superiore a 40.000 euro ma non a 80.000 euro. La detrazione spetta per la parte corrispondent". Reviewed. -/
theorem anchor_ITTax26_detrConiuge_2026 : ITTax26.detrConiuge 0 = 80000 ∧ ITTax26.detrConiuge 2000000 = 69000 ∧ ITTax26.detrConiuge 6000000 = 34500 ∧ ITTax26.detrConiuge 8000000 = 0 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/l207_2024_vig20261201.txt (sha256 aa25cc0489cc31d6, offset 5766), in force: L. 207/2024 art. 1 c. 6, Normattiva testo vigente al 2026-12-01 (A1), structural from 2025: "a) a 1.000 euro, se l'ammontare del reddito complessivo è superiore a 20.000 euro ma non a 32.000 euro; b) al prodotto tra 1.000 euro e l'importo corrispondente al rapporto tra 40.000 euro, diminuito del reddito complessivo, e 8.000 euro, se l'ammontare del reddito complessivo è superiore a 32.000 euro ma non a 40.000 euro.". Reviewed. -/
theorem anchor_ITTax26_ulteriore_2026 : ITTax26.ulteriore 2000000 = 0 ∧ ITTax26.ulteriore 3200000 = 100000 ∧ ITTax26.ulteriore 3600000 = 50000 ∧ ITTax26.ulteriore 4000000 = 0 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dlgs446_1997_art11_vig20261201_20261211.txt (sha256 1e3e944cbc26d3ef, offset 6564), in force: D.Lgs. 446/1997 art. 11 c. 4-bis, Normattiva testo vigente al 2026-12-01: "a) euro 8.000 se la base imponibile non supera euro 180.759,91; b) euro 6.000 se la base imponibile supera euro 180.759,91 ma non euro 180.839,91; c) euro 4.000 se la base imponibile supera euro 180.839,91 ma non euro 180.919,91; d) euro 2.000 se la base imponibile supera euro 180.919,91 ma non euro 180.999,91;". Reviewed. -/
theorem anchor_ItGlobal_Y2026_Irap_ded4bisCents : ItGlobal.Y2026.Irap.ded4bisCents 18075991 = 800000 ∧ ItGlobal.Y2026.Irap.ded4bisCents 18075992 = 600000 ∧ ItGlobal.Y2026.Irap.ded4bisCents 18083991 = 600000 ∧ ItGlobal.Y2026.Irap.ded4bisCents 18091991 = 400000 ∧ ItGlobal.Y2026.Irap.ded4bisCents 18099991 = 200000 ∧ ItGlobal.Y2026.Irap.ded4bisCents 18099992 = 0 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dlgs504_1995_art39octies_vig20261201_20261211.txt (sha256 fa31ee95e4b6d283, offset 10692), in force: D.Lgs. 504/1995 (TUA) art. 39-octies c. 3 a) as amended by L. 199/2025, Normattiva testo vigente al 2026-12-01 (specific element only; the 49,23 % ad valorem of Allegato I not checked): "«per l'anno 2026, in 32 euro per 1.000 sigarette, per l'anno 2027, in 35,50 euro per 1.000 sigarette". Reviewed. -/
theorem anchor_ItGlobal_Y2026_Consumption_cigarettes26_specific : ItGlobal.Y2026.Consumption.cigarettes26.perUnitNum = 3200 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dl66_2014_art3_vig20261201.txt (sha256 9248e3c11d995340, offset 3299), in force: D.L. 66/2014 art. 3 c. 1, Normattiva vigente al 1.12.2026 (ritenute on capital income, incl. DPR 600/1973 art. 27): "sono stabilite nella misura del 26 per cento". Reviewed. -/
theorem anchor_ItGlobal_Corporate_p8wht2 : ItGlobal.Corporate.p8wht2.rules.head?.map (·.rateBp) = some 2600 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tuir917_akn20261201.txt (sha256 d3f38fbdb3d42d14, offset 296117), in force: TUIR art. 16-ter c. 1-3 a), Normattiva AKN vigente al 1.12.2026: "per i soggetti con reddito complessivo superiore a 75.000 euro gli oneri e le spese per i quali il presente testo unico o altre disposizioni normative prevedono una detrazione dall'imposta lorda, considerati complessivamente, sono ammessi in detrazione fino all'ammontare calcolato moltiplicando l'importo base determinato ai sensi del comma 2 in corrispondenza del reddito complessivo del contribuen". Reviewed. -/
theorem anchor_ItGlobal_HouseholdConcepts_itOneriCeil : ItGlobal.HouseholdConcepts.itOneriCeil 75000 0 = -1 ∧ ItGlobal.HouseholdConcepts.itOneriCeil 90000 0 = 7000 ∧ ItGlobal.HouseholdConcepts.itOneriCeil 150000 0 = 4000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dpcm159-art4_gl_20260101.txt (sha256 490aa94daee0431a, offset 5745), in force: DPCM 5 dicembre 2013 n. 159 (ISEE) art. 4 c. 3 lett. e), Normattiva version 2026-01-01 (Global law italy-law@6039fa40, Source https://www.normattiva.it/atto/caricaDettaglioAtto?atto.dataPubblicazioneGazzetta=2014-01-24&atto.codiceRedazionale=14G00009): "e) fino ad un massimo di 3.000 euro, una quota dei redditi da lavoro dipendente, nonche' degli altri redditi da lavoro ad essi assimilati a fini fiscali, pari al 20 per cento dei redditi medesimi;" -- text 3000 x 100 = 300000. Reviewed. -/
theorem anchor_ITTax26_iseeDipCap : ITTax26.iseeDipCap = 300000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dpcm159-art4_gl_20260101.txt (sha256 490aa94daee0431a, offset 5942), in force: DPCM 159/2013 art. 4 c. 3 lett. f), Normattiva version 2026-01-01 (italy-law@6039fa40): "f) fino ad un massimo di 1.000 euro e alternativamente a quanto previsto alla lettera e), una quota dei redditi da pensione" -- text 1000 x 100 = 100000. Reviewed. -/
theorem anchor_ITTax26_iseePenCap : ITTax26.iseePenCap = 100000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dpcm159-all1_gl_20260101.txt (sha256 0c93114a89f3211b, offset 241), in force: DPCM 159/2013 Allegato 1 (scala di equivalenza), Normattiva version 2026-01-01 (italy-law@6039fa40); parameters x 100: "Numero componenti Parametro 1 1,00 2 1,57 3 2,04 4 2,46 5 2,85 Il parametro della scala di equivalenza e' incrementato di 0,35 per ogni ulteriore componente.". Reviewed. -/
theorem anchor_A11_ITTax26_scalaBase : ITTax26.scalaBase 1 = 100 ∧ ITTax26.scalaBase 2 = 157 ∧ ITTax26.scalaBase 3 = 204 ∧ ITTax26.scalaBase 4 = 246 ∧ ITTax26.scalaBase 5 = 285 ∧ ITTax26.scalaBase 6 = 285 + 35 ∧ ITTax26.scalaBase 8 = 285 + 3 * 35 := by decide
