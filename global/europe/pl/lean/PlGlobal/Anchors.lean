import PlGlobal.Corporate
import PlGlobal.Y2026.Corporate
import PlGlobal.Y2026.Pit.Params
import PlGlobal.Y2026.Pit.Scale

/-!
# PlGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x100, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/pit_tj2026_592.txt (sha256 7879751905f3ad02, offset 580882), in force: ustawa o PIT, tekst jednolity Dz.U. 2026 poz. 592 (ELI DU/2026/592), art. 27 ust. 1: "Podatek dochodowy, z zastrzeżeniem art. 29–30f, pobiera się od podstawy jego obliczenia według następującej skali podatkowej: Podstawa obliczenia podatku w złotych Podatek wynosi ponad do 120 000 12 % minus kwota zmniejszająca podatek 3600 zł 120 000 10 800 zł + 32 % nadwyżki ponad 120 000 zł". Reviewed. -/
theorem anchor_PlTax26_scale : PlTax26.scaleThreshold = 120000 * 100 ∧ PlTax26.rateLow = 12 * 100 ∧ PlTax26.rateHigh = 32 * 100 ∧ PlTax26.kwotaZmniejszajaca = 3600 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/pit_tj2026_592.txt (sha256 7879751905f3ad02, offset 279330), in force: ustawa o PIT, tekst jednolity Dz.U. 2026 poz. 592 (ELI DU/2026/592), art. 22 ust. 2 pkt 1, 3: "2. Koszty uzyskania przychodów z tytułu stosunku służbowego, stosunku pracy, spółdzielczego stosunku pracy oraz pracy nakładczej: 1) wynoszą 250 zł miesięcznie, a za rok podatkowy łącznie niewięcej niż 3000 zł – w przypadku gdy podatnik uzyskuje przychody z tytułu jednego stosunku służbowego, stosunku pracy, spółdzielczego stosunku pracy oraz pracy nakładczej; 2) nie mogą przekroczyć łącznie 4500 ". Reviewed. -/
theorem anchor_PlTax26_kup : PlTax26.kupMonthly = 250 * 100 ∧ PlTax26.kupAnnual = 3000 * 100 ∧ PlTax26.kupCommuterMonthly = 300 * 100 ∧ PlTax26.kupCommuterAnnual = 3600 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/pit_tj2026_592.txt (sha256 7879751905f3ad02, offset 213720), in force: ustawa o PIT, tekst jednolity Dz.U. 2026 poz. 592 (ELI DU/2026/592), art. 21 ust. 1 pkt 148: "148) przychody: a) ze stosunku służbowego, stosunku pracy, pracy nakładczej, spółdzielczego stosunku pracy, b) z umów zlecenia, o których mowa w art. 13 pkt 8, c) z tytułu odbywania praktyki absolwenckiej, o której mowa w przepisach ustawy z dnia 17 lipca 2009 r. o prakty- kach absolwenckich (Dz. U. z 2025 r. poz. 1578), d) z tytułu odbywania stażu uczniowskiego, o którym mowa w art. 121a ustawy z". Reviewed. -/
theorem anchor_PlTax26_zeroPitLimit : PlTax26.zeroPitLimit = 85528 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/pit_tj2026_592.txt (sha256 7879751905f3ad02, offset 585023), in force: ustawa o PIT, tekst jednolity Dz.U. 2026 poz. 592 (ELI DU/2026/592), art. 27f ust. 1 pkt 1-3: "1) jednego małoletniego dziecka – kwota 92,67 zł, jeżeli dochody podatnika: a) pozostającego przez cały rok podatkowy w związku małżeńskim i jego małżonka, nie przekroczyły w roku podatkowym kwoty 112 000 zł, b) niepozostającego w związku małżeńskim, w tym również przez część roku podatkowego, nie przekroczyły w roku podatkowym kwoty 56 000 zł, za wyjątkiem podatnika samotnie wychowującego małolet". Reviewed. -/
theorem anchor_PlTax26_child : PlTax26.childMonthly12 = 9267 ∧ PlTax26.childMonthly3 = 16667 ∧ PlTax26.childMonthly4 = 225 * 100 ∧ PlTax26.oneChildLimitCouple = 112000 * 100 ∧ PlTax26.oneChildLimitSingle = 56000 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cit_tj2026_554.txt (sha256 aadcf53cdbddd30f, offset 513020), in force: ustawa o CIT, tekst jednolity Dz.U. 2026 poz. 554, art. 19 ust. 1 pkt 1: "Art. 19. 1. Podatek, z zastrzeżeniem art. 21, art. 22, art. 24a, art. 24b, art. 24ca, art. 24d i art. 24f, wynosi: 1) 19 % podstawy opodatkowania;". Reviewed. -/
theorem anchor_PlGlobal_Corporate_cit : PlGlobal.Corporate.cit.sched = TaxKernel.Schedule.flat 1900 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/pit_tj2026_592.txt (sha256 7879751905f3ad02, offset 581008), in force: ustawa o PIT, tekst jednolity Dz.U. 2026 poz. 592 (A2), art. 27 ust. 1, in force 2026: "Podstawa obliczenia podatku w złotych Podatek wynosi ponad do 120 000 12 % minus kwota zmniejszająca podatek 3600 zł 120 000 10 800 zł + 32 % nadwyżki ponad 120 000 zł". Reviewed. -/
theorem anchor_PlTax26_scaleStatute : PlTax26.scaleStatute 3000000 = 0 ∧ PlTax26.scaleStatute 12000000 = 1080000 ∧ PlTax26.scaleStatute 13000000 = 1080000 + 320000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cit_tj2026_554.txt (sha256 aadcf53cdbddd30f, offset 757612), in force: ustawa o CIT, tekst jednolity Dz.U. 2026 poz. 554 (A2), in force for tax years begun in 2026; art. 38aa ust. 1 pkt 1 lit. a (art. 19 ust. 1 pkt 3 banks): "Art. 38aa.61) 1. Stawka podatku, o której mowa w art. 19 ust. 1 pkt 3, wynosi: 1) 30 % w roku podatkowym rozpoczynającym się w: a) 2026 r.". Reviewed. -/
theorem anchor_PlGlobal_Y2026_Corporate_bank : PlGlobal.Y2026.Corporate.bank.regime.sched = TaxKernel.Schedule.flat 3000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cit_tj2026_554.txt (sha256 aadcf53cdbddd30f, offset 760686), in force: ustawa o CIT, tekst jednolity Dz.U. 2026 poz. 554 (A2), in force for tax years begun in 2026; art. 38ab ust. 1 pkt 1 lit. a (art. 19 ust. 1 pkt 4 cooperative banks, SKOK): "Art. 38ab.61) 1. Stawka podatku, o której mowa w art. 19 ust. 1 pkt 4, wynosi: 1) 27 % w roku podatkowym rozpoczynającym się w: a) 2026 r.". Reviewed. -/
theorem anchor_PlGlobal_Y2026_Corporate_coop : PlGlobal.Y2026.Corporate.coop.regime.sched = TaxKernel.Schedule.flat 2700 := by decide
