import PlTax.Params

/-!
# PlTax: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x100, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/pit_tj2026_592.txt (sha256 7879751905f3ad02, offset 580882), in force: ustawa o PIT, tekst jednolity Dz.U. 2026 poz. 592, art. 27 ust. 1 (the 2025 model's scale is unchanged in 2026): "Podatek dochodowy, z zastrzeżeniem art. 29–30f, pobiera się od podstawy jego obliczenia według następującej skali podatkowej: Podstawa obliczenia podatku w złotych Podatek wynosi ponad do 120 000 12 % minus kwota zmniejszająca podatek 3600 zł 120 000 10 800 zł + 32 % nadwyżki ponad 120 000 zł". Reviewed. -/
theorem anchor_PlTax_scale : PlTax.scaleThreshold = 120000 * 100 ∧ PlTax.rateLow = 12 * 100 ∧ PlTax.rateHigh = 32 * 100 ∧ PlTax.kwotaZmniejszajaca = 3600 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/pit_tj2026_592.txt (sha256 7879751905f3ad02, offset 279330), in force: ustawa o PIT, tj Dz.U. 2026 poz. 592, art. 22 ust. 2 pkt 1 and 3 (unchanged in 2026): "2. Koszty uzyskania przychodów z tytułu stosunku służbowego, stosunku pracy, spółdzielczego stosunku pracy oraz pracy nakładczej: 1) wynoszą 250 zł miesięcznie, a za rok podatkowy łącznie niewięcej niż 3000 zł – w przypadku gdy podatnik uzyskuje przychody z tytułu jednego stosunku służbowego, stosunku pracy, spółdzielczego stosunku pracy oraz pracy nakładczej; 2) nie mogą przekroczyć łącznie 4500 ". Reviewed. -/
theorem anchor_PlTax_kup : PlTax.kupMonthly = 250 * 100 ∧ PlTax.kupAnnual = 3000 * 100 ∧ PlTax.kupCommuterMonthly = 300 * 100 ∧ PlTax.kupCommuterAnnual = 3600 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/pit_tj2026_592.txt (sha256 7879751905f3ad02, offset 213720), in force: ustawa o PIT, tj Dz.U. 2026 poz. 592, art. 21 ust. 1 pkt 148 (unchanged in 2026): "148) przychody: a) ze stosunku służbowego, stosunku pracy, pracy nakładczej, spółdzielczego stosunku pracy, b) z umów zlecenia, o których mowa w art. 13 pkt 8, c) z tytułu odbywania praktyki absolwenckiej, o której mowa w przepisach ustawy z dnia 17 lipca 2009 r. o prakty- kach absolwenckich (Dz. U. z 2025 r. poz. 1578), d) z tytułu odbywania stażu uczniowskiego, o którym mowa w art. 121a ustawy z". Reviewed. -/
theorem anchor_PlTax_zeroPitLimit : PlTax.zeroPitLimit = 85528 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/pit_tj2026_592.txt (sha256 7879751905f3ad02, offset 585023), in force: ustawa o PIT, tj Dz.U. 2026 poz. 592, art. 27f ust. 2 pkt 1-3 (unchanged in 2026): "1) jednego małoletniego dziecka – kwota 92,67 zł, jeżeli dochody podatnika: a) pozostającego przez cały rok podatkowy w związku małżeńskim i jego małżonka, nie przekroczyły w roku podatkowym kwoty 112 000 zł, b) niepozostającego w związku małżeńskim, w tym również przez część roku podatkowego, nie przekroczyły w roku podatkowym kwoty 56 000 zł, za wyjątkiem podatnika samotnie wychowującego małolet". Reviewed. -/
theorem anchor_PlTax_child : PlTax.childMonthly12 = 9267 ∧ PlTax.childMonthly3 = 16667 ∧ PlTax.childMonthly4 = 225 * 100 ∧ PlTax.oneChildLimitCouple = 112000 * 100 ∧ PlTax.oneChildLimitSingle = 56000 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/pit_tj2026_592.txt (sha256 7879751905f3ad02, offset 626564), in force: ustawa o PIT, tj Dz.U. 2026 poz. 592, art. 30c ust. 1 (unchanged in 2026): "Art. 30c. 1. Podatek dochodowy od dochodów z pozarolniczej działalności gospodarczej lub działów specjalnych pro- dukcji rolnej uzyskanych przez podatników, o których mowa w art. 9a ust. 2 lub 7, z zastrzeżeniem art. 29 i art. 30, wynosi 19 % podstawy obliczenia podatku.". Reviewed. -/
theorem anchor_PlTax_flatRate : PlTax.flatRate = 19 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/pit_tj2026_592.txt (sha256 7879751905f3ad02, offset 505321), in force: ustawa o PIT, tj Dz.U. 2026 poz. 592, art. 26 ust. 5 (unchanged in 2026): "5. Łączna kwota odliczeń z tytułów określonych w ust. 1 pkt 9 nie może przekroczyć w roku podatkowym kwoty stanowiącej 6 % dochodu,". Reviewed. -/
theorem anchor_PlTax_giftCapBp : PlTax.giftCapBp = 6 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sus_tj2026_1474.txt (sha256 e362140ded79e39c, offset 105666), in force: ustawa o systemie ubezpieczeń społecznych, tj Dz.U. 2026 poz. 1474, art. 22 ust. 1 pkt 1-3 (unchanged in 2026; the self-employed pay the whole rate): "Art. 22. 1. Stopy procentowe składek wynoszą: 1) 19,52 % podstawy wymiaru – na ubezpieczenie emerytalne, z zastrzeżeniem ust. 3 i 4; 2) 8,00 % podstawy wymiaru – na ubezpieczenia rentowe; 3) 2,45 % podstawy wymiaru – na ubezpieczenie chorobowe;". Reviewed. -/
theorem anchor_PlTax_sus_rates : PlTax.seEmerytalne = 1952 ∧ PlTax.seRentowe = 800 ∧ PlTax.seChorobowe = 245 ∧ PlTax.eeChorobowe = 245 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sus_tj2026_1474.txt (sha256 e362140ded79e39c, offset 68674), in force: ustawa o s.u.s., tj Dz.U. 2026 poz. 1474, art. 16 ust. 1 (emerytalne 19,52 % of art. 22 ust. 1 pkt 1, in equal parts: the employee half is 9,76 %): "12) członków rad nadzorczych – finansują z własnych środków, w równych częściach, ubezpieczeni i płatnicy składek.". Reviewed. -/
theorem anchor_PlTax_eeEmerytalne : 2 * PlTax.eeEmerytalne = 1952 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sus_tj2026_1474.txt (sha256 e362140ded79e39c, offset 68982), in force: ustawa o s.u.s., tj Dz.U. 2026 poz. 1474, art. 16 ust. 1b (unchanged in 2026): "1b. Składki na ubezpieczenia rentowe osób, o których mowa w ust. 1 i 1a, finansują z własnych środków, w wysokości 1,5 % podstawy wymiaru ubezpieczeni i w wysokości 6,5 % podstawy wymiaru płatnicy składek.". Reviewed. -/
theorem anchor_PlTax_eeRentowe : PlTax.eeRentowe = 150 := by decide
