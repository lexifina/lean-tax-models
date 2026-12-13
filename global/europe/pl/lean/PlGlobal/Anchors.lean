import PlGlobal.Consumption
import PlGlobal.Corporate
import PlGlobal.HouseholdConcepts
import PlGlobal.Other
import PlGlobal.Property
import PlGlobal.Social
import PlGlobal.Y2026.Consumption
import PlGlobal.Y2026.Corporate
import PlGlobal.Y2026.Pit.Household
import PlGlobal.Y2026.Pit.Params
import PlGlobal.Y2026.Pit.Scale
import PlGlobal.Y2026.Property
import PlGlobal.Y2026.Social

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

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/pit_tj2026_592.txt (sha256 7879751905f3ad02, offset 279460), in force: ustawa o podatku dochodowym od osób fizycznych, tekst jednolity Dz.U. 2026 poz. 592 (api.sejm.gov.pl, law/pit_tj2026_592.txt saved earlier, never compared for this definition); amounts in grosze: art. 22 ust. 2 pkt 1: 3000 zł a year: "1) wynoszą 250 zł miesięcznie, a za rok podatkowy łącznie niewięcej niż 3000 zł". Reviewed. -/
theorem anchor_PlTax26_kupAnnual_a22 : PlTax26.kupAnnual = 3000 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/pit_tj2026_592.txt (sha256 7879751905f3ad02, offset 279927), in force: ustawa o podatku dochodowym od osób fizycznych, tekst jednolity Dz.U. 2026 poz. 592 (api.sejm.gov.pl, law/pit_tj2026_592.txt saved earlier, never compared for this definition); amounts in grosze: art. 22 ust. 2 pkt 3: 3600 zł a year: "3) wynoszą 300 zł miesięcznie, a za rok podatkowy łącznie niewięcej niż 3600 zł". Reviewed. -/
theorem anchor_PlTax26_kupCommuterAnnual_a22 : PlTax26.kupCommuterAnnual = 3600 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/pit_tj2026_592.txt (sha256 7879751905f3ad02, offset 279927), in force: ustawa o podatku dochodowym od osób fizycznych, tekst jednolity Dz.U. 2026 poz. 592 (api.sejm.gov.pl, law/pit_tj2026_592.txt saved earlier, never compared for this definition); amounts in grosze: art. 22 ust. 2 pkt 3: 300 zł a month: "3) wynoszą 300 zł miesięcznie, a za rok podatkowy łącznie niewięcej niż 3600 zł". Reviewed. -/
theorem anchor_PlTax26_kupCommuterMonthly_a22 : PlTax26.kupCommuterMonthly = 300 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/pit_tj2026_592.txt (sha256 7879751905f3ad02, offset 581046), in force: ustawa o podatku dochodowym od osób fizycznych, tekst jednolity Dz.U. 2026 poz. 592 (api.sejm.gov.pl, law/pit_tj2026_592.txt saved earlier, never compared for this definition); amounts in grosze: art. 27 ust. 1: kwota zmniejszająca podatek 3600 zł: "Podatek wynosi ponad do 120 000 12 % minus kwota zmniejszająca podatek 3600 zł 120 000 10 800 zł + 32 % nadwyżki ponad 120 000 zł". Reviewed. -/
theorem anchor_PlTax26_kwotaZmniejszajaca_a22 : PlTax26.kwotaZmniejszajaca = 3600 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/pit_tj2026_592.txt (sha256 7879751905f3ad02, offset 581046), in force: ustawa o podatku dochodowym od osób fizycznych, tekst jednolity Dz.U. 2026 poz. 592 (api.sejm.gov.pl, law/pit_tj2026_592.txt saved earlier, never compared for this definition); amounts in grosze: art. 27 ust. 1: 12 % to 120 000 zł: "Podatek wynosi ponad do 120 000 12 % minus kwota zmniejszająca podatek 3600 zł 120 000 10 800 zł + 32 % nadwyżki ponad 120 000 zł". Reviewed. -/
theorem anchor_PlTax26_rateLow_a22 : PlTax26.rateLow = 12 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/pit_tj2026_592.txt (sha256 7879751905f3ad02, offset 581046), in force: ustawa o podatku dochodowym od osób fizycznych, tekst jednolity Dz.U. 2026 poz. 592 (api.sejm.gov.pl, law/pit_tj2026_592.txt saved earlier, never compared for this definition); amounts in grosze: art. 27 ust. 1: 32 % above 120 000 zł: "Podatek wynosi ponad do 120 000 12 % minus kwota zmniejszająca podatek 3600 zł 120 000 10 800 zł + 32 % nadwyżki ponad 120 000 zł". Reviewed. -/
theorem anchor_PlTax26_rateHigh_a22 : PlTax26.rateHigh = 32 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/pit_tj2026_592.txt (sha256 7879751905f3ad02, offset 585699), in force: ustawa o podatku dochodowym od osób fizycznych, tekst jednolity Dz.U. 2026 poz. 592 (api.sejm.gov.pl, law/pit_tj2026_592.txt saved earlier, never compared for this definition); amounts in grosze: art. 27f ust. 1 pkt 3 lit. b: 166,67 zł a month for the third child: "b) 166,67 zł na trzecie dziecko,". Reviewed. -/
theorem anchor_PlTax26_childMonthly3_a22 : PlTax26.childMonthly3 = 16667 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/pit_tj2026_592.txt (sha256 7879751905f3ad02, offset 585732), in force: ustawa o podatku dochodowym od osób fizycznych, tekst jednolity Dz.U. 2026 poz. 592 (api.sejm.gov.pl, law/pit_tj2026_592.txt saved earlier, never compared for this definition); amounts in grosze: art. 27f ust. 1 pkt 3 lit. c: 225 zł a month for the fourth and each further child: "c) 225 zł na czwarte i każde kolejne dziecko.". Reviewed. -/
theorem anchor_PlTax26_childMonthly4_a22 : PlTax26.childMonthly4 = 225 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/pit_tj2026_592.txt (sha256 7879751905f3ad02, offset 585179), in force: ustawa o podatku dochodowym od osób fizycznych, tekst jednolity Dz.U. 2026 poz. 592 (api.sejm.gov.pl, law/pit_tj2026_592.txt saved earlier, never compared for this definition); amounts in grosze: art. 27f ust. 1 pkt 1 lit. a: one child, income of the couple at most 112 000 zł: "nie przekroczyły w roku podatkowym kwoty 112 000 zł,". Reviewed. -/
theorem anchor_PlTax26_oneChildLimitCouple_a22 : PlTax26.oneChildLimitCouple = 112000 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/pit_tj2026_592.txt (sha256 7879751905f3ad02, offset 585318), in force: ustawa o podatku dochodowym od osób fizycznych, tekst jednolity Dz.U. 2026 poz. 592 (api.sejm.gov.pl, law/pit_tj2026_592.txt saved earlier, never compared for this definition); amounts in grosze: art. 27f ust. 1 pkt 1 lit. b: one child, single parent income at most 56 000 zł: "nie przekroczyły w roku podatkowym kwoty 56 000 zł,". Reviewed. -/
theorem anchor_PlTax26_oneChildLimitSingle_a22 : PlTax26.oneChildLimitSingle = 56000 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/pl_mp_2025_poz1206_ograniczenie_2026_sejm_20261127.txt (sha256 4e37a30f8622e85d, offset 564), in force: Obwieszczenie MRPiPS z 19.11.2025, M.P. 2025 poz. 1206 (api.sejm.gov.pl ELI PDF; copied by A25 from exchange/law/PL + ARCHIVE_INDEX), under ustawa o SUS art. 19 ust. 10: annual limit of the pension and disability contribution base in 2026 282 600 zł (forecast average wage 9420 zł): "ogłasza się, że kwota ograniczenia rocznej podstawy wymiaru składek na ubezpieczenia emerytalne i rentowe w roku 2026 wynosi 282 600 zł". Reviewed. -/
theorem anchor_PlTax26_ceilingY3_a25 : PlTax26.ceilingY3 2026 = 282600 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/pl_mp_2025_poz1206_ograniczenie_2026_sejm_20261127.txt (sha256 4e37a30f8622e85d, offset 564), in force: Obwieszczenie MRPiPS z 19.11.2025, M.P. 2025 poz. 1206 (api.sejm.gov.pl ELI PDF; copied by A25 from exchange/law/PL + ARCHIVE_INDEX), under ustawa o SUS art. 19 ust. 10: annual limit of the pension and disability contribution base in 2026 282 600 zł (forecast average wage 9420 zł) (the 2026 ceiling of c0): "ogłasza się, że kwota ograniczenia rocznej podstawy wymiaru składek na ubezpieczenia emerytalne i rentowe w roku 2026 wynosi 282 600 zł". Reviewed. -/
theorem anchor_PlGlobal_Y2026_Social_c0_a25 : PlGlobal.Y2026.Social.c0.ceiling = 282600 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/pl_mp_2025_poz1206_ograniczenie_2026_sejm_20261127.txt (sha256 4e37a30f8622e85d, offset 564), in force: Obwieszczenie MRPiPS z 19.11.2025, M.P. 2025 poz. 1206 (api.sejm.gov.pl ELI PDF; copied by A25 from exchange/law/PL + ARCHIVE_INDEX), under ustawa o SUS art. 19 ust. 10: annual limit of the pension and disability contribution base in 2026 282 600 zł (forecast average wage 9420 zł) (the 2026 ceiling of c1): "ogłasza się, że kwota ograniczenia rocznej podstawy wymiaru składek na ubezpieczenia emerytalne i rentowe w roku 2026 wynosi 282 600 zł". Reviewed. -/
theorem anchor_PlGlobal_Y2026_Social_c1_a25 : PlGlobal.Y2026.Social.c1.ceiling = 282600 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ryczalt_tj2025_843.txt (sha256 75422f851615e1e3, offset 42488), in force: ustawa o zryczałtowanym podatku dochodowym, t.j. Dz.U. 2025 poz. 843 (latest consolidated text saved; the rates of art. 12 ust. 1 unchanged for 2026), art. 12 ust. 1 (rental, 8,5 % to 100 000 zł): "8,5 % przychodów do kwoty 100 000 zł oraz 12,5 % przychodów od nadwyżki ponad kwotę 100 000 zł" -- text 8.5 x 100 = 850. Reviewed. -/
theorem anchor_PlTax26_rentLow : PlTax26.rentLow = 850 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ryczalt_tj2025_843.txt (sha256 75422f851615e1e3, offset 42488), in force: ustawa o zryczałtowanym podatku dochodowym, t.j. Dz.U. 2025 poz. 843 (latest consolidated text saved; the rates of art. 12 ust. 1 unchanged for 2026), art. 12 ust. 1 (rental, 12,5 % above 100 000 zł): "8,5 % przychodów do kwoty 100 000 zł oraz 12,5 % przychodów od nadwyżki ponad kwotę 100 000 zł" -- text 12.5 x 100 = 1250. Reviewed. -/
theorem anchor_PlTax26_rentHigh : PlTax26.rentHigh = 1250 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ryczalt_tj2025_843.txt (sha256 75422f851615e1e3, offset 42488), in force: ustawa o zryczałtowanym podatku dochodowym, t.j. Dz.U. 2025 poz. 843 (latest consolidated text saved; the rates of art. 12 ust. 1 unchanged for 2026), art. 12 ust. 1 (rental band end 100 000 zł): "8,5 % przychodów do kwoty 100 000 zł oraz 12,5 % przychodów od nadwyżki ponad kwotę 100 000 zł" -- text 100000 x 100 = 10000000. Reviewed. -/
theorem anchor_PlTax26_rentThreshold : PlTax26.rentThreshold = 10000000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ryczalt_tj2025_843.txt (sha256 75422f851615e1e3, offset 41486), in force: ustawa o zryczałtowanym podatku dochodowym, t.j. Dz.U. 2025 poz. 843 (latest consolidated text saved; the rates of art. 12 ust. 1 unchanged for 2026), art. 12 ust. 1 pkt 2b (12 %, IT services, the model default business rate): "2b) 12 % przychodów ze świadczenia usług" -- text 12 x 100 = 1200. Reviewed. -/
theorem anchor_PlTax26_ryczaltDefaultBp : PlTax26.ryczaltDefaultBp = 1200 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/pit_tj2026_592.txt (sha256 7879751905f3ad02, offset 505167), in force: ustawa o PIT, t.j. Dz.U. 2026 poz. 592, art. 26 ust. 1 pkt 9 lit. a: gifts deductible up to 6 % of income: "niewięcej jednak niż kwoty stanowiącej 6 % dochodu" -- text 6 x 100 = 600. Reviewed. -/
theorem anchor_PlTax26_giftCapBp : PlTax26.giftCapBp = 600 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sus_tj2026_1474.txt (sha256 e362140ded79e39c, offset 105712), in force: ustawa o systemie ubezpieczeń społecznych, t.j. Dz.U. 2026 poz. 1474, art. 22 ust. 1 pkt 1 (19,52 %) with art. 16 ust. 1 (financed in equal parts by the insured and the payer): employee half 9,76 %: "1) 19,52 % podstawy wymiaru – na ubezpieczenie emerytalne". Reviewed. -/
theorem anchor_PlTax26_eeEmerytalne_a27 : 2 * PlTax26.eeEmerytalne = 1952 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sus_tj2026_1474.txt (sha256 e362140ded79e39c, offset 105712), in force: ustawa o systemie ubezpieczeń społecznych, t.j. Dz.U. 2026 poz. 1474, art. 22 ust. 1 pkt 1 and art. 16 ust. 1: payer half of 19,52 % (the 2026 record Y2026.Social.c0 inherits this schedule); at 100 000 below the ceiling: "1) 19,52 % podstawy wymiaru – na ubezpieczenie emerytalne". Reviewed. -/
theorem anchor_PlGlobal_Social_c0_a27 : PlGlobal.Social.c0.amount 100000 = 100000 * 1952 / 2 / 10000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sus_tj2026_1474.txt (sha256 e362140ded79e39c, offset 69085), in force: ustawa o systemie ubezpieczeń społecznych, t.j. Dz.U. 2026 poz. 1474, art. 16 ust. 1b: rentowe 1,5 % by the insured: "w wysokości 1,5 % podstawy wymiaru ubezpieczeni i w wysokości 6,5 % podstawy wymiaru płatnicy składek" -- text 1.5 x 100 = 150. Reviewed. -/
theorem anchor_PlTax26_eeRentowe : PlTax26.eeRentowe = 150 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sus_tj2026_1474.txt (sha256 e362140ded79e39c, offset 69085), in force: ustawa o systemie ubezpieczeń społecznych, t.j. Dz.U. 2026 poz. 1474, art. 16 ust. 1b: rentowe 6,5 % by the payer (inherited by Y2026.Social.c1); at 100 000 below the ceiling: "w wysokości 1,5 % podstawy wymiaru ubezpieczeni i w wysokości 6,5 % podstawy wymiaru płatnicy składek". Reviewed. -/
theorem anchor_PlGlobal_Social_c1_a27 : PlGlobal.Social.c1.amount 100000 = 100000 * 650 / 10000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sus_tj2026_1474.txt (sha256 e362140ded79e39c, offset 105799), in force: ustawa o systemie ubezpieczeń społecznych, t.j. Dz.U. 2026 poz. 1474, art. 22 ust. 1 pkt 2: rentowe 8 % (self-employed pay it whole): "2) 8,00 % podstawy wymiaru – na ubezpieczenia rentowe" -- text 8.00 x 100 = 800. Reviewed. -/
theorem anchor_PlTax26_seRentowe : PlTax26.seRentowe = 800 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sus_tj2026_1474.txt (sha256 e362140ded79e39c, offset 105854), in force: ustawa o systemie ubezpieczeń społecznych, t.j. Dz.U. 2026 poz. 1474, art. 22 ust. 1 pkt 3: chorobowe 2,45 % (financed by the insured, art. 16 ust. 2): "3) 2,45 % podstawy wymiaru – na ubezpieczenie chorobowe" -- text 2.45 x 100 = 245. Reviewed. -/
theorem anchor_PlTax26_eeChorobowe : PlTax26.eeChorobowe = 245 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sus_tj2026_1474.txt (sha256 e362140ded79e39c, offset 105854), in force: ustawa o systemie ubezpieczeń społecznych, t.j. Dz.U. 2026 poz. 1474, art. 22 ust. 1 pkt 3: chorobowe 2,45 %: "3) 2,45 % podstawy wymiaru – na ubezpieczenie chorobowe" -- text 2.45 x 100 = 245. Reviewed. -/
theorem anchor_PlTax26_seChorobowe : PlTax26.seChorobowe = 245 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/wypadkowa_tj2025_257.txt (sha256 0ad40f6dc5af4c3b, offset 42367), in force: ustawa o ubezpieczeniu społecznym z tytułu wypadków przy pracy i chorób zawodowych, t.j. Dz.U. 2025 poz. 257, art. 28 ust. 2: 50 % of the highest group rate; the tariff (wypadkowa_taryfa2024_451, group B-05) highest rate 3,33 %: 1,665 %, i.e. 1,67 % at the basis-point grid: "nie więcej niż 9 ubezpieczonych wynosi 50 % najwyższej stopy procentowej". Reviewed. -/
theorem anchor_PlTax26_seWypadkowe_a27 : 333 ≤ 2 * PlTax26.seWypadkowe ∧ 2 * PlTax26.seWypadkowe ≤ 334 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/du2025_1461_swiadczenia_tj.txt (sha256 4cbef9b79c1714fc, offset 441886), in force: ustawa o świadczeniach opieki zdrowotnej finansowanych ze środków publicznych, t.j. Dz.U. 2025 poz. 1461, art. 79 ust. 1: 9 %: "Składka na ubezpieczenie zdrowotne wynosi 9 % podstawy wymiaru składki" -- text 9 x 100 = 900. Reviewed. -/
theorem anchor_PlTax26_healthRate : PlTax26.healthRate = 900 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/du2025_1461_swiadczenia_tj.txt (sha256 4cbef9b79c1714fc, offset 442533), in force: ustawa o świadczeniach opieki zdrowotnej finansowanych ze środków publicznych, t.j. Dz.U. 2025 poz. 1461, art. 79a ust. 1 (liniowy): 4,9 %: "wynosi 4,9 % podstawy wymiaru składki" -- text 4.9 x 100 = 490. Reviewed. -/
theorem anchor_PlTax26_healthLiniowyRate : PlTax26.healthLiniowyRate = 490 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/du2025_1461_swiadczenia_tj.txt (sha256 4cbef9b79c1714fc, offset 453589), in force: ustawa o świadczeniach opieki zdrowotnej finansowanych ze środków publicznych, t.j. Dz.U. 2025 poz. 1461, art. 81 ust. 2e pkt 2 (ryczałt revenue bands): 60 000 zł: "przekroczyły w tym okresie kwotę 60 000 zł i nie przekroczyły kwoty 300 000 zł" -- text 60000 x 100 = 6000000. Reviewed. -/
theorem anchor_PlTax26_ryczBand1 : PlTax26.ryczBand1 = 6000000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/du2025_1461_swiadczenia_tj.txt (sha256 4cbef9b79c1714fc, offset 453589), in force: ustawa o świadczeniach opieki zdrowotnej finansowanych ze środków publicznych, t.j. Dz.U. 2025 poz. 1461, art. 81 ust. 2e pkt 2: 300 000 zł: "przekroczyły w tym okresie kwotę 60 000 zł i nie przekroczyły kwoty 300 000 zł" -- text 300000 x 100 = 30000000. Reviewed. -/
theorem anchor_PlTax26_ryczBand2 : PlTax26.ryczBand2 = 30000000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/swiadczenie800_tj2024_1576.txt (sha256 c66a974d66b0f915, offset 9113), in force: ustawa o pomocy państwa w wychowywaniu dzieci, t.j. Dz.U. 2024 poz. 1576, art. 5 ust. 1: 800,00 zł a month per child (12 months, grosze): "w wysokości 800,00 zł miesięcznie na dziecko". Reviewed. -/
theorem anchor_PlTax26_benefit800Annual_a27 : PlTax26.benefit800Annual = 12 * 80000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dobrystart_rozp2021_1092.txt (sha256 2e8036abc039331f, offset 8749), in force: rozporządzenie RM w sprawie szczegółowych warunków realizacji rządowego programu „Dobry start”, t.j. Dz.U. 2021 poz. 1092, § 5 ust. 1: 300 zł: "Świadczenie dobry start przysługuje osobom, o których mowa w § 4 ust. 1, w wysokości 300 zł" -- text 300 x 100 = 30000. Reviewed. -/
theorem anchor_PlTax26_dobryStart : PlTax26.dobryStart = 30000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/pl_akcyza_tj2026_412_eli_20261212.txt (sha256 c03b8030a2466c15, offset 532293), in force: ustawa o podatku akcyzowym, t.j. Dz.U. 2026 poz. 412 (obwieszczenie 12.3.2026; ELI PDF saved by A27), art. 89 ust. 1 pkt 2 (benzyny silnikowe; the 2026 rule Y2026.Consumption.petrol inherits it): "spełniających wymagania jakościowe określone w odrębnych przepisach – 1529 zł/1000 litrów" -- text 1529 x 1 = 1529. Reviewed. -/
theorem anchor_PlGlobal_Consumption_petrol_perUnitNum : (PlGlobal.Consumption.petrol.perUnitNum) = 1529 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/pl_akcyza_tj2026_412_eli_20261212.txt (sha256 c03b8030a2466c15, offset 532293), in force: ustawa o podatku akcyzowym, t.j. Dz.U. 2026 poz. 412 (obwieszczenie 12.3.2026; ELI PDF saved by A27), art. 89 ust. 1 pkt 2 (benzyny silnikowe; the 2026 rule Y2026.Consumption.petrol inherits it): "spełniających wymagania jakościowe określone w odrębnych przepisach – 1529 zł/1000 litrów" -- text 1000 x 1 = 1000. Reviewed. -/
theorem anchor_PlGlobal_Consumption_petrol_perUnitDen : (PlGlobal.Consumption.petrol.perUnitDen) = 1000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/pl_akcyza_tj2026_412_eli_20261212.txt (sha256 c03b8030a2466c15, offset 532822), in force: ustawa o podatku akcyzowym, t.j. Dz.U. 2026 poz. 412 (obwieszczenie 12.3.2026; ELI PDF saved by A27), art. 89 ust. 1 pkt 6 (oleje napędowe; inherited by the 2026 rule): "spełniających wymagania jakościowe określone w odrębnych przepisach – 1160 zł/1000 litrów" -- text 1160 x 1 = 1160. Reviewed. -/
theorem anchor_PlGlobal_Consumption_diesel_perUnitNum : (PlGlobal.Consumption.diesel.perUnitNum) = 1160 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/pl_akcyza_tj2026_412_eli_20261212.txt (sha256 c03b8030a2466c15, offset 532822), in force: ustawa o podatku akcyzowym, t.j. Dz.U. 2026 poz. 412 (obwieszczenie 12.3.2026; ELI PDF saved by A27), art. 89 ust. 1 pkt 6 (oleje napędowe; inherited by the 2026 rule): "spełniających wymagania jakościowe określone w odrębnych przepisach – 1160 zł/1000 litrów" -- text 1000 x 1 = 1000. Reviewed. -/
theorem anchor_PlGlobal_Consumption_diesel_perUnitDen : (PlGlobal.Consumption.diesel.perUnitDen) = 1000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/pl_akcyza_tj2026_412_eli_20261212.txt (sha256 c03b8030a2466c15, offset 533265), in force: ustawa o podatku akcyzowym, t.j. Dz.U. 2026 poz. 412 (obwieszczenie 12.3.2026; ELI PDF saved by A27), art. 89 ust. 1 pkt 9 (inherited by the 2026 rule): "zabarwionych na czerwono i oznaczonych znacznikiem zgodnie z przepisami szczególnymi – 232,00 zł/1000 litrów" -- text 232.00 x 1 = 232. Reviewed. -/
theorem anchor_PlGlobal_Consumption_heatingOil_perUnitNum : (PlGlobal.Consumption.heatingOil.perUnitNum) = 232 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/pl_akcyza_tj2026_412_eli_20261212.txt (sha256 c03b8030a2466c15, offset 533265), in force: ustawa o podatku akcyzowym, t.j. Dz.U. 2026 poz. 412 (obwieszczenie 12.3.2026; ELI PDF saved by A27), art. 89 ust. 1 pkt 9 (inherited by the 2026 rule): "zabarwionych na czerwono i oznaczonych znacznikiem zgodnie z przepisami szczególnymi – 232,00 zł/1000 litrów" -- text 1000 x 1 = 1000. Reviewed. -/
theorem anchor_PlGlobal_Consumption_heatingOil_perUnitDen : (PlGlobal.Consumption.heatingOil.perUnitDen) = 1000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/pl_akcyza_tj2026_412_eli_20261212.txt (sha256 c03b8030a2466c15, offset 746977), in force: ustawa o podatku akcyzowym, t.j. Dz.U. 2026 poz. 412 (obwieszczenie 12.3.2026; ELI PDF saved by A27), art. 165a ust. 2 pkt 1 lit. d tiret 2 (1.3-31.12.2025: 345,00 zł / 1000 and 32,05 %; the 2026 rule keeps the 32,05 % and sets 414,00): "1 marca 2025 r. do dnia 31 grudnia 2025 r. – 345,00 zł za każde 1000 sztuk i 32,05 % maksymalnej ceny detalicznej" -- text 345.00 x 1 = 345. Reviewed. -/
theorem anchor_PlGlobal_Consumption_cigFrom_perUnitNum : (PlGlobal.Consumption.cigFrom.perUnitNum) = 345 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/pl_akcyza_tj2026_412_eli_20261212.txt (sha256 c03b8030a2466c15, offset 746977), in force: ustawa o podatku akcyzowym, t.j. Dz.U. 2026 poz. 412 (obwieszczenie 12.3.2026; ELI PDF saved by A27), art. 165a ust. 2 pkt 1 lit. d tiret 2 (1.3-31.12.2025: 345,00 zł / 1000 and 32,05 %; the 2026 rule keeps the 32,05 % and sets 414,00): "1 marca 2025 r. do dnia 31 grudnia 2025 r. – 345,00 zł za każde 1000 sztuk i 32,05 % maksymalnej ceny detalicznej" -- text 32.05 x 100 = 3205. Reviewed. -/
theorem anchor_PlGlobal_Consumption_cigFrom_adValoremBp : (PlGlobal.Consumption.cigFrom.adValoremBp) = 3205 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/pl_akcyza_tj2026_412_eli_20261212.txt (sha256 c03b8030a2466c15, offset 744771), in force: ustawa o podatku akcyzowym, t.j. Dz.U. 2026 poz. 412 (obwieszczenie 12.3.2026; ELI PDF saved by A27), art. 165a ust. 1 pkt 1 lit. e: "e) 2026 r. – 8391,00 zł od 1 hektolitra alkoholu etylowego 100 % vol." -- text 8391.00 x 1 = 8391. Reviewed. -/
theorem anchor_PlGlobal_Y2026_Consumption_spirits_perUnitNum : (PlGlobal.Y2026.Consumption.spirits.perUnitNum) = 8391 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/pl_akcyza_tj2026_412_eli_20261212.txt (sha256 c03b8030a2466c15, offset 745273), in force: ustawa o podatku akcyzowym, t.j. Dz.U. 2026 poz. 412 (obwieszczenie 12.3.2026; ELI PDF saved by A27), art. 165a ust. 1 pkt 2 lit. e (per hl and degree Plato, model x 100): "e) 2026 r. – 11,47 zł od 1 hektolitra za każdy stopień Plato" -- text 11.47 x 100 = 1147. Reviewed. -/
theorem anchor_PlGlobal_Y2026_Consumption_beer_perPlatoNum : (PlGlobal.Y2026.Consumption.beer.perPlatoNum) = 1147 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/pl_akcyza_tj2026_412_eli_20261212.txt (sha256 c03b8030a2466c15, offset 745636), in force: ustawa o podatku akcyzowym, t.j. Dz.U. 2026 poz. 412 (obwieszczenie 12.3.2026; ELI PDF saved by A27), art. 165a ust. 1 pkt 3 lit. e: "e) 2026 r. – 233,00 zł od 1 hektolitra gotowego wyrobu" -- text 233.00 x 1 = 233. Reviewed. -/
theorem anchor_PlGlobal_Y2026_Consumption_wine_perUnitNum : (PlGlobal.Y2026.Consumption.wine.perUnitNum) = 233 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/pl_akcyza_tj2026_412_eli_20261212.txt (sha256 c03b8030a2466c15, offset 747092), in force: ustawa o podatku akcyzowym, t.j. Dz.U. 2026 poz. 412 (obwieszczenie 12.3.2026; ELI PDF saved by A27), art. 165a ust. 2 pkt 1 lit. e: "e) 2026 r. – 414,00 zł za każde 1000 sztuk i 32,05 % maksymalnej ceny detalicznej" -- text 414.00 x 1 = 414. Reviewed. -/
theorem anchor_PlGlobal_Y2026_Consumption_cigarettes_perUnitNum : (PlGlobal.Y2026.Consumption.cigarettes.perUnitNum) = 414 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/pl_akcyza_tj2026_412_eli_20261212.txt (sha256 c03b8030a2466c15, offset 747092), in force: ustawa o podatku akcyzowym, t.j. Dz.U. 2026 poz. 412 (obwieszczenie 12.3.2026; ELI PDF saved by A27), art. 165a ust. 2 pkt 1 lit. e: "e) 2026 r. – 414,00 zł za każde 1000 sztuk i 32,05 % maksymalnej ceny detalicznej" -- text 32.05 x 100 = 3205. Reviewed. -/
theorem anchor_PlGlobal_Y2026_Consumption_cigarettes_adValoremBp : (PlGlobal.Y2026.Consumption.cigarettes.adValoremBp) = 3205 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/pl_mp2025_1238_oplata_paliwowa_2026_eli_20261212.txt (sha256 4d644ba0c0482f77, offset 491), in force: Obwieszczenie Ministra Infrastruktury z 4.12.2025 w sprawie stawki opłaty paliwowej na rok 2026, M.P. 2025 poz. 1238 (ELI PDF saved by A27), pkt 1 (model x 100 per 100 000): "1) 210,29 zł za 1000 l benzyn silnikowych" -- text 210.29 x 100 = 21029. Reviewed. -/
theorem anchor_PlGlobal_Y2026_Consumption_oplPalPetrol_perUnitNum : (PlGlobal.Y2026.Consumption.oplPalPetrol.perUnitNum) = 21029 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/pl_mp2025_1238_oplata_paliwowa_2026_eli_20261212.txt (sha256 4d644ba0c0482f77, offset 649), in force: Obwieszczenie Ministra Infrastruktury z 4.12.2025 w sprawie stawki opłaty paliwowej na rok 2026, M.P. 2025 poz. 1238 (ELI PDF saved by A27), pkt 2: "2) 453,52 zł za 1000 l olejów napędowych" -- text 453.52 x 100 = 45352. Reviewed. -/
theorem anchor_PlGlobal_Y2026_Consumption_oplPalDiesel_perUnitNum : (PlGlobal.Y2026.Consumption.oplPalDiesel.perUnitNum) = 45352 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/pl_pos_tj2026_1453_eli_20261212.txt (sha256 60d0f6b49540e4e2, offset 519305), in force: Prawo ochrony środowiska, t.j. Dz.U. 2026 poz. 1453 (ELI PDF saved by A27), art. 321f (inherited by the 2026 rules) pkt 1: "Art. 321f. Stawka opłaty emisyjnej dla: 1) benzyn silnikowych – wynosi 80 zł za 1000 litrów" -- text 80 x 1 = 80. Reviewed. -/
theorem anchor_PlGlobal_Consumption_oplEmPetrol_perUnitNum : (PlGlobal.Consumption.oplEmPetrol.perUnitNum) = 80 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/pl_pos_tj2026_1453_eli_20261212.txt (sha256 60d0f6b49540e4e2, offset 519305), in force: Prawo ochrony środowiska, t.j. Dz.U. 2026 poz. 1453 (ELI PDF saved by A27), art. 321f (inherited by the 2026 rules) pkt 1: "Art. 321f. Stawka opłaty emisyjnej dla: 1) benzyn silnikowych – wynosi 80 zł za 1000 litrów" -- text 1000 x 1 = 1000. Reviewed. -/
theorem anchor_PlGlobal_Consumption_oplEmPetrol_perUnitDen : (PlGlobal.Consumption.oplEmPetrol.perUnitDen) = 1000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/pl_pos_tj2026_1453_eli_20261212.txt (sha256 60d0f6b49540e4e2, offset 519398), in force: Prawo ochrony środowiska, t.j. Dz.U. 2026 poz. 1453 (ELI PDF saved by A27), art. 321f (inherited by the 2026 rules) pkt 2: "2) olejów napędowych – wynosi 80 zł za 1000 litrów" -- text 80 x 1 = 80. Reviewed. -/
theorem anchor_PlGlobal_Consumption_oplEmDiesel_perUnitNum : (PlGlobal.Consumption.oplEmDiesel.perUnitNum) = 80 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/pl_pos_tj2026_1453_eli_20261212.txt (sha256 60d0f6b49540e4e2, offset 519398), in force: Prawo ochrony środowiska, t.j. Dz.U. 2026 poz. 1453 (ELI PDF saved by A27), art. 321f (inherited by the 2026 rules) pkt 2: "2) olejów napędowych – wynosi 80 zł za 1000 litrów" -- text 1000 x 1 = 1000. Reviewed. -/
theorem anchor_PlGlobal_Consumption_oplEmDiesel_perUnitDen : (PlGlobal.Consumption.oplEmDiesel.perUnitDen) = 1000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/pl_vat_tj2026_1263_eli_20261212.txt (sha256 87f8e931c4df5c90, offset 642238), in force: ustawa o VAT, t.j. Dz.U. 2026 poz. 1263 (ELI PDF saved by A27), art. 113 ust. 1 (240 000 zł from 1.1.2026): "nie przekroczyła w poprzednim ani bieżącym roku podatkowym kwoty 240 000 zł" -- text 240000 x 1 = 240000. Reviewed. -/
theorem anchor_PlGlobal_Y2026_Consumption_vat_threshold : (PlGlobal.Y2026.Consumption.vat.threshold) = 240000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/pl_vat_tj2026_1263_eli_20261212.txt (sha256 87f8e931c4df5c90, offset 801749), in force: ustawa o VAT, t.j. Dz.U. 2026 poz. 1263 (ELI PDF saved by A27), art. 146ef ust. 1 pkt 1 (from 1.1.2024): 23 %: "art. 109 ust. 2, art. 110 i art. 138i ust. 4, wynosi 23 %" -- text 23 x 100 = 2300. Reviewed. -/
theorem anchor_PlGlobal_Y2026_Consumption_vat_standard : (PlGlobal.Y2026.Consumption.vat.standard) = 2300 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/pit_tj2026_592.txt (sha256 7879751905f3ad02, offset 76042), in force: ustawa o PIT, t.j. Dz.U. 2026 poz. 592, art. 12 ust. 2a pkt 1-2 (250 / 400 zł per month, in force 2026); model: zł, 12 months: "250 zł miesięcznie – dla samochodów: a) o mocy silnika do 60 kW, b) stanowiących pojazd elektryczny w rozumieniu art. 2 pkt 12 ustawy z dnia 11 stycznia 2018 r. o elektromobilności i paliwach alternatywnych (Dz. U. z 2024 r. poz. 1289, 1853 i 1881) lub pojazd napędzany wodorem w rozumieniu art. 2 pkt 15 tej ustawy; 2) 400 zł miesięcznie – dla samochodów innych niż wymienione w pkt 1.". Reviewed. -/
theorem anchor_O7_PlGlobal_HouseholdConcepts_plCar : PlGlobal.HouseholdConcepts.plCarSmallMonthly = 250 ∧ PlGlobal.HouseholdConcepts.plCarOtherMonthly = 400 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/pl_akcyza_tj2026_412_eli_20261212.txt (sha256 c03b8030a2466c15, offset 621080), in force: ustawa o podatku akcyzowym, t.j. Dz.U. 2026 poz. 412, art. 105 pkt 1 (18,6 %), 1a (9,3 %), 1b (1,55 %), 2 (3,1 %); model in basis points: "Art. 105. Stawka akcyzy na samochody osobowe wynosi: 1) 18,6 % podstawy opodatkowania – dla samochodów osobowych o pojemności silnika powyżej 2000 centymetrów sześciennych; 1a) 9,3 % podstawy opodatkowania – dla samochodów osobowych: a) o hybrydowym napędzie spalinowo-elektrycznym, w którym energia elektryczna nie jest akumulowana przez podłączenie do zewnętrznego źródła zasilania, o pojemności si". Reviewed. -/
theorem anchor_O7_PlGlobal_Other_p11plAkcyza : PlGlobal.Other.p11plRate1 = 1860 ∧ PlGlobal.Other.p11plRate1a = 930 ∧ PlGlobal.Other.p11plRate1b = 155 ∧ PlGlobal.Other.p11plRate2 = 310 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/pl_pcc_tj2026_191_eli_20261212.txt (sha256 cf4fd27451164ad5, offset 19145), in force: ustawa o PCC, t.j. Dz.U. 2026 poz. 191 (ELI status IN_FORCE), art. 7 ust. 1 pkt 1 lit. a: 2 %; model in basis points: "Art. 7. 1. Stawki podatku wynoszą: 1) od umowy sprzedaży: a) nieruchomości, rzeczy ruchomych, prawa użytkowania wieczystego, własnościowego spółdzielczego prawa do lokalu mieszkalnego, spółdzielczego prawa do lokalu użytkowego oraz wynikających z przepisów prawa spół- dzielczego: prawa do domu jednorodzinnego oraz prawa do lokalu w małym domu mieszkalnym – 2 %". Reviewed. -/
theorem anchor_O7_PlGlobal_Property_d0 : PlGlobal.Property.d0Rate = 200 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/pl_mp2025_1156_ikze2026_eli_20261212.txt (sha256 d0157bcfae755a11, offset 676), in force: obwieszczenie MRPiPS, M.P. 2025 poz. 1156: IKZE limits for 2026 (art. 13a ust. 1 and 1a ustawy o IKE i IKZE); model in grosze: "w roku 2026 wynosi 11 304 zł; 2) wysokość kwoty wpłat na indywidualne konto zabezpieczenia emerytalnego, o której mowa w art. 13a ust. 1a wymienio- nej ustawy, w roku 2026 wynosi 16 956 zł.". Reviewed. -/
theorem anchor_O7_PlTax26_allocIkze : PlTax26.ikzeLimit2026 = 11304 * 100 ∧ PlTax26.ikzeLimitSelf2026 = 16956 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/pl_mp2025_726_lokalne2026_eli_20261212.txt (sha256 bb526a9aeafc80ff, offset 594), in force: obwieszczenie MF, M.P. 2025 poz. 726: upper limit for 2026 under art. 5 ust. 1 pkt 2 lit. a ustawy o podatkach i opłatach lokalnych (residential buildings, per m²); model in grosze: "b) pkt 2: – lit. a – 1,25 zł". Reviewed. -/
theorem anchor_O7_PlGlobal_Y2026_Property_lfw4100P0 : PlGlobal.Y2026.Property.lfw4100P0.maxNum = 125 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/pl_mp2025_726_lokalne2026_eli_20261212.txt (sha256 bb526a9aeafc80ff, offset 554), in force: obwieszczenie MF, M.P. 2025 poz. 726: upper limit for 2026 under art. 5 ust. 1 pkt 1 lit. c (other land, per m²); model in grosze: "– lit. c – 0,77 zł, – lit. d – 4,72 zł, b) pkt 2". Reviewed. -/
theorem anchor_O7_PlGlobal_Y2026_Property_lfw4100P1 : PlGlobal.Y2026.Property.lfw4100P1.maxNum = 77 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/pl_budget2026_62_eli.txt (sha256 5658966c0a58315b, offset 11721), in force: ustawa budżetowa na rok 2026, Dz.U. 2026 poz. 62, art. 25 (FP 1,0 %), art. 26 (FS 1,45 %), art. 27 (FGŚP 0,10 %); minimum 4806 zł from Dz.U. 2025 poz. 1242 § 1; model in basis points: "Fundusz Pracy, która wynosi 1,0 % podstawy wymiaru składek na ubezpieczenia emerytalne i rentowe, określonej w art. 259 ust. 1 wymienionej ustawy. Art. 26. Zgodnie z art. 4 ust. 2 ustawy z dnia 23 października 2018 r. o Funduszu Solidarnościowym (Dz. U. z 2024 r. poz. 1848) ustala się wysokość obowiązkowej składki na Fundusz Solidarnościowy, która wynosi 1,45 % podstawy wymiaru składek na ubezpiec". Reviewed. -/
theorem anchor_O7_PlGlobal_Y2026_Social_employmentFunds26 : PlGlobal.Y2026.Social.fpRate26 = 100 ∧ PlGlobal.Y2026.Social.fsRate26 = 145 ∧ PlGlobal.Y2026.Social.fgspRate26 = 10 ∧ PlGlobal.Y2026.Social.minWage26 = 4806 := by decide
