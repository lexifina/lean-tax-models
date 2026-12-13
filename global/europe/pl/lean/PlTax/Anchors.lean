import PlTax.Params
import PlTax.Withholding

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

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mp2024_1051_ograniczenie.txt (sha256 be2da2d8ffd0b2d8, offset 550), in force: Obwieszczenie MRPiPS z 10.12.2024, M.P. 2024 poz. 1051 (SUS art. 19 ust. 1 and 10): the 2025 ceiling, the PlTax model year: "ogłasza się, że kwota ograniczenia rocznej podstawy wymiaru składek na ubezpieczenia emerytalne i rentowe w roku 2025 wynosi 260 190 zł, a przyjęta do jej ustalenia kwota prognozowanego przeciętnego wynagrodzenia wynosi 8673 zł.". Reviewed. -/
theorem anchor_PlTax_ceiling_2025 : PlTax.ceiling = 260190 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mp2024_1055_ikze.txt (sha256 86b2441a1802fc41, offset 509), in force: Obwieszczenie MRPiPS z 10.12.2024, M.P. 2024 poz. 1055 (ustawa o IKE i IKZE art. 13a ust. 1 and 1a): IKZE limits for 2025, the PlTax model year: "1) wysokość kwoty wpłat na indywidualne konto zabezpieczenia emerytalnego, o której mowa w art. 13a ust. 1 wymie- nionej ustawy, w roku 2025 wynosi 10 407,60 zł; 2) wysokość kwoty wpłat na indywidualne konto zabezpieczenia emerytalnego, o której mowa w art. 13a ust. 1a wymie- nionej ustawy, w roku 2025 wynosi 15 611,40 zł.". Reviewed. -/
theorem anchor_PlTax_ikzeLimits_2025 : PlTax.ikzeLimit = 1040760 ∧ PlTax.ikzeLimitSelf = 1561140 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mp2024_1055_ikze.txt (sha256 86b2441a1802fc41, offset 509), in force: M.P. 2024 poz. 1055 pkt 2 (art. 13a ust. 1a): 2025; the theorem is anchor_PlTax_ikzeLimits_2025: "1) wysokość kwoty wpłat na indywidualne konto zabezpieczenia emerytalnego, o której mowa w art. 13a ust. 1 wymie- nionej ustawy, w roku 2025 wynosi 10 407,60 zł; 2) wysokość kwoty wpłat na indywidualne konto zabezpieczenia emerytalnego, o której mowa w art. 13a ust. 1a wymie- nionej ustawy, w roku 2025 wynosi 15 611,40 zł.". Reviewed. -/
theorem anchor_PlTax_ikzeLimitSelf_2025 : PlTax.ikzeLimitSelf = 1561140 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mp2024_1084_zdrowotna_liniowy.txt (sha256 25adbfb26a361f79, offset 461), in force: Obwieszczenie MF z 17.12.2024, M.P. 2024 poz. 1084 (PIT art. 30c ust. 2b-2c): the 2025 deductible health contribution cap, the PlTax model year: "ogłasza się, że wysokość kwoty składki na ubezpieczenie zdrowotne zapłaconej w roku podatkowym na podstawie ustawy z dnia 27 sierpnia 2004 r. o świadczeniach opieki zdrowotnej finansowanych ze środków publicznych (Dz. U. z 2024 r. poz. 146, 858, 1222, 1593 i 1615), zaliczanej do kosztów uzyskania przychodów na podstawie art. 23 ust. 1 pkt 58 ustawy z dnia 26 lipca 1991 r. o podatku dochodowym od o". Reviewed. -/
theorem anchor_PlTax_liniowyHealthCap_2025 : PlTax.liniowyHealthCap = 12900 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/du2025_1461_swiadczenia_tj.txt (sha256 4cbef9b79c1714fc, offset 441874), in force: ustawa o świadczeniach opieki zdrowotnej finansowanych ze środków publicznych, tekst jednolity Dz.U. 2025 poz. 1461 (Obwieszczenie Marszałka Sejmu z 26.09.2025; wording in force throughout 2025), art. 79 ust. 1: "Art. 79. 1. Składka na ubezpieczenie zdrowotne wynosi 9 % podstawy wymiaru składki". Reviewed. -/
theorem anchor_PlTax_healthRate_2025 : PlTax.healthRate = 900 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/du2025_1461_swiadczenia_tj.txt (sha256 4cbef9b79c1714fc, offset 442462), in force: ustawa o świadczeniach opieki zdrowotnej finansowanych ze środków publicznych, tekst jednolity Dz.U. 2025 poz. 1461 (Obwieszczenie Marszałka Sejmu z 26.09.2025; wording in force throughout 2025), art. 79a ust. 1 (liniowy): "ustawy z dnia 26 lipca 1991 r. o podatku dochodowym od osób fizycznych wynosi 4,9 % podstawy wymiaru składki". Reviewed. -/
theorem anchor_PlTax_healthLiniowyRate_2025 : PlTax.healthLiniowyRate = 490 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/du2024_1362_minimalne.txt (sha256 f97f4e7fadf67fcb, offset 451), in force: Rozporządzenie Rady Ministrów z 12.09.2024, Dz.U. 2024 poz. 1362, § 1 (minimum wage from 1.1.2025): "§ 1. Od dnia 1 stycznia 2025 r. ustala się minimalne wynagrodzenie za pracę w wysokości 4666 zł.". Reviewed. -/
theorem anchor_PlTax_minWageM_2025 : PlTax.minWageM 2025 1 = 466600 ∧ PlTax.minWageM 2025 12 = 466600 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mp2025_84_przecietne_q4_2024.txt (sha256 4d95969b82bf7c19, offset 639), in force: Komunikat Prezesa GUS, M.P. 2025 poz. 84 (average wage incl. profit payments, Q4 2024: the base of the 2025 ryczałt health bands): "w czwartym kwartale w 2024 r. wyniosło 8549,18 zł". Reviewed. -/
theorem anchor_PlTax_ryczAvgQ4_2025 : PlTax.ryczAvgQ4 2025 = 854918 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/du2024_1915_swiadczenia_zm.txt (sha256 407ee5114ab11f98, offset 7032), in force: ustawa z 6.12.2024 o zmianie ustawy o świadczeniach (Dz.U. 2024 poz. 1915), art. 4 pkt 2 lit. a (and pkt 1 lit. a): for 2025 the monthly base is 75 % of the minimum wage of the first day of the contribution year; with art. 79 ust. 1 (9 %, Dz.U. 2025 poz. 1461) and Dz.U. 2024 poz. 1362 § 1 (4 666 zł): 9 % x 3 499,50 zł = 314,96 zł (to the grosz): "w art. 81 ust. 2d ustawy zmienianej w art. 1, stanowi kwota 75 % minimalnego wynagrodzenia". Reviewed. -/
theorem anchor_PlTax_healthMinMonthly_2025 : PlTax.healthMinMonthly = 31496 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/du2025_1461_swiadczenia_tj.txt (sha256 4cbef9b79c1714fc, offset 454524), in force: ustawa o świadczeniach opieki zdrowotnej finansowanych ze środków publicznych, tekst jednolity Dz.U. 2025 poz. 1461 (Obwieszczenie Marszałka Sejmu z 26.09.2025; wording in force throughout 2025), art. 81 ust. 2f pkt 1-3 (60 % / 100 % / 180 % of the GUS Q4 average wage, revenue up to 60 000 / to 300 000 / above 300 000 zł); with art. 79 ust. 1 (9 %) and M.P. 2025 poz. 84 (8 549,18 zł): 461,66 / 769,43 / 1 384,97 zł a month (base rounded to the grosz, then 9 %): "2f. Za każdy miesiąc podlegania ubezpieczeniu ubezpieczony, o którym mowa w ust. 2e, wpłaca składkę na ubezpie- czenie zdrowotne od miesięcznej podstawy wymiaru składki na ubezpieczenie zdrowotne, którą stanowi: 1) kwota odpowiadająca 60 % przeciętnego miesięcznego wynagrodzenia w sektorze przedsiębiorstw w czwartym kwar- tale roku poprzedniego, włącznie z wypłatami z zysku, ogłaszanego przez Prez". Reviewed. -/
theorem anchor_PlTax_ryczHealth_2025 : PlTax.ryczHealth1 = 46166 ∧ PlTax.ryczHealth2 = 76943 ∧ PlTax.ryczHealth3 = 138497 ∧ PlTax.ryczBand1 = 6000000 ∧ PlTax.ryczBand2 = 30000000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ryczalt_tj2025_843.txt (sha256 75422f851615e1e3, offset 42485), in force: ustawa o zryczałtowanym podatku dochodowym od niektórych przychodów osiąganych przez osoby fizyczne, t.j. Dz.U. 2025 poz. 843 (13.06.2025), art. 12 ust. 1 pkt 4 (rental and similar income; rates unchanged in 2025): "4) 8,5 % przychodów do kwoty 100 000 zł oraz 12,5 % przychodów od nadwyżki ponad kwotę 100 000 zł". Reviewed. -/
theorem anchor_PlTax_rent_2025 : PlTax.rentLow = 850 ∧ PlTax.rentHigh = 1250 ∧ PlTax.rentThreshold = 100000 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ryczalt_tj2025_843.txt (sha256 75422f851615e1e3, offset 41486), in force: Dz.U. 2025 poz. 843, art. 12 ust. 1 pkt 2b (12 %: the IT-services rate the model takes as its default ryczałt rate): "2b) 12 % przychodów". Reviewed. -/
theorem anchor_PlTax_ryczaltDefaultBp_2025 : PlTax.ryczaltDefaultBp = 1200 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/swiadczenie800_tj2024_1576.txt (sha256 c66a974d66b0f915, offset 9026), in force: ustawa o pomocy państwa w wychowywaniu dzieci, t.j. Dz.U. 2024 poz. 1576 (in force through 2025), art. 5 ust. 1 (800,00 zł a month; art. 4 ust. 3: to the child's 18th birthday): "Art. 5. 1. Świadczenie wychowawcze przysługuje osobom, o których mowa w art. 4 ust. 2, w wysokości 800,00 zł miesięcznie na dziecko.". Reviewed. -/
theorem anchor_PlTax_benefit800_2025 : PlTax.benefit800Annual = 12 * 800 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dobrystart_rozp2021_1092.txt (sha256 2e8036abc039331f, offset 8741), in force: Rozporządzenie Rady Ministrów z 15.06.2021 w sprawie szczegółowych warunków realizacji rządowego programu "Dobry start", Dz.U. 2021 poz. 1092, § 5 ust. 1 (in force through 2025; next change Dz.U. 2026 poz. 866 from 2026-07-01): "§ 5. 1. Świadczenie dobry start przysługuje osobom, o których mowa w § 4 ust. 1, w wysokości 300 zł.". Reviewed. -/
theorem anchor_PlTax_dobryStart_2025 : PlTax.dobryStart = 300 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sus_tj2025.txt (sha256 011d894af732adab, offset 81795), in force: ustawa o systemie ubezpieczeń społecznych, t.j. Dz.U. 2025 poz. 350, art. 18a ust. 1: at least 30 % of the minimum wage (4 666 zł from 1.1.2025, Dz.U. 2024 poz. 1362) = 1 399,80 zł a month: "stanowi zadeklarowana kwota, nie niższa jednak niż 30 % kwoty minimalnego wynagrodzenia". Reviewed. -/
theorem anchor_PlTax_seBasePreferential_2025 : PlTax.seBasePreferential = 30 * 466600 / 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sus_tj2025.txt (sha256 011d894af732adab, offset 78139), in force: Dz.U. 2025 poz. 350, art. 18 ust. 8: at least 60 % of the forecast average monthly wage of M.P. 2024 poz. 1051 (8 673 zł, law/mp2024_1051_ograniczenie.txt) = 5 203,80 zł a month: "8. Podstawę wymiaru składek na ubezpieczenia emerytalne i rentowe ubezpieczonych, o których mowa w art. 6 ust. 1 pkt 5 i 5a, stanowi zadeklarowana kwota, nie niższa jednak niż 60 % prognozowanego". Reviewed. -/
theorem anchor_PlTax_seBaseStandard_2025 : PlTax.seBaseStandard = 60 * 867300 / 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ustawa_budzetowa2025_63.txt (sha256 b3976224c2b97148, offset 11491), in force: Ustawa budżetowa na rok 2025 (Dz.U. 2025 poz. 63) art. 25 (Fundusz Pracy 1,0 %) and art. 26 (Fundusz Solidarnościowy 1,45 %), the 2025 rates under ustawa o promocji zatrudnienia art. 104 ust. 2 and ustawa o Funduszu Solidarnościowym art. 4 ust. 2: the model's funduszPracy is their sum, 2,45 %: "Art. 25. Zgodnie z art. 104 ust. 2 ustawy z dnia 20 kwietnia 2004 r. o promocji zatrudnienia i instytucjach rynku pracy (Dz. U. z 2024 r. poz. 475, z późn. zm.3)) ustala się wysokość obowiązkowej składki na Fundusz Pracy, która wynosi 1,0 % podstawy wymiaru składek na ubezpieczenia emerytalne i rentowe, określonej w art. 104 ust. 1 wymienionej ustawy. Art. 26. Zgodnie z art. 4 ust. 2 ustawy z dnia". Reviewed. -/
theorem anchor_PlTax_funduszPracy_2025 : PlTax.funduszPracy = 100 + 145 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/wypadkowa_tj2025_257.txt (sha256 0ad40f6dc5af4c3b, offset 42237), in force: ustawa wypadkowa t.j. Dz.U. 2025 poz. 257 art. 28 ust. 1: payers with at most 9 insured pay 50 % of the highest group rate of the contribution year (in force throughout 2025): "Art. 28. 1. Stopa procentowa składki na ubezpieczenie wypadkowe dla płatnika składek zgłaszającego do ubezpiecze- nia wypadkowego nie więcej niż 9 ubezpieczonych wynosi 50 % najwyższej stopy procentowej ustalonej na dany rok skład- kowy dla grup działalności, zgodnie z zasadami określonymi w art. 30.". Reviewed. -/
theorem anchor_PlTax_seWypadkowe_art28 : PlTax.seWypadkowe = (333 * 50 + 50) / 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/wypadkowa_taryfa2024_451.txt (sha256 c041e3e1a3b83631, offset 2199), in force: rozporządzenie MRPiPS z 25.3.2024 (Dz.U. 2024 poz. 451), załącznik nr 2 from 1.4.2024 (unchanged by Dz.U. 2025 poz. 1292): highest group rate 3,33 % (B-05 and B-09, category 12), the rate of the contribution years 2024/25 and 2025/26 that cover 2025 (the row prints "B-09 12 3,33": rate 3,33 in the last column; text_values left empty because the checker reads "09 12 3,33" as one number): "Działalność usługowa wspomagająca górnictwo B-09 12 3,33". Reviewed. -/
theorem anchor_PlTax_seWypadkowe_2025 : PlTax.seWypadkowe = (333 * 50 + 50) / 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/wypadkowa_rozp_tj2022_740.txt (sha256 34a9a2585392455d, offset 8607), in force: rozporządzenie t.j. Dz.U. 2022 poz. 740 § 6 ust. 2: rates rounded by the mathematical rule to the precision of the annexes (0,01): 50 % x 3,33 = 1,665 -> 1,67 %: "2. Wartości stóp procentowych składki, kategorii ryzyka i wskaźników częstości zaokrągla się zgodnie z zasadą mate- matyczną, z dokładnością przyjętą odpowiednio w załącznikach nr 1–3 do rozporządzenia.". Reviewed. -/
theorem anchor_PlTax_seWypadkowe_rounding : PlTax.seWypadkowe = (333 * 50 + 50) / 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/pit_tj2025.txt (sha256 1e8311177d69e78e, offset 706000), in force: Ustawa o PIT t.j. Dz.U. 2025 poz. 163, art. 32 ust. 2 (12 % up to 120 000 zł of income from the payer since January, 32 % above) and art. 31a / 32 (advance reduced by 1/12 of the kwota zmniejszająca podatek 3 600 zł = 300 zł, art. 27 ust. 1); expected values computed from the text: pay 5 000 zł, SUS 9,76 + 1,5 + 2,45 % = 685,50 zł, KUP 250 zł (art. 22 ust. 2 pkt 1), income 4 064,50 -> 4 065 zł (Ordynacja art. 63 § 1), 12 % = 487,80 - 300 = 187,80 -> 188 zł; with 119 000 zł already earned: 1 000 x 12 % + 3 065 x 32 % - 300 = 800,80 -> 801 zł: "2. Zaliczki za miesiące od stycznia do grudnia wynoszą: 1) za miesiące, w których dochód podatnika uzyskany od początku roku od danego płatnika nie przekroczył kwoty 120 000 zł – 12 % dochodu uzyskanego w danym miesiącu; 2) za miesiąc, w którym dochód podatnika uzyskany od początku roku od danego płatnika przekroczył kwotę 120 000 zł – 12 % od tej części dochodu uzyskanego w tym miesiącu, która ni". Reviewed. -/
theorem anchor_PlTax_withholding_2025 : (PlTax.whMonth false true false {} 500000).advances = 188 ∧ (PlTax.whMonth false true false { cumIncome := 119000 } 500000).advances = 801 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/pit_tj2025.txt (sha256 1e8311177d69e78e, offset 701864), in force: Ustawa o PIT t.j. Dz.U. 2025 poz. 163, art. 32 ust. 2 (12 % up to 120 000 zł of income from the payer since January, 32 % above) and art. 31a / 32 (advance reduced by 1/12 of the kwota zmniejszająca podatek 3 600 zł = 300 zł, art. 27 ust. 1); expected values computed from the text: pay 5 000 zł, SUS 9,76 + 1,5 + 2,45 % = 685,50 zł, KUP 250 zł (art. 22 ust. 2 pkt 1), income 4 064,50 -> 4 065 zł (Ordynacja art. 63 § 1), 12 % = 487,80 - 300 = 187,80 -> 188 zł; with 119 000 zł already earned: 1 000 x 12 % + 3 065 x 32 % - 300 = 800,80 -> 801 zł (the 1/12 reduction): "iejsza zaliczki o kwotę stanowiącą nie więcej niż 1/12 kwoty zmniejszającej podatek". Reviewed. -/
theorem anchor_PlTax_withholding_pit2_2025 : (PlTax.whMonth false true false {} 500000).advances = 188 ∧ (PlTax.whMonth false true false { cumIncome := 119000 } 500000).advances = 801 := by decide
