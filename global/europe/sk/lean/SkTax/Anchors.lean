import SkTax.Params
import SkTax.Tax

/-!
# SkTax: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x100, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/z461_2003_20260101.txt (sha256 916647b7f4198a3a, offset 327090), in force: zákon 461/2003 Z. z. § 128 ods. 1, § 131 ods. 1, znenie od 1. 1. 2026 (A3: the vendored SkTax holds the same rates): "Sadzba poistného na nemocenské poistenie je pre a) zamestnanca 1,4 % z vymeriavacieho základu, b) zamestnávateľa 1,4 % z vymeriavacieho základu, c) povinne nemocensky poistenú samostatne zárobkovo činnú osobu 4,4 % z vymeriavacieho základu, d) dobrovoľne nemocensky poistenú osobu 4,4 % z vymeriavacieho základu. § 131 Sadzba poistného na starobné poistenie (1) Sadzba poistného na starobné poistenie". Reviewed. -/
theorem anchor_SkTax_eeRates : SkTax.sickEE = 140 ∧ SkTax.oldEE = 4 * 100 ∧ SkTax.sickSE = 440 ∧ SkTax.oldSE = 18 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/z461_2003_20260101.txt (sha256 916647b7f4198a3a, offset 329356), in force: zákon 461/2003 Z. z. § 133 ods. 1, znenie od 1. 1. 2026 (A3: the vendored SkTax holds the same rates): "Sadzba poistného na invalidné poistenie je pre a) zamestnanca 3 % z vymeriavacieho základu, b) zamestnávateľa 3 % z vymeriavacieho základu, c) povinne dôchodkovo poistenú samostatne zárobkovo činnú osobu 6 % z vymeriavacieho základu". Reviewed. -/
theorem anchor_SkTax_invRates : SkTax.invEE = 3 * 100 ∧ SkTax.invSE = 6 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dp_20260101.txt (sha256 1e901108b8d34918, offset 179239), in force: zákon 595/2003 Z. z. o dani z príjmov § 15 písm. a) bod 2, znenie od 1.1.2026 (slov-lex): "2. 15 % zo základu dane zisteného podľa § 4 ods. 1 písm. b) zníženého o daňovú stratu pre daňovníka, ktorý dosiahol za zdaňovacie obdobie zdaniteľné príjmy (výnosy) podľa § 6 ods. 1 a 2 neprevyšujúce sumu 100 000 eur,". Reviewed. -/
theorem anchor_SkTax_smallBiz : SkTax.rate15 = 15 * 100 ∧ SkTax.smallBizLimit = 100000 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dp_20260101.txt (sha256 1e901108b8d34918, offset 178818), in force: ZDP § 15 písm. a) bod 1b, znenie od 1.1.2026 (the 25 % rate; its 2026 band edges, 154,8 and 212,4 x ŽM, differ from the 2025 model's 176,8 x ŽM): "1b. 25 % z tej časti základu dane, ktorá presiahne 154,8-násobok sumy platného životného minima a nepresiahne 212,4-násobok sumy platného životného minima vrátane,". Reviewed. -/
theorem anchor_SkTax_rate25 : SkTax.rate25 = 25 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dp_20260101.txt (sha256 1e901108b8d34918, offset 178711), in force: ZDP § 15 písm. a) bod 1a, znenie od 1.1.2026 (the 19 % rate; the 2026 band edge 154,8 x ŽM differs from the 2025 model's 176,8 x ŽM): "1a. 19 % z tej časti základu dane, ktorá nepresiahne 154,8-násobok sumy platného životného minima vrátane,". Reviewed. -/
theorem anchor_SkTax_rate19 : SkTax.rate19 = 19 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sk_zz2024_149_20261212.txt (sha256 7e48668dd50cbe3e, offset 1599), in force: Opatrenie MPSVR SR č. 149/2024 Z. z. § 1 písm. a), účinné od 1.7.2024 (to 30.6.2025): the životné minimum valid on 1.1.2025, which ZDP § 11 ods. 2 a) makes the "platné životné minimum" of the 2025 tax year: "§ 1 Sumy životného minima upravené podľa § 5 ods. 2 zákona sa ustanovujú takto: a) suma podľa § 2 písm. a) zákona je 273,99 eura,". Reviewed. -/
theorem anchor_SkTax_zm_2025 : SkTax.zm = 27399 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dp_20250101.txt (sha256 ccf15ee95f887fab, offset 185291), in force: ZDP (595/2003 Z. z.) § 15 písm. a) bod 1a-1b as in force 1.1.2025 (slov-lex consolidation 20250101): the 19 % / 25 % edge at 176,8 x the platné životné minimum (273,99 EUR, anchor_SkTax_zm_2025): 48 441,43 EUR; `sched` uses the same edge (sched_threshold): "1a. 19 % z tej časti základu dane, ktorá nepresiahne 176,8-násobok sumy platného životného minima vrátane, 1b. 25 % z tej časti základu dane, ktorá presiahne 176,8-násobok platného životného minima,". Reviewed. -/
theorem anchor_SkTax_th1768_2025 : SkTax.th1768 = 1768 * 27399 / 10 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/z461_2003_20250101.txt (sha256 ecb55e76ec51f512, offset 339030), in force: Zákon o sociálnom poistení (461/2003 Z. z.) § 137 písm. b) as in force 1.1.2025 (slov-lex consolidation 20250101): 4,75 %: "Sadzba poistného do rezervného fondu solidarity je pre a) zamestnávateľa 4,75 % z vymeriavacieho základu, b) povinne dôchodkovo poistenú samostatne zárobkovo činnú osobu 4,75 % z vymeriavacieho základu,". Reviewed. -/
theorem anchor_SkTax_reserveSE_2025 : SkTax.reserveSE = 475 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/z461_2003_20250101.txt (sha256 ecb55e76ec51f512, offset 341046), in force: Zákon o sociálnom poistení § 138 ods. 2 as in force 1.1.2025: the SZČO base is the income base divided by the coefficient 1,486 (held in thousandths): "poistné do rezervného fondu solidarity povinne dôchodkovo poistenej samostatne zárobkovo činnej osoby a upraveného o príjmy a výdavky, ktoré sa nezahŕňajú do vymeriavacieho základu, a koeficientu 1,486.". Reviewed. -/
theorem anchor_SkTax_seCoef_2025 : SkTax.seCoef = 1486 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sk_socpoist_vvz2023_20261212.txt (sha256 89145d1d88e646fa, offset 1337), in force: Sociálna poisťovňa notice of 14.3.2024: the všeobecný vymeriavací základ for 2023 (ZSP § 11: 12 x the ŠÚ SR average monthly wage) is 1 430 x 12 = 17 160 eur and applies to the 2025 contributions (ZSP § 138 ods. 9-10, two years back); an official body's statement of the ŠÚ SR figure, whose own confirmation (slovak.statistics.sk PDF) answered HTTP 522 on 2026-12-12: "Všeobecný vymeriavací základ za rok 2023 bol určený ako súčin hodnoty priemernej mesačnej mzdy v národnom hospodárstve za rok 2023 a čísla 12, čiže 1 430 x 12 = 17 160.". Reviewed. -/
theorem anchor_SkTax_avgWage2023 : SkTax.avgWage2023 = 1430 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dp_20250101.txt (sha256 ccf15ee95f887fab, offset 490046), in force: ZDP § 33 ods. 1 písm. a)-b) as in force 1.1.2025 (slov-lex consolidation 20250101): 50 € a month for a child of 15-17, 100 € for a child under 15: "suma daňového bonusu, o ktorú sa znižuje daň, je a) 50 eur mesačne, ak vyživované dieťa dovŕšilo 15 rokov veku a nedovŕšilo 18 rokov veku, a to poslednýkrát za kalendárny mesiac, v ktorom dieťa dovŕši 18 rokov veku, alebo b) 100 eur mesačne, ak vyživované dieťa nedovŕšilo 15 rokov veku". Reviewed. -/
theorem anchor_SkTax_bonus_2025 : SkTax.bonusUnder15 = 100 * 100 ∧ SkTax.bonus15to18 = 50 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dp_20250101.txt (sha256 ccf15ee95f887fab, offset 492640), in force: ZDP § 33 ods. 6 as in force 1.1.2025: the cap as a percentage of the (partial) tax base by the number of children: 29 / 36 / 43 / 50 / 57 / 64 %: "Počet vyživovaných detí Percentuálny limit základu dane (čiastkového základu dane) 1 29 % 2 36 % 3 43 % 4 50 % 5 57 % 6 a viac 64 %". Reviewed. -/
theorem anchor_SkTax_bonusPct_2025 : [1, 2, 3, 4, 5, 6, 7].map SkTax.bonusPct = [29 * 100, 36 * 100, 43 * 100, 50 * 100, 57 * 100, 64 * 100, 64 * 100] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dp_20250101.txt (sha256 ccf15ee95f887fab, offset 496829), in force: ZDP § 33 ods. 11 as in force 1.1.2025: each child's bonus falls by 1/10 of the excess of the base over 1,5 x 12 x the ŠÚ SR average monthly wage of the year two years back (2023: 1 430 €, anchor_SkTax_avgWage2023): 25 740 €; checked on a child under 15 claimed all year at 1 200 € of excess: "nárok na daňový bonus na každé jedno vyživované dieťa sa znižuje o 1/10 rozdielu medzi základom dane (čiastkovým základom dane) z príjmov podľa § 5 alebo základom dane (čiastkový základ dane) z príjmov podľa § 6 ods. 1 a 2 alebo ich úhrnom a 1,5-násobkom 12-násobku priemernej mesačnej mzdy zamestnanca v hospodárstve Slovenskej republiky zistenej Štatistickým úradom Slovenskej republiky za kalendár". Reviewed. -/
theorem anchor_SkTax_bonusTaper_2025 : SkTax.bonusTaperStart = 15 * 12 * (1430 * 100) / 10 ∧ SkTax.Kid.reduction { age := 6 } (SkTax.bonusTaperStart + 120000) = 120000 / 10 := by decide
