import SkGlobal.Consumption
import SkGlobal.Corporate
import SkGlobal.Y2026.Consumption
import SkGlobal.Y2026.Pit.Household
import SkGlobal.Y2026.Pit.Params
import SkGlobal.Y2026.Pit.Social
import SkGlobal.Y2026.Pit.Tax

/-!
# SkGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x100, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dp_20260101.txt (sha256 1e901108b8d34918, offset 178711), in force: zákon 595/2003 Z. z. § 15 písm. a) bod 1a-1d, znenie od 1. 1. 2026 (slov-lex static 20260101); the ŽM itself (284,13 EUR, opatrenie MPSVR) is the model's zm2026 and is not anchored here: "1a. 19 % z tej časti základu dane, ktorá nepresiahne 154,8-násobok sumy platného životného minima vrátane, 1b. 25 % z tej časti základu dane, ktorá presiahne 154,8-násobok sumy platného životného minima a nepresiahne 212,4-násobok sumy platného životného minima vrátane, 1c. 30 % z tej časti základu dane, ktorá presiahne 212,4-násobok sumy platného životného minima a nepresiahne 264-násobok sumy pl". Reviewed. -/
theorem anchor_SkTax26_schedY_2026 : SkTax26.schedY 2026 = TaxKernel.Schedule.ofList [(0, 19 * 100), (SkTax26.rh (1548 * SkTax26.zm2026) 10, 25 * 100), (SkTax26.rh (2124 * SkTax26.zm2026) 10, 30 * 100), (SkTax26.rh (2640 * SkTax26.zm2026) 10, 35 * 100)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dp_20260101.txt (sha256 1e901108b8d34918, offset 137393), in force: zákon 595/2003 Z. z. § 11 ods. 2, znenie od 1. 1. 2026 (ŽM = model zm2026): "(2) Ak daňovník v príslušnom zdaňovacom období dosiahne základ dane, ktorý a) sa rovná alebo je nižší ako 91,8-násobok sumy životného minima 39a ) platného k 1. januáru príslušného zdaňovacieho obdobia (ďalej len "platné životné minimum"), nezdaniteľná časť základu dane ročne na daňovníka je suma zodpovedajúca 21,0-násobku sumy životného minima 39a ) platného k 1. januáru príslušného zdaňovacieho ". Reviewed. -/
theorem anchor_SkTax26_nczTaxpayerY_2026 : SkTax26.nczTaxpayerY 2026 0 = SkTax26.rh (210 * SkTax26.zm2026) 10 ∧ SkTax26.nczTaxpayerY 2026 (SkTax26.rh (918 * SkTax26.zm2026) 10) = SkTax26.rh (210 * SkTax26.zm2026) 10 ∧ SkTax26.nczTaxpayerY 2026 3000000 = SkTax26.rh (516 * SkTax26.zm2026) 10 - SkTax26.rh 3000000 3 ∧ SkTax26.nczTaxpayerY 2026 9000000 = 0 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dp_20260101.txt (sha256 1e901108b8d34918, offset 138144), in force: zákon 595/2003 Z. z. § 11 ods. 3, znenie od 1. 1. 2026 (ŽM = model zm2026): "(3) Ak daňovník v príslušnom zdaňovacom období dosiahne základ dane a) rovnajúci sa alebo nižší ako 154,8-násobok platného životného minima a jeho manželka (manžel) žijúca s daňovníkom v domácnosti 57 ) v tomto zdaňovacom období 1. nemá vlastný príjem, nezdaniteľná časť základu dane ročne na manželku (manžela) je suma zodpovedajúca 19,2-násobku platného životného minima, 2. má vlastný príjem nepre". Reviewed. -/
theorem anchor_SkTax26_nczSpouseY_2026 : SkTax26.nczSpouseY 2026 0 0 = SkTax26.rh (192 * SkTax26.zm2026) 10 ∧ SkTax26.nczSpouseY 2026 (SkTax26.rh (1548 * SkTax26.zm2026) 10) 0 = SkTax26.rh (192 * SkTax26.zm2026) 10 ∧ SkTax26.nczSpouseY 2026 5000000 0 = SkTax26.rh (708 * SkTax26.zm2026) 10 - SkTax26.rh 5000000 3 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/z461_2003_20260101.txt (sha256 916647b7f4198a3a, offset 327090), in force: zákon 461/2003 Z. z. § 128 ods. 1, § 131 ods. 1, znenie od 1. 1. 2026: "Sadzba poistného na nemocenské poistenie je pre a) zamestnanca 1,4 % z vymeriavacieho základu, b) zamestnávateľa 1,4 % z vymeriavacieho základu, c) povinne nemocensky poistenú samostatne zárobkovo činnú osobu 4,4 % z vymeriavacieho základu, d) dobrovoľne nemocensky poistenú osobu 4,4 % z vymeriavacieho základu. § 131 Sadzba poistného na starobné poistenie (1) Sadzba poistného na starobné poistenie". Reviewed. -/
theorem anchor_SkTax26_eeRates : SkTax26.sickEE = 140 ∧ SkTax26.oldEE = 4 * 100 ∧ SkTax26.sickSE = 440 ∧ SkTax26.oldSE = 18 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/z461_2003_20260101.txt (sha256 916647b7f4198a3a, offset 329356), in force: zákon 461/2003 Z. z. § 133 ods. 1, znenie od 1. 1. 2026: "Sadzba poistného na invalidné poistenie je pre a) zamestnanca 3 % z vymeriavacieho základu, b) zamestnávateľa 3 % z vymeriavacieho základu, c) povinne dôchodkovo poistenú samostatne zárobkovo činnú osobu 6 % z vymeriavacieho základu". Reviewed. -/
theorem anchor_SkTax26_invRates : SkTax26.invEE = 3 * 100 ∧ SkTax26.invSE = 6 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dp_20260101.txt (sha256 1e901108b8d34918, offset 487396), in force: zákon 595/2003 Z. z. o dani z príjmov, časová verzia účinná od 01.01.2026 (static.slov-lex.sk); § 33 ods. 6: "Počet vyživovaných detí Percentuálny limit základu dane (čiastkového základu dane) 1 29 % 2 36 % 3 43 % 4 50 % 5 57 % 6 a viac 64 %". Reviewed. -/
theorem anchor_SkTax26_bonusPct_2026 : SkTax26.bonusPct 1 = 2900 ∧ SkTax26.bonusPct 2 = 3600 ∧ SkTax26.bonusPct 3 = 4300 ∧ SkTax26.bonusPct 4 = 5000 ∧ SkTax26.bonusPct 5 = 5700 ∧ SkTax26.bonusPct 6 = 6400 ∧ SkTax26.bonusPct 9 = 6400 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dp_20260101.txt (sha256 1e901108b8d34918, offset 484841), in force: zákon 595/2003 Z. z. o dani z príjmov, časová verzia účinná od 01.01.2026 (static.slov-lex.sk); § 33 ods. 1: "suma daňového bonusu, o ktorú sa znižuje daň, je a) 50 eur mesačne, ak vyživované dieťa dovŕšilo 15 rokov veku a nedovŕšilo 18 rokov veku, a to poslednýkrát za kalendárny mesiac, v ktorom dieťa dovŕši 18 rokov veku, alebo b) 100 eur mesačne, ak vyživované dieťa nedovŕšilo 15 rokov veku, a to poslednýkrát za kalendárny mesiac, v ktorom dieťa dovŕši 15 rokov veku". Reviewed. -/
theorem anchor_SkTax26_Kid_monthly_2026 : SkTax26.Kid.monthly { age := 10 } 1 = 10000 ∧ SkTax26.Kid.monthly { age := 16 } 1 = 5000 ∧ SkTax26.Kid.monthly { age := 18, birthMonth := 6 } 6 = 5000 ∧ SkTax26.Kid.monthly { age := 18, birthMonth := 6 } 7 = 0 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dp_20260101.txt (sha256 1e901108b8d34918, offset 487479), in force: zákon 595/2003 Z. z. o dani z príjmov, časová verzia účinná od 01.01.2026 (static.slov-lex.sk); § 33 ods. 6 and 10 (percentage of 1/12 of the base): "1 29 % 2 36 % 3 43 %". Reviewed. -/
theorem anchor_SkTax26_capMonth_2026 : SkTax26.capMonth [{ age := 10 }] 1200000 1 = 29000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dp_20260101.txt (sha256 1e901108b8d34918, offset 491604), in force: zákon 595/2003 Z. z. o dani z príjmov, časová verzia účinná od 01.01.2026 (static.slov-lex.sk); § 33 ods. 11 (the 1/10 rule; the start 27 432 EUR is 1,5 x 12 x the 2024 average wage, a statistic): "nárok na daňový bonus na každé jedno vyživované dieťa sa znižuje o 1/10 rozdielu medzi základom dane". Reviewed. -/
theorem anchor_SkTax26_Kid_reductionY_2026 : SkTax26.Kid.reductionY { age := 10 } 2026 (2743200 + 100000) = 10000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/z600_2003_20260101_20261211.txt (sha256 8df271245e541665, offset 19571), in force: zákon 600/2003 Z. z. o prídavku na dieťa, časová verzia účinná k 01.01.2026 (static.slov-lex.sk); § 8 ods. 1 (used for 2025 and 2026): "(1) Prídavok je 60 eur mesačne. Suma podľa prvej vety sa zvýši o 110 eur za kalendárny mesiac, v ktorom nezaopatrené dieťa prvýkrát nastúpilo do prvého ročníka základnej školy.". Reviewed. -/
theorem anchor_SkTax26_pridavokFor_2026 : SkTax26.pridavokFor [{ age := 10 }] = 72000 ∧ SkTax26.pridavokFor [{ age := 6, schoolEntry := true }] = 72000 + 11000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/z580_2004_20260101_20261211.txt (sha256 b5511c3dbe8a1442, offset 148208), in force: zákon 580/2004 Z. z. o zdravotnom poistení, časová verzia účinná od 01.01.2026 do 28.02.2026 (static.slov-lex.sk); § 12 ods. 1 písm. a): "§ 12 Sadzba poistného (1) Sadzba poistného je pre a) zamestnanca 5 % z vymeriavacieho základu podľa § 13 ods. 1". Reviewed. -/
theorem anchor_SkTax26_healthEmployeeRateY_2026 : SkTax26.healthEmployeeRateY 2026 = 500 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/z580_2004_20260101_20261211.txt (sha256 b5511c3dbe8a1442, offset 389420), in force: zákon 580/2004 Z. z. o zdravotnom poistení, časová verzia účinná od 01.01.2026 do 28.02.2026 (static.slov-lex.sk); § 38ezk písm. a): "Od 1. januára 2026 do 31. decembra 2027 je sadzba poistného podľa § 12 ods. 1 a) písm. b) pre zamestnanca, samostatne zárobkovo činnú osobu, poistenca podľa § 11 ods. 2 a poistenca štátu podľa § 11 ods. 7 16 % z vymeriavacieho základu podľa § 13 ods. 7". Reviewed. -/
theorem anchor_SkTax26_healthOtherRateY_2026 : SkTax26.healthOtherRateY 2026 = 1600 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/z580_2004_20260101_20261211.txt (sha256 b5511c3dbe8a1442, offset 389353), in force: zákon 580/2004 Z. z. o zdravotnom poistení, časová verzia účinná od 01.01.2026 do 28.02.2026 (static.slov-lex.sk); § 38ezk písm. c): "§ 38ezk Prechodné ustanovenie k úpravám účinným od 1. januára 2026 Od 1. januára 2026 do 31. decembra 2027 je sadzba poistného podľa § 12 ods. 1 a) písm. b) pre zamestnanca, samostatne zárobkovo činnú osobu, poistenca podľa § 11 ods. 2 a poistenca štátu podľa § 11 ods. 7 16 % z vymeriavacieho základu podľa § 13 ods. 7; ak je zamestnanec, samostatne zárobkovo činná osoba, poistenec podľa § 11 ods. ". Reviewed. -/
theorem anchor_SkTax26_healthEmployerRateY_2026 : SkTax26.healthEmployerRateY 2026 = 1100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/z580_2004_20260101_20261211.txt (sha256 b5511c3dbe8a1442, offset 158947), in force: zákon 580/2004 Z. z. o zdravotnom poistení, časová verzia účinná od 01.01.2026 do 28.02.2026 (static.slov-lex.sk); § 13a ods. 2 (and the dvojnásobok reduction of ods. 4-6): "(2) Odpočítateľná položka je 4 560 eur v rozhodujúcom období, ak v odsekoch 3 až 6 nie je ustanovené inak.". Reviewed. -/
theorem anchor_SkTax26_healthAllowanceY_2026 : SkTax26.healthAllowanceY 2026 456000 456000 0 = 456000 ∧ SkTax26.healthAllowanceY 2026 500000 500000 0 = 368000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/z222_2004_20260101_20261211.txt (sha256 bf287c0c8e7d8f7e, offset 143813), in force: zákon 222/2004 Z. z. o DPH, časová verzia účinná od 01.01.2026 (static.slov-lex.sk), § 27 ods. 1 and 3 a) (the press classes of príloha 7 bod 2 per the model docstring; the annex PDF not saved): "§ 27 Sadzby dane (1) Základná sadzba dane na tovary a služby je 23 % zo základu dane. (2) Znížená sadzba dane 19 % zo základu dane sa uplatňuje na a) tovary uvedené v prílohe č. 7 bode 1 okrem dovážaného tovaru, pri ktorom sa daň priznáva a platí podľa § 68cb, b) služby uvedené v prílohe č. 7a bode 1. (3) Znížená sadzba dane 5 % zo základu dane sa uplatňuje na: a) tovary uvedené v prílohe č. 7 bod". Reviewed. -/
theorem anchor_SkGlobal_Y2026_Consumption_pressBp26 : SkGlobal.Y2026.Consumption.pressBp26 "" = some 500 ∧ SkGlobal.Y2026.Consumption.pressBp26 "advertisingOver50Percent" = some 2300 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/z222_2004_20260101_20261211.txt (sha256 bf287c0c8e7d8f7e, offset 143813), in force: Zákon 222/2004 Z. z. (DPH), Slov-Lex version from 1.1.2026, § 27 (1)-(2): "§ 27 Sadzby dane (1) Základná sadzba dane na tovary a služby je 23 % zo základu dane. (2) Znížená sadzba dane 19 % zo základu dane". Reviewed. -/
theorem anchor_SkGlobal_Consumption_vat_rates : SkGlobal.Consumption.vat.standard = 2300 ∧ SkGlobal.Consumption.vat.reduced = 1900 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/z222_2004_20260101_20261211.txt (sha256 bf287c0c8e7d8f7e, offset 144116), in force: Zákon 222/2004 Z. z. (DPH), Slov-Lex version from 1.1.2026, § 27 (3): "(3) Znížená sadzba dane 5 % zo základu dane". Reviewed. -/
theorem anchor_SkGlobal_Consumption_vat_super : SkGlobal.Consumption.vat.superReduced = 500 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/z222_2004_20260101_20261211.txt (sha256 bf287c0c8e7d8f7e, offset 34542), in force: Zákon 222/2004 Z. z. (DPH), Slov-Lex version from 1.1.2026, § 4 ods. 1 (registration turnover): "ktoré sa zahŕňajú do obratu podľa odseku 15, presiahla 50 000 eur". Reviewed. -/
theorem anchor_SkGlobal_Consumption_vat_threshold : SkGlobal.Consumption.vat.threshold = 50000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dp_20260101.txt (sha256 1e901108b8d34918, offset 180528), in force: Zákon 595/2003 Z. z. (ZDP), Slov-Lex version from 1.1.2026, § 15 písm. b) body 1a-1b: "1a. 10 % pre daňovníka, ktorý dosiahol za zdaňovacie obdobie zdaniteľné príjmy (výnosy) neprevyšujúce sumu 100 000 eur, 1b. 21 % pre daňovníka neuvedeného v bode 1a. alebo bode 1c., 1c. 24 % pre daňovníka, ktorý dosiahol za zdaňovacie obdobie zdaniteľné príjmy (výnosy) prevyšujúce sumu 5 000 000 eur". Reviewed. -/
theorem anchor_SkGlobal_Corporate_cit : SkGlobal.Corporate.cit.sched = TaxKernel.Schedule.flat 2100 ∧ SkGlobal.Corporate.cit.smallTurnover = 100000 ∧ SkGlobal.Corporate.cit.smallSched = TaxKernel.Schedule.flat 1000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dp_20260101.txt (sha256 1e901108b8d34918, offset 180528), in force: Zákon 595/2003 Z. z. (ZDP), Slov-Lex version from 1.1.2026, § 15 písm. b) bod 1c: "1a. 10 % pre daňovníka, ktorý dosiahol za zdaňovacie obdobie zdaniteľné príjmy (výnosy) neprevyšujúce sumu 100 000 eur, 1b. 21 % pre daňovníka neuvedeného v bode 1a. alebo bode 1c., 1c. 24 % pre daňovníka, ktorý dosiahol za zdaňovacie obdobie zdaniteľné príjmy (výnosy) prevyšujúce sumu 5 000 000 eur". Reviewed. -/
theorem anchor_SkGlobal_Corporate_citLarge : SkGlobal.Corporate.citLarge.sched = TaxKernel.Schedule.flat 2400 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dp_20260101.txt (sha256 1e901108b8d34918, offset 560465), in force: Zákon 595/2003 Z. z. (ZDP), Slov-Lex version from 1.1.2026, § 43 ods. 1 písm. a)-b): "§ 43 Daň vyberaná zrážkou (1) Daň sa vyberá zrážkou vo výške a) 7 % z príjmov podľa odseku 3 písm. r) a s) okrem príjmov zdaňovaných podľa písmena c), b) 19 % z príjmov podľa odsekov 2 a 3 okrem príjmov zdaňovaných podľa písmen a) a c), c) 35 % z príjmov podľa odsekov 2 a 3". Reviewed. -/
theorem anchor_SkGlobal_Corporate_p8wht : SkGlobal.Corporate.p8wht.rules.map (·.rateBp) = [1900, 1900, 700] := by decide
