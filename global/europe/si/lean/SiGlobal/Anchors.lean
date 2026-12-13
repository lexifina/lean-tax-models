import SiGlobal.Capital
import SiGlobal.Consumption
import SiGlobal.Corporate
import SiGlobal.CxeConcepts
import SiGlobal.MF
import SiGlobal.ShareGainParticipation
import SiGlobal.Social
import SiGlobal.Y2026.Pit.Basic
import SiGlobal.Y2026.Pit.Params
import SiGlobal.Y2026.Pit.Years

/-!
# SiGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x100, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/si_zddpo2_cl025_mirror.md (sha256 6e3b573ddc268037, offset 339), in force: ZDDPO-2 (Ur. l. RS 117/06 and amendments), text from the slovenia-law mirror (blob commit 02d3f8f5b693), unchanged for 2026 (NPB 23 in force from 01.01.2026); arts. 24+26 (5 % of exempt dividends disallowed: net 95 %), 25(1) (8 %, 6 months, 50 %), 59(1) (1 % of taxable revenue): "se 50% tega dobička izvzame". Reviewed. -/
-- provenance: statute (ZDDPO-2 čl. 24 + 26 "5% zneska ... prejetih dividend" -> 9500 bp net; čl. 25(1) "50%", "najmanj 8%", "najmanj 6 mesecev" -> (800, 183 days, 5000); čl. 59(1) "1% obdavčenega prihodka" -> 100 bp)
theorem anchor_SiGlobal_CxeConcepts_params26 : (SiGlobal.CxeConcepts.params26.div.map (·.tiers)) = some [(0, (-1), 0, 9500)] ∧ (SiGlobal.CxeConcepts.params26.gain.map (·.tiers)) = some [(800, (-1), 183, 5000)] ∧ (SiGlobal.CxeConcepts.params26.don.map (·.capTurnoverBp)) = some 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/si_zddpo2_cl026_mirror.md (sha256 05586303b7dd11f6, offset 313), in force: ZDDPO-2 (Ur. l. RS 117/06 and amendments), text from the slovenia-law mirror (blob commit 02d3f8f5b693), unchanged for 2026 (NPB 23 in force from 01.01.2026); art. 24 exempts dividends, art. 26(1) disallows expenses equal to 5 % of them: net exemption 95 %: "ne priznajo v znesku, ki je enak 5% zneska v davčnem obdobju prejetih dividend in dobičkov". Reviewed. -/
-- provenance: statute (ZDDPO-2 čl. 24 + 26(1): exempt 1,234,560 less 5 % = 1,234,560 x 95 / 100 = 1,172,832)
def o5_si_gD : TaxKernel.Global.CanonGlobal := { id := "t", year := 2026, entity := .company, household := default, company := { dividendsReceived := 1234560, participationBp := 2500 }, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [])] }
theorem anchor_SiGlobal_MF_exemptDivs (m : TaxKernel.Global.GlobalModel) : SiGlobal.MF.exemptDivs m o5_si_gD = 1172832 := by unfold SiGlobal.MF.exemptDivs; decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/si_zddpo2_cl025_mirror.md (sha256 6e3b573ddc268037, offset 705), in force: ZDDPO-2 (Ur. l. RS 117/06 and amendments), text from the slovenia-law mirror (blob commit 02d3f8f5b693), unchanged for 2026 (NPB 23 in force from 01.01.2026); art. 25(1) six months, modelled as 183 days: "najmanj 6 mesecev". Reviewed. -/
-- provenance: statute (ZDDPO-2 čl. 25(1) "najmanj 6 mesecev": 183 days meets it, 182 does not)
theorem anchor_SiGlobal_ShareGainParticipation_heldOk : SiGlobal.ShareGainParticipation.heldOk (Lean.Json.mkObj [("participationHeldDays", Lean.toJson (183 : Int))]) = true ∧ SiGlobal.ShareGainParticipation.heldOk (Lean.Json.mkObj [("participationHeldDays", Lean.toJson (182 : Int))]) = false := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/si_zddpo2_cl025_mirror.md (sha256 6e3b573ddc268037, offset 570), in force: ZDDPO-2 (Ur. l. RS 117/06 and amendments), text from the slovenia-law mirror (blob commit 02d3f8f5b693), unchanged for 2026 (NPB 23 in force from 01.01.2026); art. 25(1) holding of at least 8 %: "najmanj 8%". Reviewed. -/
-- provenance: statute (ZDDPO-2 čl. 25(1) "najmanj 8%": 800 bp qualifies, 799 bp does not)
def o5_si_gT2 (bp days gain : Int) : TaxKernel.Global.CanonGlobal := { id := "t", year := 2026, entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("participationBp", Lean.toJson bp), ("participationHeldDays", Lean.toJson days), ("employees", Lean.toJson (3:Int)), ("shareGain", Lean.toJson gain)])] }
theorem anchor_SiGlobal_ShareGainParticipation_commonEligible : SiGlobal.ShareGainParticipation.commonEligible (o5_si_gT2 800 200 1000) = true ∧ SiGlobal.ShareGainParticipation.commonEligible (o5_si_gT2 799 200 1000) = false := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/si_zddpo2_cl025_mirror.md (sha256 6e3b573ddc268037, offset 876), in force: ZDDPO-2 (Ur. l. RS 117/06 and amendments), text from the slovenia-law mirror (blob commit 02d3f8f5b693), unchanged for 2026 (NPB 23 in force from 01.01.2026); art. 25(1)-(2) 50 % of gain exempt / 50 % of loss not recognised; art. 26(1) 5 % add-back: "se ne prizna v višini 50%". Reviewed. -/
-- provenance: statute (ZDDPO-2 čl. 25(1)+26(1): gain 1,234,560 -> 617,280 exempt less 5 % (30,864) = 586,416; 799 bp -> 0; čl. 25(2) loss 1,234,560 -> -617,280)
def o5_si_gT (bp days gain : Int) : TaxKernel.Global.CanonGlobal := { id := "t", year := 2026, entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("participationBp", Lean.toJson bp), ("participationHeldDays", Lean.toJson days), ("employees", Lean.toJson (3:Int)), ("shareGain", Lean.toJson gain)])] }
theorem anchor_SiGlobal_ShareGainParticipation_reduction : SiGlobal.ShareGainParticipation.reduction (o5_si_gT 800 200 1234560) = 586416 ∧ SiGlobal.ShareGainParticipation.reduction (o5_si_gT 799 200 1234560) = 0 ∧ SiGlobal.ShareGainParticipation.reduction (o5_si_gT 800 200 (-1234560)) = -617280 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/pisrs_pravilnik_dohodnina2026_419843757.txt (sha256 2ccd685d3862cd39, offset 3002), in force: Pravilnik o določitvi usklajenih zneskov olajšav, enačbe za določitev olajšave in lestvice za odmero dohodnine za leto 2026 (Ur. l. RS 104/2025, velja 1.1.2026), PISRS PDF, 3. člen (table cells join in the number scanner: no text_values): "nad do 9.721,43 16 % 9.721,43 28.592,44 1.555,43 + 26 % nad 9.721,43 28.592,44 57.184,88 6.461,89 + 33 % nad 28.592,44 57.184,88 82.346,23 15.897,40 + 39 % nad 57.184,88 82.346,23 25.710,33 + 50 % nad 82.346,23". Reviewed. -/
theorem anchor_SiTax26_yp2026_sched : SiTax26.yp2026.sched = TaxKernel.Schedule.ofList [(0, 1600), (972143, 2600), (2859244, 3300), (5718488, 3900), (8234623, 5000)] ∧ SiTax26.yp2026.edges = [0, 972143, 2859244, 5718488, 8234623] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/pisrs_pravilnik_dohodnina2026_419843757.txt (sha256 2ccd685d3862cd39, offset 2736), in force: Pravilnik o določitvi usklajenih zneskov olajšav, enačbe za določitev olajšave in lestvice za odmero dohodnine za leto 2026 (Ur. l. RS 104/2025, velja 1.1.2026), PISRS PDF, 2. člen (2); base amount 5.551,93 from 1. člen: "zmanjšanje = 20.832,39 eura – 1,17259 x skupni dohodek". Reviewed. -/
theorem anchor_SiTax26_yp2026_general : SiTax26.yp2026.generalTaper.full = 555193 + 2083239 ∧ SiTax26.yp2026.generalTaper.num = 117259 ∧ SiTax26.yp2026.generalTaper.den = 100000 ∧ SiTax26.yp2026.generalTaper.floor = 555193 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/pisrs_pravilnik_dohodnina2026_419843757.txt (sha256 2ccd685d3862cd39, offset 1266), in force: Pravilnik o določitvi usklajenih zneskov olajšav, enačbe za določitev olajšave in lestvice za odmero dohodnine za leto 2026 (Ur. l. RS 104/2025, velja 1.1.2026), PISRS PDF, 1. člen 1. točka: "1. splošna olajšava 5.551,93 eura". Reviewed. -/
theorem anchor_SiTax26_yp2026_generalBase : SiTax26.yp2026.generalTaper.floor = 555193 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/pisrs_pravilnik_dohodnina2026_419843757.txt (sha256 2ccd685d3862cd39, offset 1722), in force: Pravilnik o določitvi usklajenih zneskov olajšav, enačbe za določitev olajšave in lestvice za odmero dohodnine za leto 2026 (Ur. l. RS 104/2025, velja 1.1.2026), PISRS PDF, 1. člen 3. točka (do 29. leta): "dopolnjenega 29. leta starosti 1.443,50 eura". Reviewed. -/
theorem anchor_SiTax26_yp2026_young : SiTax26.yp2026.young = 144350 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/pisrs_pravilnik_dohodnina2026_419843757.txt (sha256 2ccd685d3862cd39, offset 1364), in force: Pravilnik o določitvi usklajenih zneskov olajšav, enačbe za določitev olajšave in lestvice za odmero dohodnine za leto 2026 (Ur. l. RS 104/2025, velja 1.1.2026), PISRS PDF, 1. člen 2. točka (two-column PDF layout: 1.665,58 is the 70+ amount): "– zavezancu po dopolnjenem 70. letu eura – zavezancu, ki prostovoljno in nepoklicno opravlja operativne 1.665,58". Reviewed. -/
theorem anchor_SiTax26_yp2026_age70 : SiTax26.yp2026.age70 = 166558 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/pisrs_pravilnik_dohodnina2026_419843757.txt (sha256 2ccd685d3862cd39, offset 1791), in force: Pravilnik o določitvi usklajenih zneskov olajšav, enačbe za določitev olajšave in lestvice za odmero dohodnine za leto 2026 (Ur. l. RS 104/2025, velja 1.1.2026), PISRS PDF, 1. člen 4. točka (increments for the 2nd-5th child: 260,94 / 2.436,19 / 4.611,44 / 6.786,68; further 2.175,25; other dependant 2.995,83; two-column PDF layout): "– za prvega vzdrževanega otroka 2.995,83 – za vzdrževanega otroka, ki potrebuje posebno nego in varstvo eura – za vsakega nadaljnjega otroka se olajšava za prvega 10.856,24 vzdrževanega otroka oziroma olajšava za otroka, ki potrebuje eura posebno nego in varstvo poveča za: – drugega vzdrževanega otroka za – tretjega vzdrževanega otroka za 260,94 eura – četrtega vzdrževanega otroka za 2.436,19 – pe". Reviewed. -/
theorem anchor_SiTax26_yp2026_children : SiTax26.yp2026.child5 = [299583, 299583 + 26094, 299583 + 243619, 299583 + 461144, 299583 + 678668] ∧ SiTax26.yp2026.childStep = 217525 ∧ SiTax26.yp2026.otherDep = 299583 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zdoh2_npb36_20261211.txt (sha256 378ac80662349f1c, offset 105043), in force: ZDoh-2 NPB 36 (PISRS ZAKO4697, consolidated to Ur. l. RS 40/25 - ZINR), in force 2026; čl. 59 (1)-(2) for tax years from 1.1.2025, kept for 2026 by ZPZR 6. člen (3): "59. člen (normirani odhodki) Opomba: Spremenjeni 59. člen se uporablja za davčna leta, ki se začnejo od vključno 1. januarja 2025. (1) Pri ugotavljanju davčne osnove zavezanca iz tretjega in četrtega odstavka 48. člena tega zakona se upoštevajo normirani odhodki, če je bil zavezanec v davčnem letu, za katero se ugotavlja davčna osnova, v skladu z zakonom, ki ureja pokojninsko in invalidsko zavarov". Reviewed. -/
theorem anchor_SiTax26_normExpenses_59 : SiTax26.normExpenses true 6000000 = 4800000 ∧ SiTax26.normExpenses true 9000000 = 4800000 ∧ SiTax26.normExpenses false 1250000 = 1000000 ∧ SiTax26.normExpenses false 3000000 = 1700000 ∧ SiTax26.normExpenses false 5000000 = 1700000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zdoh2_npb36_20261211.txt (sha256 378ac80662349f1c, offset 105043), in force: ZDoh-2 NPB 36 (PISRS ZAKO4697, consolidated to Ur. l. RS 40/25 - ZINR), in force 2026; 2026 branch = čl. 59 (1)-(2) (ZPZR 6. člen (3)): "59. člen (normirani odhodki) Opomba: Spremenjeni 59. člen se uporablja za davčna leta, ki se začnejo od vključno 1. januarja 2025. (1) Pri ugotavljanju davčne osnove zavezanca iz tretjega in četrtega odstavka 48. člena tega zakona se upoštevajo normirani odhodki, če je bil zavezanec v davčnem letu, za katero se ugotavlja davčna osnova, v skladu z zakonom, ki ureja pokojninsko in invalidsko zavarov". Reviewed. -/
theorem anchor_SiTax26_normExpensesY_2026 : SiTax26.normExpensesY 2026 true 9000000 = 4800000 ∧ SiTax26.normExpensesY 2026 false 1250000 = 1000000 ∧ SiTax26.normExpensesY 2026 false 5000000 = 1700000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zdoh2_npb36_20261211.txt (sha256 378ac80662349f1c, offset 258953), in force: ZDoh-2 NPB 36 (PISRS ZAKO4697, consolidated to Ur. l. RS 40/25 - ZINR), in force 2026: "135.č člen (stopnja dohodnine od dohodka iz oddajanja premoženja v najem) Od dohodka iz oddajanja premoženja v najem se dohodnina izračuna in plača od davčne osnove, ugotovljene v skladu z določbami III.5.1. poglavja tega zakona, po stopnji 25 % in se šteje kot dokončni davek.". Reviewed. -/
theorem anchor_SiTax26_rentRateY_2026 : SiTax26.rentRateY 2026 = 2500 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zdoh2_npb36_20261211.txt (sha256 378ac80662349f1c, offset 250490), in force: ZDoh-2 NPB 36 (PISRS ZAKO4697, consolidated to Ur. l. RS 40/25 - ZINR), in force 2026: "132. člen (stopnja dohodnine od dohodka iz kapitala) (1) Od dohodka iz kapitala iz 1. do 3. točke prvega odstavka 80. člena tega zakona se dohodnina izračuna in plača od davčne osnove, ugotovljene v skladu z določbami poglavij III.6.1 do III.6.3 tega zakona, po 25 % stopnji in se šteje kot dokončni davek. (2) Ne glede na prvi odstavek tega člena, se stopnja dohodnine od dobička iz kapitala znižuje". Reviewed. -/
theorem anchor_SiTax26_gainsRate_132 : SiTax26.gainsRate 0 = 2500 ∧ SiTax26.gainsRate 4 = 2500 ∧ SiTax26.gainsRate 5 = 2000 ∧ SiTax26.gainsRate 9 = 2000 ∧ SiTax26.gainsRate 10 = 1500 ∧ SiTax26.gainsRate 14 = 1500 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zdoh2_npb36_20261211.txt (sha256 378ac80662349f1c, offset 161941), in force: ZDoh-2 NPB 36 (PISRS ZAKO4697, consolidated to Ur. l. RS 40/25 - ZINR), in force 2026: "96. člen (oprostitev) (1) Dohodnine se ne plača od dobička iz kapitala, doseženega pri odsvojitvi kapitala po 15 letih imetništva.". Reviewed. -/
theorem anchor_SiTax26_gainsRate_96 : SiTax26.gainsRate 15 = 0 ∧ SiTax26.gainsRate 40 = 0 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zdoh2_npb36_20261211.txt (sha256 378ac80662349f1c, offset 251035), in force: ZDoh-2 NPB 36 (PISRS ZAKO4697, consolidated to Ur. l. RS 40/25 - ZINR), in force 2026 (ZINR, Ur. l. RS 40/25): "(3) Od dohodka iz kapitala iz 4. točke prvega odstavka 80. člena tega zakona se dohodnina izračuna in plača od davčne osnove, ugotovljene v skladu z določbami III.6.4 poglavja tega zakona, po 15 % stopnji in se šteje kot dokončni davek.". Reviewed. -/
theorem anchor_SiTax26_inrTax_132_3 : SiTax26.inrTax { year := 2026, inrReturnPayout := 100000 } = 15000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zdoh2_npb36_20261211.txt (sha256 378ac80662349f1c, offset 183334), in force: ZDoh-2 NPB 36 (PISRS ZAKO4697, consolidated to Ur. l. RS 40/25 - ZINR), in force 2026 (ZINR, Ur. l. RS 40/25): "104.b člen (oprostitev) (1) Dohodnina se ne plača pri prvem izplačilu z INR, ki je opravljeno po preteku najmanj 15 let od dne odprtja INR, če v obdobju pred tem ni prišlo do izplačila z INR, in pri izplačilu z INR, ki je opravljeno najmanj 15 let po zadnjem predhodnem izplačilu z INR.". Reviewed. -/
theorem anchor_SiTax26_inrTax_104b : SiTax26.inrTax { year := 2026, inrReturnPayout := 100000, inrExempt15y := true } = 0 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zdoh2_npb36_20261211.txt (sha256 378ac80662349f1c, offset 224214), in force: ZDoh-2 NPB 36 (PISRS ZAKO4697, consolidated to Ur. l. RS 40/25 - ZINR), in force 2026; čl. 117 (1) (5,844 % of the pension): "vendar največ do zneska, ki je enak 24% obveznih prispevkov za pokojninsko in invalidsko zavarovanje za zavarovanca, oziroma 5,844% pokojnine zavarovanca". Reviewed. -/
theorem anchor_SiTax26_pdpzAllowance_117 : SiTax26.pdpzAllowance { year := 2026, pension := 1000000, pdpz := 1000000 } = 58440 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/pisrs_pravilnik_dohodnina2026_419843757.txt (sha256 2ccd685d3862cd39, offset 2429), in force: Pravilnik o določitvi zneskov olajšav, lestvice in enačbe za leto 2026 (PISRS file 419843757), for the 2026 tax year; 1. člen 5. (čl. 117 (1) cap for 2026): "5. olajšava za prostovoljno dodatno pokojninsko zavarovanje 3.224,18 eura". Reviewed. -/
theorem anchor_SiTax26_pdpzAllowance_cap2026 : SiTax26.pdpzAllowance { year := 2026, wages := 1000000000, pdpz := 1000000000 } = 322418 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/pisrs_pravilnik_dohodnina2026_419843757.txt (sha256 2ccd685d3862cd39, offset 1364), in force: Pravilnik o določitvi zneskov olajšav, lestvice in enačbe za leto 2026 (PISRS file 419843757), for the 2026 tax year; 1. člen 2. (čl. 112 (8), after the 70th year): "– zavezancu po dopolnjenem 70. letu eura – zavezancu, ki prostovoljno in nepoklicno opravlja operativne 1.665,58". Reviewed. -/
theorem anchor_SiTax26_ageAllowance_2026 : SiTax26.ageAllowance { year := 2026, age := 70 } = 166558 ∧ SiTax26.ageAllowance { year := 2026, age := 69 } = 0 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/pisrs_pravilnik_dohodnina2026_419843757.txt (sha256 2ccd685d3862cd39, offset 1661), in force: Pravilnik o določitvi zneskov olajšav, lestvice in enačbe za leto 2026 (PISRS file 419843757), for the 2026 tax year; 1. člen 3. (čl. 113 (6)): "zavezancu, prejemniku dohodka iz delovnega razmerja, do eura dopolnjenega 29. leta starosti 1.443,50 eura". Reviewed. -/
theorem anchor_SiTax26_youngAllowance_2026 : SiTax26.youngAllowance { year := 2026, age := 29, wages := 100 } = 144350 ∧ SiTax26.youngAllowance { year := 2026, age := 30, wages := 100 } = 0 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zdoh2_npb36_20261211.txt (sha256 378ac80662349f1c, offset 209085), in force: ZDoh-2 NPB 36 (PISRS ZAKO4697, consolidated to Ur. l. RS 40/25 - ZINR), in force 2026; čl. 113 (6) (proportional to full months): "(6) Rezidentu, prejemniku dohodka iz delovnega razmerja, se do dopolnjenega 29. leta starosti, vključno z letom, v katerem dopolni 29 let starosti, prizna zmanjšanje davčne osnove od dohodka iz delovnega razmerja v znesku 1.300 eurov letno. Olajšava se prizna sorazmerno glede na število mesecev delovnega razmerja v posameznem davčnem letu, pri čemer se upošteva vsak polni mesec zaposlitve.". Reviewed. -/
theorem anchor_SiTax26_youngAllowance_months : SiTax26.youngAllowance { year := 2026, age := 25, wages := 100, youngMonths := some 6 } = 72175 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zpzr_npb1_20261211.txt (sha256 64a4565dce48e0b2, offset 14479), in force: ZPZR NPB 1 (PISRS ZAKO9359, Ur. l. RS 91/25 and 32/26 - ZPZR-A), 7. člen (1), for tax years from 1.1.2026: "| | 72.000 | 20 % | 72.000 | | 14.400 + 35 % nad 72.000 – če zavezanec v davčnem letu, za katero se ugotavlja davčna osnova, v skladu z zakonom, ki ureja pokojninsko in invalidsko zavarovanje, ni bil obvezno zavarovan na podlagi samozaposlitve za polni delovni čas neprekinjeno vsaj devet mesecev, po stopnji: | Če znaša davčna osnova, za leto za katero se izračunava dohodnina, v eur | znaša dohodni". Reviewed. -/
theorem anchor_SiTax26_normSchedFull26 : SiTax26.normSchedFull26 = TaxKernel.Schedule.ofList [(0, 2000), (7200000, 3500)] ∧ SiTax26.normSchedFull26.tax TaxKernel.Rule.unitHalfUp 7200000 = 1440000 ∧ SiTax26.normSchedFull26.tax TaxKernel.Rule.unitHalfUp 8200000 = 1790000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zpzr_npb1_20261211.txt (sha256 64a4565dce48e0b2, offset 14479), in force: ZPZR NPB 1 (PISRS ZAKO9359, Ur. l. RS 91/25 and 32/26 - ZPZR-A), 7. člen (1), for tax years from 1.1.2026: "| | 72.000 | 20 % | 72.000 | | 14.400 + 35 % nad 72.000 – če zavezanec v davčnem letu, za katero se ugotavlja davčna osnova, v skladu z zakonom, ki ureja pokojninsko in invalidsko zavarovanje, ni bil obvezno zavarovan na podlagi samozaposlitve za polni delovni čas neprekinjeno vsaj devet mesecev, po stopnji: | Če znaša davčna osnova, za leto za katero se izračunava dohodnina, v eur | znaša dohodni". Reviewed. -/
theorem anchor_SiTax26_normSchedPart26 : SiTax26.normSchedPart26 = TaxKernel.Schedule.ofList [(0, 2000), (3300000, 3500)] ∧ SiTax26.normSchedPart26.tax TaxKernel.Rule.unitHalfUp 3300000 = 660000 ∧ SiTax26.normSchedPart26.tax TaxKernel.Rule.unitHalfUp 4300000 = 1010000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zpiz2_npb27_20261211.txt (sha256 0cf1ac581b4840a5, offset 220436), in force: ZPIZ-2 NPB 27 (PISRS ZAKO6280), 145. člen (2), in force 2026: "Za zavarovance iz 15. člena tega zakona se tako ugotovljeni dobiček za določitev zavarovalne osnove iz prejšnjega odstavka zniža za 25 %.". Reviewed. -/
theorem anchor_SiTax26_actualMonthlyProfit_145 : SiTax26.actualMonthlyProfit { se := 1200000 } = 75000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zdoh2_npb36_20261211.txt (sha256 378ac80662349f1c, offset 216655), in force: ZDoh-2 NPB 36 (PISRS ZAKO4697, consolidated to Ur. l. RS 40/25 - ZINR), in force 2026; čl. 115 (2)-(3): "(2) Za vzdrževanega družinskega člana zavezanca se šteje tudi otrok do 18. leta starosti. (3) Za vzdrževanega družinskega člana zavezanca se šteje tudi otrok do 26 leta starosti, če: - neprekinjeno ali s prekinitvijo do enega leta nadaljuje šolanje na srednji, višji ali visoki stopnji". Reviewed. -/
theorem anchor_SiTax26_taxChildren_115 : SiTax26.taxChildren { id := "a", children := [{ age := 17 }, { age := 18 }] } = 1 ∧ SiTax26.taxChildren { id := "a", children := [{ age := 25 }, { age := 26 }], raw := Lean.Json.mkObj [("siChildrenInSchool", Lean.Json.bool true)] } = 1 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zdoh2_npb36_20261211.txt (sha256 378ac80662349f1c, offset 105043), in force: ZDoh-2 NPB 36 (PISRS ZAKO4697, consolidated to Ur. l. RS 40/25 - ZINR), in force 2026; čl. 59 (1), used for 2026 via ZPZR 6. člen (3): "59. člen (normirani odhodki) Opomba: Spremenjeni 59. člen se uporablja za davčna leta, ki se začnejo od vključno 1. januarja 2025. (1) Pri ugotavljanju davčne osnove zavezanca iz tretjega in četrtega odstavka 48. člena tega zakona se upoštevajo normirani odhodki, če je bil zavezanec v davčnem letu, za katero se ugotavlja davčna osnova, v skladu z zakonom, ki ureja pokojninsko in invalidsko zavarov" -- text 60000 x 100 = 6000000. Reviewed. -/
theorem anchor_SiTax26_normFullCap : SiTax26.normFullCap = 6000000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zdoh2_npb36_20261211.txt (sha256 378ac80662349f1c, offset 105043), in force: ZDoh-2 NPB 36 (PISRS ZAKO4697, consolidated to Ur. l. RS 40/25 - ZINR), in force 2026; čl. 59 (2): "59. člen (normirani odhodki) Opomba: Spremenjeni 59. člen se uporablja za davčna leta, ki se začnejo od vključno 1. januarja 2025. (1) Pri ugotavljanju davčne osnove zavezanca iz tretjega in četrtega odstavka 48. člena tega zakona se upoštevajo normirani odhodki, če je bil zavezanec v davčnem letu, za katero se ugotavlja davčna osnova, v skladu z zakonom, ki ureja pokojninsko in invalidsko zavarov" -- text 12500 x 100 = 1250000. Reviewed. -/
theorem anchor_SiTax26_normPartCap1 : SiTax26.normPartCap1 = 1250000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zdoh2_npb36_20261211.txt (sha256 378ac80662349f1c, offset 105043), in force: ZDoh-2 NPB 36 (PISRS ZAKO4697, consolidated to Ur. l. RS 40/25 - ZINR), in force 2026; čl. 59 (2): "59. člen (normirani odhodki) Opomba: Spremenjeni 59. člen se uporablja za davčna leta, ki se začnejo od vključno 1. januarja 2025. (1) Pri ugotavljanju davčne osnove zavezanca iz tretjega in četrtega odstavka 48. člena tega zakona se upoštevajo normirani odhodki, če je bil zavezanec v davčnem letu, za katero se ugotavlja davčna osnova, v skladu z zakonom, ki ureja pokojninsko in invalidsko zavarov" -- text 30000 x 100 = 3000000. Reviewed. -/
theorem anchor_SiTax26_normPartCap2 : SiTax26.normPartCap2 = 3000000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zdoh2_npb36_20261211.txt (sha256 378ac80662349f1c, offset 258953), in force: ZDoh-2 NPB 36 (PISRS ZAKO4697, consolidated to Ur. l. RS 40/25 - ZINR), in force 2026; čl. 135.č: "135.č člen (stopnja dohodnine od dohodka iz oddajanja premoženja v najem) Od dohodka iz oddajanja premoženja v najem se dohodnina izračuna in plača od davčne osnove, ugotovljene v skladu z določbami III.5.1. poglavja tega zakona, po stopnji 25 % in se šteje kot dokončni davek." -- text 25 x 100 = 2500. Reviewed. -/
theorem anchor_SiTax26_rentRate : SiTax26.rentRate = 2500 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zdoh2_npb36_20261211.txt (sha256 378ac80662349f1c, offset 142417), in force: ZDoh-2 NPB 36 (PISRS ZAKO4697, consolidated to Ur. l. RS 40/25 - ZINR), in force 2026; čl. 77 (1): "77. člen (davčna osnova) (1) Davčna osnova je dohodek iz oddajanja premoženja v najem, zmanjšan za normirane stroške v višini 10% od dohodka, doseženega z oddajanjem premoženja v najem." -- text 10 x 100 = 1000. Reviewed. -/
theorem anchor_SiTax26_rentCostPct : SiTax26.rentCostPct = 1000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zdoh2_npb36_20261211.txt (sha256 378ac80662349f1c, offset 250490), in force: ZDoh-2 NPB 36 (PISRS ZAKO4697, consolidated to Ur. l. RS 40/25 - ZINR), in force 2026; čl. 132 (1): "132. člen (stopnja dohodnine od dohodka iz kapitala) (1) Od dohodka iz kapitala iz 1. do 3. točke prvega odstavka 80. člena tega zakona se dohodnina izračuna in plača od davčne osnove, ugotovljene v skladu z določbami poglavij III.6.1 do III.6.3 tega zakona, po 25 % stopnji in se šteje kot dokončni davek. (2) Ne glede na prvi odstavek tega člena, se stopnja dohodnine od dobička iz kapitala znižuje" -- text 25 x 100 = 2500. Reviewed. -/
theorem anchor_SiTax26_capitalRate : SiTax26.capitalRate = 2500 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zdoh2_npb36_20261211.txt (sha256 378ac80662349f1c, offset 251889), in force: ZDoh-2 NPB 36 (PISRS ZAKO4697, consolidated to Ur. l. RS 40/25 - ZINR), in force 2026; čl. 133 (bonds issued 2024-2026): "se zmanjša za 1.000 eurov. 134. člen" -- text 1000 x 100 = 100000. Reviewed. -/
theorem anchor_SiTax26_interestExempt : SiTax26.interestExempt = 100000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zdoh2_npb36_20261211.txt (sha256 378ac80662349f1c, offset 250797), in force: ZDoh-2 NPB 36 (PISRS ZAKO4697, consolidated to Ur. l. RS 40/25 - ZINR), in force 2026; čl. 132 (1)-(2) (months: 60 = five years): "(2) Ne glede na prvi odstavek tega člena, se stopnja dohodnine od dobička iz kapitala znižuje vsakih pet let imetništva kapitala in znaša po dopolnjenih: 1. petih letih imetništva kapitala: 20%, 2. desetih letih imetništva kapitala: 15%.". Reviewed. -/
theorem anchor_SiGlobal_Capital_p6cgSecRate_132 : SiGlobal.Capital.p6cgSecRate 0 = 2500 ∧ SiGlobal.Capital.p6cgSecRate 59 = 2500 ∧ SiGlobal.Capital.p6cgSecRate 60 = 2000 ∧ SiGlobal.Capital.p6cgSecRate 119 = 2000 ∧ SiGlobal.Capital.p6cgSecRate 120 = 1500 ∧ SiGlobal.Capital.p6cgSecRate 179 = 1500 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zdoh2_npb36_20261211.txt (sha256 378ac80662349f1c, offset 161941), in force: ZDoh-2 NPB 36 (PISRS ZAKO4697, consolidated to Ur. l. RS 40/25 - ZINR), in force 2026; čl. 96 (1) (180 months): "96. člen (oprostitev) (1) Dohodnine se ne plača od dobička iz kapitala, doseženega pri odsvojitvi kapitala po 15 letih imetništva.". Reviewed. -/
theorem anchor_SiGlobal_Capital_p6cgSecRate_96 : SiGlobal.Capital.p6cgSecRate 180 = 0 ∧ SiGlobal.Capital.p6cgSecRate 400 = 0 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zdoh2_npb36_20261211.txt (sha256 378ac80662349f1c, offset 250797), in force: ZDoh-2 NPB 36 (PISRS ZAKO4697, consolidated to Ur. l. RS 40/25 - ZINR), in force 2026; čl. 132 (1)-(2) (months: 60 = five years): "(2) Ne glede na prvi odstavek tega člena, se stopnja dohodnine od dobička iz kapitala znižuje vsakih pet let imetništva kapitala in znaša po dopolnjenih: 1. petih letih imetništva kapitala: 20%, 2. desetih letih imetništva kapitala: 15%.". Reviewed. -/
theorem anchor_SiGlobal_Capital_p6cgReRate_132 : SiGlobal.Capital.p6cgReRate 0 = 2500 ∧ SiGlobal.Capital.p6cgReRate 59 = 2500 ∧ SiGlobal.Capital.p6cgReRate 60 = 2000 ∧ SiGlobal.Capital.p6cgReRate 119 = 2000 ∧ SiGlobal.Capital.p6cgReRate 120 = 1500 ∧ SiGlobal.Capital.p6cgReRate 179 = 1500 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zdoh2_npb36_20261211.txt (sha256 378ac80662349f1c, offset 161941), in force: ZDoh-2 NPB 36 (PISRS ZAKO4697, consolidated to Ur. l. RS 40/25 - ZINR), in force 2026; čl. 96 (1) (180 months): "96. člen (oprostitev) (1) Dohodnine se ne plača od dobička iz kapitala, doseženega pri odsvojitvi kapitala po 15 letih imetništva.". Reviewed. -/
theorem anchor_SiGlobal_Capital_p6cgReRate_96 : SiGlobal.Capital.p6cgReRate 180 = 0 ∧ SiGlobal.Capital.p6cgReRate 400 = 0 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zddv1_npb20_20261211.txt (sha256 aa610d29805a4444, offset 69271), in force: ZDDV-1 NPB 20 (PISRS ZAKO4701), in force 2026; 41. člen (1)-(2): "41. člen (stopnja DDV) (1) DDV se obračunava in plačuje po splošni stopnji 22% od davčne osnove in je enaka za dobavo blaga in storitev. (2) Ne glede na prvi odstavek tega člena, se DDV obračunava in plačuje po nižji stopnji 9,5 % od davčne osnove za dobave blaga in storitev iz Priloge I in po posebni nižji stopnji 5 % od davčne osnove". Reviewed. -/
theorem anchor_SiGlobal_Consumption_vat_rates : SiGlobal.Consumption.vat.standard = 2200 ∧ SiGlobal.Consumption.vat.reduced = 950 ∧ SiGlobal.Consumption.vat.superReduced = 500 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zddv1_npb20_20261211.txt (sha256 aa610d29805a4444, offset 162600), in force: ZDDV-1 NPB 20 (PISRS ZAKO4701), in force 2026; 94. člen (small-business threshold): "ne bo presegel zneska 60.000 eurov letnega prometa na ozemlju Slovenije". Reviewed. -/
theorem anchor_SiGlobal_Consumption_vat_threshold : SiGlobal.Consumption.vat.threshold = 60000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zorzfs_ul131_2023_wb.txt (sha256 ebf5907f822677cd, offset 65345), in force: ZORZFS (Uradni list RS 131/2023, uradni-list.si via an archived copy) 64. člen (1): 22 % for 2024-2028 notwithstanding ZDDPO-2 60. člen: "Ne glede na 60. člen ZDDPO-2 se davek plačuje po stopnji 22 odstotkov od davčne osnove za leta 2024, 2025, 2026, 2027 in 2028.". Reviewed. -/
theorem anchor_SiGlobal_Corporate_cit_2025 : SiGlobal.Corporate.cit.sched = TaxKernel.Schedule.flat (22 * 100) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zddpo2_cl070_slovenia-law_02d3f8f5b693.md (sha256 5656ca9baa2a411d, offset 78), in force: ZDDPO-2 70. člen (1) (PIS register NPB 23, in force from 21.11.2025): 15 % withholding on Slovene-source dividends (1.), interest (2.) and royalties (3.): "(1) Davek se izračuna, odtegne in plača po stopnji 15% od dohodkov rezidentov in nerezidentov". Reviewed. -/
theorem anchor_SiGlobal_Corporate_p6wht_2025 : (SiGlobal.Corporate.p6wht.rules.map (·.rateBp)) = [15 * 100, 15 * 100, 15 * 100] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zpsv_npb14_pisrs.txt (sha256 3c8347f3b7a41bfd, offset 9938), in force: ZPSV NPB 14 (PISRS; rates unchanged in 2025) 8. člen: employer pension and invalidity 8,85 %: "Prispevek za pokojninsko in invalidsko zavarovanje plačujejo: - zavarovanci po stopnji 15,50% - delodajalci po stopnji 8,85%". Reviewed. -/
theorem anchor_SiGlobal_Social_c0_2025 : SiGlobal.Social.c0.sched = TaxKernel.Schedule.flat 885 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zpsv_npb14_pisrs.txt (sha256 3c8347f3b7a41bfd, offset 10778), in force: ZPSV NPB 14 (PISRS; rates unchanged in 2025) 11. člen 1.: employer health 6,56 %: "delodajalci za zavarovance iz 1., 2., in 3. točke prvega odstavka 15. člena in zavarovanci iz 4., 5., 6. in 8. točke prvega odstavka 15. člena ZZZ po stopnji 6,56%". Reviewed. -/
theorem anchor_SiGlobal_Social_c1_2025 : SiGlobal.Social.c1.sched = TaxKernel.Schedule.flat 656 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zpsv_npb14_pisrs.txt (sha256 3c8347f3b7a41bfd, offset 12051), in force: ZPSV NPB 14 (PISRS; rates unchanged in 2025) 12. člen 1.: injury at work 0,53 % (employer): "Prispevke za zavarovanje za primer poškodbe pri delu in poklicne bolezni plačujejo: 1. za vse pravice - delodajalci za zavarovance iz 1., 2., 3. točke prvega odstavka 15. člena, zavarovanci iz 5., 6., 8. točke prvega odstavka 15. člena ter zavarovanci iz 7. točke prvega odstavka 15. člena ZZZ, ki so pokojninsko in invalidsko zavarovani, po stopnji, 0,53%". Reviewed. -/
theorem anchor_SiGlobal_Social_c2_2025 : SiGlobal.Social.c2.sched = TaxKernel.Schedule.flat 53 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zpsv_npb14_pisrs.txt (sha256 3c8347f3b7a41bfd, offset 12833), in force: ZPSV NPB 14 (PISRS; rates unchanged in 2025) 13. člen: parental protection 0,10 % (employer): "po stopnji 0,10% - delodajalci po stopnji 0,10%". Reviewed. -/
theorem anchor_SiGlobal_Social_c3_2025 : SiGlobal.Social.c3.sched = TaxKernel.Schedule.flat 10 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zpsv_npb14_pisrs.txt (sha256 3c8347f3b7a41bfd, offset 12976), in force: ZPSV NPB 14 (PISRS; rates unchanged in 2025) 14. člen: employment 0,06 % (employer): "Prispevek za zaposlovanje plačujejo: - zavarovanci po stopnji 0,14% - delodajalci po stopnji 0,06%". Reviewed. -/
theorem anchor_SiGlobal_Social_c4_2025 : SiGlobal.Social.c4.sched = TaxKernel.Schedule.flat 6 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zdosk1_npb2_pisrs.txt (sha256 d6668622eb45a38c, offset 91626), in force: ZDOsk-1 (NPB 2) 56. člen (1): 1 % (employer share); 137. člen: collected from 1.7.2025, so 6/12 of 1 % of the year's pay in 2025: "Zavezanec za plačilo prispevka za DO plačuje prispevek za obvezno zavarovanje za DO po stopnji 1 odstotek". Reviewed. -/
theorem anchor_SiGlobal_Social_c5_2025 : SiGlobal.Social.c5.sched = TaxKernel.Schedule.flat (100 * 6 / 12) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zpiz2_npb27_20261211.txt (sha256 0cf1ac581b4840a5, offset 220436), in force: ZPIZ-2 145. člen (2), NPB 27 (consolidated to ZPIZ-2O, Ur. l. RS 90/25; the sentence unchanged since ZPIZ-2 96/12, applied from 2014, 25 % from 2016 per 410. člen (3)); same rule in Pravilnik o določanju zavarovalne osnove (PISRS PRAV11769 NPB 3, in use from 1.1.2018, in force 2025 and 2026) 2. člen (2), law/prav11769_npb3_20261212.txt; 3. člen (2): flat-rate profit = revenue less normirani odhodki; for 2026: "Za zavarovance iz 15. člena tega zakona se tako ugotovljeni dobiček za določitev zavarovalne osnove iz prejšnjega odstavka zniža za 25 %.". Reviewed.Q3. -/
theorem anchor_SiTax26_seProfitReduction_2026 : SiTax26.seProfitReduction = 25 * 100 := by decide
