import SeGlobal.Corporate
import SeGlobal.Y2026.Pit.Grundavdrag
import SeGlobal.Y2026.Pit.Params
import SeGlobal.Y2026.Pit.Reductions
import SeGlobal.Y2026.PitLine
import SeGlobal.Y2026.Social

/-!
# SeGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/il_1999-1229_riksdagen_20261127.txt (sha256 dd85eed0d800eb94, offset 840616), in force: Inkomstskattelag (1999:1229), riksdagen.se consolidated text fetched 2026-11-27 (in force for inkomstår 2026); 63 kap. 3 § (values in kr x 10^7 at pbb 59 200): "3 § För dem som är obegränsat skattskyldiga under hela beskattningsåret eller begränsat skattskyldiga uppgår grundavdraget till följande belopp. Fastställd förvärvsinkomst Grundavdrag överstiger inte 0,99 prisbasbelopp 0,423 prisbasbelopp överstiger 0,99 men inte 2,72 prisbasbelopp 0,423 prisbasbelopp ökat med 20 procent av det belopp med vilket den fastställda förvärvsinkomsten överstiger 0,99 pr". Reviewed. -/
theorem anchor_SETax26_baseN : SETax26.baseN 59200 50000 = 250416000000 ∧ SETax26.baseN 59200 100000 = 333200000000 ∧ SETax26.baseN 59200 170000 = 455840000000 ∧ SETax26.baseN 59200 300000 = 339952000000 ∧ SETax26.baseN 59200 500000 = 173456000000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/il_1999-1229_riksdagen_20261127.txt (sha256 dd85eed0d800eb94, offset 841371), in force: Inkomstskattelag (1999:1229), riksdagen.se consolidated text fetched 2026-11-27 (in force for inkomstår 2026); 63 kap. 3 a § (version to 2026-12-31, 66 years), rows up to 3,24 pbb (the 2026 path uses extraN only there): "För dem som vid beskattningsårets ingång har fyllt 66 år är grundavdraget beloppet enligt 3 § med tillägg av följande särskilda belopp. Fastställd förvärvsinkomst Särskilt belopp överstiger inte 0,91 prisbasbelopp 0,687 prisbasbelopp överstiger 0,91 men inte 1,11 prisbasbelopp 0,885 prisbasbelopp minskat med 20 procent av den fastställda förvärvsinkomsten överstiger 1,11 men inte 1,965 prisbasbelo". Reviewed. -/
theorem anchor_SETax26_extraN : SETax26.extraN 59200 50000 = 406704000000 ∧ SETax26.extraN 59200 60000 = 403920000000 ∧ SETax26.extraN 59200 100000 = 412200000000 ∧ SETax26.extraN 59200 150000 = 489486000000 ∧ SETax26.extraN 59200 170000 = 545826000000 ∧ SETax26.extraN 59200 190000 = 630694000000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/il_1999-1229_riksdagen_20261127.txt (sha256 dd85eed0d800eb94, offset 842231), in force: Inkomstskattelag (1999:1229), riksdagen.se consolidated text fetched 2026-11-27 (in force for inkomstår 2026); 63 kap. 3 a § as amended by Lag (2025:1376), rows above 3,24 pbb: "överstiger 3,24 men inte 5,00 prisbasbelopp 35,6 procent av den fastställda förvärvsinkomsten minskat med 0,073 prisbasbelopp överstiger 5,00 men inte 7,88 prisbasbelopp 0,017 prisbasbelopp ökat med 33,8 procent av den fastställda förvärvsinkomsten överstiger 7,88 men inte 8,08 prisbasbelopp 0,703 prisbasbelopp ökat med 25,1 procent av den fastställda förvärvsinkomsten överstiger 8,08 men inte 11,". Reviewed. -/
theorem anchor_SETax26_extraN2026 : SETax26.extraN2026 59200 250000 = 846784000000 ∧ SETax26.extraN2026 59200 400000 = 1362064000000 ∧ SETax26.extraN2026 59200 470000 = 1595876000000 ∧ SETax26.extraN2026 59200 600000 = 1617344000000 ∧ SETax26.extraN2026 59200 700000 = 1373392000000 ∧ SETax26.extraN2026 59200 800000 = 1001072000000 ∧ SETax26.extraN2026 59200 100000 = 412200000000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/il_1999-1229_riksdagen_20261127.txt (sha256 dd85eed0d800eb94, offset 871680), in force: Inkomstskattelag (1999:1229), riksdagen.se consolidated text fetched 2026-11-27 (in force for inkomstår 2026); 67 kap. 7 § (the base before the grundavdrag and the kommunal rate), rows up to 3,24 pbb (the 2026 path uses jsaBaseN only there): "summan av 0,91 prisbasbelopp och 38,74 procent av arbetsinkomsterna mellan 0,91 och 3,24 prisbasbelopp". Reviewed. -/
theorem anchor_SETax26_jsaBaseN : SETax26.jsaBaseN 59200 50000 = 500000000000 ∧ SETax26.jsaBaseN 59200 100000 = 717419872000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/il_1999-1229_riksdagen_20261127.txt (sha256 dd85eed0d800eb94, offset 871947), in force: Inkomstskattelag (1999:1229), riksdagen.se consolidated text fetched 2026-11-27 (in force for inkomstår 2026); 67 kap. 7 § as amended by Lag (2025:1376): "summan av 1,813 prisbasbelopp och 25,1 procent av arbets- inkomsterna mellan 3,24 och 8,08 prisbasbelopp och å andra sidan grundavdraget, multiplicerad med skattesatsen för kommunal inkomstskatt överstiger 8,08 prisbasbelopp skillnaden mellan 3,027 prisbasbelopp och grundavdraget". Reviewed. -/
theorem anchor_SETax26_jsaBaseN2026 : SETax26.jsaBaseN2026 59200 300000 = 1344857920000 ∧ SETax26.jsaBaseN2026 59200 500000 = 1791984000000 ∧ SETax26.jsaBaseN2026 59200 100000 = 717419872000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/il_1999-1229_riksdagen_20261127.txt (sha256 dd85eed0d800eb94, offset 872546), in force: Inkomstskattelag (1999:1229), riksdagen.se consolidated text fetched 2026-11-27 (in force for inkomstår 2026); 67 kap. 8 § (66 years; öretal dropped): "beskattas i Sverige överstiger inte 22 procent av arbetsinkomsterna 1,75 prisbasbelopp överstiger 1,75 men inte summan av 0,2635 prisbasbelopp 5,24 prisbasbelopp och 7 procent av arbetsinkomsterna överstiger 0,6293 prisbasbelopp 5,24 prisbasbelopp Lag (2024:1131).". Reviewed. -/
theorem anchor_SETax26_jsa66 : SETax26.jsa66 { SETax26.p2025 with pbb := 59200 } 50000 = 11000 ∧ SETax26.jsa66 { SETax26.p2025 with pbb := 59200 } 200000 = 29599 ∧ SETax26.jsa66 { SETax26.p2025 with pbb := 59200 } 400000 = 37254 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sfb_2010-110_riksdagen_20261211.txt (sha256 d1eb4c7a0b0d0a9f, offset 111716), in force: Socialförsäkringsbalk (2010:110) 15 kap. 3 §, riksdagen.se consolidated text fetched 2026-12-11: "Allmänt barnbidrag lämnas med 1 250 kronor i månaden för varje barn". Reviewed. -/
theorem anchor_SETax26_barnbidragMonth : SETax26.barnbidragMonth = 1250 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sfb_2010-110_riksdagen_20261211.txt (sha256 d1eb4c7a0b0d0a9f, offset 112618), in force: Socialförsäkringsbalk (2010:110) 15 kap. 8 §, riksdagen.se consolidated text fetched 2026-12-11: "lämnas flerbarnstillägg med 1. 150 kronor i månaden för det andra barnet, 2. 580 kronor i månaden för det tredje barnet, 3. 1 010 kronor i månaden för det fjärde barnet, och 4. 1 250 kronor i månaden för det femte barnet och varje ytterligare barn.". Reviewed. -/
theorem anchor_SETax26_flerbarnstillaggMonth : SETax26.flerbarnstillaggMonth 1 = 0 ∧ SETax26.flerbarnstillaggMonth 2 = 150 ∧ SETax26.flerbarnstillaggMonth 3 = 150 + 580 ∧ SETax26.flerbarnstillaggMonth 4 = 150 + 580 + 1010 ∧ SETax26.flerbarnstillaggMonth 5 = 150 + 580 + 1010 + 1250 ∧ SETax26.flerbarnstillaggMonth 6 = 150 + 580 + 1010 + 1250 * 2 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sal_2000-980_riksdagen_20261211.txt (sha256 5c1b62ace39769ba, offset 21808), in force: Socialavgiftslag (2000:980) 3 kap. 13 § (Lag 2025:1362) and 15 §, riksdagen.se consolidated text fetched 2026-12-11; plus allmän löneavgift 12,62 % (Lag (1994:1920) 3 §, law/alf_1994-1920_riksdagen_20261211.txt); 67 at the start of the year = 68 at its end: ålderspensionsavgift 10,21 % only: "13 § Egenavgifterna är 16,35 procent av avgiftsunderlaget". Reviewed. -/
theorem anchor_SETax26_egenavgiftRate_a : SETax26.egenavgiftRate 40 2026 = 1635 + 1262 ∧ SETax26.egenavgiftRate 68 2026 = 1021 ∧ SETax26.egenavgiftRate 67 2026 = 1635 + 1262 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/alf_1994-1920_riksdagen_20261211.txt (sha256 a9f0e68daa4b7cfc, offset 2305), in force: Lag (1994:1920) om allmän löneavgift 3 § (Lag 2025:1360), riksdagen.se consolidated text fetched 2026-12-11: "3 § Allmän löneavgift tas ut med 12,62 procent av underlaget". Reviewed. -/
theorem anchor_SETax26_egenavgiftRate_b : SETax26.egenavgiftRate 40 2026 - 1635 = 1262 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/apa_1994-1744_riksdagen_20261211.txt (sha256 e3fb1dabc11a9ceb, offset 2773), in force: Lag (1994:1744) om allmän pensionsavgift 4 §, riksdagen.se consolidated text fetched 2026-12-11: "om inkomsterna understiger 42,3 procent av det för året gällande prisbasbeloppet". Reviewed. -/
theorem anchor_SETax26_feeFloor : SETax26.feeFloor { SETax26.p2025 with pbb := 59200 } = (423 * 59200 + 999) / 1000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/apa_1994-1744_riksdagen_20261211.txt (sha256 e3fb1dabc11a9ceb, offset 2359), in force: Lag (1994:1744) 3 §, riksdagen.se consolidated text fetched 2026-12-11: "överstiger 8,07 gånger det för året gällande inkomstbasbeloppet". Reviewed. -/
theorem anchor_SETax26_feeCeiling : SETax26.feeCeiling { SETax26.p2025 with ibb := 83400 } = 807 * 83400 / 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/apa_1994-1744_riksdagen_20261211.txt (sha256 e3fb1dabc11a9ceb, offset 1530), in force: Lag (1994:1744) 2 §, riksdagen.se consolidated text fetched 2026-12-11: "på avgiftsunderlaget för varje år betala allmän pensionsavgift med 7 procent". Reviewed. -/
theorem anchor_SETax26_pensionFee : (SETax26.pensionFee SETax26.p2025).sched = TaxKernel.Schedule.flat (7 * 100) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/il_1999-1229_riksdagen_20261127.txt (sha256 dd85eed0d800eb94, offset 876492), in force: Inkomstskattelag (1999:1229), riksdagen.se consolidated text fetched 2026-11-27 (in force for inkomstår 2026); 67 kap. 10 §: "ska skatten minskas med 30 procent av den del av underskottet som inte överstiger 100 000 kronor och med 21 procent av det återstående underskottet". Reviewed. -/
theorem anchor_SETax26_dual : (SETax26.dual SETax26.p2025).deficit = TaxKernel.Schedule.ofList [(0, 30 * 100), (100000, 21 * 100)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sink_1991-586_riksdagen_20261211.txt (sha256 65582ca1ccf6ea20, offset 10329), in force: Lag (1991:586) om särskild inkomstskatt för utomlands bosatta 7 § (Lag 2025:1355), riksdagen.se consolidated text fetched 2026-12-11: "Särskild inkomstskatt tas ut med 22,5 procent av skattepliktig inkomst.". Reviewed. -/
theorem anchor_SeGlobal_Y2026_sinkRateBp : SeGlobal.Y2026.sinkRateBp = 225 * 10 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sal_2000-980_riksdagen_20261211.txt (sha256 5c1b62ace39769ba, offset 17349), in force: Socialavgiftslag (2000:980) 2 kap. 26 § (Lag 2025:1362), riksdagen.se consolidated text fetched 2026-12-11: "26 § Arbetsgivaravgifterna är 18,80 procent av avgiftsunderlaget". Reviewed. -/
theorem anchor_SeGlobal_Y2026_Social_c0_26 : SeGlobal.Y2026.Social.c0_26.sched = TaxKernel.Schedule.flat (1880) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/alf_1994-1920_riksdagen_20261211.txt (sha256 a9f0e68daa4b7cfc, offset 2305), in force: Lag (1994:1920) om allmän löneavgift 3 § (Lag 2025:1360), riksdagen.se consolidated text fetched 2026-12-11: "3 § Allmän löneavgift tas ut med 12,62 procent av underlaget". Reviewed. -/
theorem anchor_SeGlobal_Y2026_Social_c1_26 : SeGlobal.Y2026.Social.c1_26.sched = TaxKernel.Schedule.flat (1262) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sfs-1970-624.txt (sha256 2045a5042fcfa39d, offset 8433), in force: Kupongskattelag (1970:624) 5 §, riksdagen.se text "Ändrad: t.o.m. SFS 2026:840" (family carried to 2026): "5 § Kupongskatt utgår med trettio procent av utdelningen.". Reviewed. -/
theorem anchor_SeGlobal_Corporate_p8wht : (SeGlobal.Corporate.p8wht.rules.map (·.rateBp)) = [30 * 100] := by decide
