import SeGlobal.Consumption
import SeGlobal.Corporate
import SeGlobal.CxxConcepts
import SeGlobal.Property
import SeGlobal.WeightTax
import SeGlobal.Y2026.Consumption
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
/-- law/sfs-1984-404.txt (sha256 000a73700beeb4c1, offset 5333), in force: 2026: "Stämpelskatten är femton kronor för varje fullt tusental kronor av egendomens värde". Reviewed. -/
-- provenance: statute (Lag (1984:404) om stämpelskatt 8 §: «Stämpelskatten är femton kronor för varje fullt tusental kronor av egendomens värde» -> 15/1000 = 150 bp; the 4,25 % rate for legal-person acquirers is not modelled)
theorem anchor_se_p6stamp : SeGlobal.Property.p6stamp.sched = TaxKernel.Schedule.flat 150 := by decide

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

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ml2023.txt (sha256 f7f7b9b7aeda4527, offset 113743), in force: Mervärdesskattelag (2023:200) as saved from riksdagen.se (wording with Lag 2026:118 / 2026:119; in force 2026): 9 kap. 2 §: "Normalskattesats - 25 procent 2 § /Upphör att gälla U:2028-01-01/ Skatt enligt denna lag tas ut med 25 procent av beskattningsunderlaget". Reviewed. -/
theorem anchor_SeGlobal_Consumption_vat : SeGlobal.Consumption.vat.standard = 25 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ml2023.txt (sha256 f7f7b9b7aeda4527, offset 114083), in force: Mervärdesskattelag (2023:200) as saved from riksdagen.se (wording with Lag 2026:118 / 2026:119; in force 2026): 9 kap. (heading of the 12 % rate, hotels and restaurants; food moved to 9 kap. 19 § 6 % from 1.4.2026, modelled in Y2026): "Reducerad skattesats - 12 procent". Reviewed. -/
theorem anchor_SeGlobal_Consumption_vat_reduced : SeGlobal.Consumption.vat.reduced = 12 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ml2023.txt (sha256 f7f7b9b7aeda4527, offset 115746), in force: Mervärdesskattelag (2023:200) as saved from riksdagen.se (wording with Lag 2026:118 / 2026:119; in force 2026): 9 kap. 8 §: "Reducerad skattesats - 6 procent Persontransporttjänster 8 § Skatt tas ut med 6 procent av beskattningsunderlaget för persontransporttjänster". Reviewed. -/
theorem anchor_SeGlobal_Consumption_vat_super : SeGlobal.Consumption.vat.superReduced = 6 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ml2023.txt (sha256 f7f7b9b7aeda4527, offset 284469), in force: Mervärdesskattelag (2023:200) as saved from riksdagen.se (wording with Lag 2026:118 / 2026:119; in force 2026): 18 kap. 4 § (Lag 2024:942): "vars årsomsättning inom landet 1. inte överstiger 120 000 kronor under kalenderåret". Reviewed. -/
theorem anchor_SeGlobal_Consumption_vat_threshold : SeGlobal.Consumption.vat.threshold = 120000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lsf_1984_1052_3_mirror_20261213.md (sha256 2c0b2e38bf22d085, offset 1377), in force: Lag (1984:1052) om statlig fastighetsskatt 3 § första stycket 1, as amended to Lag (2025:1372), in force 2026. Conditions: category given as input flag sePropertyCategory (modelled as input); kommunal fastighetsavgift caps and new-build exemptions not modelled here.: "d) 0,5 procent av: taxeringsvärdet avseende industrienhet och elproduktionsenhet". Reviewed.B. -/
-- provenance: statute (Lag (1984:1052) 3 § första stycket 1 d): «d) 0,5 procent av: taxeringsvärdet avseende industrienhet och elproduktionsenhet» -> 50 bp
theorem anchor_SeGlobal_Property_statePropertyRateCite_d_o5b : (SeGlobal.Property.statePropertyRateCite 2026 .realEstate "industrialUnit").map (·.1) = some 50 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lsf_1984_1052_3_mirror_20261213.md (sha256 2c0b2e38bf22d085, offset 1156), in force: Lag (1984:1052) om statlig fastighetsskatt 3 § första stycket 1, as amended to Lag (2025:1372), in force 2026. Conditions: category given as input flag sePropertyCategory (modelled as input); kommunal fastighetsavgift caps and new-build exemptions not modelled here.: "c) 1,0 procent av: taxeringsvärdet avseende hyreshusenhet till den del det avser värderingsenhet för lokaler". Reviewed.B. -/
-- provenance: statute (Lag (1984:1052) 3 § första stycket 1 c): «c) 1,0 procent av: taxeringsvärdet avseende hyreshusenhet till den del det avser värderingsenhet för lokaler» -> 100 bp
theorem anchor_SeGlobal_Property_statePropertyRateCite_c_o5b : (SeGlobal.Property.statePropertyRateCite 2026 .realEstate "commercialPremises").map (·.1) = some 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lsf_1984_1052_3_mirror_20261213.md (sha256 2c0b2e38bf22d085, offset 791), in force: Lag (1984:1052) om statlig fastighetsskatt 3 § första stycket 1, as amended to Lag (2025:1372), in force 2026. Conditions: category given as input flag sePropertyCategory (modelled as input); kommunal fastighetsavgift caps and new-build exemptions not modelled here.: "b) 0,4 procent av: taxeringsvärdet avseende hyreshusenhet till den del det avser värderingsenhet för bostäder som är under uppförande". Reviewed.B. -/
-- provenance: statute (Lag (1984:1052) 3 § första stycket 1 b): «b) 0,4 procent av: taxeringsvärdet avseende hyreshusenhet till den del det avser värderingsenhet för bostäder som är under uppförande» -> 40 bp
theorem anchor_SeGlobal_Property_statePropertyRateCite_b_o5b : (SeGlobal.Property.statePropertyRateCite 2026 .land "undevelopedRentalHousingPlot").map (·.1) = some 40 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sfs2025_885_1_gl_b9_20261212.md (sha256 162eb0c1464b1177, offset 154), in force: Förordning (2025:885) 1 § 1 (omräknade belopp, Lag (2022:155) om tobaksskatt 2 kap. 2 §), in force 2026-01-01. Conditions: per-stick amount modelled; the 1 procent of detaljhandelspriset part modelled in cigaretteDue2026; other tobacco products not modelled (grade C).: "Skatt på cigaretter tas ut med 2 kronor och 8 öre per styck". Reviewed.B. -/
-- provenance: statute (Förordning (2025:885) 1 § 1: «Skatt på cigaretter tas ut med 2 kronor och 8 öre per styck» -> 2,08 kr = 104/50 kr per stick)
theorem anchor_SeGlobal_Y2026_Consumption_excise26_o5b : (SeGlobal.Y2026.Consumption.excise26.rates.filter (·.good == .cigarettes)).map (fun r => (r.perUnitNum, r.perUnitDen)) = [(104, 50)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lse_1994_1776_k2_1_mirror_20261213.md (sha256 a3b4f5143f8c91fd, offset 474), in force: Lag (1994:1776) om skatt på energi 2 kap. 1 § as amended by Lag (2026:1226), the version in force 1.10.-30.11.2026 (mirror text ends Lag (2026:1226)). Anchors the Oct-Nov rows: petrol miljöklass 1 2 kr 39 öre/l = 2390 kr/m3, diesel miljöklass 1 1 561 kr/m3. Other periods' rows not anchored by this text. Conditions: miljöklass 1 only modelled; other classes not modelled.: "motorbensin 1 kr 52 öre 87 öre 2 kr 39 öre". Reviewed.B. -/
-- provenance: statute (LSE 2 kap. 1 § (Lag 2026:1226): «motorbensin 1 kr 52 öre 87 öre 2 kr 39 öre» per liter -> 2390 kr/m3; «miljöklass 1 1 150 kr 411 kr 1 561 kr» per m3 -> 1561)
theorem anchor_SeGlobal_Y2026_Consumption_fuelRules26_o5b : (SeGlobal.Y2026.Consumption.fuelRules26[3]?.map (·.perUnitNum), SeGlobal.Y2026.Consumption.fuelRules26[8]?.map (·.perUnitNum)) = (some 2390, some 1561) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lse_1994_1776_k2_1_mirror_20261213.md (sha256 a3b4f5143f8c91fd, offset 1071), in force: Lag (1994:1776) om skatt på energi 2 kap. 1 § första stycket 3 a (version Lag 2026:1226, in force 1.10.2026). Marked heating oil 318 + 3 642 = 3 960 kr per m3. Conditions: marked oil only modelled.: "318 kr 3 642 kr 3 960kr". Reviewed.B. -/
-- provenance: statute (LSE 2 kap. 1 § 3 a: «318 kr 3 642 kr 3 960kr» per m3)
theorem anchor_SeGlobal_Y2026_Consumption_heatingRules26_o5b : SeGlobal.Y2026.Consumption.heatingRules26.map (fun r => (r.perUnitNum, r.perUnitDen)) = [(3960, 1000), (3960, 1000)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sfs2026_100_2_mirror_20261213.md (sha256 77022ffdf60fe733, offset 100), in force: Lag (2026:100) 2 §, in force 2026-04-01 (övergångsbestämmelser 1, law/sfs2026_100_overgang_mirror_20261213.md). Arithmetic: SAL 2 kap. 26 § 18,80 % = ålderspensionsavgift 10,21 % + others 8,59 %; half 4,295 -> 4,29 (two decimals, rest dropped) -> 14,50 % = 1450 bp; löneavgift 12,62 % / 2 = 6,31 % = 631 bp. Conditions: age 18-22 at year start modelled; cap 25 000 kr per month modelled; April start modelled (first three months ordinary).: "hela ålderspensionsavgiften men bara hälften av de övriga arbetsgivaravgifterna och den allmänna löneavgiften betalas". Reviewed.B. -/
-- provenance: statute (Lag (2026:100) 2 §: full ålderspensionsavgift 10,21 + half of 8,59 = 4,29 -> 14,50 %; half of 12,62 = 6,31 %; «högst 25 000 kronor per kalendermånad»)
theorem anchor_SeGlobal_Y2026_Social_youthContribs26_o5b : SeGlobal.Y2026.Social.youthContribs26.map (·.2.2.1) = [1450, 631] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/vtsl_2006_228_riksdagen_20261213.txt (sha256 1abe0c1d3394553e, offset 5987), in force: Lag (2006:228) med särskilda bestämmelser om fordonsskatt, bilaga A, ändrad t.o.m. SFS 2014:1503 (riksdagen.se consolidated text, in force 2026). Conditions: personbil klass I, fordonsår <= 2005 and not miljöklass 2005/El/Hybrid (3 § 1, modelled via regTo 2005 and euroClass <= 3); veteran exemption 4 § (common family); skattevikt to 3000 kg modelled, above not modelled. Amounts kept in öre (x100) in the table.: "dieselolja 0- 900 913 0 901- 1 129 214". Reviewed.B. -/
-- provenance: statute (Lag (2006:228) bilaga A: «dieselolja 0- 900 913 0 901- 1 129 214»: 913 kr to 900 kg; 1129 kr at 901 kg plus 214 kr per full 100 kg above 901 kg; table in öre)
theorem anchor_SeGlobal_WeightTax_petrolAmounts_o5b : SeGlobal.WeightTax.petrolAmounts.bands = (0, 913 * 100) :: ((List.range 21).map (fun (k : Nat) => ((901 : Int) + 100 * (k : Int), (1129 + 214 * (k : Int)) * 100))) ++ [(3001, 0)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/vtsl_2006_228_riksdagen_20261213.txt (sha256 1abe0c1d3394553e, offset 6068), in force: Lag (2006:228) med särskilda bestämmelser om fordonsskatt, bilaga A, ändrad t.o.m. SFS 2014:1503 (riksdagen.se consolidated text, in force 2026). Conditions: personbil klass I, fordonsår <= 2005 and not miljöklass 2005/El/Hybrid (3 § 1, modelled via regTo 2005 and euroClass <= 3); veteran exemption 4 § (common family); skattevikt to 3000 kg modelled, above not modelled. Amounts kept in öre (x100) in the table.: "dieselolja 0- 900 2 298 0 901- 2 863 564". Reviewed.B. -/
-- provenance: statute (Lag (2006:228) bilaga A: «dieselolja 0- 900 2 298 0 901- 2 863 564»: 2298 kr to 900 kg; 2863 kr at 901 kg plus 564 kr per full 100 kg above 901 kg; table in öre)
theorem anchor_SeGlobal_WeightTax_dieselAmounts_o5b : SeGlobal.WeightTax.dieselAmounts.bands = (0, 2298 * 100) :: ((List.range 21).map (fun (k : Nat) => ((901 : Int) + 100 * (k : Int), (2863 + 564 * (k : Int)) * 100))) ++ [(3001, 0)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/skv_belopp_procent_2026_20261213.txt (sha256 c39492bc7604b5e9, offset 19444), in force: Skatteverket, Belopp och procent 2026 (fetched 2026-12-13): prisbasbelopp for inkomstår 2026 (fixed by förordning under SFB 2 kap. 7 §). Conditions: year key "2026" modelled; other years fall to 58 800 (2025) not checked here.: "Prisbasbeloppet inkomstår 2026: 59 200 kronor". Reviewed.B. -/
-- provenance: statute (Skatteverket Belopp och procent 2026: «Prisbasbeloppet inkomstår 2026: 59 200 kronor»)
theorem anchor_SeGlobal_CxxConcepts_pbb_o5b : SeGlobal.CxxConcepts.pbb "2026" = 59200 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/skv_belopp_procent_2026_20261213.txt (sha256 c39492bc7604b5e9, offset 13223), in force: Skatteverket, Belopp och procent 2026 (fetched 2026-12-13): average municipal rate (kommunal + regional, SCB) 2026, used where no kommun is given. Conditions: applies as default when no kommun input; actual kommun rate is a municipal decision (not modelled per kommun). 32,38 % = 3238 bp.: "genomsnittliga kommunala skattesatsen för 2026 är 32,38 procent". Reviewed.B. -/
-- provenance: statute (Skatteverket Belopp och procent 2026: «genomsnittliga kommunala skattesatsen för 2026 är 32,38 procent» = 3238 bp)
theorem anchor_SeGlobal_Y2026_avgKommunBp_o5b : SeGlobal.Y2026.avgKommunBp = 3238 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/skv_belopp_procent_2026_20261213.txt (sha256 c39492bc7604b5e9, offset 27195), in force: Skatteverket, Belopp och procent 2026 (fetched 2026-12-13), inkomstår 2026. Conditions: skiktgräns applies to beskattningsbar förvärvsinkomst (IL 65 kap. 5 §, modelled as the 20 % state tax threshold); ibb used for public service cap and pension fee (modelled). Kommun rate 30,55 % Stockholm not anchored here (municipal decision).: "Skiktgränsen för 2026 är 643 000 kronor". Reviewed.B. -/
-- provenance: statute (Skatteverket Belopp och procent 2026: «Skiktgränsen för 2026 är 643 000 kronor»; «Inkomstbasbeloppet för år 2026 har fastställts till 83 400 kronor»)
theorem anchor_SETax26_yearParams_o5b : (SETax26.yearParams SETax26.p2025 2026).skiktgrans = 643000 ∧ (SETax26.yearParams SETax26.p2025 2026).ibb = 83400 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/alkoholskatt_2022_156_k2_mirror_20261213.md (sha256 32b4e15b1d6460a8, offset 808), in force: Lag (2022:156) om alkoholskatt 2 kap. 2 § («2,28 kronor för varje volymprocent alkohol»), 3 § (8,5-15 % vol: 29,58 kr/l), 6 § («526,97 kronor per liter ren alkohol»), wording Lag (2022:1793), act amended to Lag (2026:738), in force 2026 (the 2026 excise26 reuses these rates). Conditions: beer > 2,8 % vol modelled as per litre pure alcohol (2,28 kr/l/%vol = 228 kr per l pure alcohol); wine only the 8,5-15 % band modelled (other bands not modelled); spirits per l pure alcohol modelled. Cigarette row is the 2025 rate (y2025; 2026 cigarettes anchored in excise26).: "överstiger 8,5 men inte 15 volymprocent med 29,58 kronor". Reviewed.B. -/
-- provenance: statute (Lag (2022:156) 2 kap. 2 § 2,28 kr per litre and % vol = 228 kr per l pure alcohol; 3 § «överstiger 8,5 men inte 15 volymprocent med 29,58 kronor» = 1479/50; 6 § «526,97 kronor per liter ren alkohol» = 52697/100)
theorem anchor_SeGlobal_Consumption_excise_o5b : (SeGlobal.Consumption.excise.rates.map fun r => (r.perUnitNum, r.perUnitDen)).drop 1 = [(228, 1), (1479, 50), (52697, 100)] := by decide
