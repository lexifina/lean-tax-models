import NoGlobal.Consumption
import NoGlobal.Corporate
import NoGlobal.Other
import NoGlobal.Property
import NoGlobal.Social
import NoGlobal.Y2026.Consumption
import NoGlobal.Y2026.Engangs
import NoGlobal.Y2026.Pit.Household
import NoGlobal.Y2026.Pit.Person
import NoGlobal.Y2026.Pit.Years
import NoGlobal.Y2026.PitLine
import NoGlobal.Y2026.Vehicles
import NoGlobal.Y2026.Wealth

/-!
# NoGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/stv_tfa2026_20261211.txt (sha256 241561eb05b60681, offset 2005), in force: 2026: "§ 2. Avgift skal betales med følgende beløp (kr) per døgn: Avgiftsgrupper Trafikkforsikringsavtale som tegnes eller har hovedforfall, og gebyr som er mottatt før 1. mars 2025 fra 1. mars 2025 t.o.m. februar 2026 fra 1. mars 2026 eller senere Avgiftsgruppe a personbiler, varebiler, campingbiler, busser, kombinerte biler, lastebiler, samt trekkbiler med tillatt totalvekt fra og med 3 500 kg 7,60 6,3". Reviewed. -/
-- provenance: statute (Stortingsvedtak om avgift på trafikkforsikringer for 2026 (FOR-2025-12-18-2756) § 2, column «fra 1. mars 2025 t.o.m. februar 2026»: e «0,38», f «8,96», a «6,38», d «5,39» kr per døgn -> øre x 365; the column «fra 1. mars 2026 eller senere» (0,39 / 9,16 / 6,52 / 5,51) is not modelled)
theorem anchor_no_tfa26 : NoGlobal.Y2026.Vehicles.tfa26.map (·.fixed) = [38*365, 896*365, 638*365, 539*365] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/stv_tfa2026_20261211.txt (sha256 241561eb05b60681, offset 2005), in force: 2026: "§ 2. Avgift skal betales med følgende beløp (kr) per døgn: Avgiftsgrupper Trafikkforsikringsavtale som tegnes eller har hovedforfall, og gebyr som er mottatt før 1. mars 2025 fra 1. mars 2025 t.o.m. februar 2026 fra 1. mars 2026 eller senere Avgiftsgruppe a personbiler, varebiler, campingbiler, busser, kombinerte biler, lastebiler, samt trekkbiler med tillatt totalvekt fra og med 3 500 kg 7,60 6,3". Reviewed. -/
-- provenance: statute (Stortingsvedtak om avgift på trafikkforsikringer for 2026 (FOR-2025-12-18-2756) § 2, column «før 1. mars 2025» (contracts still on that hovedforfall): e «0,37», f «8,70», a «7,60», d «5,23» kr per døgn -> øre x 365)
theorem anchor_no_p11noTfa : NoGlobal.Other.p11noTfa.map (·.fixed) = [37*365, 870*365, 760*365, 523*365] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/stv_skatt2026_20261211.txt (sha256 1936d1a094f2e9be, offset 6589), in force: Stortingets skattevedtak 2026 (FOR-2025-12-18-2747, as amended by FOR-2026-06-19-1243), Lovdata, § 3-1: "trinnskatt til staten med - 1,7 pst. for den delen av inntekten som overstiger 226 100 kroner, - 4,0 pst. for den delen av inntekten som overstiger 318 300 kroner, - 13,7 pst. for den delen av inntekten som overstiger 725 050 kroner, - 16,8 pst. for den delen av inntekten som overstiger 980 100 kroner, og - 17,8 pst. for den delen av inntekten som overstiger 1 467 200 kroner". Reviewed. -/
theorem anchor_NOTax26_yp2026_trinn : NOTax26.yp2026.trinn = TaxKernel.Schedule.ofList [(0, 0), (226100, 170), (318300, 400), (725050, 1370), (980100, 1680), (1467200, 1780)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/stv_skatt2026_20261211.txt (sha256 1936d1a094f2e9be, offset 7797), in force: Stortingets skattevedtak 2026 (FOR-2025-12-18-2747, as amended by FOR-2026-06-19-1243), Lovdata, § 3-2: "For personlig skattepliktig og dødsbo ellers: 8,25 pst.". Reviewed. -/
theorem anchor_NOTax26_yp2026_felles : NOTax26.yp2026.felles = 825 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/stv_skatt2026_20261211.txt (sha256 1936d1a094f2e9be, offset 11775), in force: Stortingets skattevedtak 2026 (FOR-2025-12-18-2747, as amended by FOR-2026-06-19-1243), Lovdata, § 3-8 (maxima, used for Oslo): "Den fylkeskommunale inntektsskattøren for personlige skattytere og dødsbo skal være maksimum 2,40 pst. Den kommunale inntektsskattøren for personlige skattytere og dødsbo skal være maksimum 11,35 pst.". Reviewed. -/
theorem anchor_NOTax26_yp2026_kommune : NOTax26.yp2026.fylke = 240 ∧ NOTax26.yp2026.kommune = 1135 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/stv_skatt2026_20261211.txt (sha256 1936d1a094f2e9be, offset 15473), in force: Stortingets skattevedtak 2026 (FOR-2025-12-18-2747, as amended by FOR-2026-06-19-1243), Lovdata, § 6-1: "Minstefradrag i lønnsinntekt mv. etter skatteloven § 6-32 første ledd bokstav a skal ikke settes høyere enn 95 700 kroner. Minstefradrag i pensjonsinntekt etter skatteloven § 6-32 første ledd bokstav b skal ikke settes høyere enn 75 400 kroner.". Reviewed. -/
theorem anchor_NOTax26_yp2026_minst : NOTax26.yp2026.minstMax = 95700 ∧ NOTax26.yp2026.minstPensionMax = 75400 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/stv_skatt2026_20261211.txt (sha256 1936d1a094f2e9be, offset 16307), in force: Stortingets skattevedtak 2026 (FOR-2025-12-18-2747, as amended by FOR-2026-06-19-1243), Lovdata, § 6-3: "Fradrag etter skatteloven § 15-4 er 114 540 kroner i klasse 1". Reviewed. -/
theorem anchor_NOTax26_yp2026_pf : NOTax26.yp2026.pf = 114540 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/stv_skatt2026_20261211.txt (sha256 1936d1a094f2e9be, offset 16495), in force: Stortingets skattevedtak 2026 (FOR-2025-12-18-2747, as amended by FOR-2026-06-19-1243), Lovdata, § 6-4: "skal være 163 750 kroner for enslige og 151 350 kroner for hver ektefelle". Reviewed. -/
theorem anchor_NOTax26_yp2026_sb : NOTax26.yp2026.sbSingle = 163750 ∧ NOTax26.yp2026.sbSpouse = 151350 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/stv_skatt2026_20261211.txt (sha256 1936d1a094f2e9be, offset 16781), in force: Stortingets skattevedtak 2026 (FOR-2025-12-18-2747, as amended by FOR-2026-06-19-1243), Lovdata, § 6-5 (taper rates 19,1 % / 6 % from skatteloven § 16-1, not printed here): "Fradraget som nevnt i skatteloven § 16-1 første ledd skal være 39 100 kroner. Beløpsgrensene som nevnt i skatteloven § 16-1 tredje ledd skal være 294 200 kroner i trinn 1 og 437 100 kroner i trinn 2.". Reviewed. -/
theorem anchor_NOTax26_yp2026_pc : NOTax26.yp2026.pcFull = 39100 ∧ NOTax26.yp2026.pcTaper = TaxKernel.Schedule.ofList [(0, 0), (294200, 1910), (437100, 600)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/stv_folketrygd2026_20261211.txt (sha256 5a1658ccb5a83394, offset 16650), in force: Stortingsvedtak om fastsetting av avgifter mv. til folketrygden for 2026 (FOR-2025-12-18-2748), Lovdata, §§ 6-8: "beregnes trygdeavgift med 5,1 pst. 🔗 Del paragraf § 7. Trygdeavgift av lønnsinntekt mv. Av lønnsinntekt og annen personinntekt som nevnt i folketrygdloven § 23-3 annet ledd nr. 2 , beregnes trygdeavgift med 7,6 pst. 🔗 Del paragraf § 8. Trygdeavgift av næringsinntekt mv. Av næringsinntekt og annen personinntekt som nevnt i folketrygdloven § 23-3 annet ledd nr. 3 , beregnes trygdeavgift med 10,8 pst". Reviewed. -/
theorem anchor_NOTax26_yp2026_ta : NOTax26.yp2026.taLow = 510 ∧ NOTax26.yp2026.taMid = 760 ∧ NOTax26.yp2026.taHigh = 1080 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/stv_skatt2026_20261211.txt (sha256 1936d1a094f2e9be, offset 8453), in force: Stortingets skattevedtak 2026 (FOR-2025-12-18-2747, as amended by FOR-2026-06-19-1243), Lovdata, § 3-3 (company income tax 2026; the def cites the 2025 resolution, same rate): "Selskaper og innretninger som nevnt i skatteloven § 2-36 annet ledd , svarer skatt til staten med 22 pst. av inntekten". Reviewed. -/
theorem anchor_NoGlobal_Corporate_cit : NoGlobal.Corporate.cit.sched = TaxKernel.Schedule.flat 2200 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/stv_mva2026_20261211.txt (sha256 3cec2bad467a7d37, offset 1805), in force: Stortingsvedtak om merverdiavgift for 2026 (FOR-2025-12-18-2752), §§ 2-4 (12 % in § 4); the def cites the 2025 resolution, same rates: "§ 2. Alminnelig sats Merverdiavgift beregnes med 25 pst. av avgiftspliktig omsetning, uttak og innførsel når ikke redusert sats skal anvendes etter bestemmelsene nedenfor. 🔗 Del paragraf § 3. Redusert sats med 15 pst. Merverdiavgift beregnes med 15 pst. av omsetning, uttak og innførsel av næringsmidler". Reviewed. -/
theorem anchor_NoGlobal_Consumption_vat : NoGlobal.Consumption.vat.standard = 2500 ∧ NoGlobal.Consumption.vat.reduced = 1500 ∧ NoGlobal.Consumption.vat.reduced2 = 1200 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ftrl_23-3_20261211.txt (sha256 29e880ce1b9a1a14, offset 37591), in force: Folketrygdloven § 23-3 (4), Lovdata current text (read 2026-12-11), in force for 2026: "Det skal ikke betales avgift når inntekten er inntil 99 650 kroner. Avgiften må ikke utgjøre mer enn 25 prosent av den del av inntekten som overstiger 99 650 kroner.". Reviewed. -/
theorem anchor_NOTax26_yp2026_taFloor : NOTax26.yp2026.taFloor = 99650 ∧ NOTax26.taCapRate = 25 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ftrl_23-3_20261211.txt (sha256 29e880ce1b9a1a14, offset 36319), in force: folketrygdloven § 23-3 (2) nr. 1 c (Lovdata, fetched 11 Dec 2026 by A1), in force 2026: "c. personinntekt for personer under 17 år eller over 69 år.". Reviewed. -/
theorem anchor_NOTax26_lowRateAge : NOTax26.lowRateAge 16 = true ∧ NOTax26.lowRateAge 17 = false ∧ NOTax26.lowRateAge 69 = false ∧ NOTax26.lowRateAge 70 = true := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/stv_skatt2026_20261211.txt (sha256 1936d1a094f2e9be, offset 4630), in force: Stortingets skattevedtak 2026 (FOR-2025-12-18-2747, Lovdata, A1), § 2-1 (stat) with § 2-2 (kommune, maksimum 0,35 pst.): "svarer formuesskatt til staten av den delen av skattyterens samlede antatte formue som overstiger 1 900 000 kroner. Satsen skal være 0,65 pst. for formue inntil 21 500 000 kroner og 0,75 pst. for den delen av formuen som overstiger 21 500 000 kroner.". Reviewed. -/
theorem anchor_NoGlobal_Y2026_Wealth_formue26 : NoGlobal.Y2026.Wealth.formue26.allowance = 1900000 ∧ NoGlobal.Y2026.Wealth.formue26.sched = TaxKernel.Schedule.ofList [(0, 65 + 35), (21500000 - 1900000, 75 + 35)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/stv_skatt2026_20261211.txt (sha256 1936d1a094f2e9be, offset 5197), in force: Stortingets skattevedtak 2026 (FOR-2025-12-18-2747, Lovdata, A1), § 2-1 (stat) with § 2-2 (kommune, maksimum 0,35 pst.) (spouses taxed jointly): "svarer formuesskatt til staten av den delen av ektefellenes samlede antatte formue som overstiger 3 800 000 kroner. Satsen skal være 0,65 pst. for formue inntil 43 000 000 kroner og 0,75 pst. for den delen av formuen som overstiger 43 000 000 kroner.". Reviewed. -/
theorem anchor_NoGlobal_Y2026_Wealth_formue26For : (NoGlobal.Y2026.Wealth.formue26For true).allowance = 3800000 ∧ (NoGlobal.Y2026.Wealth.formue26For true).sched = TaxKernel.Schedule.ofList [(0, 65 + 35), (43000000 - 3800000, 75 + 35)] ∧ (NoGlobal.Y2026.Wealth.formue26For false).allowance = 1900000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sktl_4-10_20261211.txt (sha256 54c09b4f086e74da, offset 24264), in force: skatteloven § 4-10 (2) as amended by LOV-2026-06-23-66 (Lovdata current text): 25 % and 70 % above 14 000 000: "Prosentandelen skal likevel være 70 for den delen av den beregnede eller dokumenterte omsetningsverdien som overstiger 14 000 000 kroner.". Reviewed. -/
theorem anchor_NoGlobal_Y2026_Wealth_primaerbolig : NoGlobal.Y2026.Wealth.primaerbolig 10000000 = 2500000 ∧ NoGlobal.Y2026.Wealth.primaerbolig 14000000 = 3500000 ∧ NoGlobal.Y2026.Wealth.primaerbolig 20000000 = 3500000 + 4200000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/stv_engangs2026_20261211.txt (sha256 63e274a9b41376f6, offset 2452), in force: Stortingsvedtak om engangsavgift på motorvogner mv. 2026 (FOR-2025-12-18-2755, Lovdata), § 2: "betales avgift med 12,71 kroner per kg for den delen av egenvekten som overstiger 500 kg.". Reviewed. -/
theorem anchor_NoGlobal_Y2026_Engangs_eng26 : NoGlobal.Y2026.Engangs.eng26.map (fun r => r.parts.map (fun p => (p.2.steps, p.2.den))) = [[([(500, 1271)], 100)]] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/stv_skatt2026_20261211.txt (sha256 1936d1a094f2e9be, offset 10117), in force: Stortingets skattevedtak for inntektsåret 2026 § 3-5 (lovdata): "Av aksjeutbytte som utdeles til aksjonær som er hjemmehørende i utlandet, svares skatt til staten med 25 pst. eller i tilfelle den sats som følger av skatteavtale med fremmed stat.". Reviewed. -/
theorem anchor_NoGlobal_Corporate_p8wht : NoGlobal.Corporate.p8wht.rules.head?.map (·.rateBp) = some 2500 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sktl_6-61_20261211.txt (sha256 46d92ed2e2db8be7, offset 24914), in force: § 6-61 (1)-(2): skatteloven (lov 26. mars 1999 nr. 14), lovdata.no current text fetched 11.12.2026 (endret ved lov 22. des 2025 nr. 119, i kraft 1.1.2026 med virkning fra inntektsåret 2026); private def: anchor theorem in NoGlobal/Y2026/Pit/Household.lean before persons: "(1) Sjøfolk gis fradrag med inntil 30 prosent av inntekten om bord, begrenset til 86 300 kroner. | (2) Sjøfolk er personer som har arbeid om bord på skip i fart som hovedbeskjeftigelse såfremt arbeidet varer til sammen minst 130 dager i samme inntektsår.". Reviewed. -/
example := @NOTax26.anchor_NOTax26_seafarerDeduction

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sktl_6-61_20261211.txt (sha256 46d92ed2e2db8be7, offset 25013), in force: § 6-61 (2): skatteloven (lov 26. mars 1999 nr. 14), lovdata.no current text fetched 11.12.2026 (endret ved lov 22. des 2025 nr. 119, i kraft 1.1.2026 med virkning fra inntektsåret 2026); private def: anchor theorem in NoGlobal/Y2026/Pit/Household.lean before persons: "(2) Sjøfolk er personer som har arbeid om bord på skip i fart som hovedbeskjeftigelse såfremt arbeidet varer til sammen minst 130 dager i samme inntektsår.". Reviewed. -/
example := @NOTax26.anchor_NOTax26_qualifyingSeafarerBoundary

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sktl_6-61_20261211.txt (sha256 46d92ed2e2db8be7, offset 24055), in force: § 6-60 (1): skatteloven (lov 26. mars 1999 nr. 14), lovdata.no current text fetched 11.12.2026 (endret ved lov 22. des 2025 nr. 119, i kraft 1.1.2026 med virkning fra inntektsåret 2026); private def: anchor theorem in NoGlobal/Y2026/Pit/Household.lean before persons: "(1) Skattyter som i minst 130 dager av inntektsåret personlig har drevet eller deltatt i fiske eller fangst på havet eller langs kysten, gis fradrag med inntil 30 prosent av netto arbeidsinntekt av fisket eller fangsten, begrenset til 160 000 kroner.". Reviewed. -/
example := @NOTax26.anchor_NOTax26_fishingAllowance

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sktl_6-61_20261211.txt (sha256 46d92ed2e2db8be7, offset 24055), in force: § 6-60 (1): skatteloven (lov 26. mars 1999 nr. 14), lovdata.no current text fetched 11.12.2026 (endret ved lov 22. des 2025 nr. 119, i kraft 1.1.2026 med virkning fra inntektsåret 2026); private def: anchor theorem in NoGlobal/Y2026/Pit/Household.lean before persons: "(1) Skattyter som i minst 130 dager av inntektsåret personlig har drevet eller deltatt i fiske eller fangst på havet eller langs kysten, gis fradrag med inntil 30 prosent av netto arbeidsinntekt av fisket eller fangsten, begrenset til 160 000 kroner.". Reviewed. -/
example := @NOTax26.anchor_NOTax26_standaloneFishingDeduction

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sktl_6-61_20261211.txt (sha256 46d92ed2e2db8be7, offset 24055), in force: § 6-60 (1): skatteloven (lov 26. mars 1999 nr. 14), lovdata.no current text fetched 11.12.2026 (endret ved lov 22. des 2025 nr. 119, i kraft 1.1.2026 med virkning fra inntektsåret 2026); private def: anchor theorem in NoGlobal/Y2026/Pit/Household.lean before persons: "(1) Skattyter som i minst 130 dager av inntektsåret personlig har drevet eller deltatt i fiske eller fangst på havet eller langs kysten, gis fradrag med inntil 30 prosent av netto arbeidsinntekt av fisket eller fangsten, begrenset til 160 000 kroner.". Reviewed. -/
example := @NOTax26.anchor_NOTax26_standaloneFishingBusinessDeduction

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sktl_6-61_20261211.txt (sha256 46d92ed2e2db8be7, offset 24055), in force: § 6-60 (1): skatteloven (lov 26. mars 1999 nr. 14), lovdata.no current text fetched 11.12.2026 (endret ved lov 22. des 2025 nr. 119, i kraft 1.1.2026 med virkning fra inntektsåret 2026); private def: anchor theorem in NoGlobal/Y2026/Pit/Household.lean before persons: "(1) Skattyter som i minst 130 dager av inntektsåret personlig har drevet eller deltatt i fiske eller fangst på havet eller langs kysten, gis fradrag med inntil 30 prosent av netto arbeidsinntekt av fisket eller fangsten, begrenset til 160 000 kroner.". Reviewed. -/
example := @NOTax26.anchor_NOTax26_combinedFishingDeduction

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sktl_6-19_20261211.txt (sha256 efd3e28d52d6d390, offset 32493), in force: § 6-20 (3): skatteloven (lov 26. mars 1999 nr. 14), lovdata.no current text fetched 11.12.2026 (endret ved lov 22. des 2025 nr. 119, i kraft 1.1.2026 med virkning fra inntektsåret 2026); private def: anchor theorem in NoGlobal/Y2026/Pit/Household.lean before persons: "(3) Fradrag er betinget av at skattyter er lønnstaker eller aktiv fisker og betaler slik kontingent. Fradrag kan samlet gis med inntil 8 700 kroner eller med en forholdsmessig del av dette beløpet når fradragsberettiget kontingent er betalt bare for en del av året.". Reviewed. -/
example := @NOTax26.anchor_NOTax26_householdUnionDuesDeduction

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sktl_6-19_20261211.txt (sha256 efd3e28d52d6d390, offset 30110), in force: § 6-19 (2): skatteloven (lov 26. mars 1999 nr. 14), lovdata.no current text fetched 11.12.2026 (endret ved lov 22. des 2025 nr. 119, i kraft 1.1.2026 med virkning fra inntektsåret 2026); private def: anchor theorem in NoGlobal/Y2026/Pit/Household.lean before persons: "Fradrag gis kun til aktiv yrkesutøver eller næringsdrivende og er betinget av at det senest ved utløpet av fristen for å levere skattemelding legges frem attest for innbetalt kontingent. Fradrag kan enten gis med inntil 8 700 kroner eller med inntil to promille av samlet utbetalt lønn.". Reviewed. -/
example := @NOTax26.anchor_NOTax26_fishingBusinessDuesDeduction

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/no_innst_3s_2025-2026_skatter_avgifter_2026_stortinget_20261127.txt (sha256 41b36f9711797832, offset 147053), in force: Innst. 3 S (2025-2026), finance committee recommendation "Skatter og avgifter 2026", Komiteens tilråding (the resolutions; adoption in Storting case 104915, also in the exchange) (stortinget.no PDF, pdftotext -raw; copied by A25 from exchange/law/NO + ARCHIVE_INDEX), vedtak om fastsetting av avgifter mv. til folketrygden for 2026 § 3 (1): sone I 14,1 pst.: "§ 3 Satser for arbeidsgiveravgift etter sone (1) Satsene for arbeidsgiveravgift for inntektsåret 2026 er: – Sone I: 14,1 pst.". Reviewed. -/
theorem anchor_NoGlobal_Social_c0_a25 : NoGlobal.Social.c0.sched = TaxKernel.Schedule.flat 1410 ∧ NoGlobal.Social.c0.ceiling = -1 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/no_innst_3s_2025-2026_skatter_avgifter_2026_stortinget_20261127.txt (sha256 41b36f9711797832, offset 215712), in force: Innst. 3 S (2025-2026), finance committee recommendation "Skatter og avgifter 2026", Komiteens tilråding (the resolutions; adoption in Storting case 104915, also in the exchange) (stortinget.no PDF, pdftotext -raw; copied by A25 from exchange/law/NO + ARCHIVE_INDEX), vedtak om dokumentavgift for 2026 § 1: 2,5 pst. of the base, at least kr 250 (kr 4 000 000 gives kr 100 000; kr 5 000 gives kr 250): "Fra 1. januar 2026 skal det i henhold til lov 12. desember 1975 nr. 59 om dokumentavgift betales avgift til statskassen ved tinglysing av dokument som overfører hjemmel til fast eiendom, herunder bygning på fremmed grunn og tilhørende festerett til tomta. Avgift skal betales med 2,5 pst. av avgiftsgrunnlaget, men minst kr 250.". Reviewed. -/
theorem anchor_NoGlobal_Property_dokDuty_a25 : NoGlobal.Property.dokDuty 4000000 4000000 = 4000000 * 25 / 1000 ∧ NoGlobal.Property.dokDuty 5000 5000 = 250 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/stv_alkohol2026_lovdata_20261213.txt (sha256 3899886e60484989, offset 1675), in force: Stortingsvedtak om avgift på alkohol for 2026 (FOR-2025-12-18-2753, lovdata.no/dokument/STV/forskrift/2025-12-18-2753, fetched 2026-12-13) § 1, in force from 1.1.2026; the tenth entry 3,31 is tobacco, FOR-2025-12-18-2754 § 1 «Sigaretter 3,31 per stk» (law/stv_tobakk2026_lovdata_20261213.txt). perUnitNum in øre (kr x100).: "Brennevinsbasert over 0,7 9,23 per volumprosent per liter Annen over 0,7 t.o.m. 2,7 3,72 per liter over 2,7 t.o.m. 3,7 13,98 per liter over 3,7 t.o.m. 4,7 24,20 per liter over 4,7 t.o.m. 22 5,41 per volumprosent per liter". Reviewed.B. -/
theorem anchor_NoGlobal_Y2026_Consumption_saerRules26_o5b : (NoGlobal.Y2026.Consumption.saerRules26.take 10).map (·.perUnitNum) = [923, 372, 1398, 2420, 541, 372, 1398, 2420, 541, 331] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/stv_co2mineral2026_lovdata_20261213.txt (sha256 17404233695c585c, offset 3273), in force: Stortingsvedtak om CO2-avgift på mineralske produkter for 2026 (FOR-2025-12-18-2763) § 1 første ledd bokstav a/b, in force from 1.1.2026: mineralolje kr 4,42, bensin «b. Bensin: kr 3,80 per liter»; øre per liter. Covers roadFuelCarbon26 (private def, which uses these named defs).: "a. Mineralolje (generell sats): kr 4,42 per liter.". Reviewed.B. -/
theorem anchor_NoGlobal_Y2026_Consumption_co2_o5b : NoGlobal.Y2026.Consumption.co2Petrol26 = 380 ∧ NoGlobal.Y2026.Consumption.co2MineralOil26 = 442 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/stv_co2mineral2026_endr483_lovdata_20261213.txt (sha256 94128d5f40df8a1e, offset 1776), in force: FOR-2026-03-26-483 amending the 2026 CO2-avgift vedtak § 1 første ledd bokstav a (new sixth strekpunkt), in force from 1.4/1.5.2026 to 1.9.2026: autodiesel kr 3,09 per liter (øre).: "- autodiesel: kr 3,09 per liter.". Reviewed.B. -/
theorem anchor_NoGlobal_Y2026_Consumption_co2AutodieselReduced26_o5b : NoGlobal.Y2026.Consumption.co2AutodieselReduced26 = 309 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/no_innst_3s_2025-2026_skatter_avgifter_2026_stortinget_20261127.txt (sha256 41b36f9711797832, offset 135222), in force: Innst. 3 S (2025-2026) Stortingets skattevedtak 2026 § 3-9, in force for income year 2026: 25 pst. (x100). Pins nrLineNo rate.: "§ 3-9 Skatt til staten for personer bosatt i utlandet Skattyter som skattlegges etter reglene i skatteloven kapittel 20, svarer skatt til staten med 25 pst. av inntekten.". Reviewed.B. -/
theorem anchor_NoGlobal_Y2026_nrPayeRate26_o5b : NoGlobal.Y2026.nrPayeRate26 = 25 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/no_innst_3s_2025-2026_skatter_avgifter_2026_stortinget_20261127.txt (sha256 41b36f9711797832, offset 55232), in force: Innst. 3 S (2025-2026) Stortingets skattevedtak 2026 § 3-1 trinnskatt trinn 3 limit 725 050 kroner (income year 2026), used as the PAYE-scheme wage ceiling in nrLineNo, in øre (x100).: "13,7 pst. for den delen av inntekten som overstiger 725 050 kroner". Reviewed.B. -/
theorem anchor_NoGlobal_Y2026_nrPayeCapOre26_o5b : NoGlobal.Y2026.nrPayeCapOre26 = 725050 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/stv_mva2026_20261211.txt (sha256 3cec2bad467a7d37, offset 1805), in force: Stortingsvedtak om merverdiavgift for 2026 (FOR-2025-12-18-2752) § 2 25 pst., § 3 «Merverdiavgift beregnes med 15 pst. av omsetning ... av næringsmidler», § 4 «beregnes med 12 pst. ... persontransport», in force from 1.1.2026 (bp).: "§ 2. Alminnelig sats Merverdiavgift beregnes med 25 pst. av avgiftspliktig omsetning". Reviewed.B. -/
theorem anchor_NoGlobal_Consumption_noRate_o5b : NoGlobal.Consumption.noRate .other "noOrdinaryDomestic" = some (25*100) ∧ NoGlobal.Consumption.noRate .food "noFoodRetail" = some (15*100) ∧ NoGlobal.Consumption.noRate .transport "noDomesticPassenger" = some (12*100) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sktl_kap6_lovdata_20261213.txt (sha256 48d070f1c6cfee41, offset 70584), in force: Skatteloven (LOV-1999-03-26-14) § 6-47 første ledd bokstav c/d, current consolidated text on lovdata (fetched 2026-12-13), in force for 2026: IPS deduction cap 25 000 kroner (whole kroner).: "Samlet fradrag etter bokstav c og d kan ikke overstige 25 000 kroner per år.". Reviewed.B. -/
theorem anchor_NOTax26_yp2026_ipsCap_o5b : NOTax26.yp2026.ipsCap = 25000 := by decide
