import IsGlobal.Capital
import IsGlobal.Consumption
import IsGlobal.Corporate
import IsGlobal.CxeConcepts
import IsGlobal.F1Excise2
import IsGlobal.HouseholdConcepts
import IsGlobal.K3Km6
import IsGlobal.Property
import IsGlobal.Social
import IsGlobal.Y2026.Alcohol
import IsGlobal.Y2026.Pit.Basic
import IsGlobal.Y2026.Pit.Params
import IsGlobal.Y2026.Wealth

/-!
# IsGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/stjtid_2026_tekjuskattur_34903c0c.txt (sha256 c51f0e3b5ce62cc2, offset 1915), in force: Auglýsing nr. 1521/2025 (B deild, útgáfudagur 30.12.2025) um fjárhæðarmörk tekjuskattsstofns ... og persónuafslátt árið 2026 (Stjórnartíðindi, island.is): "Tekjuskattshlutfall á árinu 2026 verður 16,55% af tekjuskattsstofni að 5.977.470 kr., 23,05% af tekjuskattsstofni frá 5.977.471 kr. að 16.781.397 kr. og 31,35% af tekjuskattsstofni frá 16.781.398 kr.". Reviewed. -/
theorem anchor_IsTax26_yp2026_sched : IsTax26.yp2026.r1 = 1655 ∧ IsTax26.yp2026.r2 = 2305 ∧ IsTax26.yp2026.r3 = 3135 ∧ IsTax26.yp2026.t1 = 5977470 ∧ IsTax26.yp2026.t3 = 16781397 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/stjtid_2026_tekjuskattur_34903c0c.txt (sha256 c51f0e3b5ce62cc2, offset 2626), in force: Auglýsing nr. 1521/2025 (B deild, útgáfudagur 30.12.2025) um fjárhæðarmörk tekjuskattsstofns ... og persónuafslátt árið 2026 (Stjórnartíðindi, island.is) (67. gr. A): "skal persónuafsláttur hvers einstaklings á árinu 2026 vera 869.898 kr.". Reviewed. -/
theorem anchor_IsTax26_yp2026_pers : IsTax26.yp2026.pers = 869898 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/stjtid_2026_tekjuskattur_34903c0c.txt (sha256 c51f0e3b5ce62cc2, offset 2115), in force: Auglýsing nr. 1521/2025 (B deild, útgáfudagur 30.12.2025) um fjárhæðarmörk tekjuskattsstofns ... og persónuafslátt árið 2026 (Stjórnartíðindi, island.is): "Meðalútsvar á árinu 2026 samkvæmt fyrirliggjandi ákvörðunum sveitarstjórna verður 14,94%". Reviewed. -/
theorem anchor_IsTax26_yp2026_utsvarAvg : IsTax26.yp2026.utsvarAvg = 1494 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/158a_2003_90.xml (sha256 5ae00177b37182ed, offset 350134), in force: Lög um tekjuskatt nr. 90/2003, 66. gr. 3. mgr. 4. málsl. (25 % of residential rent untaxed, L. 103/2025 2. gr.), Althingi lagasafn útgáfa 158a (1 October 2026); point: rent 1 000 000 -> base 750 000: "Enn fremur skal ekki reikna tekjuskatt af 25% af tekjum manns af útleigu íbúðarhúsnæðis sem nýtt er til búsetu leigjanda og fellur undir húsaleigulög enda hafi leigusamningur verið skráður í leiguskrá húsnæðisgrunns Húsnæðis-, mannvirkja- og skipulagsstofnunar, sbr. 5. gr. húsaleigulaga, nr. 36/1994.</sen>". Reviewed. -/
theorem anchor_IsTax26_capBaseY : IsTax26.capBaseY IsTax26.yp2026 { rent := 1000000 } 0 = 1000000 - 25 * 1000000 / 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/158a_1995_96.xml (sha256 7622c2970e33e578, offset 12861), in force: Lög um gjald af áfengi og tóbaki nr. 96/1995, 3. gr. 1.-3. tölul. as amended by L. 99/2025 2. gr. (from 1 January 2026), Althingi lagasafn útgáfa 158a: beer 156,45 kr. and unfortified wine up to 15 % 142,50 kr. per cl above 2,25 cl, other alcohol 192,85 kr. per cl; points: 100 l at 3,25 % (100 cl above 2,25 cl) and 100 l at 40 % (4 000 cl): "156,45 kr. á hvern sentilítra umfram 2,25 sentilítra.</sen> </paragraph> </numart> <numart nr="2" nr-type="numeric"> <nr-title>2.</nr-title> <paragraph nr="1"> <sen nr="1">Af víni sem flokkast undir vöruliði 2204 og 2205, svo og af gerjuðum drykkjarvörum í vörulið 2206 sem ekki hafa verið blandaðar annarri gerjaðri drykkjarvöru eða óáfengri drykkjarvöru, enda sé varan að hámarki 15% að styrkleika ". Reviewed. -/
theorem anchor_IsGlobal_Y2026_AlcoholRead_chargeOf : (IsGlobal.Y2026.AlcoholRead.chargeOf { good := .beer, amount := 0, quantity := 100000, abvBp := 325 } {}).map (·.due) = [15645] ∧ (IsGlobal.Y2026.AlcoholRead.chargeOf { good := .wine, amount := 0, quantity := 100000, abvBp := 325 } { sub := "unfortified" }).map (·.due) = [14250] ∧ (IsGlobal.Y2026.AlcoholRead.chargeOf { good := .spirits, amount := 0, quantity := 100000, abvBp := 4000 } {}).map (·.due) = [771400] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/stjtid_2026_tekjuskattur_34903c0c.txt (sha256 c51f0e3b5ce62cc2, offset 2812), in force: Stjórnartíðindi 2026 (island.is/stjornartidindi/nr/34903c0c...): "skal skattfrelsismark erfðafjárskatts í skattstofni dánarbús á árinu 2026 vera 6.789.790 kr."; rate lög nr. 14/2004 2. gr. "Erfðafjárskattur er 10%." (law/158a_2004_14.xml): "skattfrelsismark erfðafjárskatts í skattstofni dánarbús á árinu 2026 vera 6.789.790 kr.". Reviewed. -/
theorem anchor_IsGlobal_Y2026_Wealth_p6erfd26_o4 : IsGlobal.Y2026.Wealth.p6erfd26.classes.map (·.allowance) = [6789790] ∧ IsGlobal.Y2026.Wealth.p6erfd26.classes.map (·.sched) = [TaxKernel.Schedule.flat 1000] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/vsk_wb.html (sha256 68cf8295a826465e, offset 83247), in force: Lög nr. 50/1988 um virðisaukaskatt 14. gr. 1. mgr. "Virðisaukaskattur skal vera [24%]", 14. gr. 2. mgr. "skal virðisaukaskattur af sölu á eftirtalinni vöru og þjónustu vera [11%]", 4. gr. 3. tölul. "[Þeir sem selja skattskylda vöru eða þjónustu fyrir [2.000.000 kr.]" (althingi lagasafn nuna/1988050, version 20250904; in force 2026): "Virðisaukaskattur skal vera [24%]". Reviewed. -/
theorem anchor_IsGlobal_Consumption_vat_o4 : IsGlobal.Consumption.vat.standard = 2400 ∧ IsGlobal.Consumption.vat.reduced = 1100 ∧ IsGlobal.Consumption.vat.threshold = 2000000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/158a_2003_90.xml (sha256 5ae00177b37182ed, offset 418971), in force: Lög nr. 90/2003 um tekjuskatt 70. gr. (Lagasafn 158a as at 2026-10-01): 3. tölul. a/b "20% af greiðslu"/"20% af tekjum ef um lögaðila er að ræða" (services); 6. tölul. "Tekjuskattur aðila sem um ræðir í 6. tölul. 3. gr. skal vera 22% af tekjum." (royalty); 7. tölul. a "22% af tekjum ef um mann er að ræða." b "20% af tekjum ef um lögaðila er að ræða" (dividend); 8. tölul. a "12% af tekjum ef um mann er að ræða." b "12% af tekjum lögaðila." (interest): "12% af tekjum lögaðila.". Reviewed. -/
theorem anchor_IsGlobal_Corporate_p9wht_o4 : IsGlobal.Corporate.p9wht.rules.map (·.rateBp) = [2000, 2200, 1200, 2200, 2000] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/158a_2003_90.xml (sha256 5ae00177b37182ed, offset 278930), in force: Lög nr. 90/2003 55. gr. "Skilyrði samsköttunar eru að eigi minna en 90% hlutafjár í dótturfélögum sé ..."; 31. gr. 2. tölul. "Einstakar gjafir og framlög til lögaðila skv. 9. tölul. 4. gr., þó ekki yfir 1,5% af tekjum skv. B-lið 7. gr."; 31. gr. 9. a. tölul. full deduction of gains on shares (Lagasafn 158a as at 2026-10-01): "Skilyrði samsköttunar eru að eigi minna en 90% hlutafjár". Reviewed. -/
theorem anchor_IsGlobal_CxeConcepts_params26_o4 : (IsGlobal.CxeConcepts.params26.grp.map (·.minStakeBp)) = some 9000 ∧ (IsGlobal.CxeConcepts.params26.don.map (·.capTurnoverBp)) = some 150 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/158a_2003_90.xml (sha256 5ae00177b37182ed, offset 349255), in force: Lög nr. 90/2003 66. gr. 2. mgr. "Tekjuskattur af þeim tekjum barna, sem um ræðir í 2. mgr. 64. gr., skal vera 4% af tekjum umfram 300.000 kr. og skal barn ekki njóta persónuafsláttar." (Lagasafn 158a as at 2026-10-01; L. 103/2025): "skal vera 4% af tekjum umfram 300.000 kr. og skal barn ekki njóta persónuafsláttar.". Reviewed. -/
theorem anchor_IsGlobal_HouseholdConcepts_childRate26Bp_o4 : IsGlobal.HouseholdConcepts.childRate26Bp = 400 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/158a_2003_90.xml (sha256 5ae00177b37182ed, offset 349255), in force: Lög nr. 90/2003 66. gr. 2. mgr. "Tekjuskattur af þeim tekjum barna, sem um ræðir í 2. mgr. 64. gr., skal vera 4% af tekjum umfram 300.000 kr. og skal barn ekki njóta persónuafsláttar." (Lagasafn 158a as at 2026-10-01; L. 103/2025): "skal vera 4% af tekjum umfram 300.000 kr. og skal barn ekki njóta persónuafsláttar.". Reviewed. -/
theorem anchor_IsGlobal_HouseholdConcepts_childAllowance26_o4 : IsGlobal.HouseholdConcepts.childAllowance26 = 300000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/skatturinn_kilometragjald_2026.html (sha256 bedd7097e3d1f3fe, offset 17439), in force: Skatturinn (official tax authority), Kílómetragjald á ökutæki, fetched 2026-11-23: "Frá 1. janúar 2026 skal greiða kílómetragjald af öllum ökutækjum"; table Leyfð heildarþyngd/Kílómetragjald, kr: 0 – 3.500 6,95; 3.501 – 5.000 9,85; 5.001 - 6.000 10,44; 6.001 – 7.000 11,06; 7.001 – 8.000 11,73; 8.001 – 9.000 12,43; 9.001 – 10.000 13,18; motorcycles "4,15 kr á hvern ekinn kílómeter." (in force from 2026-01-01; statute lög um kílómetragjald á ökutæki not held): "<td>9.001 – 10.000</td><td>13,18</td>". Reviewed. -/
theorem anchor_IsGlobal_K3Km6_levies26_o4 : (IsGlobal.K3Km6.levies26.take 7).map (fun l => (l.rateNum * 100 / l.rateDen, l.rateNum * 100 % l.rateDen)) = [(695, 0), (985, 0), (1044, 0), (1106, 0), (1173, 0), (1243, 0), (1318, 0)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/reykjavik_fasteignagjold_2026.html (sha256 8c9a55095ff557dc, offset 11887), in force: Sub-national: Reykjavíkurborg (municipality). Álagning fasteignagjalda 2026: "Fasteignaskattur ... 0,18% af fasteignamati húss og lóðar" (íbúðarhúsnæði, A-flokkur); lög nr. 4/1995 3. gr.: "0,18% af fasteignamati húss og lóðar". Reviewed. -/
theorem anchor_IsGlobal_Property_fasteignHome_o4 : IsGlobal.Property.fasteignHome.sched = TaxKernel.Schedule.flat 18 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/158a_2003_90.xml (sha256 5ae00177b37182ed, offset 349415), in force: Lög um tekjuskatt nr. 90/2003, 66. gr. 3. mgr. (capital income of individuals outside business 22 %), Althingi lagasafn útgáfa 158a; point 1 000 000: "Tekjuskattur af fjármagnstekjum einstaklinga utan rekstrar skal vera 22% af þeim tekjum.". Reviewed. -/
theorem anchor_IsGlobal_Capital_p6cgSecTax : IsGlobal.Capital.p6cgSecTax 1000000 = 22 * 1000000 / 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/158a_2003_90.xml (sha256 5ae00177b37182ed, offset 349415), in force: Lög um tekjuskatt nr. 90/2003, 66. gr. 3. mgr. (capital income incl. söluhagnaður 22 %), lagasafn 158a; point 1 000 000: "Tekjuskattur af fjármagnstekjum einstaklinga utan rekstrar skal vera 22% af þeim tekjum.". Reviewed. -/
theorem anchor_IsGlobal_Capital_p6cgReTax : IsGlobal.Capital.p6cgReTax 1000000 = 22 * 1000000 / 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/158a_1990_113.xml (sha256 1525cfd970dfb02e, offset 15543), in force: Lög nr. 113/1990 um tryggingagjald 2. gr. 3. mgr. 4,90 %, with 2. gr. 1. mgr. atvinnutryggingagjald 1,35 % and 23. gr. b markaðsgjald 0,05 % (L. 99/2025, from 1.1.2026) of the same file, plus Lög nr. 88/2003 23. gr. 1. mgr. ábyrgðargjald 0,05 % (law/158a_2003_88.xml): 6,35 % in all (Lagasafn 158a, althingi lagasafn-xml as at 2026-10-01; law/ file saved by an earlier agent, never compared for this definition): "Almennt tryggingagjald skal vera 4,90% af gjaldstofni skv. III. kafla.". Reviewed. -/
theorem anchor_IsGlobal_Social_rateBp_a22 : IsGlobal.Social.rateBp = 490 + 135 + 5 + 5 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/158a_1997_129.xml (sha256 27dd44115309f094, offset 14518), in force: Lög nr. 129/1997 2. gr. 1. mgr. minimum premium 15,5 %, less the employee 4 % (lög nr. 90/2003 30. gr. A 4. tölul.): employer 11,5 % (Lagasafn 158a, althingi lagasafn-xml as at 2026-10-01; law/ file saved by an earlier agent, never compared for this definition): "Lágmarksiðgjald til lífeyrissjóðs skal vera a.m.k. 15,5% af iðgjaldsstofni.". Reviewed. -/
theorem anchor_IsGlobal_Social_motframlagBp_a22 : IsGlobal.Social.motframlagBp = 1550 - 400 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/158a_2009_129.xml (sha256 e0cf2ec3e3417a5e, offset 7204), in force: Lög nr. 129/2009 um umhverfis- og auðlindaskatta 1. gr. 2. mgr. as amended by L. 100/2025 29. gr.: gas and diesel oil 28,30 kr. a litre (heating gas oil the same), petrol 24,25 kr. a litre (Lagasafn 158a, althingi lagasafn-xml as at 2026-10-01; law/ file saved by an earlier agent, never compared for this definition): "Fjárhæð kolefnisgjalds skal vera 28,30 kr. á hvern lítra af gas- og dísilolíu, 24,25 kr. á hvern lítra af bensíni". Reviewed. -/
theorem anchor_IsGlobal_F1Excise2_rules26_a22 : IsGlobal.F1Excise2.rules26.map (fun r => (r.perUnitNum * 100 / r.perUnitDen, r.perUnitNum * 100 % r.perUnitDen)) = [(2425, 0), (2830, 0), (2830, 0)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/158a_2013_138.xml (sha256 a9e6a75ae346bbf4, offset 14196), in force: Lög nr. 138/2013 um stimpilgjald 5. gr. a-liður 0,8 % for an individual, b-liður 1,6 % for a legal person ("1,6% stimpilgjald ef rétthafi er lögaðili."), 3. mgr. half for an individual's first purchase of a dwelling ("Þegar um er að ræða fyrstu kaup einstaklings á íbúðarhúsnæði greiðist hálft stimpilgjald af gjaldskyldu skjali.") (Lagasafn 158a, althingi lagasafn-xml as at 2026-10-01; law/ file saved by an earlier agent, never compared for this definition): "0,8% stimpilgjald ef rétthafi er einstaklingur,". Reviewed. -/
theorem anchor_IsGlobal_Property_stimpRateBp_a22 : IsGlobal.Property.stimpRateBp false { kind := .home, price := 1 } = 80 ∧ IsGlobal.Property.stimpRateBp true { kind := .home, price := 1 } = 160 ∧ IsGlobal.Property.stimpRateBp false { kind := .home, price := 1, firstHome := true } = 80 / 2 ∧ IsGlobal.Property.stimpRateBp false { kind := .land, price := 1 } = 80 := by decide
