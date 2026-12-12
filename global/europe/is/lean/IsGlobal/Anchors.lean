import IsGlobal.Capital
import IsGlobal.Y2026.Alcohol
import IsGlobal.Y2026.Pit.Basic
import IsGlobal.Y2026.Pit.Params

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
/-- law/158a_2003_90.xml (sha256 5ae00177b37182ed, offset 349415), in force: Lög um tekjuskatt nr. 90/2003, 66. gr. 3. mgr. (capital income of individuals outside business 22 %), Althingi lagasafn útgáfa 158a; point 1 000 000: "Tekjuskattur af fjármagnstekjum einstaklinga utan rekstrar skal vera 22% af þeim tekjum.". Reviewed. -/
theorem anchor_IsGlobal_Capital_p6cgSecTax : IsGlobal.Capital.p6cgSecTax 1000000 = 22 * 1000000 / 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/158a_2003_90.xml (sha256 5ae00177b37182ed, offset 349415), in force: Lög um tekjuskatt nr. 90/2003, 66. gr. 3. mgr. (capital income incl. söluhagnaður 22 %), lagasafn 158a; point 1 000 000: "Tekjuskattur af fjármagnstekjum einstaklinga utan rekstrar skal vera 22% af þeim tekjum.". Reviewed. -/
theorem anchor_IsGlobal_Capital_p6cgReTax : IsGlobal.Capital.p6cgReTax 1000000 = 22 * 1000000 / 100 := by decide
