import HuGlobal.Consumption
import HuGlobal.Corporate
import HuGlobal.Other
import HuGlobal.Property
import HuGlobal.Social
import HuGlobal.Wealth
import HuGlobal.Y2026.Other
import HuGlobal.Y2026.Pit.Params

/-!
# HuGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/szja8_gl_20240101.txt (sha256 185d64f0e50894b0, offset 75), in force: Szja tv. (1995. évi CXVII.) 8. § (1), state in force from 2024-01-01 and still the latest in 2026 (Global law hungary-law@eb3efe73, NJT https://njt.jog.gov.hu/jogszabaly/1995-117-00-00.197): "az adó mértéke – ha e törvény másként nem rendelkezik – az adóalap 15 százaléka." -- text 15 x 100 = 1500. Reviewed. -/
theorem anchor_HuTax26_pitRate : HuTax26.pitRate = 1500 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/szja8_gl_20240101.txt (sha256 185d64f0e50894b0, offset 75), in force: Szja tv. 8. § (1) (hungary-law@eb3efe73, in force from 2024-01-01, latest in 2026): dividends (66. §) and interest (65. §) taxed at the 8. § (1) rate: "az adó mértéke – ha e törvény másként nem rendelkezik – az adóalap 15 százaléka.". Reviewed. -/
theorem anchor_A11_HuGlobal_Corporate_p9whti : HuGlobal.Corporate.p9whti.rules.map (·.rateBp) = [15 * 100, 15 * 100] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/szja29-a_gl_20260101.txt (sha256 60a1939db2d962a8, offset 274), in force: Szja tv. 29/A. § (2), state in force from 2026-01-01 (hungary-law@20ba48da, NJT https://njt.jog.gov.hu/jogszabaly/1995-117-00-00.210): "a) egy eltartott esetén 133 340 forint, b) kettő eltartott esetén 266 660 forint, c) három és minden további eltartott esetén 440 000 forint.". Reviewed. -/
theorem anchor_A11_HuTax26_fam2026 : HuTax26.fam2026 = [133340, 266660, 440000] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/szja29-c_gl_20250701.txt (sha256 e06aab0fde27e41a, offset 299), in force: Szja tv. 29/C. § (3), state in force from 2025-07-01, latest in 2026 (hungary-law@345d4e8f, NJT 1995-117-00-00.209): "(3) A házastársak által együttesen érvényesíthető kedvezmény jogosultsági hónaponként 33 335 forint." -- text 33335 x 1 = 33335. Reviewed. -/
theorem anchor_HuTax26_firstMarriageMonthly : HuTax26.firstMarriageMonthly = 33335 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/szja29-e_gl_20250701.txt (sha256 b3e23a3b3794ff78, offset 458), in force: Szja tv. 29/E. § (3) (hungary-law@345d4e8f, in force from 2025-07-01, latest in 2026) with the 2026 minimálbér 322 800 forint (426/2025. Korm. rendelet 2. § (1), law/mw426-2025-2_gl_20260101.txt): 322 800 / 3 = 107 600, rounded to 100: "(3) A kedvezmény jogosultsági hónaponként a minimálbér egyharmada száz forintra kerekítve.". Reviewed. -/
theorem anchor_A11_HuTax26_personalMonthlyFor_2026 : HuTax26.personalMonthlyFor 2026 = (322800 / 3 + 50) / 100 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/szja29-b_gl_20250620.txt (sha256 af94c7db40d5e58e, offset 5383), in force: Szja tv. 29/B. § (6), state in force from 2025-06-20, latest in 2026 (hungary-law@9aa54127, NJT 1995-117-00-00.215): "az adó mértékére vonatkozó rendelkezés szerinti mértékkel elosztott része (667 százaléka)." -- text 667 x 100 = 66700. Reviewed. -/
theorem anchor_HuTax26_famContribGrossUpBp : HuTax26.famContribGrossUpBp = 66700 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tbj25_gl_20200715.txt (sha256 39523f7b36c8421d, offset 0), in force: Tbj. (2019. évi CXXII.) 25. § (1), state in force from 2020-07-15, latest in 2026 (hungary-law@583fb948, NJT https://njt.jog.gov.hu/jogszabaly/2019-122-00-00.3): "25. § (1) A társadalombiztosítási járulék mértéke 18,5 százalék." -- text 18.5 x 100 = 1850. Reviewed. -/
theorem anchor_HuTax26_tbRate : HuTax26.tbRate = 1850 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tbj34_gl_20250701.txt (sha256 8bf6df6e4152e039, offset 861), in force: Tbj. 34. § (3), state in force from 2025-07-01, latest in 2026 (hungary-law@edc53660, NJT 2019-122-00-00.36): "csökkentett összeg 15 százaléka, de legfeljebb a társadalombiztosítási járulék vagy nyugdíjjárulék összege." -- text 15 x 100 = 1500. Reviewed. -/
theorem anchor_HuTax26_famContribRate : HuTax26.famContribRate = 1500 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/szocho2_gl_20250101.txt (sha256 82bd93803015fb92, offset 42), in force: Szocho tv. (2018. évi LII.) 2. § (1), state in force from 2025-01-01, latest in 2026 (hungary-law@867fb725, NJT https://njt.jog.gov.hu/jogszabaly/2018-52-00-00.32): "2. § (1) Az adó mértéke az adóalap 13 százaléka," -- text 13 x 100 = 1300. Reviewed. -/
theorem anchor_HuTax26_szochoRate : HuTax26.szochoRate = 1300 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/szocho2_gl_20250101.txt (sha256 82bd93803015fb92, offset 42), in force: Szocho tv. 2. § (1) (hungary-law@867fb725, in force from 2025-01-01, latest in 2026); no ceiling for wages: "2. § (1) Az adó mértéke az adóalap 13 százaléka,". Reviewed. -/
theorem anchor_A11_HuGlobal_Social_c0 : HuGlobal.Social.c0.sched = TaxKernel.Schedule.flat (13 * 100) ∧ HuGlobal.Social.c0.ceiling = -1 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mw426-2025-2_gl_20260101.txt (sha256 adc1fbb2af144e93, offset 129), in force: 426/2025. (XII.) Korm. rendelet 2. § (1), in force from 2026-01-01 (hungary-law@b9d0b075, NJT https://njt.jog.gov.hu/jogszabaly/2025-426-20-22.1): "a teljes munkaidő teljesítése esetén 2026. január 1-jétől havibér alkalmazása esetén 322 800 forint,". Reviewed. -/
theorem anchor_A11_HuTax26_minWageFor_2026 : HuTax26.minWageFor 2026 = 322800 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mw426-2025-2_gl_20260101.txt (sha256 adc1fbb2af144e93, offset 582), in force: 426/2025. Korm. rendelet 2. § (2) (garantált bérminimum), in force from 2026-01-01 (hungary-law@b9d0b075): "a teljes munkaidő teljesítése esetén 2026. január 1-jétől havibér alkalmazása esetén 373 200 forint,". Reviewed. -/
theorem anchor_A11_HuTax26_guaranteedMinWageFor_2026 : HuTax26.guaranteedMinWageFor 2026 = 373200 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/szocho8_gl_20260101.txt (sha256 bb2ee15932879f7f, offset 943), in force: Szocho tv. 8. § (3), state in force from 2026-01-01 (hungary-law@65f053eb, NJT https://njt.jog.gov.hu/jogszabaly/2018-52-00-00.35): 'legalább a minimálbér' = 322 800 (426/2025. Korm. rendelet 2. § (1)): "(3) Az egyéni vállalkozót saját maga után havonta terhelő adó alapja legalább a minimálbér.". Reviewed. -/
theorem anchor_A11_HuTax26_szochoMinMonthlyFor_2026 : HuTax26.szochoMinMonthlyFor 2026 = 322800 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/szja53_gl_20260101.txt (sha256 a730ada5d4e6fd2a, offset 0), in force: Szja tv. 53. § (1) a), state in force from 2026-01-01 (hungary-law@20ba48da, NJT 1995-117-00-00.210): "53. § (1) A jövedelmet a bevételből a) az egyéni vállalkozó 45 százalék," -- text 45 x 100 = 4500. Reviewed. -/
theorem anchor_HuTax26_atalanyCostDefault : HuTax26.atalanyCostDefault = 4500 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/kata7_gl_20220901.txt (sha256 7a6d77435cd8bdac, offset 36), in force: Kata tv. (2022. évi XIII.) 7. § (1), state in force from 2022-09-01, latest in 2026 (hungary-law@f7cf7cb9, NJT https://njt.jog.gov.hu/jogszabaly/2022-13-00-00.2): "7. § (1) A tételes adó mértéke havonta 50 ezer forint.". Reviewed. -/
theorem anchor_A11_HuTax26_kataMonthly : HuTax26.kataMonthly = 50 * 1000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/kata7_gl_20220901.txt (sha256 7a6d77435cd8bdac, offset 975), in force: Kata tv. 7. § (4)-(5) (hungary-law@f7cf7cb9): keretösszeg 18 millió, pro rata 'a keretösszeg egytizenkettedének' per month of liability: "(5) A (4) bekezdésben meghatározott keretösszeg 18 millió forint.". Reviewed. -/
theorem anchor_A11_HuTax26_kataRevenuePerMonth : HuTax26.kataRevenuePerMonth = 18 * 1000000 / 12 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/kata7_gl_20220901.txt (sha256 7a6d77435cd8bdac, offset 502), in force: Kata tv. 7. § (4) (hungary-law@f7cf7cb9, in force from 2022-09-01, latest in 2026): "az (5) bekezdés szerinti keretösszeget meghaladó rész után 40 százalékos mértékű különadót" -- text 40 x 100 = 4000. Reviewed. -/
theorem anchor_HuTax26_kataExcessRate : HuTax26.kataExcessRate = 4000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cst11_gl_20210701.txt (sha256 6c0b075b0124fd2b, offset 0), in force: Cst. (1998. évi LXXXIV.) 11. § (1) a), c), e), state in force from 2021-07-01, latest in 2026 (hungary-law@947e5cc7, NJT https://njt.jog.gov.hu/jogszabaly/1998-84-00-00.64): "11. § (1) A családi pótlék havi összege a) egygyermekes család esetén 12 200 forint, b) egy gyermeket nevelő egyedülálló esetén 13 700 forint, c) kétgyermekes család esetén gyermekenként 13 300 forint, d) két gyermeket nevelő egyedülálló esetén gyermekenként 14 800 forint, e) három- vagy többgyermekes család esetén gyermekenként 16 000 forint, f) három vagy több gyermeket nevelő egyedülálló esetén". Reviewed. -/
theorem anchor_A11_HuTax26_cspCouple : HuTax26.cspCouple = [12200, 13300, 16000] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cst11_gl_20210701.txt (sha256 6c0b075b0124fd2b, offset 0), in force: Cst. 11. § (1) b), d), f) (hungary-law@947e5cc7, in force from 2021-07-01, latest in 2026): "11. § (1) A családi pótlék havi összege a) egygyermekes család esetén 12 200 forint, b) egy gyermeket nevelő egyedülálló esetén 13 700 forint, c) kétgyermekes család esetén gyermekenként 13 300 forint, d) két gyermeket nevelő egyedülálló esetén gyermekenként 14 800 forint, e) három- vagy többgyermekes család esetén gyermekenként 16 000 forint, f) három vagy több gyermeket nevelő egyedülálló esetén". Reviewed. -/
theorem anchor_A11_HuTax26_cspSingle : HuTax26.cspSingle = [13700, 14800, 17000] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/afa82_gl_20240101.txt (sha256 b0911d365e868832, offset 29), in force: Áfa tv. (2007. évi CXXVII.) 82. § (1)-(3), state in force from 2024-01-01, latest in 2026 (hungary-law@ebdaa41f, NJT https://njt.jog.gov.hu/jogszabaly/2007-127-00-00.77): "82. § (1) Az adó mértéke az adó alapjának 27 százaléka. (2) A 3. számú mellékletben felsorolt termékek, szolgáltatások esetében az adó mértéke az adó alapjának 5 százaléka. (3) A 3/A. számú mellékletben felsorolt termékek, szolgáltatások esetében az adó mértéke az adó alapjának 18 százaléka.". Reviewed. -/
theorem anchor_A11_HuGlobal_Consumption_vat : HuGlobal.Consumption.vat.standard = 27 * 100 ∧ HuGlobal.Consumption.vat.reduced = 18 * 100 ∧ HuGlobal.Consumption.vat.superReduced = 5 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tao19_gl_20190101.txt (sha256 dbd60b70632057a6, offset 67), in force: Tao. tv. (1996. évi LXXXI.) 19. §, state in force from 2019-01-01, latest in 2026 (hungary-law@c22e3fba, NJT https://njt.jog.gov.hu/jogszabaly/1996-81-00-00.119): "19. § A társasági adó mértéke 9 százalék.". Reviewed. -/
theorem anchor_A11_HuGlobal_Corporate_cit : HuGlobal.Corporate.cit.sched = TaxKernel.Schedule.flat (9 * 100) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/itv19_gl_20230722.txt (sha256 8329c7732f0f26b2, offset 212), in force: Itv. (1990. évi XCIII.) 19. § (1), state in force from 2023-07-22, latest in 2026 (hungary-law@f0047a28, NJT https://njt.jog.gov.hu/jogszabaly/1990-93-00-00.191): "ingatlan, illetve belföldi ingatlanvagyonnal rendelkező társaságban fennálló vagyoni betét megszerzése esetén ingatlanonként 1 milliárd forintig 4%, a forgalmi érték ezt meghaladó része után 2%, de ingatlanonként legfeljebb 200 millió forint.". Reviewed. -/
theorem anchor_A11_HuGlobal_Property_p6vagyon : HuGlobal.Property.p6vagyon.sched = TaxKernel.Schedule.ofList [(0, 4 * 100), (1000 * 1000000, 2 * 100)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/itv12_gl_20170101.txt (sha256 fc0c43b34442199b, offset 279), in force: Itv. 12. § (2), state in force from 2017-01-01, latest in 2026 (hungary-law@91547fce, NJT https://njt.jog.gov.hu/jogszabaly/1990-93-00-00.154): "(2) A lakástulajdon és a lakástulajdonhoz kapcsolódó vagyoni értékű jog ingyenes szerzése esetén az öröklési és ajándékozási illeték mértéke 9 %.". Reviewed. -/
theorem anchor_A11_HuGlobal_Wealth_homeAcquisition : HuGlobal.Wealth.homeAcquisition.classes.map (fun c => (c.allowance, c.sched)) = [(0, TaxKernel.Schedule.flat (9 * 100))] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mw394_njt_20261212.txt (sha256 9f9f0d4b93974b13, offset 2032), in force: 394/2024. (XII. 12.) Korm. rendelet 2. § (1)-(2), in force 2025-01-01 to 2025-12-31 (Nemzeti Jogszabálytár, saved by A17); these HuTax26 definitions are the 2025 fallback values (2026 reads minWageFor / guaranteedMinWageFor 2026 = 322 800 / 373 200, anchored by A11 on 426/2025): minimálbér 290 800 Ft a month: "2. § (1) A teljes munkaidőben foglalkoztatott munkavállaló részére megállapított alapbér kötelező legkisebb összege (minimálbér) a teljes munkaidő teljesítése esetén 2025. január 1-jétől havibér alkalmazása esetén 290 800 forint". Reviewed. -/
theorem anchor_HuTax26_minWage_a21 : HuTax26.minWage = 290800 ∧ HuTax26.minWageFor 2025 = 290800 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mw394_njt_20261212.txt (sha256 9f9f0d4b93974b13, offset 2568), in force: 394/2024. (XII. 12.) Korm. rendelet 2. § (1)-(2), in force 2025-01-01 to 2025-12-31 (Nemzeti Jogszabálytár, saved by A17); these HuTax26 definitions are the 2025 fallback values (2026 reads minWageFor / guaranteedMinWageFor 2026 = 322 800 / 373 200, anchored by A11 on 426/2025): garantált bérminimum 348 800 Ft a month: "alapbérként megállapított garantált bérminimum a teljes munkaidő teljesítése esetén 2025. január 1-jétől havibér alkalmazása esetén 348 800 forint". Reviewed. -/
theorem anchor_HuTax26_guaranteedMinWage_a21 : HuTax26.guaranteedMinWage = 348800 ∧ HuTax26.guaranteedMinWageFor 2025 = 348800 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/szocho8_gl_20190101.md (sha256 d30cdc39afb96e56, offset 978), in force: Szocho tv. 8. § (3), version in force 2019-01-01 to the end of 2025 (Global law hungary-law, saved as szocho8_gl_20190101.md) with 394/2024. Korm. rendelet 2. § (1)-(2); 2025 fallback values (2026: szochoMinMonthlyFor / SkilledFor, anchored by A11): at least 112,5 % of the minimum wage 290 800: "(3) Az egyéni vállalkozót saját maga után havonta terhelő adó alapja legalább a minimálbér 112,5 százaléka.". Reviewed. -/
theorem anchor_HuTax26_szochoMinMonthly_a21 : HuTax26.szochoMinMonthly = 290800 * 1125 / 1000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/szocho8_gl_20190101.md (sha256 d30cdc39afb96e56, offset 978), in force: Szocho tv. 8. § (3), version in force 2019-01-01 to the end of 2025 (Global law hungary-law, saved as szocho8_gl_20190101.md) with 394/2024. Korm. rendelet 2. § (1)-(2); 2025 fallback values (2026: szochoMinMonthlyFor / SkilledFor, anchored by A11): 112,5 % of the guaranteed minimum wage 348 800 for skilled work: "(3) Az egyéni vállalkozót saját maga után havonta terhelő adó alapja legalább a minimálbér 112,5 százaléka.". Reviewed. -/
theorem anchor_HuTax26_szochoMinMonthlySkilled_a21 : HuTax26.szochoMinMonthlySkilled = 348800 * 1125 / 1000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/afa188_gl_20260101.txt (sha256 d44fa83113519294, offset 699), in force: Áfa tv. 188. § (2) in the 2026.I.1 state (Global law hungary-law@47b8f8e1, saved by A11): alanyi adómentesség limit 20 000 000 Ft (the 2025 branch, 18 000 000, is not anchored): "(2) Az alanyi adómentesség választására jogosító felső értékhatár: 20 000 000 forintnak megfelelő pénzösszeg.". Reviewed. -/
theorem anchor_HuGlobal_Consumption_smallLimit_a21 : HuGlobal.Consumption.smallLimit { id := "", year := 2026, household := default, raw := Lean.Json.null } = 20000000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/nav_cegautoado_valorizalt_2026.txt (sha256 382422d94cb9b929, offset 101), in force: NAV „Cégautóadó 2026. évre valorizált mértéke“ (Ügyféliránytű 2025.10.27.), Gjt. 17/E. § (2) valorisation of the 1. melléklet, in force for 2026; monthly Ft: "0–50 38 500 Ft 20 000 Ft 17 500 Ft 51–90 51 000 Ft 25 000 Ft 20 000 Ft 91–120 76 000 Ft 51 000 Ft 25 000 Ft 120 felett 101 000 Ft 76 000 Ft 51 000 Ft". Reviewed. -/
theorem anchor_O2_HuGlobal_Y2026_Other_cegVeh26 : HuGlobal.Y2026.Other.cegVeh26.map (·.fixed) = [12*38500, 12*20000, 12*17500, 12*51000, 12*25000, 12*20000, 12*76000, 12*51000, 12*25000, 12*101000, 12*76000, 12*51000] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/nav_cegautoado_valorizalt_2026.txt (sha256 382422d94cb9b929, offset 26), in force: NAV „Cégautóadó 2026. évre valorizált mértéke“ (Ügyféliránytű 2025.10.27.), Gjt. 17/E. § (2) valorisation of the 1. melléklet, in force for 2026; monthly Ft: kW bands 0–50, 51–90, 91–120, 120 felett: "Teljesítmény (kW) Környezetvédelmi osztályjelzés". Reviewed. -/
theorem anchor_O2_HuGlobal_Other_cegKw : HuGlobal.Other.cegKw.map (fun x => (x.1, x.2.1)) = [(-1, 50), (50, 90), (90, 120), (120, TaxKernel.Global.VehicleTax.noBound)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/nav_gjt_valorizalt_2026.txt (sha256 e8b7a5daab52a617, offset 144), in force: NAV „Belföldi gépjárműadó 2026. évre valorizált mértéke“ (2025.10.27.), Gjt. 6. § (1), 7/A. §, in force for 2026: 375 / 325 / 250 / 205 / 150 Ft/kW by calendar year after manufacture: "a gyártási évben és az azt követő 3 naptári évben 375 Ft/kW a gyártási évet követő 4–7. naptári évben 325 Ft/kW a gyártási évet követő 8–11. naptári évben 250 Ft/kW a gyártási évet követő 12–15. naptári évben 205 Ft/kW a gyártási évet követő 16. naptári évben és az azt követő naptári években 150 Ft/kW". Reviewed. -/
theorem anchor_O2_HuGlobal_Y2026_Other_gjtVeh26 : [2026, 2023, 2022, 2019, 2018, 2015, 2014, 2011, 2010, 1995].map (fun y => HuGlobal.Other.amtIn HuGlobal.Y2026.Other.gjtVeh26 2026 { kind := "car", fuel := .petrol, engineKw := 100, firstRegYear := y }) = [100*375, 100*375, 100*325, 100*325, 100*250, 100*250, 100*205, 100*205, 100*150, 100*150] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/htv39_gl_e5012b40.md (sha256 9a1d5b5abbe4b233, offset 1678), in force: Htv. (1990. évi C. tv.) 39. § (4), current text in hungary-law@e5012b40 (in force 2026): bands 500 millió (100 %), to 20 milliárd 85 %, to 80 milliárd 75 %, above 70 %. Expected: 0.5e9; 0.5e9+19.5e9*0.85=17.075e9; +60e9*0.75=62.075e9; +20e9*0.7=76.075e9: "80 milliárd forintot meghaladó összegéből az e sávba jutó nettó árbevétel csökkentő összeg, de legfeljebb az e sávba jutó nettó árbevétel 70%-a". Reviewed. -/
theorem anchor_O2_HuGlobal_Other_lbtCostCap : HuGlobal.Other.lbtCostCap 500000000 = 500000000 ∧ HuGlobal.Other.lbtCostCap 20000000000 = 17075000000 ∧ HuGlobal.Other.lbtCostCap 80000000000 = 62075000000 ∧ HuGlobal.Other.lbtCostCap 100000000000 = 76075000000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/itv19_gl_20230722.txt (sha256 8329c7732f0f26b2, offset 322), in force: Itv. (1990. évi XCIII.) 19. § (1), state from 2023-07-22, latest in 2026 (hungary-law@f0047a28): 4 % to 1 milliárd, 2 % above, at most 200 millió per property. Expected: 7e9 -> 40e6+120e6=160e6; 9e9 -> 40e6+160e6=200e6 (cap); 12 345 678 900 -> cap 200e6: "ingatlanonként 1 milliárd forintig 4%, a forgalmi érték ezt meghaladó része után 2%, de ingatlanonként legfeljebb 200 millió forint.". Reviewed. -/
theorem anchor_O2_HuGlobal_Property_p6vagyonCap : HuGlobal.Property.p6vagyonCap { kind := .home, price := 7000000000 } = 160000000 ∧ HuGlobal.Property.p6vagyonCap { kind := .home, price := 9000000000 } = 200000000 ∧ HuGlobal.Property.p6vagyonCap { kind := .home, price := 12345678900 } = 200000000 := by decide
