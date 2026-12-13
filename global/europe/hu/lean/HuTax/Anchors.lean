import HuTax.Model
import HuTax.Params

/-!
# HuTax: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/szja8_gl_20240101.md (sha256 185d64f0e50894b0, offset 23), in force: Szja tv. (1995. évi CXVII.) 8. § (1), version in force 2024-01-01 to the end of 2025 (Global law repository hungary-law (Nemzeti Jogszabálytár consolidated text)): "(1) Az e törvény hatálya alá tartozó jövedelem után az adó mértéke – ha e törvény másként nem rendelkezik – az adóalap 15 százaléka". Reviewed. -/
theorem anchor_HuTax_pitRate_2025 : HuTax.pitRate = 1500 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/szja29a_gl_20231201.md (sha256 ba3f5cddd79f79a9, offset 148), in force: Szja tv. 29/A. § (2) and (2a), version in force 2023-12-01 to 2025-06-30 (amounts for January-June 2025; unchanged in the 2025-06-20 version) (Global law repository hungary-law (Nemzeti Jogszabálytár consolidated text)): "(2) A családi kedvezmény – az eltartottak lélekszámától függően – kedvezményezett eltartottanként és jogosultsági hónaponként a) egy eltartott esetén 66 670 forint, b) kettő eltartott esetén 133 330 forint, c) három és minden további eltartott esetén 220 000 forint. (2a) A (2) bekezdés szerinti családi kedvezmény minden olyan kedvezményezett eltartott után, aki a családok támogatásáról szóló törvé". Reviewed. -/
theorem anchor_HuTax_famH1_2025 : HuTax.famH1 = [66670, 133330, 220000] ∧ HuTax.famDisabledH1 = 66670 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/szja29a_gl_20250701.md (sha256 e2cc766dc069494e, offset 148), in force: Szja tv. 29/A. § (2) and (2a) as set by 2024. évi LV. törvény, version in force from 2025-07-01 (amounts per eligibility month July-December 2025, so 6 months of 2025: monthsAtNewAmounts 2025 = 6) (Global law repository hungary-law (Nemzeti Jogszabálytár consolidated text)): "(2) A családi kedvezmény – az eltartottak lélekszámától függően – kedvezményezett eltartottanként és jogosultsági hónaponként a) egy eltartott esetén 100 000 forint, b) kettő eltartott esetén 200 000 forint, c) három és minden további eltartott esetén 330 000 forint. (2a) A (2) bekezdés szerinti családi kedvezmény minden olyan kedvezményezett eltartott után, aki a családok támogatásáról szóló törv". Reviewed. -/
theorem anchor_HuTax_famH2_2025 : HuTax.famH2 = [100000, 200000, 330000] ∧ HuTax.famDisabledH2 = 100000 ∧ HuTax.monthsAtNewAmounts 2025 = 6 ∧ HuTax.monthsH1 = 6 ∧ HuTax.monthsH2 = 6 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/szja29c_gl_20250101.md (sha256 ec5f89fc9648ae3c, offset 370), in force: Szja tv. 29/C. § (3), versions in force 2025-01-01 and 2025-07-01 (same amount) (Global law repository hungary-law (Nemzeti Jogszabálytár consolidated text)): "(3) A házastársak által együttesen érvényesíthető kedvezmény jogosultsági hónaponként 33 335 forint". Reviewed. -/
theorem anchor_HuTax_firstMarriageMonthly_2025 : HuTax.firstMarriageMonthly = 33335 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/szja29e_gl_20210101.md (sha256 8857eb1e98a343bf, offset 561), in force: Szja tv. 29/E. § (3), versions in force 2021-01-01 and 2025-07-01 (Global law repository hungary-law (Nemzeti Jogszabálytár consolidated text)): a third of the minimum wage, rounded to 100 forint; minimum wage 290 800 forint from 2025-01-01 (394/2024. (XII. 12.) Korm. rendelet 2. § (1), law/mw394_njt_20261212.txt): 96900: "(3) A kedvezmény jogosultsági hónaponként a minimálbér egyharmada száz forintra kerekítve". Reviewed. -/
theorem anchor_HuTax_personalMonthly_2025 : HuTax.personalMonthlyFor 2025 = 96900 ∧ HuTax.personalMonthly = 96900 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/nav73_2025_20250916.txt (sha256 572bb92f2870a442, offset 25970), in force: Szja tv. 29/F. § (2) and 29/G. § (3) (versions 2025-01-01 / 2024-01-01 and 2025-07-01, saved law/szja29f_gl_20250101.md, szja29g_gl_20240101.md) cap the under-25 and the under-30 mothers' allowances at the KSH national average gross earnings of July of the previous year per month; the 2025 figure as printed by NAV information booklet 73 (2025, published 2025-09-16; official tax-authority publication, not a statute): "A kedvezmény havi összege 2025- ben 656 785 forint". Reviewed. -/
theorem anchor_HuTax_youthCap_2025 : HuTax.youthCapFor 2025 = 656785 ∧ HuTax.youthCapMonthly = 656785 ∧ HuTax.under30CapMonthly = 656785 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tbj25_gl_20200715.md (sha256 39523f7b36c8421d, offset 10), in force: Tbj. (2019. évi CXXII.) 25. § (1), version in force 2020-07-15 to the end of 2025 (Global law repository hungary-law (Nemzeti Jogszabálytár consolidated text)): "A társadalombiztosítási járulék mértéke 18,5 százalék". Reviewed. -/
theorem anchor_HuTax_tbRate_2025 : HuTax.tbRate = 1850 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tbj34_gl_20250101.md (sha256 90488280c305e2a3, offset 813), in force: Tbj. 34. § (3), versions in force 2025-01-01 and 2025-07-01 (same rate) (Global law repository hungary-law (Nemzeti Jogszabálytár consolidated text)): "ténylegesen érvényesített családi kedvezménnyel csökkentett összeg 15 százaléka, de legfeljebb a társadalombiztosítási járulék vagy nyugdíjjárulék összege". Reviewed. -/
theorem anchor_HuTax_famContribRate_2025 : HuTax.famContribRate = 1500 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/szja29b_gl_20250101.md (sha256 d6d4c30c2ae7b995, offset 5362), in force: Szja tv. 29/B. § (6), versions in force 2025-01-01 and 2025-06-20 (Global law repository hungary-law (Nemzeti Jogszabálytár consolidated text)): "az adó mértékére vonatkozó rendelkezés szerinti mértékkel elosztott része (667 százaléka)". Reviewed. -/
theorem anchor_HuTax_famContribGrossUpBp_2025 : HuTax.famContribGrossUpBp = 66700 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/szocho2_gl_20250101.md (sha256 82bd93803015fb92, offset 47), in force: Szocho tv. (2018. évi LII.) 2. § (1)-(2), version in force 2025-01-01 to the end of 2025 (Global law repository hungary-law (Nemzeti Jogszabálytár consolidated text)); ceiling = 24 x the minimum wage 290 800 forint (394/2024. Korm. rendelet 2. § (1)); interestSzochoFor 2025: interest is taxable from the 2025-01-01 version of 1. § (5) f) ("a természetes személy kamatjövedelme", law/szocho1_gl_20250101.md): "(1) Az adó mértéke az adóalap 13 százaléka, az 1. § (4) bekezdésben foglalt esetekben a juttatások adóalapként meghatározott összegének 13 százaléka. (1a) Az adó mértéke az 1. § (5) bekezdés g) pontja szerinti adókötelezettség esetén az adóalap a) nulla százaléka az Szja tv. 67/B. § (5) bekezdés a) pontja, b) 8 százaléka az Szja tv. 67/B. § (5) bekezdés b) pontja, c) 13 százaléka az Szja tv. 67/B.". Reviewed. -/
theorem anchor_HuTax_szocho_2025 : HuTax.szochoRate = 1300 ∧ HuTax.szochoCapitalCeilingFor 2025 = 6979200 ∧ HuTax.szochoCapitalCeiling = 6979200 ∧ HuTax.interestSzochoFor 2025 = true := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mw394_njt_20261212.txt (sha256 9f9f0d4b93974b13, offset 2032), in force: 394/2024. (XII. 12.) Korm. rendelet 2. § (1)-(2), in force 2025-01-01 to 2025-12-31 (repealed by 426/2025. Korm. rendelet 4. §), Nemzeti Jogszabálytár: "2. § (1) A teljes munkaidőben foglalkoztatott munkavállaló részére megállapított alapbér kötelező legkisebb összege (minimálbér) a teljes munkaidő teljesítése esetén 2025. január 1-jétől havibér alkalmazása esetén 290 800 forint, hetibér alkalmazása esetén 66 860 forint, napibér alkalmazása esetén 13 380 forint, órabér alkalmazása esetén 1672 forint. (2) Az (1) bekezdés ben meghatározottaktól elté". Reviewed. -/
theorem anchor_HuTax_minWage_2025 : HuTax.minWageFor 2025 = 290800 ∧ HuTax.minWage = 290800 ∧ HuTax.guaranteedMinWageFor 2025 = 348800 ∧ HuTax.guaranteedMinWage = 348800 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tbj40_gl_20240101.md (sha256 e3c505ddacfb1403, offset 832), in force: Tbj. 40. § (3), version in force 2024-01-01 to the end of 2025, and 4. § 14.2 (garantált bérminimum for a skilled main activity, law/tbj4_gl_20250301.md) (Global law repository hungary-law (Nemzeti Jogszabálytár consolidated text)); with 394/2024. Korm. rendelet 2. §: "(3) A biztosított egyéni vállalkozó társadalombiztosítási járulékának alapja havonta legalább a minimálbér.". Reviewed. -/
theorem anchor_HuTax_tbMinYear_2025 : HuTax.tbMinYearFor 2025 false = 3489600 ∧ HuTax.tbMinYearFor 2025 true = 4185600 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/szocho8_gl_20190101.md (sha256 d30cdc39afb96e56, offset 978), in force: Szocho tv. 8. § (3), version in force 2019-01-01 to the end of 2025 (Global law repository hungary-law (Nemzeti Jogszabálytár consolidated text)); with 394/2024. Korm. rendelet 2. § (1): 112,5 % x 290 800 = 327150 forint a month (the skilled variant, 112,5 % of the guaranteed minimum, is not exercised by any finding and not anchored here): "(3) Az egyéni vállalkozót saját maga után havonta terhelő adó alapja legalább a minimálbér 112,5 százaléka.". Reviewed. -/
theorem anchor_HuTax_szochoMin_2025 : HuTax.szochoMinYearFor 2025 false = 3925800 ∧ HuTax.szochoMinMonthly = 327150 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/szja53_gl_20250101.md (sha256 2ea9207afdc11ddb, offset 0), in force: Szja tv. 53. § (1) a), version in force 2025-01-01 to 2025-12-31 (Global law repository hungary-law (Nemzeti Jogszabálytár consolidated text)): "53. § (1) A jövedelmet a bevételből a) az egyéni vállalkozó 40 százalék". Reviewed. -/
theorem anchor_HuTax_atalanyCostDefault_2025 : HuTax.atalanyCostDefault = 4000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/szjamell1_gl_20250301.md (sha256 88574b62a98c50b3, offset 36420), in force: Szja tv. 1. számú melléklet 4.48. (version of 2025-03-01; same point in the 2025 versions) (Global law repository hungary-law (Nemzeti Jogszabálytár consolidated text)): half the annual minimum wage, 6 x 290 800 forint: "4.48. az átalányadózást alkalmazó egyéni vállalkozó e tevékenységéből származó jövedelmének az éves minimálbér felét meg nem haladó rész". Reviewed. -/
theorem anchor_HuTax_atalanyFree_2025 : HuTax.atalanyFreeFor 2025 = 1744800 ∧ HuTax.atalanyFree = 1744800 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/kata7_gl_20220901.txt (sha256 7a6d77435cd8bdac, offset 36), in force: Kata tv. (2022. évi XIII.) 7. § (1), (4), (5), version in force 2022-09-01 to the end of 2025 (Global law repository hungary-law (Nemzeti Jogszabálytár consolidated text)): 50 000 forint a month, 40 % on revenue above 18 million forint a year (the model pro rata: 1 500 000 a month): "7. § (1) A tételes adó mértéke havonta 50 ezer forint. (2) Az (1) bekezdés szerinti tételes adó teljes összegét az adóalanyiság fennállásának minden megkezdett naptári hónapjára meg kell fizetni. (3) A tételes adót a kisadózó a tárgyhónapot követő hónap 12. napjáig fizeti meg. (4) Az a kisadózó, aki a naptári év minden hónapjára köteles az (1) bekezdés szerinti tételes adót megfizetni, az egyéni v". Reviewed. -/
theorem anchor_HuTax_kata_2025 : HuTax.kataMonthly = 50000 ∧ HuTax.kataExcessRate = 4000 ∧ 12 * HuTax.kataRevenuePerMonth = 18000000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cst11_gl_20210701.txt (sha256 6c0b075b0124fd2b, offset 40), in force: Cst. (1998. évi LXXXIV.) 11. § (1), version in force 2021-07-01 to the end of 2025 (Global law repository hungary-law (Nemzeti Jogszabálytár consolidated text)): "a) egygyermekes család esetén 12 200 forint, b) egy gyermeket nevelő egyedülálló esetén 13 700 forint, c) kétgyermekes család esetén gyermekenként 13 300 forint, d) két gyermeket nevelő egyedülálló esetén gyermekenként 14 800 forint, e) három- vagy többgyermekes család esetén gyermekenként 16 000 forint, f) három vagy több gyermeket nevelő egyedülálló esetén gyermekenként 17 000 forint". Reviewed. -/
theorem anchor_HuTax_csp_2025 : HuTax.cspCouple = [12200, 13300, 16000] ∧ HuTax.cspSingle = [13700, 14800, 17000] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/szja29f_gl_20250101.md (sha256 30539725dbefbfab, offset 1746), in force: Szja tv. 29/F. § (1) and (3), versions in force 2025-01-01 and 2025-07-01 (Global law repository hungary-law): eligibility months are the months before the 25th birthday, the last being the month of the birthday (age = age reached in 2025): "(3) Jogosultsági hónapként azok a hónapok vehetők figyelembe, amelyekben a fiatal a 25. életévét nem töltötte be, utoljára a 25. életéve betöltésének hónapja.". Reviewed. -/
theorem anchor_HuTax_youthMonths_2025 : HuTax.youthMonths 24 7 = 12 ∧ HuTax.youthMonths 25 6 = 6 ∧ HuTax.youthMonths 25 12 = 12 ∧ HuTax.youthMonths 26 1 = 0 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/szja29a_gl_20260101.md (sha256 60a1939db2d962a8, offset 148), in force: Szja tv. 29/A. § (2), version in force from 2026-01-01 (Global law repository hungary-law): the 2026 amounts (F6 compares 2025 with 2026): "(2) A családi kedvezmény – az eltartottak lélekszámától függően – kedvezményezett eltartottanként és jogosultsági hónaponként a) egy eltartott esetén 133 340 forint, b) kettő eltartott esetén 266 660 forint, c) három és minden további eltartott esetén 440 000 forint.". Reviewed. -/
theorem anchor_HuTax_fam2026 : HuTax.fam2026 = [133340, 266660, 440000] := by decide
