import DKTax.Loopholes
import DKTax.Params

/-!
# DKTax: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/skm_psl_wb20250514.txt (sha256 8f536d0d33f08729, offset 867), in force: Skatteministeriet, Satser og beloebsgraenser i personskatteloven, table for 2024 and 2025 (an archived copy of skm.dk, 14 May 2025), the 2025 column = PSL as in force for indkomstaaret 2025 (LBK 1284/2021 with lov 108/2024, 1564/2023, 1691/2024; reguleringstal 131,0): "Bundskatteprocent Bundskatteprocent på Christiansø (§ 6, stk. 2) - - 12,01 pct. 4,01 pct. 12,01 pct. 4,01 pct." -- text 12.01 x 100 = 1201. Reviewed. -/
theorem anchor_DKTax_p2025_bundRate : (DKTax.p2025.bundRate) = 1201 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/skm_psl_wb20250514.txt (sha256 8f536d0d33f08729, offset 978), in force: Skatteministeriet, Satser og beloebsgraenser i personskatteloven, table for 2024 and 2025 (an archived copy of skm.dk, 14 May 2025), the 2025 column = PSL as in force for indkomstaaret 2025 (LBK 1284/2021 with lov 108/2024, 1564/2023, 1691/2024; reguleringstal 131,0): 2025 = 52.400 kr.: "Bundfradrag for positiv nettokapitalindkomst i topskattegrundlag - ugifte - ægtepar (2 x bundfradrag for ugifte) (§ 7, stk. 1) 40.000 kr. (80.000 kr.) 50.500 kr. 101.000 kr. 52.400 kr. 104.800 kr." -- text 52400 x 1 = 52400. Reviewed. -/
theorem anchor_DKTax_p2025_kapGrund : (DKTax.p2025.kapGrund) = 52400 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/skm_psl_wb20250514.txt (sha256 8f536d0d33f08729, offset 1175), in force: Skatteministeriet, Satser og beloebsgraenser i personskatteloven, table for 2024 and 2025 (an archived copy of skm.dk, 14 May 2025), the 2025 column = PSL as in force for indkomstaaret 2025 (LBK 1284/2021 with lov 108/2024, 1564/2023, 1691/2024; reguleringstal 131,0): 2025 = 15 pct., 611.800 kr.: "Topskat - Topskatteprocent - Topskattegrænse (§ 7, stk. 2) 467.000 kr. 15 pct. 588.900 kr. 15 pct. 611.800 kr." -- text 15 x 100 = 1500. Reviewed. -/
theorem anchor_DKTax_p2025_topRate : (DKTax.p2025.topRate) = 1500 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/skm_psl_wb20250514.txt (sha256 8f536d0d33f08729, offset 1175), in force: Skatteministeriet, Satser og beloebsgraenser i personskatteloven, table for 2024 and 2025 (an archived copy of skm.dk, 14 May 2025), the 2025 column = PSL as in force for indkomstaaret 2025 (LBK 1284/2021 with lov 108/2024, 1564/2023, 1691/2024; reguleringstal 131,0): 2025 = 15 pct., 611.800 kr.: "Topskat - Topskatteprocent - Topskattegrænse (§ 7, stk. 2) 467.000 kr. 15 pct. 588.900 kr. 15 pct. 611.800 kr." -- text 611800 x 1 = 611800. Reviewed. -/
theorem anchor_DKTax_p2025_topThreshold : (DKTax.p2025.topThreshold) = 611800 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/skm_psl_wb20250514.txt (sha256 8f536d0d33f08729, offset 1286), in force: Skatteministeriet, Satser og beloebsgraenser i personskatteloven, table for 2024 and 2025 (an archived copy of skm.dk, 14 May 2025), the 2025 column = PSL as in force for indkomstaaret 2025 (LBK 1284/2021 with lov 108/2024, 1564/2023, 1691/2024; reguleringstal 131,0): 2025 = 27 / 42 pct., 67.500 kr.: "Aktieindkomst - Skattesats, laveste trin - Skattesats, højeste trin - Progressionsgrænse for beskatning af aktieindkomst (Grundbeløbet for progressionsgrænsen forhøjes til 57.800 kr. i 2026 og 63.400 kr. fra og med 2027) (§ 8 a, stk. 1 og 2) 48.300 kr. 51.500 kr. 27 pct. 42 pct. 61.000 kr. - 27 pct. 42 pct. - 67.500 kr." -- text 27 x 100 = 2700. Reviewed. -/
theorem anchor_DKTax_p2025_aktieLow : (DKTax.p2025.aktieLow) = 2700 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/skm_psl_wb20250514.txt (sha256 8f536d0d33f08729, offset 1286), in force: Skatteministeriet, Satser og beloebsgraenser i personskatteloven, table for 2024 and 2025 (an archived copy of skm.dk, 14 May 2025), the 2025 column = PSL as in force for indkomstaaret 2025 (LBK 1284/2021 with lov 108/2024, 1564/2023, 1691/2024; reguleringstal 131,0): 2025 = 27 / 42 pct., 67.500 kr.: "Aktieindkomst - Skattesats, laveste trin - Skattesats, højeste trin - Progressionsgrænse for beskatning af aktieindkomst (Grundbeløbet for progressionsgrænsen forhøjes til 57.800 kr. i 2026 og 63.400 kr. fra og med 2027) (§ 8 a, stk. 1 og 2) 48.300 kr. 51.500 kr. 27 pct. 42 pct. 61.000 kr. - 27 pct. 42 pct. - 67.500 kr." -- text 42 x 100 = 4200. Reviewed. -/
theorem anchor_DKTax_p2025_aktieHigh : (DKTax.p2025.aktieHigh) = 4200 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/skm_psl_wb20250514.txt (sha256 8f536d0d33f08729, offset 1286), in force: Skatteministeriet, Satser og beloebsgraenser i personskatteloven, table for 2024 and 2025 (an archived copy of skm.dk, 14 May 2025), the 2025 column = PSL as in force for indkomstaaret 2025 (LBK 1284/2021 with lov 108/2024, 1564/2023, 1691/2024; reguleringstal 131,0): 2025 = 27 / 42 pct., 67.500 kr.: "Aktieindkomst - Skattesats, laveste trin - Skattesats, højeste trin - Progressionsgrænse for beskatning af aktieindkomst (Grundbeløbet for progressionsgrænsen forhøjes til 57.800 kr. i 2026 og 63.400 kr. fra og med 2027) (§ 8 a, stk. 1 og 2) 48.300 kr. 51.500 kr. 27 pct. 42 pct. 61.000 kr. - 27 pct. 42 pct. - 67.500 kr." -- text 67500 x 1 = 67500. Reviewed. -/
theorem anchor_DKTax_p2025_aktieLimit : (DKTax.p2025.aktieLimit) = 67500 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/skm_psl_wb20250514.txt (sha256 8f536d0d33f08729, offset 1832), in force: Skatteministeriet, Satser og beloebsgraenser i personskatteloven, table for 2024 and 2025 (an archived copy of skm.dk, 14 May 2025), the 2025 column = PSL as in force for indkomstaaret 2025 (LBK 1284/2021 with lov 108/2024, 1564/2023, 1691/2024; reguleringstal 131,0): 2025 = 51.600 kr.: "Personfradrag (§ 10, stk. 1) 39.350 kr. 49.700 kr. 51.600 kr." -- text 51600 x 1 = 51600. Reviewed. -/
theorem anchor_DKTax_p2025_pf : (DKTax.p2025.pf) = 51600 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/skm_psl_wb20250514.txt (sha256 8f536d0d33f08729, offset 2201), in force: Skatteministeriet, Satser og beloebsgraenser i personskatteloven, table for 2024 and 2025 (an archived copy of skm.dk, 14 May 2025), the 2025 column = PSL as in force for indkomstaaret 2025 (LBK 1284/2021 with lov 108/2024, 1564/2023, 1691/2024; reguleringstal 131,0): "Skatteloft for personlig indkomst (§ 19, stk. 1) - 52,07 pct. 52,07 pct." -- text 52.07 x 100 = 5207. Reviewed. -/
theorem anchor_DKTax_p2025_skatteloft : (DKTax.p2025.skatteloft) = 5207 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/skm_psl_wb20250514.txt (sha256 8f536d0d33f08729, offset 2434), in force: Skatteministeriet, Satser og beloebsgraenser i personskatteloven, table for 2024 and 2025 (an archived copy of skm.dk, 14 May 2025), the 2025 column = PSL as in force for indkomstaaret 2025 (LBK 1284/2021 with lov 108/2024, 1564/2023, 1691/2024; reguleringstal 131,0): 2025 reguleringstal 131,0: "Beregnet reguleringstal efter § 20 Se også Reguleringstallet i PSL § 20 - en historik oversigt - 126,1 131,0". Reviewed. -/
theorem anchor_DKTax_p2025_rt : DKTax.p2025.rt = 1310 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/skm_ll_wb20250514.txt (sha256 c4359fa3fada4358, offset 5945), in force: Skatteministeriet, Satser og beloebsgraenser i ligningsloven, 2025 column (an archived copy of skm.dk, 14 May 2025): LL as in force for indkomstaaret 2025 (LBK 42/2023 with lov 482/2024 par. 2): 2025 = 55.600 kr.: "Maksimalt beskæftigelsesfradrag (Det maksimale beskæftigelsesfradrag er midlertidig forhøjet i 2022 og 2023. Grundbeløbet er 36.700 kr. fra og med 2025) (§ 9 J, stk. 2) 35.700 kr. 42.400 kr. 45.100 kr. - - 55.600 kr." -- text 55600 x 1 = 55600. Reviewed. -/
theorem anchor_DKTax_p2025_bfCap : (DKTax.p2025.bfCap) = 55600 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/skm_ll_wb20250514.txt (sha256 c4359fa3fada4358, offset 12888), in force: Skatteministeriet, Satser og beloebsgraenser i ligningsloven, 2025 column (an archived copy of skm.dk, 14 May 2025): LL as in force for indkomstaaret 2025 (LBK 42/2023 with lov 482/2024 par. 2): 2025 = 12,3 pct.: "Beskæftigelsesfradrag (§ 9 J, stk. 2) 10,65 pct. 12,3 pct." -- text 12.3 x 100 = 1230. Reviewed. -/
theorem anchor_DKTax_p2025_bfRate : (DKTax.p2025.bfRate) = 1230 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/skm_ll_wb20250514.txt (sha256 c4359fa3fada4358, offset 6162), in force: Skatteministeriet, Satser og beloebsgraenser i ligningsloven, 2025 column (an archived copy of skm.dk, 14 May 2025): LL as in force for indkomstaaret 2025 (LBK 42/2023 with lov 482/2024 par. 2): 2025 = 48.300 kr.: "Maksimalt ekstra beskæftigelsesfradrag til enlige forsørgere (§ 9 J, stk. 4) 20.000 kr. 36.800 kr. 25.300 kr. _ - 48.300 kr." -- text 48300 x 1 = 48300. Reviewed. -/
theorem anchor_DKTax_p2025_enligCap : (DKTax.p2025.enligCap) = 48300 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/skm_ll_wb20250514.txt (sha256 c4359fa3fada4358, offset 12947), in force: Skatteministeriet, Satser og beloebsgraenser i ligningsloven, 2025 column (an archived copy of skm.dk, 14 May 2025): LL as in force for indkomstaaret 2025 (LBK 42/2023 with lov 482/2024 par. 2): "Ekstra beskæftigelsesfradrag til enlige forsørgere (§ 9 J, stk. 4) 6,25 pct. 11,5 pct." -- text 11.5 x 100 = 1150. Reviewed. -/
theorem anchor_DKTax_p2025_enligRate : (DKTax.p2025.enligRate) = 1150 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/skm_ll_wb20250514.txt (sha256 c4359fa3fada4358, offset 6287), in force: Skatteministeriet, Satser og beloebsgraenser i ligningsloven, 2025 column (an archived copy of skm.dk, 14 May 2025): LL as in force for indkomstaaret 2025 (LBK 42/2023 with lov 482/2024 par. 2): 2025 = 224.500 kr., 2.900 kr.: "Bundgrænse for grundlaget for beregning af jobfradrag (§ 9 K, stk. 1) 171.300 kr. 216.100 kr. 224.500 kr. Maksimalt jobfradrag (§ 9 K, stk. 2) 2.200 kr. 2.800 kr. 2.900 kr." -- text 224500 x 1 = 224500. Reviewed. -/
theorem anchor_DKTax_p2025_jobStart : (DKTax.p2025.jobStart) = 224500 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/skm_ll_wb20250514.txt (sha256 c4359fa3fada4358, offset 6287), in force: Skatteministeriet, Satser og beloebsgraenser i ligningsloven, 2025 column (an archived copy of skm.dk, 14 May 2025): LL as in force for indkomstaaret 2025 (LBK 42/2023 with lov 482/2024 par. 2): 2025 = 224.500 kr., 2.900 kr.: "Bundgrænse for grundlaget for beregning af jobfradrag (§ 9 K, stk. 1) 171.300 kr. 216.100 kr. 224.500 kr. Maksimalt jobfradrag (§ 9 K, stk. 2) 2.200 kr. 2.800 kr. 2.900 kr." -- text 2900 x 1 = 2900. Reviewed. -/
theorem anchor_DKTax_p2025_jobCap : (DKTax.p2025.jobCap) = 2900 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/skm_ll_wb20250514.txt (sha256 c4359fa3fada4358, offset 6460), in force: Skatteministeriet, Satser og beloebsgraenser i ligningsloven, 2025 column (an archived copy of skm.dk, 14 May 2025): LL as in force for indkomstaaret 2025 (LBK 42/2023 with lov 482/2024 par. 2): 2025 = 83.800 kr.: "Maksimalt grundlag for ekstra pensionsfradrag (§ 9 L, stk. 1) 63.900 kr. 80.600 kr. 83.800 kr." -- text 83800 x 1 = 83800. Reviewed. -/
theorem anchor_DKTax_p2025_pensCap : (DKTax.p2025.pensCap) = 83800 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/skm_ll_wb20250514.txt (sha256 c4359fa3fada4358, offset 1480), in force: Skatteministeriet, Satser og beloebsgraenser i ligningsloven, 2025 column (an archived copy of skm.dk, 14 May 2025): LL as in force for indkomstaaret 2025 (LBK 42/2023 with lov 482/2024 par. 2): 2025 = 19.000 kr.: "Fradrag for gaver til godkendte almenvelgørende institutioner mv., - maks. fradragsbeløb pr. år (§ 8 A, stk. 1) Link til SKATs liste over godkendte almenvelgørende eller på anden måde almennyttige fonde, foreninger, stiftelser, institutioner mv. samt religiøse samfund i Den juridiske vejledning afsnit C.A.4.3.5.9. 14.500 kr. 18.300 kr. 19.000 kr." -- text 19000 x 1 = 19000. Reviewed. -/
theorem anchor_DKTax_p2025_giftCap : (DKTax.p2025.giftCap) = 19000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/skm_psl_wb20250514.txt (sha256 8f536d0d33f08729, offset 1894), in force: Skatteministeriet, Satser og beloebsgraenser i personskatteloven, table for 2024 and 2025 (an archived copy of skm.dk, 14 May 2025), the 2025 column = PSL as in force for indkomstaaret 2025 (LBK 1284/2021 with lov 108/2024, 1564/2023, 1691/2024; reguleringstal 131,0): "Kompensation for reduktion af skatteværdien af negativ nettokapitalindkomst - Kompensationsprocent - Beløbsgrænse for kompensation (§ 11, stk. 1 og 2) - - 8 pct. 50.000 kr. 8 pct. 50.000 kr." -- text 8 x 100 = 800. Reviewed. -/
theorem anchor_DKTax_p2025_negKapRate : (DKTax.p2025.negKapRate) = 800 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/skm_psl_wb20250514.txt (sha256 8f536d0d33f08729, offset 1894), in force: Skatteministeriet, Satser og beloebsgraenser i personskatteloven, table for 2024 and 2025 (an archived copy of skm.dk, 14 May 2025), the 2025 column = PSL as in force for indkomstaaret 2025 (LBK 1284/2021 with lov 108/2024, 1564/2023, 1691/2024; reguleringstal 131,0): "Kompensation for reduktion af skatteværdien af negativ nettokapitalindkomst - Kompensationsprocent - Beløbsgrænse for kompensation (§ 11, stk. 1 og 2) - - 8 pct. 50.000 kr. 8 pct. 50.000 kr." -- text 50000 x 1 = 50000. Reviewed. -/
theorem anchor_DKTax_p2025_negKapLimit : (DKTax.p2025.negKapLimit) = 50000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/skm_psl_wb20250514.txt (sha256 8f536d0d33f08729, offset 2274), in force: Skatteministeriet, Satser og beloebsgraenser i personskatteloven, table for 2024 and 2025 (an archived copy of skm.dk, 14 May 2025), the 2025 column = PSL as in force for indkomstaaret 2025 (LBK 1284/2021 with lov 108/2024, 1564/2023, 1691/2024; reguleringstal 131,0): "Skatteloft for positiv nettokapitalindkomst (§ 19, stk. 2) - 42,0 pct. 42,0 pct." -- text 42.0 x 100 = 4200. Reviewed. -/
theorem anchor_DKTax_p2025_kapLoft : (DKTax.p2025.kapLoft) = 4200 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/skm_ll_wb20250514.txt (sha256 c4359fa3fada4358, offset 13034), in force: Skatteministeriet, Satser og beloebsgraenser i ligningsloven, 2025 column (an archived copy of skm.dk, 14 May 2025): LL as in force for indkomstaaret 2025 (LBK 42/2023 with lov 482/2024 par. 2): "Jobfradrag (§ 9 K, stk. 2) 4,5 pct." -- text 4.5 x 100 = 450. Reviewed. -/
theorem anchor_DKTax_p2025_jobRate : (DKTax.p2025.jobRate) = 450 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/skm_ll_wb20250514.txt (sha256 c4359fa3fada4358, offset 7214), in force: Skatteministeriet, Satser og beloebsgraenser i ligningsloven, 2025 column (an archived copy of skm.dk, 14 May 2025): LL as in force for indkomstaaret 2025 (LBK 42/2023 with lov 482/2024 par. 2): "Maksimalt fradrag for udgifter til kontingenter til arbejdsgiverforeninger, fagforeninger og andre faglige sammenslutninger (§ 13, stk. 1) - 7.000 kr. 7.000 kr." -- text 7000 x 1 = 7000. Reviewed. -/
theorem anchor_DKTax_p2025_unionCap : (DKTax.p2025.unionCap) = 7000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/skm_ambl_wb20250318.txt (sha256 1e2ddeb2c3e1f6cc, offset 680), in force: Skatteministeriet, Satser og beloebsgraenser i arbejdsmarkedsbidragsloven, 2025 column (an archived copy of skm.dk, 18 Mar 2025): AMBL par. 1: "Bidragssats (§ 1) 8,0 pct. 8,0 pct." -- text 8.0 x 100 = 800. Reviewed. -/
theorem anchor_DKTax_p2025_amRate : (DKTax.p2025.amRate) = 800 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dst_pskat_101_20261212.csv (sha256 cefc20a30851b714, offset 78), in force: Danmarks Statistik, statbank table PSKAT (official municipal income tax rates under kommunal indkomstskattelov par. 6), Koebenhavn, fetched 12 Dec 2026 from api.statbank.dk: 2025 = 23,50 pct.: "København;Kommunal udskrivningsprocent;2025;23,50". Reviewed. -/
theorem anchor_DKTax_cph_munRate7 : DKTax.Loopholes.cph.munRate7 = 2350 * 1000 ∧ DKTax.p2025.munRate7 = 2350 * 1000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/svmn_psl_20261212.txt (sha256 1c1ad0b062ed500c, offset 859), in force: Skatteministeriet (svmn.dk), Satser og beloebsgraenser i personskatteloven, 2026 column (page of 23-10-2026, fetched 12 Dec 2026): PSL as amended by lov 482/2024 par. 1 and lov 1691/2024, in force for indkomstaaret 2026 (reguleringstal 137,3): "Bundskatteprocent Bundskatteprocent på Christiansø (§ 6, stk. 2) - - 12,01 pct. 4,01 pct. 12,01 pct. 4,01 pct." -- text 12.01 x 100 = 1201. Reviewed. -/
theorem anchor_DKTax_p2026_bundRate : (DKTax.p2026.bundRate) = 1201 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/svmn_psl_20261212.txt (sha256 1c1ad0b062ed500c, offset 970), in force: Skatteministeriet (svmn.dk), Satser og beloebsgraenser i personskatteloven, 2026 column (page of 23-10-2026, fetched 12 Dec 2026): PSL as amended by lov 482/2024 par. 1 and lov 1691/2024, in force for indkomstaaret 2026 (reguleringstal 137,3): 2026 = 55.000 kr.: "Bundfradrag for positiv nettokapitalindkomst i mellemskattegrundlag - ugifte - ægtepar (2 x bundfradrag for ugifte) (§ 7, stk. 1) 40.000 kr. (80.000 kr.) 55.000 kr. 110.000 kr." -- text 55000 x 1 = 55000. Reviewed. -/
theorem anchor_DKTax_p2026_kapGrund : (DKTax.p2026.kapGrund) = 55000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/svmn_psl_20261212.txt (sha256 1c1ad0b062ed500c, offset 1170), in force: Skatteministeriet (svmn.dk), Satser og beloebsgraenser i personskatteloven, 2026 column (page of 23-10-2026, fetched 12 Dec 2026): PSL as amended by lov 482/2024 par. 1 and lov 1691/2024, in force for indkomstaaret 2026 (reguleringstal 137,3): 2026 = 7,5 pct., 641.200 kr.: "Mellemskat - Mellemskatteprocent - Mellemskattegrænse (§ 7, stk. 2) 467.000 kr. 7,5 pct. 641.200 kr." -- text 7.5 x 100 = 750. Reviewed. -/
theorem anchor_DKTax_p2026_topRate : (DKTax.p2026.topRate) = 750 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/svmn_psl_20261212.txt (sha256 1c1ad0b062ed500c, offset 1170), in force: Skatteministeriet (svmn.dk), Satser og beloebsgraenser i personskatteloven, 2026 column (page of 23-10-2026, fetched 12 Dec 2026): PSL as amended by lov 482/2024 par. 1 and lov 1691/2024, in force for indkomstaaret 2026 (reguleringstal 137,3): 2026 = 7,5 pct., 641.200 kr.: "Mellemskat - Mellemskatteprocent - Mellemskattegrænse (§ 7, stk. 2) 467.000 kr. 7,5 pct. 641.200 kr." -- text 641200 x 1 = 641200. Reviewed. -/
theorem anchor_DKTax_p2026_topThreshold : (DKTax.p2026.topThreshold) = 641200 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/svmn_psl_20261212.txt (sha256 1c1ad0b062ed500c, offset 1292), in force: Skatteministeriet (svmn.dk), Satser og beloebsgraenser i personskatteloven, 2026 column (page of 23-10-2026, fetched 12 Dec 2026): PSL as amended by lov 482/2024 par. 1 and lov 1691/2024, in force for indkomstaaret 2026 (reguleringstal 137,3): 2026 topskat 7,5 pct. above 777.900 kr., toptopskat 5 pct. above 2.592.700 kr.: "Topskat - Topskatteprocent - Topskattegrænse (§ 7 a, stk. 2) 566.500 kr. 7,5 pct. 777.900 kr. 7,5 pct. 800.500 kr. Toptopskat - Toptopskatteprocent - Toptopskattegrænse (§ 8, stk. 2) 1.888.300 kr. 5 pct. 2.592.700 kr.". Reviewed. -/
theorem anchor_DKTax_p2026_extraBands : DKTax.p2026.extraBands = [(777900, 7 * 100 + 50), (2592700, 5 * 100)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/svmn_psl_20261212.txt (sha256 1c1ad0b062ed500c, offset 1531), in force: Skatteministeriet (svmn.dk), Satser og beloebsgraenser i personskatteloven, 2026 column (page of 23-10-2026, fetched 12 Dec 2026): PSL as amended by lov 482/2024 par. 1 and lov 1691/2024, in force for indkomstaaret 2026 (reguleringstal 137,3): 2026 = 27 / 42 pct., 79.400 kr.: "Aktieindkomst - Skattesats, laveste trin - Skattesats, højeste trin - Progressionsgrænse for beskatning af aktieindkomst (§ 8 a, stk. 1 og 2) 57.800 kr. 63.400 kr. 27 pct. 42 pct. 79.400 kr." -- text 27 x 100 = 2700. Reviewed. -/
theorem anchor_DKTax_p2026_aktieLow : (DKTax.p2026.aktieLow) = 2700 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/svmn_psl_20261212.txt (sha256 1c1ad0b062ed500c, offset 1531), in force: Skatteministeriet (svmn.dk), Satser og beloebsgraenser i personskatteloven, 2026 column (page of 23-10-2026, fetched 12 Dec 2026): PSL as amended by lov 482/2024 par. 1 and lov 1691/2024, in force for indkomstaaret 2026 (reguleringstal 137,3): 2026 = 27 / 42 pct., 79.400 kr.: "Aktieindkomst - Skattesats, laveste trin - Skattesats, højeste trin - Progressionsgrænse for beskatning af aktieindkomst (§ 8 a, stk. 1 og 2) 57.800 kr. 63.400 kr. 27 pct. 42 pct. 79.400 kr." -- text 42 x 100 = 4200. Reviewed. -/
theorem anchor_DKTax_p2026_aktieHigh : (DKTax.p2026.aktieHigh) = 4200 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/svmn_psl_20261212.txt (sha256 1c1ad0b062ed500c, offset 1531), in force: Skatteministeriet (svmn.dk), Satser og beloebsgraenser i personskatteloven, 2026 column (page of 23-10-2026, fetched 12 Dec 2026): PSL as amended by lov 482/2024 par. 1 and lov 1691/2024, in force for indkomstaaret 2026 (reguleringstal 137,3): 2026 = 27 / 42 pct., 79.400 kr.: "Aktieindkomst - Skattesats, laveste trin - Skattesats, højeste trin - Progressionsgrænse for beskatning af aktieindkomst (§ 8 a, stk. 1 og 2) 57.800 kr. 63.400 kr. 27 pct. 42 pct. 79.400 kr." -- text 79400 x 1 = 79400. Reviewed. -/
theorem anchor_DKTax_p2026_aktieLimit : (DKTax.p2026.aktieLimit) = 79400 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/svmn_psl_20261212.txt (sha256 1c1ad0b062ed500c, offset 1977), in force: Skatteministeriet (svmn.dk), Satser og beloebsgraenser i personskatteloven, 2026 column (page of 23-10-2026, fetched 12 Dec 2026): PSL as amended by lov 482/2024 par. 1 and lov 1691/2024, in force for indkomstaaret 2026 (reguleringstal 137,3): 2026 = 54.100 kr.: "Personfradrag (§ 10, stk. 1) 39.350 kr. 54.100 kr." -- text 54100 x 1 = 54100. Reviewed. -/
theorem anchor_DKTax_p2026_pf : (DKTax.p2026.pf) = 54100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/svmn_psl_20261212.txt (sha256 1c1ad0b062ed500c, offset 2346), in force: Skatteministeriet (svmn.dk), Satser og beloebsgraenser i personskatteloven, 2026 column (page of 23-10-2026, fetched 12 Dec 2026): PSL as amended by lov 482/2024 par. 1 and lov 1691/2024, in force for indkomstaaret 2026 (reguleringstal 137,3): "Skatteloft for personlig indkomst (§ 19, stk. 1) - 44,57 pct. 44,57 pct." -- text 44.57 x 100 = 4457. Reviewed. -/
theorem anchor_DKTax_p2026_skatteloft : (DKTax.p2026.skatteloft) = 4457 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/svmn_psl_20261212.txt (sha256 1c1ad0b062ed500c, offset 2579), in force: Skatteministeriet (svmn.dk), Satser og beloebsgraenser i personskatteloven, 2026 column (page of 23-10-2026, fetched 12 Dec 2026): PSL as amended by lov 482/2024 par. 1 and lov 1691/2024, in force for indkomstaaret 2026 (reguleringstal 137,3): 2026 reguleringstal 137,3: "Beregnet reguleringstal efter § 20 Se også Reguleringstallet i PSL § 20 - en historik oversigt - 137,3 141,3". Reviewed. -/
theorem anchor_DKTax_p2026_rt : DKTax.p2026.rt = 1373 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/svmn_ll_20261212.txt (sha256 909c1fea2a4bcb5f, offset 6288), in force: Skatteministeriet (svmn.dk), Satser og beloebsgraenser i ligningsloven, 2026 column (fetched 12 Dec 2026): LL as in force for indkomstaaret 2026: 2026 = 63.300 kr.: "Maksimalt beskæftigelsesfradrag (§ 9 J, stk. 2) 46.100 kr. 63.300 kr." -- text 63300 x 1 = 63300. Reviewed. -/
theorem anchor_DKTax_p2026_bfCap : (DKTax.p2026.bfCap) = 63300 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/svmn_ll_20261212.txt (sha256 909c1fea2a4bcb5f, offset 13038), in force: Skatteministeriet (svmn.dk), Satser og beloebsgraenser i ligningsloven, 2026 column (fetched 12 Dec 2026): LL as in force for indkomstaaret 2026: "Beskæftigelsesfradrag (§ 9 J, stk. 2) 12,75 pct." -- text 12.75 x 100 = 1275. Reviewed. -/
theorem anchor_DKTax_p2026_bfRate : (DKTax.p2026.bfRate) = 1275 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/svmn_ll_20261212.txt (sha256 909c1fea2a4bcb5f, offset 6369), in force: Skatteministeriet (svmn.dk), Satser og beloebsgraenser i ligningsloven, 2026 column (fetched 12 Dec 2026): LL as in force for indkomstaaret 2026: 2026 = 50.600 kr.: "Maksimalt ekstra beskæftigelsesfradrag til enlige forsørgere (§ 9 J, stk. 4) 36.800 kr. 50.600 kr." -- text 50600 x 1 = 50600. Reviewed. -/
theorem anchor_DKTax_p2026_enligCap : (DKTax.p2026.enligCap) = 50600 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/svmn_ll_20261212.txt (sha256 909c1fea2a4bcb5f, offset 13098), in force: Skatteministeriet (svmn.dk), Satser og beloebsgraenser i ligningsloven, 2026 column (fetched 12 Dec 2026): LL as in force for indkomstaaret 2026: "Ekstra beskæftigelsesfradrag til enlige forsørgere (§ 9 J, stk. 4) 11,5 pct." -- text 11.5 x 100 = 1150. Reviewed. -/
theorem anchor_DKTax_p2026_enligRate : (DKTax.p2026.enligRate) = 1150 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/svmn_ll_20261212.txt (sha256 909c1fea2a4bcb5f, offset 6580), in force: Skatteministeriet (svmn.dk), Satser og beloebsgraenser i ligningsloven, 2026 column (fetched 12 Dec 2026): LL as in force for indkomstaaret 2026: 2026 = 235.200 kr., 3.100 kr.: "Bundgrænse for grundlaget for beregning af jobfradrag (§ 9 K, stk. 1) 171.300 kr. 235.200 kr. 242.100 kr. Maksimalt jobfradrag (§ 9 K, stk. 2) 2.200 kr. 3.100 kr." -- text 235200 x 1 = 235200. Reviewed. -/
theorem anchor_DKTax_p2026_jobStart : (DKTax.p2026.jobStart) = 235200 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/svmn_ll_20261212.txt (sha256 909c1fea2a4bcb5f, offset 6580), in force: Skatteministeriet (svmn.dk), Satser og beloebsgraenser i ligningsloven, 2026 column (fetched 12 Dec 2026): LL as in force for indkomstaaret 2026: 2026 = 235.200 kr., 3.100 kr.: "Bundgrænse for grundlaget for beregning af jobfradrag (§ 9 K, stk. 1) 171.300 kr. 235.200 kr. 242.100 kr. Maksimalt jobfradrag (§ 9 K, stk. 2) 2.200 kr. 3.100 kr." -- text 3100 x 1 = 3100. Reviewed. -/
theorem anchor_DKTax_p2026_jobCap : (DKTax.p2026.jobCap) = 3100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/svmn_ll_20261212.txt (sha256 909c1fea2a4bcb5f, offset 6753), in force: Skatteministeriet (svmn.dk), Satser og beloebsgraenser i ligningsloven, 2026 column (fetched 12 Dec 2026): LL as in force for indkomstaaret 2026: 2026 = 87.800 kr.: "Maksimalt grundlag for ekstra pensionsfradrag (§ 9 L, stk. 1) 63.900 kr. 87.800 kr." -- text 87800 x 1 = 87800. Reviewed. -/
theorem anchor_DKTax_p2026_pensCap : (DKTax.p2026.pensCap) = 87800 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/svmn_psl_20261212.txt (sha256 1c1ad0b062ed500c, offset 2039), in force: Skatteministeriet (svmn.dk), Satser og beloebsgraenser i personskatteloven, 2026 column (page of 23-10-2026, fetched 12 Dec 2026): PSL as amended by lov 482/2024 par. 1 and lov 1691/2024, in force for indkomstaaret 2026 (reguleringstal 137,3): "Kompensation for reduktion af skatteværdien af negativ nettokapitalindkomst - Kompensationsprocent - Beløbsgrænse for kompensation (§ 11, stk. 1 og 2) - - 8 pct. 50.000 kr. 8 pct. 50.000 kr." -- text 8 x 100 = 800. Reviewed. -/
theorem anchor_DKTax_p2026_negKapRate : (DKTax.p2026.negKapRate) = 800 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/svmn_psl_20261212.txt (sha256 1c1ad0b062ed500c, offset 2039), in force: Skatteministeriet (svmn.dk), Satser og beloebsgraenser i personskatteloven, 2026 column (page of 23-10-2026, fetched 12 Dec 2026): PSL as amended by lov 482/2024 par. 1 and lov 1691/2024, in force for indkomstaaret 2026 (reguleringstal 137,3): "Kompensation for reduktion af skatteværdien af negativ nettokapitalindkomst - Kompensationsprocent - Beløbsgrænse for kompensation (§ 11, stk. 1 og 2) - - 8 pct. 50.000 kr. 8 pct. 50.000 kr." -- text 50000 x 1 = 50000. Reviewed. -/
theorem anchor_DKTax_p2026_negKapLimit : (DKTax.p2026.negKapLimit) = 50000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/svmn_psl_20261212.txt (sha256 1c1ad0b062ed500c, offset 2419), in force: Skatteministeriet (svmn.dk), Satser og beloebsgraenser i personskatteloven, 2026 column (page of 23-10-2026, fetched 12 Dec 2026): PSL as amended by lov 482/2024 par. 1 and lov 1691/2024, in force for indkomstaaret 2026 (reguleringstal 137,3): "Skatteloft for positiv nettokapitalindkomst (§ 19, stk. 2) - 42,0 pct. 42,0 pct." -- text 42.0 x 100 = 4200. Reviewed. -/
theorem anchor_DKTax_p2026_kapLoft : (DKTax.p2026.kapLoft) = 4200 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/svmn_ll_20261212.txt (sha256 909c1fea2a4bcb5f, offset 13307), in force: Skatteministeriet (svmn.dk), Satser og beloebsgraenser i ligningsloven, 2026 column (fetched 12 Dec 2026): LL as in force for indkomstaaret 2026: "Jobfradrag (§ 9 K, stk. 2) 4,5 pct." -- text 4.5 x 100 = 450. Reviewed. -/
theorem anchor_DKTax_p2026_jobRate : (DKTax.p2026.jobRate) = 450 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/svmn_ll_20261212.txt (sha256 909c1fea2a4bcb5f, offset 7507), in force: Skatteministeriet (svmn.dk), Satser og beloebsgraenser i ligningsloven, 2026 column (fetched 12 Dec 2026): LL as in force for indkomstaaret 2026: "Maksimalt fradrag for udgifter til kontingenter til arbejdsgiverforeninger, fagforeninger og andre faglige sammenslutninger (§ 13, stk. 1) - 7.000 kr. 7.000 kr." -- text 7000 x 1 = 7000. Reviewed. -/
theorem anchor_DKTax_p2026_unionCap : (DKTax.p2026.unionCap) = 7000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/svmn_ambl_20261212.txt (sha256 048993cea7a74e23, offset 670), in force: Skatteministeriet (svmn.dk), Satser og beloebsgraenser i arbejdsmarkedsbidragsloven, 2026 column (fetched 12 Dec 2026): AMBL par. 1: "Bidragssats (§ 1) 8,0 pct. 8,0 pct." -- text 8.0 x 100 = 800. Reviewed. -/
theorem anchor_DKTax_p2026_amRate : (DKTax.p2026.amRate) = 800 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dst_pskat_101_20261212.csv (sha256 cefc20a30851b714, offset 128), in force: Danmarks Statistik, statbank table PSKAT (official municipal income tax rates under kommunal indkomstskattelov par. 6), Koebenhavn, fetched 12 Dec 2026 from api.statbank.dk: 2026 = 23,39 pct.: "København;Kommunal udskrivningsprocent;2026;23,39". Reviewed. -/
theorem anchor_DKTax_cph26_munRate7 : DKTax.Loopholes.cph26.munRate7 = 2339 * 1000 ∧ DKTax.p2026.munRate7 = 2339 * 1000 := by decide
