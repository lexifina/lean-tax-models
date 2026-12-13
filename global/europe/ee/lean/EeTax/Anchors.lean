import EeTax.Params

/-!
# EeTax: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x100, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/rt_sms_121112026038.txt (sha256 6eb66a65d84a6b67, offset 34026), in force: Sotsiaalmaksuseadus § 7 (1), Riigi Teataja redaktsioon RT I 21.11.2026, 38 (kehtiv 1.12.2026-31.12.2026; same wording in the 2026 versions from 1.1.2026): "Sotsiaalmaksu määr on 33 protsenti maksustatavalt summalt.". Reviewed. -/
theorem anchor_EeTax_socialTax : EeTax.socialTax = 33 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/rt_tums_118122025017.txt (sha256 f72f24b9a262d6e3, offset 17118), in force: Tulumaksuseadus § 4 lg 1 (22 %) and lg 1^1 (tax objects of § 1 lg 3, i.e. distributed profit, §§ 49-52: base divided by 0,78), Riigi Teataja terviktekst 118122025017 in force 1.1.2026: "§ 4. Maksumäärad balance history link (1) Tulumaksu määr, välja arvatud lõigetes 2 ja 5 ning § 43 lõikes 4 nimetatud juhtudel, on 22%. [ RT I, 30.06.2023, 107 - jõust. 01.01.2025] balance history link (1 1 ) Paragrahvi 1 lõigetes 2, 3, 4 ja 6‒8 nimetatud maksuobjekti puhul jagatakse maksustatav summa enne maksumääraga korrutamist arvuga 0,78,". Reviewed. -/
theorem anchor_EeTax_cit : EeTax.rate = 22 * 100 ∧ EeTax.citNum = 22 ∧ EeTax.citDen = 78 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/rt_tums_118122025017.txt (sha256 f72f24b9a262d6e3, offset 106246), in force: TuMS § 23 lg 1, terviktekst 118122025017 in force 1.1.2026 (lg 2-5 kehtetu from 1.1.2026): "§ 23. Maksuvaba tulu balance history link (1) Residendist füüsilise isiku maksustamisperioodi tulust arvatakse maha maksuvaba tulu 8400 eurot.". Reviewed. -/
theorem anchor_EeTax_exemption2026 : EeTax.exemption2026 = 8400 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/rt_tums_120122024005.txt (sha256 e5305baf6a4f23f9, offset 4997), in force: Tulumaksuseadus, Riigi Teataja terviktekst RT I 20.12.2024, 5 (akt 120122024005), in force 1.1.2025-31.8.2025 (the 1.9.2025 and 1.10.2025 redactions leave these provisions unchanged): § 4(1): "§4(1) Tulumaksu määr, välja arvatud lõigetes 2 ja 5 ning § 43 lõikes 4 nimetatud juhtudel, on 22%." -- text 22 x 100 = 2200. Reviewed. -/
theorem anchor_EeTax_rate : EeTax.rate = 2200 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/rt_tums_120122024005.txt (sha256 e5305baf6a4f23f9, offset 88229), in force: Tulumaksuseadus, Riigi Teataja terviktekst RT I 20.12.2024, 5 (akt 120122024005), in force 1.1.2025-31.8.2025 (the 1.9.2025 and 1.10.2025 redactions leave these provisions unchanged): § 23(1)-(2), 7848 - 7848 / 10 800 x (tulu - 14 400): the taper ratio 7848/10 800 = 109/150: "§23(1) Residendist füüsilise isiku maksustamisperioodi tulust arvatakse maha maksuvaba tulu 7848 eurot, arvestades lõiget 2. Nimetatud maksuvaba tulu ei kohaldata alates maksustamisperioodist, kui füüsiline isik jõuab vanaduspensioniikka. [RT I 2022-12-16 5 116122022005 2023-01-01] §23(2) Kui tulu on suurem kui 14 400 eurot, arvutatakse maksuvaba tulu summa järgmise valemi kohaselt: 7848 – 7848 / ". Reviewed. -/
theorem anchor_EeTax_basicExemption_2025 : EeTax.basicExemption.full = 7848 * 100 ∧ EeTax.basicExemption.start = 14400 * 100 ∧ EeTax.basicExemption.num * 10800 = 7848 * EeTax.basicExemption.den := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/rt_tums_120122024005.txt (sha256 e5305baf6a4f23f9, offset 149540), in force: Tulumaksuseadus, Riigi Teataja terviktekst RT I 20.12.2024, 5 (akt 120122024005), in force 1.1.2025-31.8.2025 (the 1.9.2025 and 1.10.2025 redactions leave these provisions unchanged): § 42(1), monthly 654 - 654 / 900 x (väljamakse - 1200): "enne kinnipeetava tulumaksu arvutamist maha summa, mis on arvutatud järgmise valemi kohaselt: 654 – 654 / 900 × (väljamakse – 1200). Nimetatud summa ei või olla väiksem kui null ja suurem kui 654.". Reviewed. -/
theorem anchor_EeTax_monthlyExemption_2025 : EeTax.monthlyExemption.full = 654 * 100 ∧ EeTax.monthlyExemption.start = 1200 * 100 ∧ EeTax.monthlyExemption.num * 900 = 654 * EeTax.monthlyExemption.den := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/rt_tums_120122024005.txt (sha256 e5305baf6a4f23f9, offset 90438), in force: Tulumaksuseadus, Riigi Teataja terviktekst RT I 20.12.2024, 5 (akt 120122024005), in force 1.1.2025-31.8.2025 (the 1.9.2025 and 1.10.2025 redactions leave these provisions unchanged): § 23^5(1) (RT I 2024-06-19 1, from 1.1.2025): "arvatakse tema maksustamisperioodi maksustatavast tulust maha maksuvaba tulu 9312 eurot." -- text 9312 x 100 = 931200. Reviewed. -/
theorem anchor_EeTax_pensionAgeExemption : EeTax.pensionAgeExemption = 931200 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/rt_reg_124092024004.txt (sha256 773fb2d4d65fb767, offset 427), in force: Vabariigi Valitsuse määrus RT I 24.09.2024, 4 (akt 124092024004) § 1(1), under TKindlS § 41(4): the 2025-2028 employee rate: "Kindlustatu töötuskindlustusmakse määr aastatel 2025–2028 on 1,6 protsenti" -- text 1.6 x 100 = 160. Reviewed. -/
theorem anchor_EeTax_uiEmployee : EeTax.uiEmployee = 160 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/rt_kops_103122024015.txt (sha256 35627970a3478b4c, offset 12537), in force: Kogumispensionide seadus, Riigi Teataja akt 103122024015 (in force in 2025), § 9(1): "§9(1) Makse määr on 2% käesoleva seaduse § 7 lõikes 1 nimetatud tasudelt, kui kohustatud isik ei ole valinud käesoleva paragrahvi lõikes 2 sätestatud muud makse määra." -- text 2 x 100 = 200. Reviewed. -/
theorem anchor_EeTax_pillar2Default : EeTax.pillar2Default = 200 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/rt_res2025_123122024014.txt (sha256 77d8432be6e8a80f, offset 3663), in force: 2025. aasta riigieelarve seadus (RT III, akt 123122024014) § 2(7): the 2025 kuumäär under SMS § 2^1 (FIE minimum: SMS § 2(5) 12 x kuumäär): "§2(7) Sotsiaalmaksuseaduse § 2^1 alusel kehtestatav sotsiaalmaksu maksmise aluseks olev kuumäär on 820 eurot." -- text 820 x 100 = 82000. Reviewed. -/
theorem anchor_EeTax_kuumaar : EeTax.kuumaar = 82000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/rt_tums_120122024005.txt (sha256 e5305baf6a4f23f9, offset 36866), in force: Tulumaksuseadus akt 120122024005 (in force 1.1-31.8.2025) § 14(5^3): FIE income divided by 1,33: "§14(5^3) Füüsilisest isikust ettevõtja maksustamisperioodi ettevõtlustulust tehakse ettevõtlusega seotud mahaarvamised ning saadud summa jagatakse enne maksumääraga korrutamist 1,33-ga". Reviewed. -/
theorem anchor_EeTax_fieDiv_2025 : EeTax.fieDivNum * 133 = 100 * EeTax.fieDivDen := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/rt_alammaar_121122024026.txt (sha256 65892965ed27b820, offset 323), in force: Vabariigi Valitsuse määrus nr 87 (19.12.2024), RT I 21.12.2024 (akt 121122024026) § 1, in force 1.1.2025-31.3.2026: kuutasu alammäär 886 eurot (the FIE ceiling of SMS § 2(1) p5 is 10 x 12 of it): "Kehtestada tunnitasu alammääraks 5,31 eurot ja kuutasu alammääraks täistööajaga töötamise korral 886 eurot." -- text 886 x 100 = 88600. Reviewed. -/
theorem anchor_EeTax_minWage2025 : EeTax.minWage2025 = 88600 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ee_tums_para-004_gl_20261212.md (sha256 483a9099b81a858a, offset 116), in force: Global law estonia-law@35709bb (Riigi Teataja terviktekst; law/ee_*_gl_20261212.md + ARCHIVE_INDEX): TuMS § 4 (1¹) divisor 0,78 (with § 4 (1) 22 %), unchanged since 1.1.2025, in force throughout 2026: "(1¹) Paragrahvi 1 lõigetes 2, 3, 4 ja 6‒8 nimetatud maksuobjekti puhul jagatakse maksustatav summa enne maksumääraga korrutamist arvuga 0,78". Reviewed. -/
theorem anchor_EeTax_citDen_a22 : EeTax.citDen = 78 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ee_tums_para-028b2_gl_20261212.md (sha256 e412d25c65d27bd1, offset 48), in force: Global law estonia-law@35709bb (Riigi Teataja terviktekst; law/ee_*_gl_20261212.md + ARCHIVE_INDEX): TuMS § 28² (1) up to 1200 eurot, unchanged since 1.1.2024: "(1) Paragrahvides 26 ja 27 sätestatud mahaarvamisi võib maksustamisperioodil teha kokku kuni 1200 eurot maksumaksja kohta". Reviewed. -/
theorem anchor_EeTax_dedCap_a22 : EeTax.dedCap = 1200 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ee_tums_para-028b2_gl_20261212.md (sha256 e412d25c65d27bd1, offset 171), in force: Global law estonia-law@35709bb (Riigi Teataja terviktekst; law/ee_*_gl_20261212.md + ARCHIVE_INDEX): TuMS § 28² (1) not more than 50 %: "kuid mitte rohkem kui 50% ulatuses maksumaksja sama maksustamisperioodi Eestis maksustatavast tulust". Reviewed. -/
theorem anchor_EeTax_dedPct_a22 : EeTax.dedPct = 50 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ee_tums_para-028_gl_20261212.md (sha256 97dfa9b2ca46f68e, offset 2473), in force: Global law estonia-law@35709bb (Riigi Teataja terviktekst; law/ee_*_gl_20261212.md + ARCHIVE_INDEX): TuMS § 28 (2) up to 15 % of taxable income, unchanged since 27.3.2023: "(2) Lõikes 1 nimetatud summasid võib maha arvata kuni 15% ulatuses maksumaksja sama maksustamisperioodi Eestis maksustatavast tulust, millest on tehtud 6. peatükis lubatud mahaarvamised, kuid mitte rohkem kui 6000 eurot.". Reviewed. -/
theorem anchor_EeTax_p3Pct_a22 : EeTax.p3Pct = 15 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ee_tums_para-028_gl_20261212.md (sha256 97dfa9b2ca46f68e, offset 2473), in force: Global law estonia-law@35709bb (Riigi Teataja terviktekst; law/ee_*_gl_20261212.md + ARCHIVE_INDEX): TuMS § 28 (2) not more than 6000 eurot: "(2) Lõikes 1 nimetatud summasid võib maha arvata kuni 15% ulatuses maksumaksja sama maksustamisperioodi Eestis maksustatavast tulust, millest on tehtud 6. peatükis lubatud mahaarvamised, kuid mitte rohkem kui 6000 eurot.". Reviewed. -/
theorem anchor_EeTax_p3Cap_a22 : EeTax.p3Cap = 6000 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ee_phs_para-017_gl_20261212.md (sha256 5b601f91b355e3f4, offset 555), in force: Global law estonia-law@35709bb (Riigi Teataja terviktekst; law/ee_*_gl_20261212.md + ARCHIVE_INDEX): PHS § 17 (3) 80 eurot for the first and second child, unchanged through 2026 (the 1.10.2026 amendment leaves (3) as it was): "(3) Lapsetoetuse suurus pere esimese ja teise lapse kohta on 80 eurot.". Reviewed. -/
theorem anchor_EeTax_childAllowance12_a22 : EeTax.childAllowance12 = 80 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ee_phs_para-017_gl_20261212.md (sha256 5b601f91b355e3f4, offset 20), in force: Global law estonia-law@35709bb (Riigi Teataja terviktekst; law/ee_*_gl_20261212.md + ARCHIVE_INDEX): PHS § 17 (1) from birth until age 19: "(1) Lapsetoetuse saamise õigus on igal lapsel sündimisest kuni 19-aastaseks saamiseni.". Reviewed. -/
theorem anchor_EeTax_childAgeLimit_a22 : EeTax.childAgeLimit = 19 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ee_phs_para-021_gl_20261212.md (sha256 ade74c360bc23662, offset 313), in force: Global law estonia-law@35709bb (Riigi Teataja terviktekst; law/ee_*_gl_20261212.md + ARCHIVE_INDEX): PHS § 21 (2) 450 eurot, unchanged since 1.1.2024: "(2) Lasterikka pere toetuse suurus kolme kuni kuut last kasvatavale perele on 450 eurot.". Reviewed. -/
theorem anchor_EeTax_largeFamily3to6_a22 : EeTax.largeFamily3to6 = 450 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ee_phs_para-021_gl_20261212.md (sha256 ade74c360bc23662, offset 402), in force: Global law estonia-law@35709bb (Riigi Teataja terviktekst; law/ee_*_gl_20261212.md + ARCHIVE_INDEX): PHS § 21 (3) 650 eurot, unchanged since 1.1.2024: "(3) Lasterikka pere toetuse suurus seitset või enamat last kasvatavale perele on 650 eurot.". Reviewed. -/
theorem anchor_EeTax_largeFamily7_a22 : EeTax.largeFamily7 = 650 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ee_tums_para-023_v2021_gl_20261212.md (sha256 5dbbccf70703a26d, offset 23), in force: TuMS § 23 (1)-(2) as in force 1.1.2021-31.12.2022 (Global law estonia-law@54fc543, law/ee_tums_para-023_v2021_gl_20261212.md + ARCHIVE_INDEX), the model's tax years up to 2022: 6000 eurot, tapering above 14 400 by 6000 / 10 800 (= 5 / 9): "(1) Residendist füüsilise isiku maksustamisperioodi tulust arvatakse maha maksuvaba tulu 6000 eurot, arvestades lõiget 2. (2) Kui tulu on suurem kui 14 400 eurot, arvutatakse maksuvaba tulu summa järgmise valemi kohaselt: 6000 – 6000 / 10 800 × (tulu summa – 14 400). Seejuures ei või maksuvaba tulu olla väiksem kui null ja suurem kui 6000.". Reviewed. -/
theorem anchor_EeTax_exemption2022_a22 : EeTax.exemption2022.full = 6000 * 100 ∧ EeTax.exemption2022.start = 14400 * 100 ∧ EeTax.exemption2022.num * 10800 = EeTax.exemption2022.den * 6000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ee_tums_para-023b1_v2020_gl_20261212.md (sha256 5bfde2eedefcf1f1, offset 305), in force: TuMS § 23¹ (1) as in force 1.1.2020-31.12.2023, repealed 1.1.2024 (Global law estonia-law@742bc9a, law/ee_tums_para-023b1_v2020_gl_20261212.md + ARCHIVE_INDEX), the model's tax years up to 2023: 1848 eurot for the second child: "Täiendava maksuvaba tulu summa on 1848 eurot teise lapse kohta ja 3048 eurot alates kolmandast lapsest.". Reviewed. -/
theorem anchor_EeTax_childExtra2_a22 : EeTax.childExtra2 = 1848 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ee_tums_para-023b1_v2020_gl_20261212.md (sha256 5bfde2eedefcf1f1, offset 305), in force: TuMS § 23¹ (1) as in force 1.1.2020-31.12.2023, repealed 1.1.2024 (Global law estonia-law@742bc9a, law/ee_tums_para-023b1_v2020_gl_20261212.md + ARCHIVE_INDEX), the model's tax years up to 2023: 3048 eurot from the third child: "Täiendava maksuvaba tulu summa on 1848 eurot teise lapse kohta ja 3048 eurot alates kolmandast lapsest.". Reviewed. -/
theorem anchor_EeTax_childExtra3_a22 : EeTax.childExtra3 = 3048 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ee_tums_para-023b4_v2020_gl_20261212.md (sha256 fc736a10feb98815, offset 129), in force: TuMS § 23⁴ (1), (3) as in force 1.1.2020-31.12.2023, repealed 1.1.2024 (Global law estonia-law@db0cf17, law/ee_tums_para-023b4_v2020_gl_20261212.md + ARCHIVE_INDEX), the model's tax years up to 2023: 2160 eurot: "residendist abikaasa eest täiendav maksuvaba tulu 2160 eurot, kui residendist füüsilise isiku ja tema abikaasa maksustamisperioodi § 23 lõikes 3 nimetatud tulu kokku ei ületa 50 400 eurot". Reviewed. -/
theorem anchor_EeTax_spouseExtra_a22 : EeTax.spouseExtra = 2160 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ee_tums_para-023b4_v2020_gl_20261212.md (sha256 fc736a10feb98815, offset 129), in force: TuMS § 23⁴ (1), (3) as in force 1.1.2020-31.12.2023, repealed 1.1.2024 (Global law estonia-law@db0cf17, law/ee_tums_para-023b4_v2020_gl_20261212.md + ARCHIVE_INDEX), the model's tax years up to 2023: joint income not over 50 400 eurot: "residendist abikaasa eest täiendav maksuvaba tulu 2160 eurot, kui residendist füüsilise isiku ja tema abikaasa maksustamisperioodi § 23 lõikes 3 nimetatud tulu kokku ei ületa 50 400 eurot". Reviewed. -/
theorem anchor_EeTax_spouseCap_a22 : EeTax.spouseCap = 50400 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ee_phs_para-019_v2024_gl_20261212.md (sha256 e3ab4c83b566fdfb, offset 468), in force: PHS § 19 (3) as in force 1.1.2024-31.8.2026 (Global law estonia-law@9678ca18, law/ee_phs_para-019_v2024_gl_20261212.md + ARCHIVE_INDEX): 80 eurot a month, January-August 2026: "(3) Üksikvanema lapse toetuse suurus on 80 eurot.". Reviewed.Q5. -/
theorem anchor_EeTax_singleParentAllowance_mq5 : EeTax.singleParentAllowance = 80 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ee_phs_para-019_gl_20261212.md (sha256 4192a16a7b14a6c2, offset 468), in force: PHS § 19 (3) as amended by RT I, 11.07.2026, 8 (adopted 17.6.2026), in force from 1.9.2026 (Global law estonia-law@f5319e08, current text @35709bb, law/ee_phs_para-019_gl_20261212.md + ARCHIVE_INDEX): 100 eurot a month: "(3) Üksikvanema lapse toetuse suurus on 100 eurot.". Reviewed.Q5. -/
theorem anchor_EeTax_singleParentAllowanceSep2026_mq5 : EeTax.singleParentAllowanceSep2026 = 100 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ee_phs_para-019_gl_20261212.md (sha256 4192a16a7b14a6c2, offset 468), in force: PHS § 19 (3): 80 eurot to 31.8.2026 (law/ee_phs_para-019_v2024_gl_20261212.md), 100 eurot from 1.9.2026 (RT I, 11.07.2026, 8): 2026 = 8 x 80 + 4 x 100, 2027 = 12 x 100 a child: "(3) Üksikvanema lapse toetuse suurus on 100 eurot.". Reviewed.Q5. -/
theorem anchor_EeTax_singleParentAnnualFor_2026_mq5 : EeTax.singleParentAnnualFor 2026 = (8 * 80 + 4 * 100) * 100 ∧ EeTax.singleParentAnnualFor 2027 = 12 * 100 * 100 ∧ EeTax.singleParentAnnualFor 2025 = 12 * 80 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ee_emta_tax_rates_2024-2026_en_20261128.txt (sha256 2d73f68e8c8991b2, offset 5787), in force: EMTA, "Tax rates" (emta.ee, rates 2024-2026 and minimum wages since 1996, fetched 28.11.2026; copied by A25 from exchange/law/EE + ARCHIVE_INDEX), 2026: monthly rate of the minimum social tax obligation 886 euros: "The rate of social tax is 33 per cent. The monthly rate of the minimum social tax obligation is 886 euros". Reviewed. -/
theorem anchor_EeTax_kuumaar2026_a25 : EeTax.kuumaar2026 = 88600 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ee_emta_tax_rates_2024-2026_en_20261128.txt (sha256 2d73f68e8c8991b2, offset 5964), in force: EMTA, "Tax rates" (emta.ee, rates 2024-2026 and minimum wages since 1996, fetched 28.11.2026; copied by A25 from exchange/law/EE + ARCHIVE_INDEX), 2026: employer 0.8 %: "The unemployment insurance premium rates are 1.6% for the employee and 0.8% for the employer". Reviewed. -/
theorem anchor_EeTax_uiEmployer_a25 : EeTax.uiEmployer = 80 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ee_emta_tax_rates_2024-2026_en_20261128.txt (sha256 2d73f68e8c8991b2, offset 16807), in force: EMTA, "Tax rates" (emta.ee, rates 2024-2026 and minimum wages since 1996, fetched 28.11.2026; copied by A25 from exchange/law/EE + ARCHIVE_INDEX): minimum monthly wage from 1.4.2026 946 euros (Government Regulation No 36 of 23.03.2026): "Since 1 April 2026 the minimum hourly wage rate is 5,67 euros per hour. The minimum monthly wage in the case of full-time working time is 946 euros.". Reviewed. -/
theorem anchor_EeTax_minWage2026Apr_a25 : EeTax.minWage2026Apr = 94600 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ee_rpks_para-007_gl_20261212.md (sha256 fe996623f4abfcc3, offset 60), in force: RPKS § 7 (1) (last amended 1.6.2022; Riigi Teataja 111072026061 in force from 1.10.2026); transitional ages of (1^1) apply to persons born 1953-1960 only, not modelled (input field pensionAgeYears): "on isikul, kes on saanud 65-aastaseks ja kellel on vähemalt 15-aastane Eestis omandatud". Reviewed. -/
theorem anchor_EeTax_pensionAgeYears_o7 : EeTax.pensionAgeYears = 65 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ee_phs_para-017_gl_20261212.md (sha256 5b601f91b355e3f4, offset 558), in force: PHS § 17 (3), Riigi Teataja 111072026059 (unchanged through 2026): 2026 value: "(3) Lapsetoetuse suurus pere esimese ja teise lapse kohta on 80 eurot.". Reviewed. -/
theorem anchor_EeTax_childAllowance12For_2026_o7 : EeTax.childAllowance12For 2026 = 80 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ee_phs_para-021_gl_20261212.md (sha256 ade74c360bc23662, offset 315), in force: PHS § 21 (2), unchanged since 1.1.2024: 2026 value: "(2) Lasterikka pere toetuse suurus kolme kuni kuut last kasvatavale perele on 450 eurot.". Reviewed. -/
theorem anchor_EeTax_largeFamily3to6For_2026_o7 : EeTax.largeFamily3to6For 2026 = 450 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ee_phs_para-021_gl_20261212.md (sha256 ade74c360bc23662, offset 405), in force: PHS § 21 (3), unchanged since 1.1.2024: 2026 value: "(3) Lasterikka pere toetuse suurus seitset või enamat last kasvatavale perele on 650 eurot.". Reviewed. -/
theorem anchor_EeTax_largeFamily7For_2026_o7 : EeTax.largeFamily7For 2026 = 650 * 100 := by decide
