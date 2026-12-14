import BgTax.Params

/-!
# BgTax: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x100, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zbdoo2025_art009_bglaw_75dd2a7977a6.md (sha256 d3e8384f11bb43c7, offset 9), in force: ЗБДОО 2025 чл. 9 (in force for 2025): 1.1-31.3 minimum self-insured 933, maximum 3 750 лв.; from 1.4 1 077 and 4 130 лв.: "Определят се следните размери на месечния осигурителен доход за 2025 г.: 1. от 1 януари до 31 март: а) минимален месечен размер на осигурителния доход по основни икономически дейности и квалификационни групи професии съгласно приложение № 1; б) минимален месечен размер на осигурителния доход за самоосигуряващите се лица - 933 лв.; в) максимален месечен размер на осигурителния доход - 3 750 лв.; 2.". Reviewed. -/
theorem anchor_BgTax_insurable_2025 : (List.range 12).all (fun m => BgTax.maxInsurable m == (if m < 3 then 3750 * 100 else 4130 * 100) && BgTax.minSelfInsured m == (if m < 3 then 933 * 100 else 1077 * 100)) = true := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/pms359_2024_art001_bglaw_75dd2a7977a6.md (sha256 9ef6a982d92d537d, offset 18), in force: ПМС № 359/2024 чл. единствен, ал. 1 (from 1.1.2025): "(1) Определя от 1 януари 2025 г. размер на минималната месечна работна заплата за страната 1077 лв.". Reviewed. -/
theorem anchor_BgTax_minWage_2025 : BgTax.minWage = 1077 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zbnzok2025_art002_bglaw_75dd2a7977a6.md (sha256 65d94f08cc035717, offset 9), in force: ЗБНЗОК 2025 чл. 2: the 2025 health contribution rate 8 % (paid in full by the self-insured; the employee/employer split of ЗЗО чл. 40 is not anchored): "Размерът на задължителната здравноосигурителна вноска за 2025 г. е 8 на сто.". Reviewed. -/
theorem anchor_BgTax_seHealth_2025 : BgTax.seHealth = 8 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zdbrb2025_art014_bglaw_75dd2a7977a6.md (sha256 f7280517514fa17e, offset 116834), in force: ЗДБРБ 2025 чл. 64, ал. 1-4 (2025: limits 710 / 760 лв. full and to 810 / 860 лв. at 80 %, Jan-Mar / from April; monthly amounts 50 / 110 / 165 / 175 лв. + 20 лв. per further child): "Чл. 64. (1) Средномесечният доход по чл. 4 от Закона за семейни помощи за деца за 2025 г. е: 1. от 1 януари до 31 март - 810 лв.; 2. от 1 април - 860 лв. (2) Средномесечният доход по чл. 4а, ал. 2, т. 1 от Закона за семейни помощи за деца за 2025 г. е: 1. от 1 януари до 31 март - 710 лв.; 2. от 1 април - 760 лв. (3) Средномесечният доход по чл. 4а, ал. 2, т. 2 от Закона за семейни помощи за деца з". Reviewed. -/
theorem anchor_BgTax_allowance_2025 : (List.range 12).all (fun m => BgTax.allowanceFullLimit m == (if m < 3 then 710 * 100 else 760 * 100) && BgTax.allowancePartLimit m == (if m < 3 then 810 * 100 else 860 * 100)) = true ∧ BgTax.allowanceFull 1 = 50 * 100 ∧ BgTax.allowanceFull 2 = 110 * 100 ∧ BgTax.allowanceFull 3 = 165 * 100 ∧ BgTax.allowanceFull 4 = 175 * 100 ∧ BgTax.allowanceFull 5 = (175 + 20) * 100 ∧ BgTax.allowanceFull 6 = (175 + 2 * 20) * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zdbrb2025_art014_bglaw_75dd2a7977a6.md (sha256 f7280517514fa17e, offset 117864), in force: ЗДБРБ 2025 чл. 64, ал. 5: "(5) Размерът на месечните помощи за отглеждане на дете по чл. 7, ал. 1 от Закона за семейни помощи за деца за 2025 г. за семействата със средномесечен доход на член от семейството за предходните 12 месеца съгласно ал. 3 е 80 на сто от размера на помощта, определен в ал. 4.". Reviewed. -/
theorem anchor_BgTax_allowancePartRate_2025 : BgTax.allowancePartRate = 80 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zdbrb2025_art014_bglaw_75dd2a7977a6.md (sha256 f7280517514fa17e, offset 121159), in force: ЗДБРБ 2025 чл. 64, ал. 18 (and ал. 19 for grade 8: also 300 лв.): "(18) Размерът на еднократната помощ за ученици по чл. 10а от Закона за семейни помощи за деца за учебната 2025 - 2026 г. е 300 лв.". Reviewed. -/
theorem anchor_BgTax_schoolGrant_2025 : BgTax.schoolGrant = 300 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zdbrb2025_art014_bglaw_75dd2a7977a6.md (sha256 f7280517514fa17e, offset 174483), in force: ЗДБРБ 2025 ПЗР § 3, ал. 1 (the 2025 child relief, overriding the codified ЗДДФЛ чл. 22в amounts): "§ 3. (1) При ползване на данъчното облекчение за деца по чл. 22в от Закона за данъците върху доходите на физическите лица за 2025 г. сумата, която се приспада от годишните данъчни основи по чл. 17 от същия закон, е при: 1. едно ненавършило пълнолетие дете - в размер на 6 000 лв.; 2. две ненавършили пълнолетие деца - в размер на 12 000 лв.; 3. три и повече ненавършили пълнолетие деца - в размер на ". Reviewed. -/
theorem anchor_BgTax_childRelief_2025 : BgTax.childRelief 1 = 6000 * 100 ∧ BgTax.childRelief 2 = 12000 * 100 ∧ BgTax.childRelief 3 = 18000 * 100 ∧ BgTax.childRelief 4 = 18000 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/kso_cons_dv68_2026_bglaw_b74fc06bac24.md (sha256 ff7a9b2855d89281, offset 48795), in force: КСО (NSSI consolidated text to ДВ бр. 68/2026 via Global law bulgaria-law) чл. 6 ал. 3 т. 8 а) (last changed ДВ 106/2013, in force 2025): employee pension share 7,9 % for persons born before 1.1.1960, plus 2 x 0,44 from ал. 1 т. 4 (record anchor_BgTax_pensionIncrease_2025) = 8,78 %: "8. (нова - ДВ, бр. 105 от 2006 г., изм., бр. 109 от 2008 г., в сила от 1.01.2009 г., бр. 99 от 2009 г., в сила от 1.01.2010 г., бр. 98 от 2010 г., в сила от 1.01.2011 г., доп., бр. 106 от 2013 г., в сила от 1.01.2014 г.) от 1 януари 2011 г. осигурителната вноска за фонд "Пенсии" за лицата, родени преди 1 януари 1960 г., както и за лицата по чл. 127, ал. 5, работещи по трудови правоотношения, се ра". Reviewed. -/
theorem anchor_BgTax_eePensionPre1960_2025 : BgTax.eePensionPre1960 = 790 + 2 * 44 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/kso_cons_dv68_2026_bglaw_b74fc06bac24.md (sha256 ff7a9b2855d89281, offset 48795), in force: КСО (NSSI consolidated text to ДВ бр. 68/2026 via Global law bulgaria-law) чл. 6 ал. 3 т. 8 а) (in force 2025): self-insured born before 1.1.1960 17,8 %, plus the 2 x 1 point increases of ал. 1 т. 4 = 19,8 %: "8. (нова - ДВ, бр. 105 от 2006 г., изм., бр. 109 от 2008 г., в сила от 1.01.2009 г., бр. 99 от 2009 г., в сила от 1.01.2010 г., бр. 98 от 2010 г., в сила от 1.01.2011 г., доп., бр. 106 от 2013 г., в сила от 1.01.2014 г.) от 1 януари 2011 г. осигурителната вноска за фонд "Пенсии" за лицата, родени преди 1 януари 1960 г., както и за лицата по чл. 127, ал. 5, работещи по трудови правоотношения, се ра". Reviewed. -/
theorem anchor_BgTax_sePensionPre1960_2025 : BgTax.sePensionPre1960 = 1780 + 2 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/kso_cons_dv68_2026_bglaw_b74fc06bac24.md (sha256 ff7a9b2855d89281, offset 49506), in force: КСО (NSSI consolidated text to ДВ бр. 68/2026 via Global law bulgaria-law) чл. 6 ал. 3 т. 9 а) (last changed ДВ 98/2010, in force 2025): employee pension share 5,7 % for persons born after 31.12.1959, plus 2 x 0,44 from ал. 1 т. 4 = 6,58 %: "9. (нова - ДВ, бр. 109 от 2008 г., в сила от 1.01.2009 г., изм., бр. 99 от 2009 г., в сила от 1.01.2010 г., бр. 98 от 2010 г., в сила от 1.01.2011 г.) от 1 януари 2011 г. осигурителната вноска за фонд "Пенсии" за лицата, родени след 31 декември 1959 г., се разпределя, както следва: а) 5,7 на сто за сметка на осигуреното лице, а за самоосигуряващото се лице - 12,8 на сто;". Reviewed. -/
theorem anchor_BgTax_eePension1960_2025 : BgTax.eePension1960 = 570 + 2 * 44 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/kso_cons_dv68_2026_bglaw_b74fc06bac24.md (sha256 ff7a9b2855d89281, offset 49506), in force: КСО (NSSI consolidated text to ДВ бр. 68/2026 via Global law bulgaria-law) чл. 6 ал. 3 т. 9 а) (in force 2025): self-insured born after 31.12.1959 12,8 %, plus the 2 x 1 point increases of ал. 1 т. 4 = 14,8 %: "9. (нова - ДВ, бр. 109 от 2008 г., в сила от 1.01.2009 г., изм., бр. 99 от 2009 г., в сила от 1.01.2010 г., бр. 98 от 2010 г., в сила от 1.01.2011 г.) от 1 януари 2011 г. осигурителната вноска за фонд "Пенсии" за лицата, родени след 31 декември 1959 г., се разпределя, както следва: а) 5,7 на сто за сметка на осигуреното лице, а за самоосигуряващото се лице - 12,8 на сто;". Reviewed. -/
theorem anchor_BgTax_sePension1960_2025 : BgTax.sePension1960 = 1280 + 2 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/kso_cons_dv68_2026_bglaw_b74fc06bac24.md (sha256 ff7a9b2855d89281, offset 45395), in force: КСО (NSSI consolidated text to ДВ бр. 68/2026 via Global law bulgaria-law) чл. 6 ал. 1 т. 4 (ДВ 107/2014, 61/2015; in force 2025): the pension contribution rose by 1 point from 1.1.2017 and by 1 point from 1.1.2018, of which 0,44 each time on the insured person: "осигурителната вноска за фонд "Пенсии" се увеличава, както следва: а) от 1 януари 2017 г. – с 1 процентен пункт, от който 0,56 за сметка на осигурителя и 0,44 за сметка на осигуреното лице; б) от 1 януари 2018 г. – с 1 процентен пункт, от който 0,56 за сметка на осигурителя и 0,44 за сметка на осигуреното лице;". Reviewed. -/
theorem anchor_BgTax_pensionIncrease_2025 : BgTax.eePensionPre1960 - 790 = 2 * 44 ∧ BgTax.eePension1960 - 570 = 2 * 44 ∧ BgTax.sePensionPre1960 - 1780 = 2 * 100 ∧ BgTax.sePension1960 - 1280 = 2 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/kso_cons_dv68_2026_bglaw_b74fc06bac24.md (sha256 ff7a9b2855d89281, offset 45834), in force: КСО (NSSI consolidated text to ДВ бр. 68/2026 via Global law bulgaria-law) чл. 6 ал. 1 т. 5 (in force 2025): 3,5 % for the fund Общо заболяване и майчинство, split 60:40 by ал. 3 т. 7 = 1,4 % on the employee: "3,5 на сто за фонд "Общо заболяване и майчинство"; 6. (предишна т. 4". Reviewed. -/
theorem anchor_BgTax_eeGim_2025 : BgTax.eeGim = 350 * 40 / 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/kso_cons_dv68_2026_bglaw_b74fc06bac24.md (sha256 ff7a9b2855d89281, offset 48658), in force: КСО (NSSI consolidated text to ДВ бр. 68/2026 via Global law bulgaria-law) чл. 6 ал. 3 т. 7 (ДВ 109/2008, from 1.1.2009; in force 2025): Общо заболяване и майчинство and Безработица split 60:40; ал. 1 т. 6: Безработица 'едно на сто' = 1 % -> 0,4 % on the employee: "от 1 януари 2009 г. осигурителната вноска за фондовете "Общо заболяване и майчинство" и "Безработица" се разпределя в съотношение 60:40;". Reviewed. -/
theorem anchor_BgTax_eeUnemployment_2025 : BgTax.eeUnemployment = 100 * 40 / 100 ∧ BgTax.eeGim * 60 = (350 - BgTax.eeGim) * 40 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/kso_cons_dv68_2026_bglaw_b74fc06bac24.md (sha256 ff7a9b2855d89281, offset 538788), in force: КСО (NSSI consolidated text to ДВ бр. 68/2026 via Global law bulgaria-law) чл. 157 ал. 3 т. 1 (ДВ 61/2015, from 1.1.2016; in force 2025): universal pension fund, 2,2 % on the insured person: "От 1 януари 2009 г. вноските за универсални пенсионни фондове се разпределят между осигурителите и осигурените лица, както следва: 1. (доп. - ДВ, бр. 100 от 2010 г., в сила от 1.01.2011 г., изм., бр. 61 от 2015 г., в сила от 1.01.2016 г.) за сметка на осигуреното лице - 2,2 на сто;". Reviewed. -/
theorem anchor_BgTax_eeUpf_2025 : BgTax.eeUpf = 220 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/kso_cons_dv68_2026_bglaw_b74fc06bac24.md (sha256 ff7a9b2855d89281, offset 538097), in force: КСО (NSSI consolidated text to ДВ бр. 68/2026 via Global law bulgaria-law) чл. 157 ал. 1 т. 1 в) (in force 2025): universal pension fund 5 % from 2007; ал. 5: the self-insured pay it in full: "Размерът на осигурителните вноски за допълнително задължително пенсионно осигуряване е: 1. за универсален пенсионен фонд: а) за 2005 г. - 3 на сто; б) за 2006 г. - 4 на сто; в) от 2007 г. - 5 на сто;". Reviewed. -/
theorem anchor_BgTax_seUpf_2025 : BgTax.seUpf = 500 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/bg_zddfl_nra_consolidated_202609_20261128.txt (sha256 fd1d048c44e05c6b, offset 113797), in force: ЗДДФЛ, consolidated text published by the НАП ("ЗДДФЛ септември 2026") чл. 48 ал. 1 (ДВ 113/2007, in force since 1.1.2008, unamended since; in force 2025 and 2026): 10 на сто: "Чл. 48. (Изм. - ДВ, бр. 113 от 2007 г., в сила от 01.01.2008 г.) (1) Размерът на данъка върху общата годишна данъчна основа се определя, като общата годишна данъчна основа по чл. 17 се умножи по данъчна ставка 10 на сто." -- text 10 x 100 = 1000. Reviewed. -/
theorem anchor_BgTax_pitRate : BgTax.pitRate = 1000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/bg_zddfl_nra_consolidated_202609_20261128.txt (sha256 fd1d048c44e05c6b, offset 71397), in force: ЗДДФЛ, НАП consolidated text Sept 2026, чл. 29 ал. 1 т. 3 (wording from ДВ 52/2022, in force 1.1.2023; the ДВ 30/2026 change touches only т. 2 б. "г"; in force 2025): 25 на сто: "с 25 на сто за доходи от упражняване на свободна професия извън тази по т. 2, буква "г" или възнаграждения по извънтрудови правоотношения." -- text 25 x 100 = 2500. Reviewed. -/
theorem anchor_BgTax_freelanceExpenseRate : BgTax.freelanceExpenseRate = 2500 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zzo_cons_dv68_2026_bglaw_b74fc06bac24.md (sha256 b6cc319d997d9063, offset 62056), in force: Two texts (ANCHOR_GUIDE, Decided 13 Dec): ЗЗО чл. 40 ал. 1 т. 1 (consolidated to ДВ 68/2026; split employer:insured "2010 г. и следващите години - 60:40") x ЗБНЗОК 2025 чл. 2 (law/zbnzok2025_art002_bglaw_75dd2a7977a6.md, sha256 65d94f08cc035717, "Размерът на задължителната здравноосигурителна вноска за 2025 г. е 8 на сто."): insured share 8 % x 40/100 = 3,2 % (320 in rate units x100): "- 2005 г. - 70:30; - 2006 г. - 65:35; - 2007 г. - 65:35; - 2008 г. - 60:40; - 2009 г. - 60:40; - 2010 г. и следващите години - 60:40;". Reviewed. -/
theorem anchor_BgTax_eeHealth_2025_f1 : BgTax.eeHealth = 8 * 100 * 40 / 100 := by decide
