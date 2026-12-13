import DkGlobal.AtpMonthly
import DkGlobal.Consumption
import DkGlobal.Corporate
import DkGlobal.CxxConcepts
import DkGlobal.Other
import DkGlobal.Property
import DkGlobal.Social
import DkGlobal.Y2026.Property
import DkGlobal.Y2026.Wealth

/-!
# DkGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sel_lbk2025_279.txt (sha256 48cdccf2371f639f, offset 188570), in force: Selskabsskatteloven, LBK nr. 279 af 13/03/2025 (retsinformation.dk), § 17, stk. 1: 22 pct.: "§ 17. Indkomstskatten for de i § 1, stk. 1, nr. 1-2 i og 3 a-5 b, og § 3, stk. 7, nævnte selskaber og foreninger m.v. (selskabsskatten) beregnes af den skattepligtige indkomst og udgør 22 pct.". Reviewed. -/
theorem anchor_DkGlobal_Corporate_cit : DkGlobal.Corporate.cit.sched = TaxKernel.Schedule.flat (22 * 100) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/momsl_lbk2024_209.txt (sha256 9a382b3f4bb856b6, offset 80862), in force: Momsloven, LBK nr. 209 af 26/02/2024 (retsinformation.dk), § 33: 25 pct.: "§ 33. Afgiften udgør 25 pct. af afgiftsgrundlaget.". Reviewed. -/
theorem anchor_DkGlobal_Consumption_vat : DkGlobal.Consumption.vat.standard = 25 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tinglysningsafgift_lbk2025_307.txt (sha256 d9fa10f614fa43b7, offset 8165), in force: Tinglysningsafgiftsloven, LBK nr. 307 af 13/03/2025, § 4, stk. 1: 1.850 kr. og 0,6 pct. af ejerskiftesummen; points 1 000 000 and 2 500 000: "For tinglysning af ejerskifte af fast ejendom eller andele heraf udgør afgiften 1.850 kr. og 0,6 pct. af ejerskiftesummen.". Reviewed. -/
theorem anchor_DkGlobal_Property_p7tgl : DkGlobal.Property.p7tgl { kind := .home, price := 1000000 } = 1850 + 6 * 1000000 / 1000 ∧ DkGlobal.Property.p7tgl { kind := .land, price := 2500000 } = 1850 + 6 * 2500000 / 1000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/spiritus_par002_mirror.md (sha256 7e82c6e52b6fd891, offset 22), in force: spiritusafgiftsloven (lbk 1988/634, mirror; § 2 last changed 2018-02-15), in force 2026; the 2026 key uses excise (perUnitNum 150 / perUnitDen 1, on pure alcohol): "Afgiften udgør 150 kr. pr. liter 100 pct. ætanolstyrke". Reviewed. -/
theorem anchor_DkGlobal_Consumption_spirits150 : (DkGlobal.Consumption.excise.rates.find? (fun r => r.good == .spirits)).map (fun r => (r.perUnitNum, r.perUnitDen, r.onPureAlcohol)) = some (150, 1, true) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dk_skat_forskerskat_20261127.html (sha256 401a8a82289f7c67, offset 38600), in force: skat.dk, forskerskatteordningen (KSL § 48 E), page fetched 2026-11-27: minimum guaranteed monthly salary for 2026: "garanteret månedsløn på mindst 67.300 kr. i 2027 (65.400 kr. i 2026)". Reviewed. -/
theorem anchor_DkGlobal_CxxConcepts_monthly : DkGlobal.CxxConcepts.monthly "2026" = 65400 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/braendstof_par003c_mirror.md (sha256 4e9eaf829a751450, offset 2755), in force: brændstofforbrugsafgiftsloven (lov 1997/360, last changed 2025-05-29) § 3 c stk. 1 A (højst 58: 390 kr; over 645: 13.650 kr per 6 months) and stk. 3, 2. pkt. (+17,2 % from 2026, rounded up to 10 kr). LAW_FIX O4: the 2026 key now uses p11dkA26 (p11dkAFor); p11dkA stays the 2025 table (+6,5 %): "Fra og med kalenderåret 2026 forhøjes de i stk. 1 under A angivne beløb for CO2-baseret afgift med 17,2 pct.". Reviewed. -/
theorem anchor_DkGlobal_Other_p11dkA26 : (DkGlobal.Other.p11dkAFor 2026).amount 58 = 2 * ((390 * 1172 + 9999) / 10000 * 10) ∧ (DkGlobal.Other.p11dkAFor 2026).amount 646 = 2 * ((13650 * 1172 + 9999) / 10000 * 10) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/skat_gaver_2026_20261211.txt (sha256 5f7fd08d4c4cf640, offset 647), in force: Skattestyrelsen (skat.dk) Gaver: så meget må du give i 2026: tax-free gifts to the closest family up to 80.600 kr. in 2026, gaveafgift 15 % (boafgiftsloven §§ 22-23, amount regulated under PSL § 20): "Du kan frit give gaver op til 80.600 kr. i 2026 (76.900 kr. i 2025) til et familiemedlem i din nærmeste familie, dog ikke svigerbørn.". Reviewed. -/
theorem anchor_DkGlobal_Y2026_Wealth_gift26 : DkGlobal.Y2026.Wealth.gift26.classes.map (fun c => (c.allowance, c.sched)) = [(80600, TaxKernel.Schedule.flat (15 * 100))] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/borger_arveregler_2026_20261211.txt (sha256 e992b2c6bbf8171d, offset 3196), in force: borger.dk (official public portal) Arveregler og afgifter: boafgift 15 % above 392.300 kr. in 2026 (boafgiftsloven § 1, regulated bundfradrag); others pay a further 25 % after deducting the 15 % (15 + 25 % x 85 % = 36.25 %): "Boet skal betale 15 procent boafgift af den del af arven, der er større end 392.300 kr. i 2026 (346.000 kr. i 2025), som den nærmeste familie arver (afdødes børn, børnebørn, oldebørn, tipoldebørn, forældre, fraskilte ægtefælle og samlevende i mere end to år). ​ Boet skal af arv til alle andre yderligere betale 25 procent i afgift. 15-procentsafgiften fratrækkes". Reviewed. -/
theorem anchor_DkGlobal_Y2026_Wealth_bo26 : DkGlobal.Y2026.Wealth.bo26.classes.map (fun c => (c.allowance, c.sched)) = [(392300, TaxKernel.Schedule.flat (15 * 100)), (392300, TaxKernel.Schedule.flat (15 * 100 + 25 * (10000 - 15 * 100) / 100))] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sel_lbk2025_279.txt (sha256 48cdccf2371f639f, offset 30934), in force: Selskabsskatteloven (LBK nr. 279 af 13.3.2025, the latest consolidation, retsinformation.dk, law/sel_lbk2025_279.txt, in law/ but never compared for this definition) § 2, stk. 8: dividends (litra c) 22 %, interest on controlled debt (litra d, the model: stake above 50 %) 22 %, royalties (litra g) 22 %; the 0 entries are income outside § 2, stk. 1 (other interest, services): "Indkomstskatten i medfør af stk. 1, litra c, udgør 22 pct. af de samlede udbytter, medmindre andet følger af 3.-10. pkt. Indkomstskatten udgør 44 pct. af udbytter af aktier omfattet af aktieavancebeskatningslovens §§ 4 A eller 4 B, når udbyttets retmæssige ejer er skattemæssigt hjemmehørende i et af de i ligningslovens § 5 H, stk. 2, anførte lande. Indkomstskatten udgør 15 pct. af udbytter, hvis d". Reviewed. -/
theorem anchor_DkGlobal_Corporate_p8wht_a22 : DkGlobal.Corporate.p8wht.rules.map (fun r => r.rateBp) = [22 * 100, 22 * 100, 0, 22 * 100, 0] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ksl_lbk2024_460.txt (sha256 4f32b56187b9d91a, offset 24995), in force: Kildeskatteloven (LBK nr. 460 af 2024, retsinformation.dk, law/ksl_lbk2024_460.txt, in law/ but never compared for this definition; the latest consolidation, as Global law denmark-law love.csv also lists; amending acts after it were not read for these two paragraphs) § 2, stk. 11: dividends 27 %, stk. 12: royalties 22 %; the 0 entries are interest and services, not in § 2, stk. 1 for individuals: "Stk. 11. Indkomstskatten i medfør af stk. 1, nr. 6, udgør 27 pct. af de samlede udbytter, medmindre andet følger af 2.-6. pkt. Indkomstskatten udgør 44 pct. af udbyttet af hovedaktionæraktier, jf. aktieavancebeskatningslovens § 4, når udbyttets retmæssige ejer er skattemæssigt hjemmehørende i et af de i ligningslovens § 5 H, stk. 2, anførte lande. Indkomstskatten udgør 15 pct. af udbytte, hvis den". Reviewed. -/
theorem anchor_DkGlobal_Corporate_p9whti_a22 : DkGlobal.Corporate.p9whti.rules.map (fun r => r.rateBp) = [27 * 100, 0, 22 * 100, 0] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dk_lifeindenmark_atp_rates_2026_private_20261127.txt (sha256 409c2501f00ccdd0, offset 1180), in force: ATP Contribution Rates 2026 for the Private Sector (lifeindenmark.dk, the public information portal, ATP Livslang Pension; copied by A25 from exchange/law/DK + ARCHIVE_INDEX): employees paid monthly, A-contribution: at least 117 hours 99,00 + 198,00; 78-117 hours 66,00 + 132,00; 39-78 hours 33,00 + 66,00; under 39 hours 0 (employee 1/3, employer 2/3; the rates of BEK 1621/2023); employer share in hundredths of DKK for 2026: "Employees paid monthly (Work hours per month) Employee's share (1/3) Employer's share (2/3) Total A-contribution DKK At least 117 timer (full-time) 99,00 198,00 297,00 At least 78 - under 117 (2/3 working time) 66,00 132,00 198,00 At least 39 - under 78 (1/3 working time) 33,00 66,00 99,00 Less than 39 hours 0,00 0,00 0,00". Reviewed. -/
theorem anchor_DkGlobal_AtpMonthly_monthlyCents_2026_a25 : DkGlobal.AtpMonthly.monthlyCents 2026 117 = 198 * 100 ∧ DkGlobal.AtpMonthly.monthlyCents 2026 78 = 132 * 100 ∧ DkGlobal.AtpMonthly.monthlyCents 2026 39 = 66 * 100 ∧ DkGlobal.AtpMonthly.monthlyCents 2026 38 = 0 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dk_lifeindenmark_atp_rates_2026_private_20261127.txt (sha256 409c2501f00ccdd0, offset 1180), in force: ATP Contribution Rates 2026 for the Private Sector (lifeindenmark.dk, the public information portal, ATP Livslang Pension; copied by A25 from exchange/law/DK + ARCHIVE_INDEX): employees paid monthly, A-contribution: at least 117 hours 99,00 + 198,00; 78-117 hours 66,00 + 132,00; 39-78 hours 33,00 + 66,00; under 39 hours 0 (employee 1/3, employer 2/3; the rates of BEK 1621/2023); full-time employer share 12 x 198 a year: "Employees paid monthly (Work hours per month) Employee's share (1/3) Employer's share (2/3) Total A-contribution DKK At least 117 timer (full-time) 99,00 198,00 297,00 At least 78 - under 117 (2/3 working time) 66,00 132,00 198,00 At least 39 - under 78 (1/3 working time) 33,00 66,00 99,00 Less than 39 hours 0,00 0,00 0,00". Reviewed. -/
theorem anchor_DkGlobal_Social_atpEmployer_a25 : DkGlobal.Social.atpEmployer 500000 = 12 * 198 ∧ DkGlobal.Social.atpEmployer 0 = 0 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dk_svmn_ejendomsskatteloven_satser_2026-2027_20261128.txt (sha256 2f4150a3acad96bc, offset 947), in force: Skatteministeriet, Satser og beløbsgrænser i ejendomsskatteloven (svmn.dk, 27.8.2026; copied by A25 from exchange/law/DK + ARCHIVE_INDEX), § 22: columns grundbeløb / 2026 / 2027: 2026 alm. 5,1 promille, progressiv 14 promille above 9.007.000 kr. (bp): "Ejendomsværdiskattesatser Alm. ejendomsværdiskattesats Progressiv ejendomsværdiskattesats Progressionsgrænse (§ 22, stk. 2) - - 9.200.000 kr. 2) 5,1 promille 14 promille 9.007.000 kr. 5,1 promille 14 promille 9.007.000 kr.". Reviewed. -/
theorem anchor_DkGlobal_Y2026_Property_evs26_a25 : DkGlobal.Y2026.Property.evs26.sched = TaxKernel.Schedule.ofList [(0, 51), (9007000, 14 * 10)] := by decide
