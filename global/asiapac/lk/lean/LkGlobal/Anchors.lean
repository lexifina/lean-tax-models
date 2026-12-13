import LkGlobal.Capital
import LkGlobal.Consumption
import LkGlobal.Corporate
import LkGlobal.CxeConcepts
import LkGlobal.Excise
import LkGlobal.Periods
import LkGlobal.Y2026.Pit
import LkGlobal.Y2026.Req18VatFinServ
import LkGlobal.Y2026.Req53TrustCgt
import LkGlobal.Y2026.TrustGains

/-!
# LkGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lk_ira_amend11_2026_mirror.md (sha256 e0edd8cdd6dd1e3a, offset 42384), in force: Inland Revenue (Amendment) Act No. 11 of 2026 s. 36 (1), amending IRA 2017 First Schedule para. 1 (2) (a): gains from realisation of investment assets 10 % before / 15 % from the date the Bill became an Act (s. 1 (2); endorsed 2026-06-03, parliament.lk G6420): "(1) in item (a) of sub-paragraph (2) of paragraph 1 of that Schedule, by the substitution for the words and figures "at the rate of 10%;", of the following: - "at the rate of - (i) 10%, prior to the date on which the provisions referred to in subsection (2) of section 1 come into operation; and (ii) 15%". Reviewed. -/
-- provenance: statute (IRA (Amendment) Act No. 11 of 2026 s. 36 (1): 10 % / 15 %)
theorem anchor_LkGlobal_Y2026_Pit_gainsRateOn_o5 : LkGlobal.Y2026.Pit.gainsRateOn "2026-06-02" = 1000 ∧ LkGlobal.Y2026.Pit.gainsRateOn "2026-06-03" = 1500 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lk_ira_amend11_2026_mirror.md (sha256 e0edd8cdd6dd1e3a, offset 43236), in force: Inland Revenue (Amendment) Act No. 11 of 2026 s. 36 (3), amending IRA 2017 First Schedule para. 3 (2) (a) (trusts): 10 % before / 30 % from 2026-06-03 (s. 1 (2); endorsed 2026-06-03, parliament.lk G6420): "(3) in item (a) of sub-paragraph (2) of paragraph 3 of that Schedule, by the substitution for the words and figures "at the rate of 10%; and", of the following : - "at the rate of - (i) 10%, prior to the date on which the provisions referred to in subsection (2) of section 1 come into operation; and (ii) 30%". Reviewed. -/
-- provenance: statute (IRA (Amendment) Act No. 11 of 2026 s. 36 (3): 10 % / 30 %)
theorem anchor_LkGlobal_Y2026_TrustGains_trustRateOn_o5 : LkGlobal.Y2026.TrustGains.trustRateOn "2026-06-02" = 1000 ∧ LkGlobal.Y2026.TrustGains.trustRateOn "2026-06-03" = 3000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lk_ira_cons2025_ird_wb20260308.txt (sha256 38e7f3c6763fa059, offset 357351), in force: IRA 2017 First Schedule para. 4 (1) (d), IRD consolidation to 2025; Act No. 11 of 2026 s. 36 does not amend para. 4 (1) (only para. 4 (2B) (b) wording); in force 2026: "(d) with effect from April 1, 2023 shall be taxed at the rate of 30%". Reviewed. -/
-- provenance: statute (IRA First Schedule para. 4 (1) (d): 30 %)
theorem anchor_LkGlobal_Corporate_cit_o5 : LkGlobal.Corporate.cit.sched = TaxKernel.Schedule.flat 3000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lk_ira_cons2025_ird_wb20260308.txt (sha256 38e7f3c6763fa059, offset 373642), in force: IRA 2017 First Schedule para. 10 (1) (d) (ii) (b) 10 %, (iv) 14 %, (v) 15 % (s. 84A (1A) payments) and s. 85 (1B) 14 % on service fees to non-residents; IRD consolidation to 2025; Act No. 11 of 2026 does not amend para. 10 or s. 85 (1B); in force 2026: "(ii) interest or discount paid – w.e.f 01.04.2025 (a) with effect from January 1, 2023, but prior to April 1, 2025 - 5%; (b) with effect from April 1, 2025 – 10%, (iii) rent payments made to a resident person where Prior to the aggregate payment exceeds or equal to Rs. 01.10.2023 100,000 per month – 10% on full amount; (iii) rent payments made to a resident person where S18, 4 of 2023 the aggregat". Reviewed. -/
-- provenance: statute (IRA First Schedule para. 10 (1) (d); s. 85 (1B))
theorem anchor_LkGlobal_Corporate_wht_o5 : LkGlobal.Corporate.wht.rules.map (·.rateBp) = [1500, 1000, 1400, 1400] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lk_sscl_amend10_2026_mirror.md (sha256 879d4c51ce797af7, offset 2162), in force: SSCL Act No. 25 of 2022 s. 5 (1) (d) inserted by SSCL (Amendment) Act No. 10 of 2026 s. 3 (3) (endorsed 2026-04-09, parliament.lk G6418): Rs 36 million from 2026-07-01; Rs 60 million before (s. 5 (1) (c)): ""(d) for any period commencing on or after July 1, 2026, the aggregate turnover of such registered person for a period of consecutive four quarters does not exceed thirty-six million rupees". Reviewed. -/
-- provenance: statute (SSCL Act s. 5 (1) (c), (d))
theorem anchor_LkGlobal_Consumption_ssclThreshold_o5 : LkGlobal.Consumption.ssclThreshold { (default : TaxKernel.Global.CanonGlobal) with year := 2026 } = 36000000 ∧ LkGlobal.Consumption.ssclThreshold { (default : TaxKernel.Global.CanonGlobal) with year := 2025 } = 60000000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lk_vat_cons2025.txt (sha256 41ed7e8827f6ec6c, offset 15547), in force: VAT Act No. 14 of 2002 s. 2 (1) (ix) 18 % from 2024-01-01 and s. 10 registration above Rs 60 million in twelve months (Act No. 4 of 2025); VAT (Amendment) Act No. 14 of 2026 changes neither (only s. 25C financial services rate and new ss. 25L-25N); in force 2026: "at the rate of eighteen per centum (of which the tax fraction is [s 2(3) of 16 of 2024] 9/59)". Reviewed. -/
-- provenance: statute (VAT Act s. 2 (1) (ix): 18 %; s. 10: Rs 60 million)
theorem anchor_LkGlobal_Consumption_vat_o5 : LkGlobal.Consumption.vat.standard = 1800 ∧ LkGlobal.Consumption.vat.threshold = 60000000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lk_vat_cons2025.txt (sha256 41ed7e8827f6ec6c, offset 145192), in force: VAT Act No. 14 of 2002, IRD consolidated text up to 2025 (26.12.2025): s. 25A (2) (d) (from 2.5.2016): financial services registration above Rs 3 million a quarter or Rs 12 million in twelve months: "(d) where the value of such supplies for a period of three [s 10 (2) of 20 of months exceeds three million rupees or for a period of 2016 ] twelve months exceeds twelve million rupees". Reviewed. -/
theorem anchor_LkGlobal_Y2026_Req18VatFinServ_regThresholdAnnual : LkGlobal.Y2026.Req18VatFinServ.regThresholdAnnual = 12000000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lk_vat_cons2025.txt (sha256 41ed7e8827f6ec6c, offset 162888), in force: VAT Act No. 14 of 2002, IRD consolidated text up to 2025 (26.12.2025): s. 25C (6): no tax where the value addition of a calendar month does not exceed Rs 75,000: "(6) Notwithstanding the provisions of subsection (2) of Section 25A, no [s 9 of 13 of 2004] tax shall be charged from any person liable to such tax, if the value w.e.f. 1/7/2003 addition calculated in accordance with the provisions of this section does not in respect of any calendar month exceed seventy five thousand rupees.". Reviewed. -/
theorem anchor_LkGlobal_Y2026_Req18VatFinServ_deMinimisMonthly : LkGlobal.Y2026.Req18VatFinServ.deMinimisMonthly = 75000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lk_vat_cons2025.txt (sha256 41ed7e8827f6ec6c, offset 157155), in force: VAT Act No. 14 of 2002, IRD consolidated text up to 2025 (26.12.2025): s. 25C (3) (g): 18 % from 1.1.2022; anchors 2026 dates before 1.7.2026 only (the 20.5 % of VAT (Amendment) Act No. 14 of 2026 is not saved): "(g) commencing on or after January 1, 2022, shall be eighteen per centum.". Reviewed. -/
theorem anchor_LkGlobal_Y2026_Req18VatFinServ_rateBpAt : LkGlobal.Y2026.Req18VatFinServ.rateBpAt "2026-01-01" = 18 * 100 ∧ LkGlobal.Y2026.Req18VatFinServ.rateBpAt "2026-06-30" = 18 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lk_ira_cons2025_ird_wb20260308.txt (sha256 38e7f3c6763fa059, offset 385675), in force: Inland Revenue Act No. 24 of 2017, IRD consolidation (an archived copy 8.3.2026): Third Schedule (f): single gain up to Rs 50,000: "(f) a gain made by a resident individual from the realisation of an investment asset that does not exceed Rs. 50,000 and where the total gains made by the resident individual from the realisation of investment assets in the year of assessment do not exceed Rs. 600,000". Reviewed. -/
theorem anchor_LkGlobal_Y2026_Req53TrustCgt_deMinimisSingleGain : LkGlobal.Y2026.Req53TrustCgt.deMinimisSingleGain = 50000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lk_ira_cons2025_ird_wb20260308.txt (sha256 38e7f3c6763fa059, offset 385675), in force: Inland Revenue Act No. 24 of 2017, IRD consolidation (an archived copy 8.3.2026): Third Schedule (f): total gains of the year up to Rs 600,000: "(f) a gain made by a resident individual from the realisation of an investment asset that does not exceed Rs. 50,000 and where the total gains made by the resident individual from the realisation of investment assets in the year of assessment do not exceed Rs. 600,000". Reviewed. -/
theorem anchor_LkGlobal_Y2026_Req53TrustCgt_deMinimisAnnualTotal : LkGlobal.Y2026.Req53TrustCgt.deMinimisAnnualTotal = 600000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lk_ira_cons2025_ird_wb20260308.txt (sha256 38e7f3c6763fa059, offset 356251), in force: Inland Revenue Act No. 24 of 2017, IRD consolidation (an archived copy 8.3.2026): First Schedule para 3 (2) (a): trust investment-asset gains 10 %; anchors the para 3 (2) schedule before the model commencement date 3.6.2026 only (the later 30 / 15 % rest on an amending Act not saved): "(2) Where a trust’s taxable income includes gains from the realisation of investment assets, then – (a) those gains, shall be taxed to the trust at the rate of 10%;". Reviewed. -/
theorem anchor_LkGlobal_Y2026_Req53TrustCgt_rateBp : LkGlobal.Y2026.Req53TrustCgt.rateBp .para3_2 "2026-01-01" = 10 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lk_ira_cons2025_ird_wb20260308.txt (sha256 38e7f3c6763fa059, offset 411222), in force: Inland Revenue Act No. 24 of 2017, Fifth Schedule para. 1 (a) (ii) (iib), IRD consolidated text incorporating amendments to 31 March 2025 (law/lk_ira_cons2025_ird_wb20260308.txt); Inland Revenue (Amendment) Act No. 11 of 2026 s. 40 (law/lk_ira_amend11_2026_mirror.md) replaces only item (i) of para. 1 (a) (eligible institutions), not the cap in (iib); in force for 2026. Conditions: donation in money: input (charitableDonations); approved charitable institution declared by the Minister: input (not checked); entity cap one-fifth of taxable income: modelled (2000 bp of profit); Rs 500,000 absolute cap, whichever is less: modelled; individual cap (iia) one-third / Rs 75,000: not modelled here; para. 1 (b) donations: not modelled.: "(iib) in the case of an entity, one-fifth of the taxable income of the entity or Rupees five hundred thousand, whichever is l". Reviewed.C. -/
-- provenance: statute (IRA 2017 Fifth Schedule para. 1 (a) (ii) (iib): 'one-fifth of the taxable income of the entity or Rupees five hundred thousand, whichever is less' -> 1/5 = 2000 bp, Rs 500,000)
theorem anchor_LkGlobal_CxeConcepts_params26_o5c : (LkGlobal.CxeConcepts.params26.don.map (fun d => (d.capProfitBp, d.capAbs))) = some (2000, 500000) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lk_excise_notif_01-2025_2418-42.txt (sha256 82bc87325aeaed6c, offset 1621), in force: Excise Ordinance, Excise Notification No. 01/2025, Gazette Extraordinary 2418/42 of 10.1.2025, paras (1)-(11), from 11 January 2025; no later notification replacing these rates found (excise.gov.lk timed out, documents.gov.lk SSL error, mirror searched), so in force for 2026. Conditions: local manufacture / issue from licensed distillery or brewery: modelled (imported := false); strength bands 5 % (malt liquor), 18 % (para 7), 4 % (cider): modelled (abv bands); per litre of alcohol: modelled (onPureAlcohol); export and diplomatic issue relief (paras 10-11): input (sub).: "(4) Malt Liquor of Five per centum (5%) and below of absolute strength as indicated in the label, manufactured in and issued from any licensed brewery established in Sri Lanka shall be levied a duty at the rate of Rupees Five Thousand Seven Hundred and Thirty Five (Rs. 5,735.00) per litre of alcohol". Reviewed.C. -/
-- provenance: statute (Excise Notification 01/2025: (1) 'Rs. 7,244.00', (2) 'Rs. 7,752.00', (3) 'Rs. 7,969.00', (4) 'Rs. 5,735.00', (5) 'Rs. 6,015.00', (6) 'Rs. 5,735.00', (7) 'Rs. 1,567.00', (8) 'Rs. 3,982.00', (9) 'Rs. 4,347.00' per litre of alcohol; (10)-(11) not levied)
theorem anchor_LkGlobal_Excise_liquor_o5c : ((LkGlobal.Excise.rules.filter (fun r => r.name == "Excise duty (liquor)")).map (fun r => r.perUnitNum)) = [0, 0, 0, 0, 5735, 1567, 3982, 4347, 7244, 7752, 7969, 5735, 6015] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lk_ira_cons2025_ird_wb20260308.txt (sha256 38e7f3c6763fa059, offset 42380), in force: Inland Revenue Act No. 24 of 2017 s. 20 (1), IRD consolidated text to 31 March 2025; unchanged by Act No. 11 of 2026; in force for 2026: year of assessment 2026/27 = 1 April 2026 to 31 March 2027. Event period (calendar year) is the model's event-date convention: not from the text.: "20. (1) The year of assessment means the period of twelve months Year of commencing on the first day of April of any year and ending assessment on the thirty first day of March in the immediately succ". Reviewed.C. -/
-- provenance: statute (IRA s. 20 (1): 'twelve months commencing on the first day of April of any year and ending on the thirty first day of March in the immediately succeeding year')
theorem anchor_LkGlobal_periods_o5c : (LkGlobal.periods.map (fun p => (p.key, p.annualFrom, p.annualTo))) = [(2025, 20250401, 20260331), (2026, 20260401, 20270331)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lk_espa_order_2418-43_20250110.txt (sha256 1f7db3e7bce1fa64, offset 3997), in force: Excise (Special Provisions) Act No. 13 of 1989, Order in Gazette Extraordinary 2418/43 of 10.1.2025, Schedule I, HS 2402.20.20-.60, in effect from 11 January 2025 (para. 3); still in force in 2026: Order 2478/06 of 3.3.2026 (law/lk_espa_order_2478-06_20260303.pdf) amends Order 2418/43 only by inserting HS 8450.20, and the Customs tariff guide updated 3.11.2026 chapter 24 (law/lk_customs_tariff_ch24_20261103.pdf) prints the same Rs figures. Conditions: cigarettes containing tobacco: modelled (good); length band by HS sub-heading: input (sub); per 1000 cigarettes: modelled (perUnitDen 1000). The 1-10 Jan 2025 rates (Order 2364/36) are pre-2026 and not anchored here.: "2402.20.20 Cigarettes, each not exceeding 60 mm in length Rs.19,350/ - per 1000 cigarettes 2402.20.30 Cigarettes, each exceeding 60 mm but not Rs.50,150/ - per 1000 cigarettes exceeding 67 mm in length 2402.20.40 Cigarettes, each exceeding 67 mm but not Rs.71,450/ - per 1000 cigarettes exceeding 72 mm in length 2402.20.50 Cigarettes, each exceeding 72 mm but not Rs.81,000/ - per 1000 cigarettes exceed". Reviewed.C. -/
-- provenance: statute (ESPA Order 2418/43 Sch. I: 'Rs.19,350/- per 1000 cigarettes' (<=60 mm), 'Rs.50,150/-' (60-67), 'Rs.71,450/-' (67-72), 'Rs.81,000/-' (72-84), 'Rs.90,050/-' (>84 mm), in effect 11.1.2025)
theorem anchor_LkGlobal_Excise_cig_o5c : ((LkGlobal.Excise.rules.filter (fun r => r.name == "Excise duty (cigarettes)" && r.validFrom.isSome)).map (fun r => (r.perUnitNum, r.perUnitDen))) = [(19350, 1000), (50150, 1000), (71450, 1000), (81000, 1000), (90050, 1000)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lk_ira_cons2025_ird_wb20260308.txt (sha256 38e7f3c6763fa059, offset 374121), in force: IRA 2017 s. 84A (1A) (Advance Income Tax on dividends at the rate in First Schedule para. 10) and First Schedule para. 10 (1) (d) (v) 'dividend paid-15%'; IRD consolidation to 2025; Act No. 11 of 2026 amends s. 84 (2),(3) and s. 85 (1C) but not para. 10 (1) (d) (v); in force 2026. 100000 x 15 % = 15000 (model money units). Conditions: dividend with a source in Sri Lanka (modelled: !foreign); individuals (modelled: non-company); exemptions under s. 84 (3) not modelled.: "(iv) all other payments except dividend – 14%; and (v) dividend paid-15%". Reviewed. -/
-- provenance: statute (IRA 2017 s. 84A (1A), First Schedule para. 10 (1) (d) (v): dividend 15 %; Rs 1,000 x 15 % = Rs 150)
theorem anchor_A29_LkCapital_fam0_doc : True := trivial
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (LkGlobal.Capital.fam0.run [] { id := "t", household := { id := "t" }, incomes := [{ kind := .dividend, amount := 100000 }] } []).map (·.due) == [15000]
