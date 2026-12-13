import TtGlobal.Consumption
import TtGlobal.Corporate
import TtGlobal.Y2026.Model
import TtGlobal.Y2026.Pit.Basic
import TtGlobal.Y2026.Social

/-!
# TtGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/nib_contributions_20260105.txt (sha256 caa44f87b1c2c839, offset 1), in force: NIBTT 'Earnings Classes and Contributions from 05 January 2026 (Based on a contribution rate of 16.2%)', Class Z Weekly (New) column, classes I-XVI: 2.20 ... 25.43 dollars (model in cents): "Earnings Classes and Contributions from 05 January 2026 (Based on a contribution rate of 16.2%) Assumed Employee's Employer's Total Weekly Class Z Weekly Earnings Class Weekly Earnings Monthly Earnings Average Weekly Weekly Weekly Contribution (New) Earnings Contribution Contribution $ $ $ $ $ $ $ I 200 - 339.99 867 - 1472.99 270.00 14.60 29.20 43.80 2.20 II 340 - 449.99 1473 - 1949.99 395.00 21.3". Reviewed. -/
theorem anchor_TtGlobal_Y2026_Social_classZ26 : TtGlobal.Y2026.Social.classZ26 = [220, 320, 430, 556, 684, 832, 980, 1130, 1296, 1466, 1642, 1830, 2030, 2249, 2455, 2543] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sda_76.01_20261211.txt (sha256 4f982cf89301257f, offset 103977), in force: Stamp Duty Act Chap. 76:01, First Schedule, Conveyance on sale item (2) (legalaffairs.gov.tt consolidation updated to 31.12.2016; the Finance Act 2026 in lexifina/trinidad-and-tobago-law@aee6800 amends no Stamp Duty provision): 3 % on 850 000-1 250 000, 5 % on the next 500 000, 7 1/2 % thereafter; points at the band edges; the first-time-home-owner item (1A) branch (Finance Acts 2018 / 2020, not saved) is not anchored: "(2) Where the property is, or includes, a dwelling-house and the property is for use wholly or mainly for residential purposes, if application has been made to the Board in the form approved by the Board and evidence has been provided to the Board sufficient to satisfy it as to those matters, instead of the rates of duty provided for in paragraph (1), the duty is as follows: The following rates sh". Reviewed. -/
theorem anchor_TtGlobal_Y2026_ttStampDwelling : TtGlobal.Y2026.ttStampDwelling 850000 false = 0 ∧ TtGlobal.Y2026.ttStampDwelling 1250000 false = 3 * 400000 / 100 ∧ TtGlobal.Y2026.ttStampDwelling 1750000 false = 3 * 400000 / 100 + 5 * 500000 / 100 ∧ TtGlobal.Y2026.ttStampDwelling 2000000 false = 3 * 400000 / 100 + 5 * 500000 / 100 + 15 * 250000 / 200 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/75.06.txt (sha256 e0a6f533de128677, offset 12912), in force: Value Added Tax Act Chap. 75:06 s. 7 (1) as amended by Act 1 of 2016 (consolidation updated to 31.12.2016; no later rate Order held; the Finance Act 2026 amends no VAT provision): twelve and one-half per cent: "accordance with this Act at the rate of twelve and one-half per [1 of 2016]. cent or such other rate as the Minister by Order specifies". Reviewed. -/
theorem anchor_TtGlobal_Consumption_vat : TtGlobal.Consumption.vat.standard = 25 * 100 / 2 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tt_cta_75-02_first-schedule_gl_20261212.md (sha256 d0863d24c79b803e, offset 41), in force: Corporation Tax Act Chap. 75:02 First Schedule, current laws.gov.tt consolidation as held in lexifina/trinidad-and-tobago-law@aee6800 (includes the 2022-23 manufacturing para. 5 and para. 6); Finance Act 2026 (Act No. 16 of 2026, same repository) s. 22 adds s. 10AA only, rates unchanged: para. 1: "1. Subject to paragraphs 2, 3, 4, 5 and 6 the rate of corporation tax payable on the profits of a company is thirty per cent per annum.". Reviewed. -/
theorem anchor_TtGlobal_Corporate_regime : TtGlobal.Corporate.regime.sched = TaxKernel.Schedule.flat (30 * 100) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tt_cta_75-02_first-schedule_gl_20261212.md (sha256 d0863d24c79b803e, offset 1745), in force: Corporation Tax Act Chap. 75:02 First Schedule, current laws.gov.tt consolidation as held in lexifina/trinidad-and-tobago-law@aee6800 (includes the 2022-23 manufacturing para. 5 and para. 6); Finance Act 2026 (Act No. 16 of 2026, same repository) s. 22 adds s. 10AA only, rates unchanged: para. 4: "4. A person licensed to carry on banking business or the business of banking under the Financial Institutions Act, shall be subject to corporation tax at the rate of thirty-five per cent per annum.". Reviewed. -/
theorem anchor_TtGlobal_Corporate_bankRegime : TtGlobal.Corporate.bankRegime.sched = TaxKernel.Schedule.flat (35 * 100) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tt_ita_75-01_third-schedule_gl_20261212.md (sha256 23f99808fe343aee, offset 1600), in force: Income Tax Act Chap. 75:01 Third Schedule Part II, laws.gov.tt consolidation in lexifina/trinidad-and-tobago-law@aee6800; Finance Act 2026 does not amend Part II: (i) proviso: "(i) on any distribution made-8 per cent; but where such distribution is made to a parent company the rate shall be 3 per cent;". Reviewed. -/
theorem anchor_TtGlobal_Corporate_fullOwnershipParentRule : TtGlobal.Corporate.fullOwnershipParentRule.rateBp = 3 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tt_ita_75-01_third-schedule_gl_20261212.md (sha256 23f99808fe343aee, offset 1600), in force: Income Tax Act Chap. 75:01 Third Schedule Part II, laws.gov.tt consolidation in lexifina/trinidad-and-tobago-law@aee6800; Finance Act 2026 does not amend Part II: (i) 8 % (parent 3 %), (ii)-(iii) 15 %: "(i) on any distribution made-8 per cent; but where such distribution is made to a parent company the rate shall be 3 per cent; (ii) on any payment made to a person other than a company-15 per cent; (iii) on any payment made to a company-15 per cent;". Reviewed. -/
theorem anchor_TtGlobal_Corporate_wht : TtGlobal.Corporate.wht.rules.map (·.rateBp) = [3 * 100, 15 * 100, 15 * 100, 15 * 100, 8 * 100] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/nib_contributions_20260105.txt (sha256 caa44f87b1c2c839, offset 300), in force: NIB of Trinidad and Tobago, Earnings Classes and Contributions from 05 January 2026 (16.2 %), nibtt.net PDF; lower bound of weekly earnings and employee weekly contribution, classes I-XVI, in cents; in force 2026: "I 200 - 339.99 867 - 1472.99 270.00 14.60 29.20 43.80 2.20 II 340 - 449.99 1473 - 1949.99 395.00 21.30 42.60 63.90 3.20 III 450 - 609.99 1950 - 2642.99 530.00 28.60 57.20 85.80 4.30 IV 610 - 759.99 2643 - 3292.99 685.00 37.00 74.00 111.00 5.56 V 760 - 929.99 3293 - 4029.99 845.00 45.60 91.20 136.80 6.84 VI 930 - 1119.99 4030 - 4852.99 1,025.00 55.40 110.80 166.20 8.32 VII 1120 - 1299.99 4853 - 563". Reviewed. -/
theorem anchor_TtTax26_nisA9_o8 : TtTax26.nisA9 = [(20000, 1460), (34000, 2130), (45000, 2860), (61000, 3700), (76000, 4560), (93000, 5540), (112000, 6530), (130000, 7530), (149000, 8640), (171000, 9770), (191000, 10940), (214000, 12200), (238000, 13530), (263000, 14990), (292000, 16360), (313800, 16950)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tt_ita_75-01_third-schedule_gl_20261212.md (sha256 23f99808fe343aee, offset 189), in force: Income Tax Act Chap. 75:01 Third Schedule Part I para. 1 (amended to Act 16 of 2021), lexifina/trinidad-and-tobago-law @aee6800a consolidation of laws.gov.tt; 25 % = 2500 bp to $1,000,000, 30 % = 3000 bp above; no 2026 change; in force 2026: "(a) twenty-five cents for every dollar up to $1,000,000 of chargeable income; and (b) thirty cents for every dollar that exceeds $1,000,000 of chargeable income.". Reviewed. -/
theorem anchor_TtTax26_sched_o8 : TtTax26.sched = TaxKernel.Schedule.ofList [(0, 2500), (1000000, 3000)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tt_ita_75-01_third-schedule_gl_20261212.md (sha256 23f99808fe343aee, offset 837), in force: Income Tax Act Chap. 75:01 Third Schedule Part I para. 2 (a)-(f) (resident individuals), @aee6800a; worked by hand, tax in cents: x=5000 -> 0 (a); x=5200 -> min(25%*5200/2, 49.5%*200)= $99.00 (b); x=5800 -> 25%*5800*50% = $725.00 (c); x=6500 -> min($1625, $280+31.2%*500=$436.00) (d); x=7500 -> $1875*80% = $1500.00 (e); x=8300 -> min($2075, $736+59.8%*300=$915.40) (f); x=1,200,000 -> 25%*1,000,000+30%*200,000 = $310,000.00 (para. 1); in force 2026: "(b) exceeds $5,000, but does not exceed $5,500, the tax payable shall be limited to 49.5 per cent of the amount by which the chargeable income exceeds $5,000;". Reviewed. -/
theorem anchor_TtTax26_taxCents_o8 : TtTax26.taxCents 5000 = 0 ∧ TtTax26.taxCents 5200 = 9900 ∧ TtTax26.taxCents 5800 = 72500 ∧ TtTax26.taxCents 6500 = 43600 ∧ TtTax26.taxCents 7500 = 150000 ∧ TtTax26.taxCents 8300 = 91540 ∧ TtTax26.taxCents 1200000 = 31000000 := by decide
