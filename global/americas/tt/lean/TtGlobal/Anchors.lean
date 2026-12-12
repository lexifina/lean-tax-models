import TtGlobal.Consumption
import TtGlobal.Y2026.Model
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
