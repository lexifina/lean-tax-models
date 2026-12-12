import CnTax.Basic

/-!
# CnTax: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/iit_law_2018_me1.txt (sha256 eb9a3d89713d5179, offset 4245), in force: 中华人民共和国个人所得税法 (as amended 31.8.2018, in force 1.1.2019; no later amendment), law/iit_law_2018_me1, 税率表一 (综合所得): 3 / 10 / 20 / 25 / 30 / 35 / 45 % at 36000 / 144000 / 300000 / 420000 / 660000 / 960000: "个人所得税税率表一（综合所得适用） 级数 全年应纳税所得额 税率（%） 1 不超过36000元的 3 2 超过36000元至144000元的部分 10 3 超过144000元至300000元的部分 20 4 超过300000元至420000元的部分 25 5 超过420000元至660000元的部分 30 6 超过660000元至960000元的部分 35 7 超过960000元的部分 45". Reviewed. -/
theorem anchor_CnTax_sched : CnTax.sched = TaxKernel.Schedule.ofList [(0, 3 * 100), (36000, 10 * 100), (144000, 20 * 100), (300000, 25 * 100), (420000, 30 * 100), (660000, 35 * 100), (960000, 45 * 100)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/iit_law_2018_me1.txt (sha256 eb9a3d89713d5179, offset 4585), in force: 中华人民共和国个人所得税法 (as amended 31.8.2018, in force 1.1.2019; no later amendment), law/iit_law_2018_me1, 税率表二 (经营所得): 5 / 10 / 20 / 30 / 35 % at 30000 / 90000 / 300000 / 500000: "个人所得税税率表二（经营所得适用） 级数 全年应纳税所得额 税率（%） 1 不超过30000元的 5 2 超过30000元至90000元的部分 10 3 超过90000元至300000元的部分 20 4 超过300000元至500000元的部分 30 5 超过500000元的部分 35". Reviewed. -/
theorem anchor_CnTax_schedBiz : CnTax.schedBiz = TaxKernel.Schedule.ofList [(0, 5 * 100), (30000, 10 * 100), (90000, 20 * 100), (300000, 30 * 100), (500000, 35 * 100)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/iit_law_2018_me1.txt (sha256 eb9a3d89713d5179, offset 1570), in force: 中华人民共和国个人所得税法 (as amended 31.8.2018, in force 1.1.2019; no later amendment), law/iit_law_2018_me1, 第六条 (一): 减除费用六万元: "（一）居民个人的综合所得，以每一纳税年度的收入额减除费用六万元以及专项扣除、专项附加扣除和依法确定的其他扣除后的余额，为应纳税所得额。". Reviewed. -/
theorem anchor_CnTax_basicDeduction : CnTax.basicDeduction = 60000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/iit_law_2018_me1.txt (sha256 eb9a3d89713d5179, offset 1987), in force: 中华人民共和国个人所得税法 (as amended 31.8.2018, in force 1.1.2019; no later amendment), law/iit_law_2018_me1, 第六条 third paragraph: donations up to 30 % of taxable income: "捐赠额未超过纳税人申报的应纳税所得额百分之三十的部分，可以从其应纳税所得额中扣除". Reviewed. -/
theorem anchor_CnTax_donationPct : CnTax.donationPct = 30 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/iit_law_2018_me1.txt (sha256 eb9a3d89713d5179, offset 1761), in force: 中华人民共和国个人所得税法 (as amended 31.8.2018, in force 1.1.2019; no later amendment), law/iit_law_2018_me1, 第六条 (四): 800 yuan up to 4,000, 20 % above; points 3,000 and 10,000: "（四）财产租赁所得，每次收入不超过四千元的，减除费用八百元；四千元以上的，减除百分之二十的费用". Reviewed. -/
theorem anchor_CnTax_rentTaxable : CnTax.rentTaxable 3000 = 3000 - 800 ∧ CnTax.rentTaxable 10000 = 10000 - 20 * 10000 / 100 := by decide
