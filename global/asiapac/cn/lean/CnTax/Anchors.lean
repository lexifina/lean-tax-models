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

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cn_guofa_2018_41_special_deductions_govcn_20261128.txt (sha256 5826514625305f7c, offset 1103), in force: 个人所得税专项附加扣除暂行办法 (国发〔2018〕41号, gov.cn, fetched 28.11.2026, copied by A25 from exchange/law/CN + ARCHIVE_INDEX); the continuing-education and serious-illness standards were not changed by 国发〔2022〕8号 or 国发〔2023〕13号 (which raised child, infant and elderly items only), so they apply in 2026; yuan; art. 8: 每月400元, at most 48 months for the same degree: 12 months -> 4 800, 12 months after 40 earlier months -> 8 x 400: "第八条 纳税人在中国境内接受学历（学位）继续教育的支出，在学历（学位）教育期间按照每月400元定额扣除。同一学历（学位）继续教育的扣除期限不能超过48个月". Reviewed. -/
theorem anchor_CnTax_continuingDegreeDeduction_a25 : CnTax.continuingDegreeDeduction (Lean.Json.mkObj [("cnContinuingDegreeSelf", Lean.Json.mkObj [("studyCountry", "CN"), ("monthsInYear", Lean.toJson (12 : Int)), ("priorPeriodMonths", Lean.toJson (0 : Int))])]) = 12 * 400 ∧ CnTax.continuingDegreeDeduction (Lean.Json.mkObj [("cnContinuingDegreeSelf", Lean.Json.mkObj [("studyCountry", "CN"), ("monthsInYear", Lean.toJson (12 : Int)), ("priorPeriodMonths", Lean.toJson (40 : Int))])]) = (48 - 40) * 400 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cn_guofa_2018_41_special_deductions_govcn_20261128.txt (sha256 5826514625305f7c, offset 1103), in force: 个人所得税专项附加扣除暂行办法 (国发〔2018〕41号, gov.cn, fetched 28.11.2026, copied by A25 from exchange/law/CN + ARCHIVE_INDEX); the continuing-education and serious-illness standards were not changed by 国发〔2022〕8号 or 国发〔2023〕13号 (which raised child, infant and elderly items only), so they apply in 2026; yuan; art. 8: the same degree at most 48 months: 12 months after 40 earlier -> 8; after 48 -> 0: "第八条 纳税人在中国境内接受学历（学位）继续教育的支出，在学历（学位）教育期间按照每月400元定额扣除。同一学历（学位）继续教育的扣除期限不能超过48个月". Reviewed. -/
theorem anchor_CnTax_continuingDegreeMonths_a25 : CnTax.continuingDegreeMonths (Lean.Json.mkObj [("cnContinuingDegreeSelf", Lean.Json.mkObj [("studyCountry", "CN"), ("monthsInYear", Lean.toJson (12 : Int)), ("priorPeriodMonths", Lean.toJson (40 : Int))])]) = some (48 - 40) ∧ CnTax.continuingDegreeMonths (Lean.Json.mkObj [("cnContinuingDegreeSelf", Lean.Json.mkObj [("studyCountry", "CN"), ("monthsInYear", Lean.toJson (12 : Int)), ("priorPeriodMonths", Lean.toJson (48 : Int))])]) = some 0 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cn_guofa_2018_41_special_deductions_govcn_20261128.txt (sha256 5826514625305f7c, offset 1181), in force: 个人所得税专项附加扣除暂行办法 (国发〔2018〕41号, gov.cn, fetched 28.11.2026, copied by A25 from exchange/law/CN + ARCHIVE_INDEX); the continuing-education and serious-illness standards were not changed by 国发〔2022〕8号 or 国发〔2023〕13号 (which raised child, infant and elderly items only), so they apply in 2026; yuan; art. 8: 职业资格继续教育 3600元 in the year the certificate is obtained (certificate of 2026 -> 3 600 for 2026, of 2025 -> 0): "纳税人接受技能人员职业资格继续教育、专业技术人员职业资格继续教育的支出，在取得相关证书的当年，按照3600元定额扣除". Reviewed. -/
theorem anchor_CnTax_continuingCertificateValue_a25 : CnTax.continuingCertificateValue 2026 (Lean.Json.mkObj [("cnContinuingCertificateSelf", Lean.Json.mkObj [("category", "skills"), ("certificateYear", Lean.toJson (2026 : Int)), ("educationExpense", Lean.toJson (1000 : Int))])]) = some 3600 ∧ CnTax.continuingCertificateValue 2026 (Lean.Json.mkObj [("cnContinuingCertificateSelf", Lean.Json.mkObj [("category", "skills"), ("certificateYear", Lean.toJson (2025 : Int)), ("educationExpense", Lean.toJson (1000 : Int))])]) = some 0 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cn_guofa_2018_41_special_deductions_govcn_20261128.txt (sha256 5826514625305f7c, offset 1363), in force: 个人所得税专项附加扣除暂行办法 (国发〔2018〕41号, gov.cn, fetched 28.11.2026, copied by A25 from exchange/law/CN + ARCHIVE_INDEX); the continuing-education and serious-illness standards were not changed by 国发〔2022〕8号 or 国发〔2023〕13号 (which raised child, infant and elderly items only), so they apply in 2026; yuan; art. 11: 累计超过15000元的部分 … 在80000元限额内据实扣除: 50 000 -> 35 000; 200 000 -> 80 000; 10 000 -> 0: "第十一条 在一个纳税年度内，纳税人发生的与基本医保相关的医药费用支出，扣除医保报销后个人负担（指医保目录范围内的自付部分）累计超过15000元的部分，由纳税人在办理年度汇算清缴时，在80000元限额内据实扣除". Reviewed. -/
theorem anchor_CnTax_medicalSelfClaim_a25 : CnTax.medicalSelfClaim (Lean.Json.mkObj [("cnMedicalSelfClaimOutOfPocket", Lean.toJson (50000 : Int))]) = 50000 - 15000 ∧ CnTax.medicalSelfClaim (Lean.Json.mkObj [("cnMedicalSelfClaimOutOfPocket", Lean.toJson (200000 : Int))]) = 80000 ∧ CnTax.medicalSelfClaim (Lean.Json.mkObj [("cnMedicalSelfClaimOutOfPocket", Lean.toJson (10000 : Int))]) = 0 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cn_guofa_2023_13_deduction_standards_govcn_20261128.txt (sha256 20a0bd7a2664afae, offset 692), in force: 国务院关于提高个人所得税有关专项附加扣除标准的通知 (国发〔2023〕13号, from 1.1.2023, gov.cn, fetched 28.11.2026, copied by A25 from exchange/law/CN + ARCHIVE_INDEX) item 3: 独生子女 每月3000元; siblings share 3000 a month, at most 1500 each (only child -> 3 000; equal split 1 500 / 1 500 -> 1 500; a 2 000 share -> refused); yuan a month: "三、赡养老人专项附加扣除标准，由每月2000元提高到3000元。其中，独生子女按照每月3000元的标准定额扣除；非独生子女与兄弟姐妹分摊每月3000元的扣除额度，每人分摊的额度不能超过每月1500元". Reviewed. -/
theorem anchor_CnTax_elderMonthlyShare_a25 : CnTax.elderMonthlyShare (Lean.Json.mkObj [("onlyChild", Lean.Json.bool true)]) = some 3000 ∧ CnTax.elderMonthlyShare (Lean.Json.mkObj [("onlyChild", Lean.Json.bool false), ("allocation", Lean.Json.mkObj [("method", "equal"), ("shares", Lean.Json.arr #[Lean.toJson (1500 : Int), Lean.toJson (1500 : Int)]), ("claimantIndex", Lean.toJson (0 : Int))])]) = some 1500 ∧ CnTax.elderMonthlyShare (Lean.Json.mkObj [("onlyChild", Lean.Json.bool false), ("allocation", Lean.Json.mkObj [("method", "agreed"), ("writtenAgreement", Lean.Json.bool true), ("shares", Lean.Json.arr #[Lean.toJson (2000 : Int), Lean.toJson (1000 : Int)]), ("claimantIndex", Lean.toJson (0 : Int))])]) = none := by decide
