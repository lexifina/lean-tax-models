import CnGlobal.Capital
import CnGlobal.Consumption
import CnGlobal.Corporate
import CnGlobal.Cover
import CnGlobal.HouseholdConcepts
import CnGlobal.Property
import CnGlobal.Y2026.Social

/-!
# CnGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mof/mof_sat_2023_12.txt (sha256 b6e5981abf7a49d0, offset 927), in force: 2026: "且同时符合年度应纳税所得额不超过300万元、从业人数不超过300人、资产总额不超过5000万元等三个条件的企业". Reviewed. -/
-- provenance: statute (财政部 税务总局公告2023年第12号 五: 年度应纳税所得额不超过300万元、从业人数不超过300人、资产总额不超过5000万元; in force to 2027-12-31; each bound inclusive, one unit above fails)
theorem anchor_cn_smallLowProfit : CnGlobal.Corporate.smallLowProfit { profit := 3000000, employees := 300, assets := 50000000 } = true ∧ CnGlobal.Corporate.smallLowProfit { profit := 3000001, employees := 300, assets := 50000000 } = false ∧ CnGlobal.Corporate.smallLowProfit { profit := 3000000, employees := 301, assets := 50000000 } = false ∧ CnGlobal.Corporate.smallLowProfit { profit := 3000000, employees := 300, assets := 50000001 } = false := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mof/mof_sat_2023_12.txt (sha256 b6e5981abf7a49d0, offset 736), in force: 2026: "三、对小型微利企业减按25%计算应纳税所得额，按20%的税率缴纳企业所得税政策，延续执行至2027年12月31日。". Reviewed. -/
-- provenance: statute (公告2023年第12号 三: 25% of income at 20% = 5% = 500 bp; 企业所得税法 第四条 25% = 2500 bp; 第二十八条 高新技术企业 15% = 1500 bp)
theorem anchor_cn_rateOf : CnGlobal.Corporate.rateOf { profit := 2345678, employees := 120, assets := 40000000 } = 500 ∧ CnGlobal.Corporate.rateOf { profit := 3456789, employees := 120, assets := 40000000, flags := ["hnte"] } = 1500 ∧ CnGlobal.Corporate.rateOf { profit := 3456789, employees := 120, assets := 40000000 } = 2500 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/iit_law_2018_me1.txt (sha256 eb9a3d89713d5179, offset 1016), in force: 2026: "（三）利息、股息、红利所得，财产租赁所得，财产转让所得和偶然所得，适用比例税率，税率为百分之二十。". Reviewed. -/
-- provenance: statute (个人所得税法2018 第三条(三): 利息所得 税率为百分之二十 = 20/100)
theorem anchor_cn_companyInterest_rate : CnGlobal.Capital.companyInterest.rateNum = 20 ∧ CnGlobal.Capital.companyInterest.rateDen = 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/iit_law_2018_me1.txt (sha256 eb9a3d89713d5179, offset 1016), in force: 2026: "（三）利息、股息、红利所得，财产租赁所得，财产转让所得和偶然所得，适用比例税率，税率为百分之二十。". Reviewed. -/
-- provenance: statute (个人所得税法2018 第三条(三): 利息所得 税率为百分之二十 = 20/100)
theorem anchor_cn_individualInterest_rate : CnGlobal.Capital.individualInterest.rateNum = 20 ∧ CnGlobal.Capital.individualInterest.rateDen = 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/iit_law_2018_me1.txt (sha256 eb9a3d89713d5179, offset 1016), in force: 2026: "（三）利息、股息、红利所得，财产租赁所得，财产转让所得和偶然所得，适用比例税率，税率为百分之二十。". Reviewed. -/
-- provenance: statute (个人所得税法2018 第三条(三): 利息所得 税率为百分之二十 = 20/100)
theorem anchor_cn_institutionalInterest_rate : CnGlobal.Capital.institutionalInterest.rateNum = 20 ∧ CnGlobal.Capital.institutionalInterest.rateDen = 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/iit_law_2018_me1.txt (sha256 eb9a3d89713d5179, offset 1016), in force: 2026: "（三）利息、股息、红利所得，财产租赁所得，财产转让所得和偶然所得，适用比例税率，税率为百分之二十。". Reviewed. -/
-- provenance: statute (个人所得税法2018 第三条(三): 利息所得 税率为百分之二十 = 20/100)
theorem anchor_cn_foreignCompanyInterest_rate : CnGlobal.Capital.foreignCompanyInterest.rateNum = 20 ∧ CnGlobal.Capital.foreignCompanyInterest.rateDen = 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/flk/cit_law_2018.txt (sha256 567b0ba737fad111, offset 694), in force: 中华人民共和国企业所得税法 (2018 amendment, 国家法律法规数据库) 第四条: 25 %: "第四条 企业所得税的税率为25％。". Reviewed. -/
theorem anchor_CnGlobal_Corporate_base : CnGlobal.Corporate.base.sched = TaxKernel.Schedule.flat (25 * 100) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/flk/urban_maint_2020.txt (sha256 9acab4958285a9af, offset 311), in force: 中华人民共和国城市维护建设税法 (2020, in force 1.9.2021) 第四条 (一): 7 % in a city district: "第四条 城市维护建设税税率如下： （一）纳税人所在地在市区的，税率为百分之七；". Reviewed. -/
theorem anchor_CnGlobal_Consumption_urbanBp : CnGlobal.Consumption.urbanBp = 7 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/bj_rsj_shebao_base_2026_20261211.txt (sha256 a4d052fbb29e2225, offset 975), in force: 北京市人力资源和社会保障局等《关于2026年度各项社会保险缴费工资基数上下限的通告》(京人社发〔2026〕7号, 21.8.2026): from July 2026 cap 36,348 / floor 7,270; January-June 2026 under the 2025 notice (law/bj_rsj_shebao_base_2025_20261211, 18.9.2025): cap 35,811 / floor 7,162 from July 2025; points above both caps, below both floors and in range: "一、自2026年7月起，本市2026年度职工基本养老保险、失业保险、工伤保险、职工基本医疗保险（含生育）月缴费基数上限确定为36348元，月缴费基数下限为7270元。". Reviewed. -/
theorem anchor_CnGlobal_Y2026_Social_base26 : CnGlobal.Y2026.Social.base26 (12 * 50000) = 6 * 35811 + 6 * 36348 ∧ CnGlobal.Y2026.Social.base26 (12 * 5000) = 6 * 7162 + 6 * 7270 ∧ CnGlobal.Y2026.Social.base26 (12 * 20000) = 12 * 20000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cn_fcs_zanxing_tiaoli_2011_chinatax_sh_20261128.txt (sha256 edc0071f4057ad32, offset 525), in force: 中华人民共和国房产税暂行条例 (国发〔1986〕90号, 国务院令第588号 2011年1月8日修订, 状态：全文有效; shanghai.chinatax.gov.cn copy fetched 28.11.2026, copied by A25 from exchange/law/CN + ARCHIVE_INDEX) art. 4: 依照房产余值计算缴纳的，税率为1.2%; art. 3: 原值一次减除10%至30% (the model's 30 % = Beijing 京政发〔2016〕24号, within the art. 3 range, that local text is not saved and the 70 % ratio is not anchored): "第三条 房产税依照房产原值一次减除10%至30%后的余值计算缴纳。具体减除幅度，由省、自治区、直辖市人民政府规定。 没有房产原值作为依据的，由房产所在地税务机关参考同类房产核定。 房产出租的，以房产租金收入为房产税的计税依据。 第四条 房产税的税率，依照房产余值计算缴纳的，税率为1.2%；依照房产租金收入计算缴纳的，税率为12%". Reviewed. -/
theorem anchor_CnGlobal_Property_prop0_rate_a25 : CnGlobal.Property.prop0.sched = TaxKernel.Schedule.flat 120 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/iit_law_2018_me1.txt (sha256 eb9a3d89713d5179, offset 4245), in force: 中华人民共和国个人所得税法 (2018 amendment, in force; already in cn/law, used by earlier anchors) 税率表一 (综合所得): 3 % to 36 000; 10 % to 144 000; 20 % to 300 000; 25 % to 420 000; 30 % to 660 000; 35 % to 960 000; 45 % above: "个人所得税税率表一（综合所得适用） 级数 全年应纳税所得额 税率（%） 1 不超过36000元的 3 2 超过36000元至144000元的部分 10 3 超过144000元至300000元的部分 20 4 超过300000元至420000元的部分 25 5 超过420000元至660000元的部分 30 6 超过660000元至960000元的部分 35 7 超过960000元的部分 45". Reviewed. -/
theorem anchor_CnGlobal_HouseholdConcepts_cnBands_a25 : CnGlobal.HouseholdConcepts.cnBands = [(0, 3 * 100), (36000, 10 * 100), (144000, 20 * 100), (300000, 25 * 100), (420000, 30 * 100), (660000, 35 * 100), (960000, 45 * 100)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/iit_law_2018_me1.txt (sha256 eb9a3d89713d5179, offset 4585), in force: 中华人民共和国个人所得税法 (2018 amendment, in force; already in cn/law, used by earlier anchors) 税率表二 (经营所得): 5 % to 30 000; 10 % to 90 000; 20 % to 300 000; 30 % to 500 000; 35 % above (band by band; the model uses the equivalent quick deductions): "个人所得税税率表二（经营所得适用） 级数 全年应纳税所得额 税率（%） 1 不超过30000元的 5 2 超过30000元至90000元的部分 10 3 超过90000元至300000元的部分 20 4 超过300000元至500000元的部分 30 5 超过500000元的部分 35". Reviewed. -/
theorem anchor_CnGlobal_Cover_bizTax_a25 : CnGlobal.Cover.bizTax 30000 = 30000 * 5 / 100 ∧ CnGlobal.Cover.bizTax 90000 = 1500 + 60000 * 10 / 100 ∧ CnGlobal.Cover.bizTax 300000 = 1500 + 6000 + 210000 * 20 / 100 ∧ CnGlobal.Cover.bizTax 500000 = 1500 + 6000 + 42000 + 200000 * 30 / 100 ∧ CnGlobal.Cover.bizTax 600000 = 1500 + 6000 + 42000 + 60000 + 100000 * 35 / 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cn_vat_law_2024_mirror.md (sha256 8cf4673c4af877e4, offset 1471), in force: 中华人民共和国增值税法 (adopted 2024-12-25, in force 2026-01-01 per 第三十八条; china-law mirror blob 291cc07e) 第十条(一) 13 %, (二) 9 %, (三) 6 %. Conditions: goods class mapping: modelled coarsely; exempt items (第二十四条) only education/health: partly modelled.: "税率为百分之十三。". Reviewed.B. -/
-- provenance: statute (增值税法 第十条: 百分之十三 / 百分之九 / 百分之六 = 1300 / 900 / 600 bp)
theorem anchor_CnGlobal_Consumption_vat_o5b : CnGlobal.Consumption.vat.standard = 1300 ∧ CnGlobal.Consumption.vat.reduced = 900 ∧ CnGlobal.Consumption.vat.reduced2 = 600 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mof_sat_2026_10_20261213.txt (sha256 6216bf7c057fa1bc, offset 334), in force: 财政部 税务总局公告2026年第10号 一(一), 2026-01-01 to 2027-12-31 (szs.mof.gov.cn, fetched 2026-12-13). Conditions: monthly/quarterly period: modelled (vatTaxPeriodMonths); 按次纳税 1000元: not modelled; 未达到 (strict <) 2026: modelled.: "以一个月为一个计税期间的，起征点为月销售额10万元。以一个季度为一个计税期间的，起征点为季度销售额30万元。". Reviewed.B. -/
-- provenance: statute (公告2026年第10号 一(一): 月销售额10万元 = 100000; 季度 30万元 = 3 x 100000)
theorem anchor_CnGlobal_Consumption_smallMonthlyThreshold_o5b : CnGlobal.Consumption.smallMonthlyThreshold = 100000 ∧ CnGlobal.Consumption.smallMonthlyThreshold * 3 = 300000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mof_sat_2026_10_20261213.txt (sha256 6216bf7c057fa1bc, offset 13912), in force: 财政部 税务总局公告2026年第10号 三(三)6, 2026-01-01 to 2027-12-31; 增值税法 第十一条 征收率百分之三. Conditions: excludes sale/lease of real estate: input restricted to good=other (partly modelled); waiver election: input flag.: "依照3%征收率减按1%征收率征收增值税". Reviewed.B. -/
-- provenance: statute (公告2026年第10号 三(三)6: 3% 减按 1% = 100 bp; 增值税法 第十一条 3% = 300 bp)
theorem anchor_CnGlobal_Consumption_smallVatDue_o5b : CnGlobal.Consumption.smallReducedRateBp = 100 ∧ CnGlobal.Consumption.smallLevyRateBp = 300 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mof/mof_caishui_2015_11.txt (sha256 b493718697f17d80, offset 107), in force: 财税〔2015〕11号 一/二, in force from 2015-01-13 and not replaced (消费税暂行条例 still in force 2026; no later fuel unit-rate notice found in cn/law or the mirror). Conditions: petrol and diesel per litre: modelled; naphtha/solvent/lubricant/fuel oil: not modelled; jet fuel deferred: not modelled.: "一、将汽油、石脑油、溶剂油和润滑油的消费税单位税额由1.4元/升提高到1.52元/升。 二、将柴油、航空煤油和燃料油的消费税单位税额由1.1元/升提高到 1.2元/升。". Reviewed.B. -/
-- provenance: statute (财税〔2015〕11号: 汽油 1.52元/升 = 152/100; 柴油 1.2元/升 = 120/100)
theorem anchor_CnGlobal_Consumption_cnFuelRules_o5b : (CnGlobal.Consumption.cnFuelRules.map (fun r => (r.perUnitNum, r.perUnitDen))) = [(152, 100), (120, 100)] := by decide
