import CnGlobal.Consumption
import CnGlobal.Corporate
import CnGlobal.Y2026.Social

/-!
# CnGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/flk/cit_law_2018.txt (sha256 567b0ba737fad111, offset 694), in force: 中华人民共和国企业所得税法 (2018 amendment, 国家法律法规数据库) 第四条: 25 %: "第四条 企业所得税的税率为25％。". Reviewed. -/
theorem anchor_CnGlobal_Corporate_base : CnGlobal.Corporate.base.sched = TaxKernel.Schedule.flat (25 * 100) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/flk/urban_maint_2020.txt (sha256 9acab4958285a9af, offset 311), in force: 中华人民共和国城市维护建设税法 (2020, in force 1.9.2021) 第四条 (一): 7 % in a city district: "第四条 城市维护建设税税率如下： （一）纳税人所在地在市区的，税率为百分之七；". Reviewed. -/
theorem anchor_CnGlobal_Consumption_urbanBp : CnGlobal.Consumption.urbanBp = 7 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/bj_rsj_shebao_base_2026_20261211.txt (sha256 a4d052fbb29e2225, offset 975), in force: 北京市人力资源和社会保障局等《关于2026年度各项社会保险缴费工资基数上下限的通告》(京人社发〔2026〕7号, 21.8.2026): from July 2026 cap 36,348 / floor 7,270; January-June 2026 under the 2025 notice (law/bj_rsj_shebao_base_2025_20261211, 18.9.2025): cap 35,811 / floor 7,162 from July 2025; points above both caps, below both floors and in range: "一、自2026年7月起，本市2026年度职工基本养老保险、失业保险、工伤保险、职工基本医疗保险（含生育）月缴费基数上限确定为36348元，月缴费基数下限为7270元。". Reviewed. -/
theorem anchor_CnGlobal_Y2026_Social_base26 : CnGlobal.Y2026.Social.base26 (12 * 50000) = 6 * 35811 + 6 * 36348 ∧ CnGlobal.Y2026.Social.base26 (12 * 5000) = 6 * 7162 + 6 * 7270 ∧ CnGlobal.Y2026.Social.base26 (12 * 20000) = 12 * 20000 := by decide
