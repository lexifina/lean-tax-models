import TwGlobal.Corporate
import TwGlobal.Y2026.Pit.Basic
import TwGlobal.Y2026.Social

/-!
# TwGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/moj/ita_current.txt (sha256 8da5d67c2b7c5395, offset 8426), in force: 所得稅法 第5條 (law.moj.gov.tw, current text, last amended 2026-09-11): rates 5/12/20/30/40 % (numbers in Chinese numerals: no text_values); the 2026 band limits are the MOF 115年度 indexed amounts (art. 5 (3)), not printed in the Act: "一、全年綜合所得淨額在五十二萬元以下者，課徵百分之五。 二、超過五十二萬元至一百十七萬元者，課徵二萬六千元，加超過五十二萬元部分之百分之十二。 三、超過一百十七萬元至二百三十五萬元者，課徵十萬零四千元，加超過一百十七萬元部分之百分之二十。 四、超過二百三十五萬元至四百四十萬元者，課徵三十四萬元，加超過二百三十五萬元部分之百分之三十。 五、超過四百四十萬元者，課徵九十五萬五千元，加超過四百四十萬元部分之百分之四十。". Reviewed. -/
theorem anchor_TwTax26_sched_rates : TwTax26.sched.bands.map (·.rate) = [500, 1200, 2000, 3000, 4000] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/bli_files_25697_20261211.txt (sha256 337ed7c07aa89141, offset 5833), in force: Bureau of Labor Insurance table 勞工保險普通事故保險費及就業保險保險費合計之被保險人與投保單位分擔金額表 (自115年1月1日起適用), bli.gov.tw/Files/25697 (SHA-256 equal to the model citation): grades 第1級 29,500 to 第11級 45,800; points: 30 000 a month -> grade 30,300, 50 000 -> the top grade 45,800 (twOrdinaryLaborInsured, 30 days): "投保薪資 | 部分工時勞工適用 | 第1級 | 第2級 | 第3級 | 第4級 | 第5級 | 第6級 | 第7級 | 第8級 | 第9級 | 第10級 | 第11級 | 26,400 | 27,600 | 28,590 | 29,500 | 30,300 | 31,800 | 33,300 | 34,800 | 36,300 | 38,200 | 40,100 | 42,000 | 43,900 | 45,800". Reviewed. -/
theorem anchor_TwGlobal_Y2026_Social_laborBaseFor : TwGlobal.Y2026.Social.laborBaseFor { id := "c", year := 2026, household := { id := "c" }, raw := Lean.Json.mkObj [("twOrdinaryLaborInsured", Lean.Json.bool true)] } (12 * 30000) = 12 * 30300 ∧ TwGlobal.Y2026.Social.laborBaseFor { id := "c", year := 2026, household := { id := "c" }, raw := Lean.Json.mkObj [("twOrdinaryLaborInsured", Lean.Json.bool true)] } (12 * 29500) = 12 * 29500 ∧ TwGlobal.Y2026.Social.laborBaseFor { id := "c", year := 2026, household := { id := "c" }, raw := Lean.Json.mkObj [("twOrdinaryLaborInsured", Lean.Json.bool true)] } (12 * 50000) = 12 * 45800 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/nhi_dl25582_table7_20261211.txt (sha256 237d78428e342954, offset 1), in force: National Health Insurance Administration table 全民健康保險保險費負擔金額表(七) (地區人口), in force from 110.1.1 (2021); no later version of table (七) found on nhi.gov.tw: 本人 826, +1 1,652, +2 2,478, +3 3,304 a month (NHI Act arts. 23, 27 (7)); points 0-3 and 5 dependants: "全民健康保險保險費負擔金額表(七) (第六類無職業榮民之眷屬、地區人口適用﹞ 無職業榮民之眷屬 單位：新台幣元 平均保險費 自付保險費(負擔比率30％) 1,377 413 地區人口 單位：新台幣元 被保險人及眷屬負擔金額﹝負擔比率60%﹞ 平均保險費 本人 本人+１眷口 本人+２眷口 本人+３眷口 1,377 826 1652 2478 3304 110年1月1日起實施". Reviewed. -/
theorem anchor_TwTax26_cat6Annual : TwTax26.cat6Annual 0 = 12 * 826 ∧ TwTax26.cat6Annual 1 = 12 * 1652 ∧ TwTax26.cat6Annual 2 = 12 * 2478 ∧ TwTax26.cat6Annual 3 = 12 * 3304 ∧ TwTax26.cat6Annual 5 = 12 * 3304 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/moj/ita_current.txt (sha256 8da5d67c2b7c5395, offset 8852), in force: 所得稅法 第5條 第5項 第2款 (law.moj.gov.tw current text, law/moj/ita_current.txt): 20 % on the whole taxable income above NT$120,000 (the exemption and the half-of-excess cap are not anchored here): "二、營利事業全年課稅所得額超過十二萬元者，就其全部課稅所得額課徵百分之二十。". Reviewed. -/
theorem anchor_TwGlobal_Corporate_cit : TwGlobal.Corporate.cit.sched = TaxKernel.Schedule.flat (20 * 100) := by decide
