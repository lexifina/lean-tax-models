import TwGlobal.Capital
import TwGlobal.Consumption
import TwGlobal.Corporate
import TwGlobal.CxeConcepts
import TwGlobal.CxxConcepts
import TwGlobal.EstateFamily
import TwGlobal.HouseholdConcepts
import TwGlobal.NhiSupplement
import TwGlobal.Property
import TwGlobal.Property2025
import TwGlobal.RealProperty
import TwGlobal.Retirement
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

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/moj/ita_current.txt (sha256 8da5d67c2b7c5395, offset 14756), in force: 所得稅法 (law.moj.gov.tw current text, last amended 2026-09-11; law/moj/ita_current.txt, in law/ but never compared for this definition): 第14條之4 第3項 第1款 (一)-(四): 45 / 35 / 20 / 15 % for holding up to 2 / 2-5 / 5-10 / over 10 years (months in the model): "一、中華民國境內居住之個人： （一）持有房屋、土地之期間在二年以內者，稅率為百分之四十五。 （二）持有房屋、土地之期間超過二年，未逾五年者，稅率為百分之三十五。 （三）持有房屋、土地之期間超過五年，未逾十年者，稅率為百分之二十。 （四）持有房屋、土地之期間超過十年者，稅率為百分之十五。". Reviewed. -/
theorem anchor_TwGlobal_Capital_hgRate_a22 : TwGlobal.Capital.hgRate 24 = 45 * 100 ∧ TwGlobal.Capital.hgRate 25 = 35 * 100 ∧ TwGlobal.Capital.hgRate 60 = 35 * 100 ∧ TwGlobal.Capital.hgRate 61 = 20 * 100 ∧ TwGlobal.Capital.hgRate 120 = 20 * 100 ∧ TwGlobal.Capital.hgRate 121 = 15 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/moj/G0330010.txt (sha256 e96970c652afa625, offset 2152), in force: 菸酒稅法 (law.moj.gov.tw current text, law/moj/G0330010.txt, never compared for this definition): 第7條 第1款 cigarettes NT$1,590 per 1,000; 第8條 第1款 (一) beer NT$26 a litre, 第2款 spirits NT$2.5 a litre per degree (= 250 a litre of pure alcohol): "一、紙菸：每千支徵收新臺幣一千五百九十元。 二、菸絲：每公斤徵收新臺幣一千五百九十元。 三、雪茄：每公斤徵收新臺幣一千五百九十元。 四、其他菸品：每公斤徵收新臺幣一千五百九十元或每千支徵收新臺幣一千五百九十元，取其高者。 第 8 條 酒之課稅項目及應徵稅額如下： 一、釀造酒類： （一）啤酒：每公升徵收新臺幣二十六元。 （二）其他釀造酒：每公升按酒精成分每度徵收新臺幣七元。 二、蒸餾酒類：每公升按酒精成分每度徵收新臺幣二點五元。". Reviewed. -/
theorem anchor_TwGlobal_Consumption_excise_tobacco_alcohol_a22 : (TwGlobal.Consumption.excise.rates.take 3).map (fun r => (r.perUnitNum, r.perUnitDen)) = [(1590, 1000), (26, 1), (25 * 100 / 10, 1)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/moj/G0340076.txt (sha256 5f334fb5e2849aab, offset 2160), in force: 貨物稅條例 (law.moj.gov.tw current text, 修正日期 民國114年12月30日, law/moj/G0340076.txt, never compared for this definition): 第10條 第1-2款 petrol NT$6,830 / diesel NT$3,990 a kilolitre: "一、汽油：每公秉徵收新臺幣六千八百三十元。 二、柴油：每公秉徵收新臺幣三千九百九十元。". Reviewed. -/
theorem anchor_TwGlobal_Consumption_excise_oil_a22 : (TwGlobal.Consumption.excise.rates.drop 3).map (fun r => (r.perUnitNum, r.perUnitDen)) = [(6830, 1000), (3990, 1000)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/moj/ita_current.txt (sha256 8da5d67c2b7c5395, offset 8819), in force: 所得稅法 (law.moj.gov.tw current text, last amended 2026-09-11; law/moj/ita_current.txt, in law/ but never compared for this definition): 第5條 第5項 第1-2款: nothing up to NT$120,000; above, 20 % of the whole, at most half of the excess over 120,000: "一、營利事業全年課稅所得額在十二萬元以下者，免徵營利事業所得稅。 二、營利事業全年課稅所得額超過十二萬元者，就其全部課稅所得額課徵百分之二十。但其應納稅額不得超過營利事業課稅所得額超過十二萬元部分之半數。". Reviewed. -/
theorem anchor_TwGlobal_Corporate_twTax_a22 : TwGlobal.Corporate.twTax 120000 = 0 ∧ TwGlobal.Corporate.twTax 130000 = (130000 - 120000) / 2 ∧ TwGlobal.Corporate.twTax 240000 = 240000 * 20 / 100 ∧ TwGlobal.Corporate.twTax 1000000 = 1000000 * 20 / 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/moj12/wht.txt (sha256 0effba718bf950aa, offset 1658), in force: 各類所得扣繳率標準 (law.moj.gov.tw pcode G0340028, current text, 修正日期 民國110年; law/moj12/wht.html, derived law/moj12/wht.txt): 第3條 第1項 第1款 dividends 21 %, 第4款 (五) other interest 20 %, 第6款 royalties 20 %, 第8款 professional fees 20 % (第4條: 21 % also for foreign companies): "一、非中華民國境內居住之個人，如有公司分配之股利，合作社分配之盈餘，其他法人分配或應分配之盈餘，合夥組織營利事業合夥人每年應分配之盈餘，獨資組織營利事業資本主每年所得之盈餘，按給付額、應分配額或所得數扣取百分之二十一。 二、薪資按給付額扣取百分之十八。但符合下列各目規定之一者，不在此限： （一）政府派駐國外工作人員所領政府發給之薪資按全月給付總額超過新臺幣三萬元部分，扣取百分之五。 （二）自中華民國九十八年一月一日起，前目所定人員以外之個人全月薪資給付總額在行政院核定每月基本工資一點五倍以下者，按給付額扣取百分之六。 三、佣金按給付額扣取百分之二十。 四、利息按下列規定扣繳： （一）短期票券到期兌償金額超過首次發售價格部分之利息，按給付額扣取百分之十五。 （二）依金融資產證券化條例或不動產證券化條例規定發行之受益證券或資產基礎證券分配之利息，按分配額扣取百分之十五。 （三）公債、公司債或金". Reviewed. -/
theorem anchor_TwGlobal_Corporate_wht_a22 : TwGlobal.Corporate.wht.rules.map (fun r => r.rateBp) = [21 * 100, 20 * 100, 20 * 100, 20 * 100] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/moj12/wht.txt (sha256 0effba718bf950aa, offset 1768), in force: 各類所得扣繳率標準 (law.moj.gov.tw pcode G0340028, current text, 修正日期 民國110年; law/moj12/wht.html, derived law/moj12/wht.txt): 第3條 第1項 第2款: salaries of non-residents 18 % (the 6 % rate at or below 1.5 x the basic wage is outside the model, see Residence.lowPayLine): "二、薪資按給付額扣取百分之十八。". Reviewed. -/
theorem anchor_TwGlobal_CxxConcepts_nr_a22 : (match (TwGlobal.CxxConcepts.nr "2026").kind with | .flat b => b | _ => -1) = 18 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/gazette_mof11404671540_estate115_20261212.txt (sha256 2e6bf16c078b4e57, offset 195), in force: 財政部公告 114.11.27 台財稅字第11404671540號 under 遺產及贈與稅法 第12條之1第2項 (行政院公報, law/gazette_mof11404671540_estate115_20261212.htm/.txt): amounts for successions from 115.1.1 (2026): 一 (一) exemption 1,333萬, (四) 1 spouse 553萬, 2 descendant 56萬 each, 3 parent 138萬, 4 severe disability 693萬, 5 dependent siblings / grandparents 56萬, 6 funeral 138萬: "（一） 免稅額：新臺幣（下同）1,333萬元。 （二） 課稅級距金額： １、 遺產淨額5,621萬元以下者，課徵10％。 ２、 超過5,621萬元至1億1,242萬元者，課徵562萬1,000元，加超過5,621萬元部分之15％。 ３、 超過1億1,242萬元者，課徵1,405萬2,500元，加超過1億1,242萬元部分之20％。 （三） 不計入遺產總額之金額： １、 被繼承人日常生活必需之器具及用具：100萬元以下部分。 ２、 被繼承人職業上之工具：56萬元以下部分。 （四） 扣除額： １、 配偶扣除額：553萬元。 ２、 直系血親卑親屬扣除額：每人56萬元。其有未成年者，並得按其年齡距屆滿成年之年數，每年加扣56萬元。 ３、 父母扣除額：每人138萬元。 ４、 重度以上身心障礙特別扣除額：每人693萬元。 ５、 受被繼承人扶養之兄弟姊妹、祖父母扣除額：每人56萬元。兄弟姊妹中有未成年者". Reviewed. -/
theorem anchor_TwGlobal_EstateFamily_amounts_a22 : (TwGlobal.EstateFamily.amounts 2026).exemption = 1333 * 10000 ∧ (TwGlobal.EstateFamily.amounts 2026).funeral = 138 * 10000 ∧ (TwGlobal.EstateFamily.amounts 2026).spouse = 553 * 10000 ∧ (TwGlobal.EstateFamily.amounts 2026).descendant = 56 * 10000 ∧ (TwGlobal.EstateFamily.amounts 2026).parent = 138 * 10000 ∧ (TwGlobal.EstateFamily.amounts 2026).disability = 693 * 10000 ∧ (TwGlobal.EstateFamily.amounts 2026).dependent = 56 * 10000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/gazette_mof11404664070_pit115_20261212.txt (sha256 35ca7a8cd404344c, offset 794), in force: 財政部公告 114.11.27 台財稅字第11404664070號 under 所得稅法 第5條第4項, 第5條之1第1項, 第14條第4項 (行政院公報, law/gazette_mof11404664070_pit115_20261212.htm/.txt): amounts for 115年度 (2026): 六 (一) 1: NT$206,000 a year of service: "１、 一次領取總額在206,000元乘以退職服務年資之金額以下者，所得額為0。". Reviewed. -/
theorem anchor_TwGlobal_Retirement_lowerPerYear_a22 : TwGlobal.Retirement.lowerPerYear 2026 = 206000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/gazette_mof11404664070_pit115_20261212.txt (sha256 35ca7a8cd404344c, offset 893), in force: 財政部公告 114.11.27 台財稅字第11404664070號 under 所得稅法 第5條第4項, 第5條之1第1項, 第14條第4項 (行政院公報, law/gazette_mof11404664070_pit115_20261212.htm/.txt): amounts for 115年度 (2026): 六 (一) 3: NT$414,000 a year of service: "３、 超過414,000元乘以退職服務年資之金額部分，全數為所得額。". Reviewed. -/
theorem anchor_TwGlobal_Retirement_upperPerYear_a22 : TwGlobal.Retirement.upperPerYear 2026 = 414000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/gazette_mof11404664070_pit115_20261212.txt (sha256 35ca7a8cd404344c, offset 214), in force: 財政部公告 114.11.27 台財稅字第11404664070號 under 所得稅法 第5條第4項, 第5條之1第1項, 第14條第4項 (行政院公報, law/gazette_mof11404664070_pit115_20261212.htm/.txt): amounts for 115年度 (2026): 一: NT$101,000 a person: "一、 115年度綜合所得稅之免稅額，每人全年新臺幣（下同）101,000元；". Reviewed. -/
theorem anchor_TwTax26_exemption_a22 : TwTax26.exemption = 101000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/gazette_mof11404664070_pit115_20261212.txt (sha256 35ca7a8cd404344c, offset 268), in force: 財政部公告 114.11.27 台財稅字第11404664070號 under 所得稅法 第5條第4項, 第5條之1第1項, 第14條第4項 (行政院公報, law/gazette_mof11404664070_pit115_20261212.htm/.txt): amounts for 115年度 (2026): 一: NT$151,500 from age 70: "暨納稅義務人及其配偶之直系尊親屬年滿70歲受納稅義務人扶養者，每人全年151,500元。". Reviewed. -/
theorem anchor_TwTax26_exemption70_a22 : TwTax26.exemption70 = 151500 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/gazette_mof11404664070_pit115_20261212.txt (sha256 35ca7a8cd404344c, offset 313), in force: 財政部公告 114.11.27 台財稅字第11404664070號 under 所得稅法 第5條第4項, 第5條之1第1項, 第14條第4項 (行政院公報, law/gazette_mof11404664070_pit115_20261212.htm/.txt): amounts for 115年度 (2026): 二: NT$136,000: "二、 115年度綜合所得稅之標準扣除額，納稅義務人個人扣除136,000元；". Reviewed. -/
theorem anchor_TwTax26_stdSingle_a22 : TwTax26.stdSingle = 136000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/gazette_mof11404664070_pit115_20261212.txt (sha256 35ca7a8cd404344c, offset 351), in force: 財政部公告 114.11.27 台財稅字第11404664070號 under 所得稅法 第5條第4項, 第5條之1第1項, 第14條第4項 (行政院公報, law/gazette_mof11404664070_pit115_20261212.htm/.txt): amounts for 115年度 (2026): 二: NT$272,000 with a spouse: "有配偶者扣除272,000元。". Reviewed. -/
theorem anchor_TwTax26_stdMarried_a22 : TwTax26.stdMarried = 272000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/gazette_mof11404664070_pit115_20261212.txt (sha256 35ca7a8cd404344c, offset 367), in force: 財政部公告 114.11.27 台財稅字第11404664070號 under 所得稅法 第5條第4項, 第5條之1第1項, 第14條第4項 (行政院公報, law/gazette_mof11404664070_pit115_20261212.htm/.txt): amounts for 115年度 (2026): 三: NT$227,000: "三、 115年度綜合所得稅之薪資所得特別扣除額，每人每年扣除數額以227,000元為限。". Reviewed. -/
theorem anchor_TwTax26_salaryDed_a22 : TwTax26.salaryDed = 227000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/gazette_mof11404664070_pit115_20261212.txt (sha256 35ca7a8cd404344c, offset 928), in force: 財政部公告 114.11.27 台財稅字第11404664070號 under 所得稅法 第5條第4項, 第5條之1第1項, 第14條第4項 (行政院公報, law/gazette_mof11404664070_pit115_20261212.htm/.txt): amounts for 115年度 (2026): 六 (二): NT$894,000 for pensions paid in instalments: "（二） 分期領取退職所得者，以115年度全年領取總額，減除894,000元後之餘額為所得額。". Reviewed. -/
theorem anchor_TwTax26_pensionDed_a22 : TwTax26.pensionDed = 894000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/gazette_mof11404664070_pit115_20261212.txt (sha256 35ca7a8cd404344c, offset 478), in force: 財政部公告 114.11.27 台財稅字第11404664070號 under 所得稅法 第5條第4項, 第5條之1第1項, 第14條第4項 (行政院公報, law/gazette_mof11404664070_pit115_20261212.htm/.txt): amounts for 115年度 (2026): 五: 5 % to 610,000; 30,500 + 12 % to 1,380,000; 122,900 + 20 % to 2,770,000; 400,900 + 30 % to 5,190,000; 1,126,900 + 40 % above: "（一） 全年綜合所得淨額在610,000元以下者，課徵5％。 （二） 超過610,000元至1,380,000元者，課徵30,500元，加超過610,000元部分之12％。 （三） 超過1,380,000元至2,770,000元者，課徵122,900元，加超過1,380,000元部分之20％。 （四） 超過2,770,000元至5,190,000元者，課徵400,900元，加超過2,770,000元部分之30％。 （五） 超過5,190,000元者，課徵1,126,900元，加超過5,190,000元部分之40％。". Reviewed. -/
theorem anchor_TwTax26_quick_a22 : TwTax26.quick 610000 = 610000 * 5 / 100 ∧ TwTax26.quick 1000000 = 30500 + (1000000 - 610000) * 12 / 100 ∧ TwTax26.quick 1380000 = 122900 ∧ TwTax26.quick 2770000 = 400900 ∧ TwTax26.quick 5190000 = 1126900 ∧ TwTax26.quick 6190000 = 1126900 + (6190000 - 5190000) * 40 / 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/moj/ita_current.txt (sha256 8da5d67c2b7c5395, offset 17079), in force: 所得稅法 (law.moj.gov.tw current text, last amended 2026-09-11; law/moj/ita_current.txt, in law/ but never compared for this definition): 第15條 第4項: 8.5 % credit: "得就股利及盈餘合計金額按百分之八點五計算可抵減稅額". Reviewed. -/
theorem anchor_TwTax26_divCreditRate_a22 : TwTax26.divCreditRate = 85 * 100 / 10 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/moj/ita_current.txt (sha256 8da5d67c2b7c5395, offset 17133), in force: 所得稅法 (law.moj.gov.tw current text, last amended 2026-09-11; law/moj/ita_current.txt, in law/ but never compared for this definition): 第15條 第4項: at most NT$80,000 a return: "每一申報戶每年抵減金額以八萬元為限。". Reviewed. -/
theorem anchor_TwTax26_divCreditCap_a22 : TwTax26.divCreditCap = 80000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/moj/ita_current.txt (sha256 8da5d67c2b7c5395, offset 17177), in force: 所得稅法 (law.moj.gov.tw current text, last amended 2026-09-11; law/moj/ita_current.txt, in law/ but never compared for this definition): 第15條 第5項: 28 % separate tax: "百分之二十八之稅率分開計算應納稅額". Reviewed. -/
theorem anchor_TwTax26_divSepRate_a22 : TwTax26.divSepRate = 28 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/moj/ita_current.txt (sha256 8da5d67c2b7c5395, offset 18599), in force: 所得稅法 (law.moj.gov.tw current text, last amended 2026-09-11; law/moj/ita_current.txt, in law/ but never compared for this definition): 第17條 第1項 第2款 (三) 3: NT$270,000: "合計全年扣除數額以二十七萬元為限。". Reviewed. -/
theorem anchor_TwTax26_savingsCap_a22 : TwTax26.savingsCap = 270000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/moj/ita_current.txt (sha256 8da5d67c2b7c5395, offset 18813), in force: 所得稅法 (law.moj.gov.tw current text, last amended 2026-09-11; law/moj/ita_current.txt, in law/ but never compared for this definition): 第17條 第1項 第2款 (三) 6: NT$150,000 for the first child: "6.幼兒學前特別扣除：自中華民國一百十三年一月一日起，納稅義務人六歲以下之子女，第一名子女每年扣除十五萬元". Reviewed. -/
theorem anchor_TwTax26_preschool1_a22 : TwTax26.preschool1 = 150000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/moj/ita_current.txt (sha256 8da5d67c2b7c5395, offset 18867), in force: 所得稅法 (law.moj.gov.tw current text, last amended 2026-09-11; law/moj/ita_current.txt, in law/ but never compared for this definition): 第17條 第1項 第2款 (三) 6: NT$225,000 each further child: "第二名及以上子女每人每年扣除二十二萬五千元。". Reviewed. -/
theorem anchor_TwTax26_preschoolN_a22 : TwTax26.preschoolN = 225000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/moj/ita_current.txt (sha256 8da5d67c2b7c5395, offset 11913), in force: 所得稅法 (law.moj.gov.tw current text, last amended 2026-09-11; law/moj/ita_current.txt, in law/ but never compared for this definition): 第14條 第1項 第3類 五: 6 % of monthly wages: "依勞工退休金條例規定自願提繳之退休金或年金保險費，合計在每月工資百分之六範圍內，不計入提繳年度薪資收入課稅". Reviewed. -/
theorem anchor_TwTax26_volPensionPct_a22 : TwTax26.volPensionPct = 6 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/nhi_supp_reg_l0060027_art4_gl_20261212.md (sha256 88204d768baa136c, offset 23), in force: 全民健康保險扣取及繳納補充保險費辦法 第4條 第1項, 第2項 第1款 (version 2024-03-20, Global law taiwan-law@5db7c9c, law/nhi_supp_reg_l0060027_art4_gl_20261212.md + ARCHIVE_INDEX): premium on a single payment of NT$20,000 or more, the part above NT$10,000,000 exempt: "其單次給付金額達新臺幣二萬元者，應按規定之補充保險費率扣取補充保險費，並於給付日之次月底前填具繳款書，向保險人繳納。但符合本法第三十一條第一項第一款逾當月投保金額四倍部分之獎金，應全數計收補充保險費。 有下列情形之一者，免依前項規定扣取補充保險費： 一、單次給付金額逾新臺幣一千萬元之部分。". Reviewed. -/
theorem anchor_TwGlobal_NhiSupplement_individualPaymentBase_a22 : TwGlobal.NhiSupplement.individualPaymentBase 19999 = 0 ∧ TwGlobal.NhiSupplement.individualPaymentBase 20000 = 20000 ∧ TwGlobal.NhiSupplement.individualPaymentBase 10000000 = 10000000 ∧ TwGlobal.NhiSupplement.individualPaymentBase 25000000 = 10000000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/bmaa_j0080041_art45_gl_20261212.md (sha256 afe8afa07979dc14, offset 26), in force: 企業併購法 第45條 第1項 (version 2022-06-15, Global law taiwan-law@5db7c9c, law/bmaa_j0080041_art45_gl_20261212.md + ARCHIVE_INDEX): consolidated filing from 90 % of the subsidiary: "而持有其子公司股份或出資額達已發行股份總數或資本總額百分之九十者". Reviewed. -/
theorem anchor_TwGlobal_CxeConcepts_params26_grp_a22 : TwGlobal.CxeConcepts.params26.grp.map (·.minStakeBp) = some (90 * 100) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/moj/ita_current.txt (sha256 8da5d67c2b7c5395, offset 25227), in force: 所得稅法 (law.moj.gov.tw current text, last amended 2026-09-11; law/moj/ita_current.txt, in law/ but never compared for this definition): 第36條 第2款: donations to qualifying bodies up to 10 % of income: "凡對合於第十一條第四項規定之機關、團體之捐贈，以不超過所得額百分之十為限。". Reviewed. -/
theorem anchor_TwGlobal_CxeConcepts_params26_don_a22 : TwGlobal.CxeConcepts.params26.don.map (·.capProfitBp) = some (10 * 100) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/moj/G0340105.txt (sha256 5b485e74c154be19, offset 522), in force: 契稅條例 (law.moj.gov.tw current text, 修正日期 民國99年05月05日, law/moj/G0340105.txt, never compared for this definition): 第3條 第1款: sale 6 % of the contract value: "第 3 條 契稅稅率如下： 一、買賣契稅為其契價百分之六。". Reviewed. -/
theorem anchor_TwGlobal_Property_twDeedTax_a22 : ((TwGlobal.Property.twDeedTax { id := "h", household := { id := "h" }, year := 2026, purchases := [{ kind := .home, price := 9000000, assessed := 1000000 }] }).map (·.due)) = [1000000 * 6 / 100] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/moj/G0340102.txt (sha256 8d98fcc28e7d3c53, offset 996), in force: 房屋稅條例 (law.moj.gov.tw current text, 修正日期 民國113年01月03日, law/moj/G0340102.txt, never compared for this definition): 第5條 第1項 第1款 (一) own home 1.2 % (its proviso: 1 % for the only home nationwide below a local value, not modelled); 第2款 business use at least 3 % (the model takes the floor): "（一）供自住、公益出租人出租使用或以土地設定地上權之使用權房屋並供該使用權人自住使用者，為其房屋現值百分之一點二。". Reviewed. -/
theorem anchor_TwGlobal_Property_twHouseTax_a22 : ((TwGlobal.Property.twHouseTax { id := "h", household := { id := "h" }, year := 2026, assets := [{ kind := .home, value := 9000000, assessed := 1000000 }, { kind := .realEstate, value := 9000000, assessed := 2000000 }] }).map (·.due)) = [1000000 * 12 / 1000, 2000000 * 3 / 100] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/gazette_mof11404664070_pit115_20261212.txt (sha256 35ca7a8cd404344c, offset 313), in force: 財政部公告 114.11.27 台財稅字第11404664070號 under 所得稅法 第5條第4項, 第5條之1第1項, 第14條第4項 (行政院公報, law/gazette_mof11404664070_pit115_20261212.htm/.txt): amounts for 115年度 (2026): 二: standard deduction NT$136,000 (twRules doubles it for a married filer: 272,000): "二、 115年度綜合所得稅之標準扣除額，納稅義務人個人扣除136,000元；有配偶者扣除272,000元。". Reviewed. -/
theorem anchor_TwGlobal_HouseholdConcepts_rules26_a22 : TwGlobal.HouseholdConcepts.rules26 = TwGlobal.HouseholdConcepts.twRules 136000 := rfl

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/moj/G0340102.txt (sha256 8d98fcc28e7d3c53, offset 1053), in force: 房屋稅條例 第5條第1項第1款第1目 但書 (law.moj.gov.tw current text, 修正日期 民國113年01月03日, in force from 2024-07-01; law/moj/G0340102.txt): 1 % of 房屋現值 for the only home nationwide of the owner, spouse and minor children, self-used, at or below the local amount; applied by Property2025.family when the household confirms those facts and the local threshold (houseEnabled): "但本人、配偶及未成年子女於全國僅持有一戶房屋，供自住且房屋現值在一定金額以下者，為其房屋現值百分之一。". Reviewed.Q5. -/
theorem anchor_TwGlobal_Property2025_houseAmount_mq5 : TwGlobal.Property2025.houseAmount { id := "h", household := { id := "h" }, year := 2026, assets := [{ kind := .home, value := 9000000, assessed := 1000000 }] } = 1000000 * 1 / 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/bli_files_25697_20261211.txt (sha256 337ed7c07aa89141, offset 13989), in force: BLI table 自115年1月1日起適用 (2026): employee 20 % of 11.5 % LI + 1 % EI; table row 30 days: grade 29,500 -> 738, grade 45,800 -> 1,145 (29500x23/1000=678.5->679 + 29500x2/1000=59 = 738; 45800x23/1000=1053.4->1053 + 91.6->92 = 1145): "現行勞工保險普通事故保險費率11.5%，就業保險費率1%，按被保險人負擔20%". Reviewed. -/
-- provenance: official-example (BLI 2026 table, 30-day row)
theorem anchor_TwTax26_liEiMonthly_o6 : TwTax26.liEiMonthly 29500 = 738 ∧ TwTax26.liEiMonthly 45800 = 1145 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/bli_files_25697_20261211.txt (sha256 337ed7c07aa89141, offset 197), in force: BLI table 自115年1月1日起適用 (2026): part-time grades 11,100 .. 28,590 then 第1級 29,500 .. 第11級 45,800 (second header row of the same file): "11,100 | 12,540 | 13,500 | 15,840 | 16,500 | 17,280 | 17,880 | 19,047 | 20,008 | 21,009 | 22,000 | 23,100 | 24,000 | 25,250". Reviewed. -/
-- provenance: statute (BLI 2026 grade table)
theorem anchor_TwTax26_liGrades_o6 : TwTax26.liGrades = [11100, 12540, 13500, 15840, 16500, 17280, 17880, 19047, 20008, 21009, 22000, 23100, 24000, 25250, 26400, 27600, 28590, 29500, 30300, 31800, 33300, 34800, 36300, 38200, 40100, 42000, 43900, 45800] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/moj/G0340096.txt (sha256 06edb7122c56686c, offset 3018), in force: 土地稅法 第17條 (law.moj.gov.tw current text): 千分之二 = 2/1000 for owner-occupied residential land: "合於左列規定之自用住宅用地，其地價稅按千分之二計徵". Reviewed. -/
-- provenance: statute (土地稅法 第17條 千分之二)
theorem anchor_TwGlobal_RealProperty_rate2_o6 : TwGlobal.RealProperty.rate2.bands.map (·.rateNum) = [2] ∧ TwGlobal.RealProperty.rate2.rateDen = 1000 := by decide
