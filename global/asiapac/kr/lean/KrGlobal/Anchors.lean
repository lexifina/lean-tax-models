import KrGlobal.Consumption
import KrGlobal.Cover
import KrGlobal.CxeConcepts
import KrGlobal.MF
import KrGlobal.OwnerLoans
import KrGlobal.Property
import KrGlobal.Social
import KrGlobal.Transfers
import KrGlobal.Y2026.Corporate
import KrGlobal.Y2026.Other
import KrGlobal.Y2026.Pit.Basic
import KrGlobal.Y2026.Pit.Incentive
import KrGlobal.Y2026.Pit.Social
import KrGlobal.Y2026.Social

/-!
# KrGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lawgo/소득세법_20260701.html (sha256 b79d732430f42b88, offset 220419), in force: 소득세법 [시행 2026. 7. 1.] 법률 제21221호 (2025. 12. 23. 일부개정), law.go.kr, 제55조① table (unchanged for 2026): "종합소득 과세표준 세율 1,400만원 이하 과세표준의 6퍼센트 1,400만원 초과 5,000만원 이하 @@LATEX@@84만원 + \left(1,400만원을초과하는금액의15퍼센트\right)@@/LATEX@@ 5,000만원 초과 8,800만원 이하 @@LATEX@@624만원 + \left(5,000만원을초과하는금액의24퍼센트\right)@@/LATEX@@ 8,800만원 초과 1억5천만원 이하 @@LATEX@@1,536만원 + \left(8,800만원을초과하는금액의35퍼센트\right)@@/LATEX@@ 1억5천만원 초과 3억원 이하 @@LATEX@@3,706만원 + \left(1억5천만원을초과하는금액의38퍼센트\right)@@/LATEX@@ 3억원 초과 5억원 이하 @@LATEX@@9,406만원 + \lef". Reviewed. -/
theorem anchor_KrTax26_natSched : KrTax26.natSched = TaxKernel.Schedule.ofList [(0, 600), (1400 * 10000, 1500), (5000 * 10000, 2400), (8800 * 10000, 3500), (15000 * 10000, 3800), (30000 * 10000, 4000), (50000 * 10000, 4200), (100000 * 10000, 4500)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lawgo/소득세법_20260701.html (sha256 b79d732430f42b88, offset 184178), in force: 소득세법 [시행 2026. 7. 1.] 법률 제21221호 (2025. 12. 23. 일부개정), law.go.kr, 제47조① table and 단서 (공제액 2천만원 cap): "총급여액 공제액 500만원 이하 총 급여액의 100분의 70 500만원 초과 1천 500만원 이하 @@LATEX@@350만원 + \left(500만원을초과하는금액의100분의40\right)@@/LATEX@@ 1천 500만원 초과 4천 500만원 이하 @@LATEX@@750만원 + \left(1천500만원을초과하는금액의100분의15\right)@@/LATEX@@ 4천 500만원 초과 1억원 이하 @@LATEX@@1천200만원 + \left(4천500만원을초과하는금액의100분의5\right)@@/LATEX@@ 1억원 초과 1천475만원 + \left(1억원을초과하는금액의100분의2\right)". Reviewed. -/
theorem anchor_KrTax26_earnedDed : KrTax26.earnedDedSched = TaxKernel.Schedule.ofList [(0, 7000), (500 * 10000, 4000), (1500 * 10000, 1500), (4500 * 10000, 500), (10000 * 10000, 200)] ∧ KrTax26.earnedDedCap = 2000 * 10000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lawgo/소득세법_20260701.html (sha256 b79d732430f42b88, offset 186191), in force: 소득세법 [시행 2026. 7. 1.] 법률 제21221호 (2025. 12. 23. 일부개정), law.go.kr, 제47조의2① table; 단서 900만원 cap: "총연금액 공제액 350만원 이하 총연금액 350만원 초과 700만원 이하 @@LATEX@@350만원 + \left(350만원을초과하는금액의100분의40\right)@@/LATEX@@ 700만원 초과 1400만원 이하 @@LATEX@@490만원 + \left(700만원을초과하는금액의100분의20\right)@@/LATEX@@ 1400만원 초과 @@LATEX@@630만원 + \left(1400만원을초과하는금액의100분의10\right)@@/LATEX@@". Reviewed. -/
theorem anchor_KrTax26_pensionDed : KrTax26.pensionDedSched = TaxKernel.Schedule.ofList [(0, 10000), (350 * 10000, 4000), (700 * 10000, 2000), (1400 * 10000, 1000)] ∧ KrTax26.pensionDedCap = 900 * 10000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lawgo/소득세법_20260701.txt (sha256 f18fb67c74d3e4c4, offset 44321), in force: 소득세법 [시행 2026. 7. 1.] 법률 제21221호 (2025. 12. 23. 일부개정), law.go.kr, 제50조①: "제50조(기본공제) ① 종합소득이 있는 거주자(자연인만 해당한다)에 대해서는 다음 각 호의 어느 하나에 해당하는 사람의 수에 1명당 연 150만원을 곱하여 계산한 금액을 그 거주자의 해당 과세기간의 종합소득금액에서 공제한다. <개정 2015. 12. 15., 2024. 12. 31.> 1. 해당 거주자 2. 거주자의 배우자로서 해당 과세기간의 소득금액이 없거나 해당 과세기간의 소득금액 합계액이 100만원 이하인 사람(총급여액 500만원 이하의 근로소득만 있는". Reviewed. -/
theorem anchor_KrTax26_basicDed : KrTax26.basicDed = 150 * 10000 ∧ KrTax26.depIncomeLimit = 100 * 10000 ∧ KrTax26.depWageLimit = 500 * 10000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lawgo/소득세법_20260701.txt (sha256 f18fb67c74d3e4c4, offset 45313), in force: 소득세법 [시행 2026. 7. 1.] 법률 제21221호 (2025. 12. 23. 일부개정), law.go.kr, 제51조①1·3: "제51조(추가공제) ① 제50조에 따른 기본공제대상이 되는 사람(이하 “기본공제대상자”라 한다)이 다음 각 호의 어느 하나에 해당하는 경우에는 거주자의 해당 과세기간 종합소득금액에서 기본공제 외에 각 호별로 정해진 금액을 추가로 공제한다. 다만, 제3호와 제6호에 모두 해당되는 경우에는 제6호를 적용한다. <개정 2013. 1. 1., 2014. 1. 1.> 1. 70세 이상인 사람(이하 “경로우대자”라 한다)의 경우 1명당 연 100만원 2. 대통령령으로 정하는 장애인(이하 “장애인”이라 한다)인 경우 1명당 연 200만원 3. 해당 거주자(해당 과세기간에 종합소득과세표준을 계산할 때 합산하는 종합소득금액이 3천만원 이하인 거주자로 한정한다)가 배우자가 없는 여성으로서 제50조제1항제3호에 따른 부양가족이". Reviewed. -/
theorem anchor_KrTax26_addDed : KrTax26.elderlyDed = 100 * 10000 ∧ KrTax26.womanDed = 50 * 10000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lawgo/법인세법_20260701.html (sha256 7813325d7d78f887, offset 246057), in force: 법인세법 [시행 2026. 7. 1.] (제55조① 개정 2025. 12. 23., 사업연도 from 2026-01-01), law.go.kr: "과세표준 세율 2억원 이하 과세표준의 100분의 10 2억원 초과 200억원 이하 @@LATEX@@2천만원 + \left(2억원을 초과하는 금액의 100분의 20\right)@@/LATEX@@ 200억원 초과 3천억원 이하 @@LATEX@@39억8천만원 + \left(200억원을 초과하는 금액의 100분의 22\right)@@/LATEX@@ 3천억원 초과 @@LATEX@@655억8천만원 + \left(3천억원을 초과하는 금액의 100분의 25\right)@@/LATEX@@". Reviewed. -/
theorem anchor_KrGlobal_Y2026_Corporate_cit : KrGlobal.Y2026.Corporate.cit.sched = TaxKernel.Schedule.ofList [(0, 1000), (20000 * 10000, 2000), (2000000 * 10000, 2200), (30000000 * 10000, 2500)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lawgo/부가가치세법_20260102.txt (sha256 7b6a0e9f580e8af7, offset 19770), in force: 부가가치세법 [시행 2026. 1. 2.], 제30조, law.go.kr: "제30조(세율) 부가가치세의 세율은 10퍼센". Reviewed. -/
theorem anchor_KrGlobal_Consumption_vat : KrGlobal.Consumption.vat.standard = 10 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/nhis_limit_notice_2025-222_20261127.txt (sha256 159f9631075acaeb, offset 435), in force: 보건복지부고시 제2025-222호 (월별 건강보험료액의 상한과 하한에 관한 고시, 2025.12.24 개정, 시행 2026.1.1; NHIS law service copy) 제2조1호: employer half of the monthly cap: "1. 직장가입자의 보수월액보험료 : 9,183,480원". Reviewed. -/
theorem anchor_KrGlobal_Y2026_Other_healthCapAnnual2026 : KrGlobal.Y2026.Other.healthCapAnnual2026 = 12 * (9183480 / 2) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lawgo/소득세법_20260701.txt (sha256 f18fb67c74d3e4c4, offset 44846), in force: 소득세법 [시행 2026. 7. 1.] (law.go.kr 현행 text, lsiSeq per law/ARCHIVE_INDEX), unchanged in this provision through 2026: 제50조①3호나목: "나. 거주자의 직계비속으로서 대통령령으로 정하는 사람과 대통령령으로 정하는 동거 입양자(이하 “입양자”라 한다)로서 20세 이하(20세가 되는 날과 그 이전 기간을 말한다.". Reviewed. -/
theorem anchor_KrTax26_childMaxAge : KrTax26.childMaxAge = 20 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lawgo/소득세법_20260701.txt (sha256 f18fb67c74d3e4c4, offset 58893), in force: 소득세법 [시행 2026. 7. 1.] (law.go.kr 현행 text, lsiSeq per law/ARCHIVE_INDEX), unchanged in this provision through 2026: 제59조의3① 단서: "연금저축계좌에 납입한 금액 중 600만원 이내의 금액과 퇴직연금계좌에 납입한 금액을 합한 금액이 연 900만원을 초과하는 경우". Reviewed. -/
theorem anchor_KrTax26_pensionAcctCap : KrTax26.pensionAcctCap = 900 * 10000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lawgo/소득세법_20260701.txt (sha256 f18fb67c74d3e4c4, offset 64822), in force: 소득세법 [시행 2026. 7. 1.] (law.go.kr 현행 text, lsiSeq per law/ARCHIVE_INDEX), unchanged in this provision through 2026: 제59조의4⑨1호: "1. 근로소득이 있는 거주자로서 제6항, 제52조제8항 및 「조세특례제한법」 제95조의2제3항에 따른 소득공제나 세액공제 신청을 하지 아니한 경우: 연 13만원". Reviewed. -/
theorem anchor_KrTax26_stdCreditEmployee : KrTax26.stdCreditEmployee = 13 * 10000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lawgo/소득세법_20260701.txt (sha256 f18fb67c74d3e4c4, offset 64912), in force: 소득세법 [시행 2026. 7. 1.] (law.go.kr 현행 text, lsiSeq per law/ARCHIVE_INDEX), unchanged in this provision through 2026: 제59조의4⑨2호나목 (가목 성실사업자 12만원 not this def): "2. 종합소득이 있는 거주자(근로소득이 있는 자는 제외한다)로서 「조세특례제한법」 제122조의3에 따른 세액공제 신청을 하지 아니한 경우: 다음 각 목의 구분에 따른 금액 가. 제160조의5제3항에 따른 사업용계좌의 신고 등 대통령령으로 정하는 요건에 해당하는 사업자(이하 “성실사업자”라 한다)의 경우: 연 12만원 나. 가목 외의 경우: 연 7만원". Reviewed. -/
theorem anchor_KrTax26_stdCreditOther : KrTax26.stdCreditOther = 7 * 10000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lawgo/소득세법_20260701.txt (sha256 f18fb67c74d3e4c4, offset 13398), in force: 소득세법 [시행 2026. 7. 1.] (law.go.kr 현행 text, lsiSeq per law/ARCHIVE_INDEX), unchanged in this provision through 2026: 제14조③6호: "6. 제3호부터 제5호까지의 규정 외의 이자소득과 배당소득(제17조제1항제8호에 따른 배당소득은 제외한다)으로서 그 소득의 합계액이 2천만원(이하 “이자소득등의 종합과세기준금액”이라 한다)". Reviewed. -/
theorem anchor_KrTax26_finThreshold : KrTax26.finThreshold = 2000 * 10000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lawgo/소득세법_20260701.txt (sha256 f18fb67c74d3e4c4, offset 159203), in force: 소득세법 [시행 2026. 7. 1.] (law.go.kr 현행 text, lsiSeq per law/ARCHIVE_INDEX), unchanged in this provision through 2026: 제129조①1호라목: "다. 제16조제1항제10호에 따른 직장공제회 초과반환금에 대해서는 기본세율 라. 그 밖의 이자소득에 대해서는 100분의 14". Reviewed. -/
theorem anchor_KrTax26_finRateBp : KrTax26.finRateBp = 14 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lawgo/조세특례제한법_20260918_284389.txt (sha256 84d76a80ff6fdbfe, offset 327063), in force: 조세특례제한법 [시행 2026. 9. 18.] (law.go.kr 현행 text); 근로·자녀장려금 provisions last amended 2023-12-31, in force for the 2026 income year: 제100조의28①2호: "2. 거주자(그 배우자를 포함한다. 이하 이 조에서 같다)의 연간 총소득의 합계액이 7천만원 미만일 것". Reviewed. -/
theorem anchor_KrTax26_ctcLimit : KrTax26.ctcLimit = 7000 * 10000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lawgo/조세특례제한법_20260918_284389.txt (sha256 84d76a80ff6fdbfe, offset 305120), in force: 조세특례제한법 [시행 2026. 9. 18.] (law.go.kr 현행 text); 근로·자녀장려금 provisions last amended 2023-12-31, in force for the 2026 income year: 제100조의3⑤2호가목 (3호 맞벌이: 3백만원 이상): "가. 배우자의 제3호에 따른 총급여액 등이 3백만원 미만인 가구". Reviewed. -/
theorem anchor_KrTax26_dualEarnerMin : KrTax26.dualEarnerMin = 300 * 10000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lawgo/조세특례제한법_20260918_284389.txt (sha256 84d76a80ff6fdbfe, offset 306428), in force: 조세특례제한법 [시행 2026. 9. 18.] (law.go.kr 현행 text); 근로·자녀장려금 provisions last amended 2023-12-31, in force for the 2026 income year: 제100조의4①2호 (부양자녀 18세 미만; the model stores the last age, 17): "2. 18세 미만일 것. 다만, 대통령령 으로 정하는 장애인의 경우에는 연령의 제한을 받지 아니한다.". Reviewed. -/
theorem anchor_KrTax26_dependentChildMaxAge : KrTax26.dependentChildMaxAge = 18 - 1 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lawgo/아동수당법_20260910_286729.txt (sha256 be3d69620c4e46a1, offset 828), in force: 아동수당법 [시행 2026. 9. 10.] 제4조① as amended by 법률 제21489호 (2026. 3. 20.; 부칙 제2조①1호: 9세 for 2026, applied in Household.childBenefits): 매월 10만원, unchanged: "제4조(아동수당의 지급 대상 및 지급액) ① 아동수당은 13세 미만의 아동에게 매월 10만원을 지급한다.". Reviewed. -/
theorem anchor_KrTax26_childAllowanceMonthly : KrTax26.childAllowanceMonthly = 10 * 10000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/nhis_limit_notice_2025-222_20261127.txt (sha256 159f9631075acaeb, offset 466), in force: 보건복지부고시 제2025-222호 (월별 건강보험료액의 상한과 하한에 관한 고시, 2025.12.24 개정, 시행 2026.1.1; NHIS law service copy) 제2조2호 (= half of 제2조1호 9,183,480원): "2. 직장가입자의 소득월액 보험료 및 지역가입자의 월별 보험료액 : 4,591,740원". Reviewed. -/
theorem anchor_KrTax26_healthCapAnnual2026 : KrTax26.healthCapAnnual2026 = 12 * 4591740 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/nhis_limit_notice_2025-222_20261127.txt (sha256 159f9631075acaeb, offset 722), in force: 보건복지부고시 제2025-222호 (월별 건강보험료액의 상한과 하한에 관한 고시, 2025.12.24 개정, 시행 2026.1.1; NHIS law service copy) 제3조2호: "2. 지역가입자의 월별 보험료액 : 20,160원". Reviewed. -/
theorem anchor_KrTax26_healthFloorAnnual2026 : KrTax26.healthFloorAnnual2026 = 12 * 20160 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/nhis_notice_2026_rates_20251226.txt (sha256 0af8cfb1a864c3a5, offset 8175), in force: 국민건강보험공단 공지 2026년도 보험료율 기준 안내 (2025.12.26; the 외국인 지역가입자 minimum = previous-year average premium under 장기체류 재외국민 및 외국인에 대한 건강보험 적용기준): "외국인 지역가입자 평균보험료: 158,630원". Reviewed. -/
theorem anchor_KrTax26_foreignFloorAnnual2026 : KrTax26.foreignFloorAnnual2026 = 12 * 158630 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lawgo/지방세법_20260701.html (sha256 b8c5617a608bb72f, offset 321943), in force: 지방세법, law.go.kr 현행 text in force from 20260701, fetched 2026-11-21 / 2026-12-11; 지방세법 제92조제1항 표 (개인지방소득세 표준세율; rates per mille x 10 = basis points): "과세표준 세율 1천400만원 이하 과세표준의 1천분의 6 1천400만원 초과 5천만원 이하 @@LATEX@@8만4천원 + \left(1천400만원을초과하는금액의1천분의15\right)@@/LATEX@@ 5천만원 초과 8천800만원 이하 @@LATEX@@62만4천원 + \left(5천만원을초과하는금액의1천분의24\right)@@/LATEX@@ 8천800만원 초과 1억5천만원 이하 @@LATEX@@153만6천원 + \left(8천800만원을초과하는금액의1천분의35\right)@@/LATEX@@ 1억5천만원 초과 3억원 이하 @@LATEX@@370만6천원 + \left(1억5천만원을초과하는금액의1천분의38\right)@@/LATEX@@ 3억원 초과 5억원 이하 @@LATEX@@940만6천원 + \left(3억원을". Reviewed. -/
theorem anchor_KrTax26_localSched : KrTax26.localSched = TaxKernel.Schedule.ofList [(0, 6 * 10), (1400 * 10000, 15 * 10), (5000 * 10000, 24 * 10), (8800 * 10000, 35 * 10), (15000 * 10000, 38 * 10), (30000 * 10000, 40 * 10), (50000 * 10000, 42 * 10), (100000 * 10000, 45 * 10)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lawgo/소득세법_20260701.html (sha256 b79d732430f42b88, offset 242926), in force: 소득세법, law.go.kr 현행 text in force from 20260701, fetched 2026-11-21 / 2026-12-11; 소득세법 제59조제1항 표: "근로소득에 대한 종합소득 산출세액 공제액 130만원 이하 산출세액의 100분의 55 130만원 초과 @@LATEX@@71만5천원 + \left(130만원을초과하는금액의100분의30\right)@@/LATEX@@". Reviewed. -/
theorem anchor_KrTax26_earnedCreditSched : KrTax26.earnedCreditSched = TaxKernel.Schedule.ofList [(0, 55 * 100), (130 * 10000, 30 * 100)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lawgo/소득세법_20260701.txt (sha256 f18fb67c74d3e4c4, offset 57277), in force: 소득세법, law.go.kr 현행 text in force from 20260701, fetched 2026-11-21 / 2026-12-11; 소득세법 제59조제2항: "② 제1항에도 불구하고 공제세액이 다음 각 호의 구분에 따른 금액을 초과하는 경우에 그 초과하는 금액은 없는 것으로 한다. <신설 2014. 1. 1., 2015. 5. 13., 2022. 12. 31.> 1. 총급여액이 3천 300만원 이하인 경우: 74만원 2. 총급여액이 3천 300만원 초과 7천만원 이하인 경우: 74만원 - [(총급여액 - 3천 300만원) × 8/1000]. 다만, 위 금액이 66만원보다 적은 경우에는 66만원으로 한다. 3. 총급여액이 7천만원 초과 1억2천만원 이하인 경우: 66만원 - [(총급여액 - 7천만원) × 1/2]. 다만, 위 금액이 50만원보다 적은 경우에는 50만원으로 한다. 4. 총급여액이 1억2천만원을 초과하는 경우: 50만원 - [(총급여액 - 1억2천만원)". Reviewed. -/
theorem anchor_KrTax26_earnedCreditLimit : KrTax26.earnedCreditLimit 33000000 = 740000 ∧ KrTax26.earnedCreditLimit 40000000 = 740000 - (40000000 - 33000000) * 8 / 1000 ∧ KrTax26.earnedCreditLimit 60000000 = 660000 ∧ KrTax26.earnedCreditLimit 70000000 = 660000 ∧ KrTax26.earnedCreditLimit 70100000 = 660000 - (70100000 - 70000000) / 2 ∧ KrTax26.earnedCreditLimit 100000000 = 500000 ∧ KrTax26.earnedCreditLimit 120000000 = 500000 ∧ KrTax26.earnedCreditLimit 120400000 = 500000 - (120400000 - 120000000) / 2 ∧ KrTax26.earnedCreditLimit 130000000 = 200000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lawgo/소득세법_20260701.txt (sha256 f18fb67c74d3e4c4, offset 58127), in force: 소득세법, law.go.kr 현행 text in force from 20260701, fetched 2026-11-21 / 2026-12-11; 소득세법 제59조의2제1항: "1. 1명인 경우: 연 25만원 2. 2명인 경우: 연 55만원 3. 3명 이상인 경우: 연 55만원과 2명을 초과하는 1명당 연 40만원을 합한 금액". Reviewed. -/
theorem anchor_KrTax26_childCredit : KrTax26.childCredit 0 = 0 ∧ KrTax26.childCredit 1 = 250000 ∧ KrTax26.childCredit 2 = 550000 ∧ KrTax26.childCredit 4 = 550000 + 400000 * (4 - 2) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lawgo/소득세법_20260701.txt (sha256 f18fb67c74d3e4c4, offset 58340), in force: 소득세법, law.go.kr 현행 text in force from 20260701, fetched 2026-11-21 / 2026-12-11; 소득세법 제59조의2제3항: "1. 출산하거나 입양 신고한 공제대상자녀가 첫째인 경우: 연 30만원 2. 출산하거나 입양 신고한 공제대상자녀가 둘째인 경우: 연 50만원 3. 출산하거나 입양 신고한 공제대상자녀가 셋째 이상인 경우: 연 70만원". Reviewed. -/
theorem anchor_KrTax26_birthCredit : KrTax26.birthCredit 1 = 300000 ∧ KrTax26.birthCredit 2 = 500000 ∧ KrTax26.birthCredit 3 = 700000 ∧ KrTax26.birthCredit 5 = 700000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lawgo/조세특례제한법_20260918_284389.txt (sha256 84d76a80ff6fdbfe, offset 304059), in force: 조세특례제한법, law.go.kr 현행 text in force from 20260918 (lsiSeq 284389), fetched 2026-11-21 / 2026-12-11; 조세특례제한법 제100조의3제1항제2호 표: "가구원 구성 총소득기준금액 단독가구 2천200만원 홑벌이 가구 3천200만원 맞벌이 가구 4천400만원". Reviewed. -/
theorem anchor_KrTax26_eitcLimit : KrTax26.eitcLimit 0 = 2200 * 10000 ∧ KrTax26.eitcLimit 1 = 3200 * 10000 ∧ KrTax26.eitcLimit 2 = 4400 * 10000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lawgo/조세특례제한법_20260918_284389.html (sha256 b17f6cd31bbd5433, offset 1035979), in force: 조세특례제한법, law.go.kr 현행 text in force from 20260918 (lsiSeq 284389), fetched 2026-11-21 / 2026-12-11; 조세특례제한법 제100조의5제1항제1호 (단독가구): "목별 총급여액 등 근로장려금 가 400만원 미만 @@LATEX@@총급여액등 \times 400분의165@@/LATEX@@ 나 400만원 이상 900만원 미만 165만원 다 900만원 이상 2천200만원 미만 @@LATEX@@165만원- \left(총급여액등- 900만원\right) \times 1천300분의165@@/LATEX@@". Reviewed. -/
theorem anchor_KrTax26_eitcFormula_a : KrTax26.eitcFormula 0 2000000 = (2000000 * 165, 400) ∧ KrTax26.eitcFormula 0 5000000 = (165 * 10000, 1) ∧ KrTax26.eitcFormula 0 10000000 = (165 * 10000 * (1300 * 10000) - (10000000 - 900 * 10000) * (165 * 10000), 1300 * 10000) ∧ KrTax26.eitcFormula 0 22000000 = (0, 1) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lawgo/조세특례제한법_20260918_284389.html (sha256 b17f6cd31bbd5433, offset 1036289), in force: 조세특례제한법, law.go.kr 현행 text in force from 20260918 (lsiSeq 284389), fetched 2026-11-21 / 2026-12-11; 조세특례제한법 제100조의5제1항제2호 (홑벌이 가구): "목별 총급여액 등 근로장려금 가 700만원 미만 @@LATEX@@총급여액등 \times 700분의285@@/LATEX@@ 나 700만원 이상 1천400만원 미만 285만원 다 1천400만원 이상 3천200만원 미만 @@LATEX@@285만원- \left(총급여액등- 1천400만원\right) \times 1천800분의285@@/LATEX@@". Reviewed. -/
theorem anchor_KrTax26_eitcFormula_b : KrTax26.eitcFormula 1 2000000 = (2000000 * 285, 700) ∧ KrTax26.eitcFormula 1 10000000 = (285 * 10000, 1) ∧ KrTax26.eitcFormula 1 20000000 = (285 * 10000 * (1800 * 10000) - (20000000 - 1400 * 10000) * (285 * 10000), 1800 * 10000) ∧ KrTax26.eitcFormula 1 32000000 = (0, 1) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lawgo/조세특례제한법_20260918_284389.html (sha256 b17f6cd31bbd5433, offset 1036604), in force: 조세특례제한법, law.go.kr 현행 text in force from 20260918 (lsiSeq 284389), fetched 2026-11-21 / 2026-12-11; 조세특례제한법 제100조의5제1항제3호 (맞벌이 가구): "목별 총급여액 등 근로장려금 가 800만원 미만 @@LATEX@@총급여액등 \times 800분의330@@/LATEX@@ 나 800만원 이상 1천700만원 미만 330만원 다 1천700만원 이상 4천400만원 미만 @@LATEX@@330만원- \left(총급여액등- 1천700만원\right) \times 2천700분의330@@/LATEX@@". Reviewed. -/
theorem anchor_KrTax26_eitcFormula_c : KrTax26.eitcFormula 2 2000000 = (2000000 * 330, 800) ∧ KrTax26.eitcFormula 2 10000000 = (330 * 10000, 1) ∧ KrTax26.eitcFormula 2 30000000 = (330 * 10000 * (2700 * 10000) - (30000000 - 1700 * 10000) * (330 * 10000), 2700 * 10000) ∧ KrTax26.eitcFormula 2 44000000 = (0, 1) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lawgo/조세특례제한법_20260918_284389.html (sha256 b17f6cd31bbd5433, offset 1123158), in force: 조세특례제한법, law.go.kr 현행 text in force from 20260918 (lsiSeq 284389), fetched 2026-11-21 / 2026-12-11; 조세특례제한법 제100조의29제1항제1호 (홑벌이 가구; 50만원 per 4천900만원 of income): "목별 총급여액 등 자녀장려금 가 2천100만원 미만 @@LATEX@@부양자녀의수 \times 100만원@@/LATEX@@ 나 2천100만원 이상 7천만원 미만 @@LATEX@@부양자녀의수 \times \left[100만원- \left(총급여액등- 2천100만원\right) \times 4천900분의50\right]@@/LATEX@@". Reviewed. -/
theorem anchor_KrTax26_ctcFormula_a : KrTax26.ctcFormula 1 10000000 = (100 * 10000, 1) ∧ KrTax26.ctcFormula 1 30000000 = (100 * 10000 * (4900 * 10000) - (30000000 - 2100 * 10000) * (50 * 10000), 4900 * 10000) ∧ KrTax26.ctcFormula 1 70000000 = (0, 1) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lawgo/조세특례제한법_20260918_284389.html (sha256 b17f6cd31bbd5433, offset 1123469), in force: 조세특례제한법, law.go.kr 현행 text in force from 20260918 (lsiSeq 284389), fetched 2026-11-21 / 2026-12-11; 조세특례제한법 제100조의29제1항제2호 (맞벌이 가구): "목별 총급여액 등 자녀장려금 가 2천500만원 미만 @@LATEX@@부양자녀의수 \times 100만원@@/LATEX@@ 나 2천500만원 이상 7천만원 미만 @@LATEX@@부양자녀의수 \times \left[100만원- \left(총급여액등- 2천500만원\right) \times 4천500분의50\right]@@/LATEX@@". Reviewed. -/
theorem anchor_KrTax26_ctcFormula_b : KrTax26.ctcFormula 2 10000000 = (100 * 10000, 1) ∧ KrTax26.ctcFormula 2 30000000 = (100 * 10000 * (4500 * 10000) - (30000000 - 2500 * 10000) * (50 * 10000), 4500 * 10000) ∧ KrTax26.ctcFormula 2 70000000 = (0, 1) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lawgo/조세특례제한법_20260918_284389.txt (sha256 84d76a80ff6fdbfe, offset 304139), in force: 조세특례제한법, law.go.kr 현행 text in force from 20260918 (lsiSeq 284389), fetched 2026-11-21 / 2026-12-11; 조세특례제한법 제100조의3제1항제2호, 제4호 (the 1억7천만원 halving of 제100조의5 is read in the html, not exercised here): "4. 가구원이 소유하고 있는 토지ㆍ건물ㆍ자동차ㆍ예금 등 대통령령 으로 정하는 재산의 합계액(이하 제10절의4에서 “가구원 재산의 합계액”이라 한다)이 2억4천만원 미만일 것". Reviewed. -/
theorem anchor_KrTax26_eitcWithAssets : KrTax26.eitcWithAssets 0 5000000 5000000 (24000 * 10000) 2026 = 0 ∧ KrTax26.eitcWithAssets 0 5000000 (2200 * 10000) 0 2026 = 0 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lawgo/조세특례제한법_20260918_284389.txt (sha256 84d76a80ff6fdbfe, offset 327143), in force: 조세특례제한법, law.go.kr 현행 text in force from 20260918 (lsiSeq 284389), fetched 2026-11-21 / 2026-12-11; 조세특례제한법 제100조의28제1항제2호, 제4호: "4. 가구원 재산의 합계액이 2억4천만원 미만일 것". Reviewed. -/
theorem anchor_KrTax26_ctcWithAssets : KrTax26.ctcWithAssets 1 1 10000000 10000000 0 (24000 * 10000) 2026 = 0 ∧ KrTax26.ctcWithAssets 1 1 10000000 (7000 * 10000) 0 0 2026 = 0 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lawgo/국민연금법_20261020_291347.txt (sha256 801da7762c324966, offset 116259), in force: 국민연금법, law.go.kr 현행 text in force from 20261020 (lsiSeq 291347), fetched 2026-11-21 / 2026-12-11; 국민연금법 부칙 (법률, 2026년 사업장가입자 근로자 부담 1만분의 475); monthly 3 000 000 within the 2026 기준소득월액 limits: "2026년은 1만분의 475". Reviewed. -/
theorem anchor_KrTax26_pensionEmployee : KrTax26.pensionEmployee 40 36000000 2026 = 36000000 * 475 / 10000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lawgo/국민건강보험법시행령_20261201_292081.txt (sha256 fb1d21960930ac80, offset 34646), in force: 국민건강보험법시행령, law.go.kr 현행 text in force from 20261201 (lsiSeq 292081), fetched 2026-11-21 / 2026-12-11; 국민건강보험법 시행령 제44조제1항 (half each, 법 제76조): "각각 1만분의 719로 한다.". Reviewed. -/
theorem anchor_KrTax26_healthEmployeeY : KrTax26.healthEmployeeY 2026 12000000 = 12000000 * 719 / 20000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lawgo/노인장기요양보험법시행령_20260512_286011.txt (sha256 48bed8390bb089ae, offset 1277), in force: 노인장기요양보험법시행령, law.go.kr 현행 text in force from 20260512 (lsiSeq 286011), fetched 2026-11-21 / 2026-12-11; 노인장기요양보험법 시행령 제4조 with 법 제9조제1항 (건강보험료 x 장기요양보험료율 / 건강보험료율): "장기요양보험료율은 100만분의 9,448로 한다.". Reviewed. -/
theorem anchor_KrTax26_ltcEmployeeY : KrTax26.ltcEmployeeY 2026 12000000 = 12000000 * 719 / 20000 * 9448 / 71900 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lawgo/고용보험및산업재해보상보험의보험료징수등에관한법률시행령_20251223_280527.txt (sha256 a56128653adf3402, offset 7141), in force: 고용보험및산업재해보상보험의보험료징수등에관한법률시행령, law.go.kr 현행 text in force from 20251223 (lsiSeq 280527), fetched 2026-11-21 / 2026-12-11; 보험료징수법 시행령 제12조제1항제2호 (근로자 half): "2. 실업급여의 보험료율: 1천분의 18". Reviewed. -/
theorem anchor_KrTax26_employmentEmployeeY : KrTax26.employmentEmployeeY 2026 10000000 = 10000000 * 18 / 2000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lawgo/국민연금법_20261020_291347.txt (sha256 801da7762c324966, offset 116502), in force: 국민연금법, law.go.kr 현행 text in force from 20261020 (lsiSeq 291347), fetched 2026-11-21 / 2026-12-11; 국민연금법 부칙 제2항 (지역가입자 2026): "1. 2026년은 1천분의 95". Reviewed. -/
theorem anchor_KrTax26_pensionSelf26 : KrTax26.pensionSelf26 40 36000000 = 36000000 * 95 / 1000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lawgo/국민건강보험법시행령_20261201_292081.txt (sha256 fb1d21960930ac80, offset 34646), in force: 국민건강보험법시행령, law.go.kr 현행 text in force from 20261201 (lsiSeq 292081), fetched 2026-11-21 / 2026-12-11; 국민건강보험법 시행령 제44조제1항 (지역가입자 full rate) + 장기요양 100만분의 9,448 (시행령 제4조): "각각 1만분의 719로 한다.". Reviewed. -/
theorem anchor_KrTax26_healthSelf26 : KrTax26.healthSelf26 12000000 = 12000000 * 719 / 10000 + 12000000 * 719 / 10000 * 9448 / 71900 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lawgo/국민건강보험법시행령_20261201_292081.txt (sha256 fb1d21960930ac80, offset 34646), in force: 국민건강보험법 시행령 제44조제1항 (1만분의 719, half each), law.go.kr 현행 2026-12-01: "각각 1만분의 719로 한다.". Reviewed. -/
theorem anchor_KrGlobal_Y2026_Other_health : KrGlobal.Y2026.Other.health 12000000 = 12000000 * 719 / 20000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lawgo/노인장기요양보험법시행령_20260512_286011.txt (sha256 48bed8390bb089ae, offset 1277), in force: 노인장기요양보험법 시행령 제4조 (100만분의 9,448) with 법 제9조제1항: "장기요양보험료율은 100만분의 9,448로 한다.". Reviewed. -/
theorem anchor_KrGlobal_Y2026_Other_ltc : KrGlobal.Y2026.Other.ltc 12000000 = 12000000 * 719 / 20000 * 9448 / 71900 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lawgo/국민건강보험법시행령_20261201_292081.txt (sha256 fb1d21960930ac80, offset 34646), in force: 국민건강보험법 시행령 제44조제1항 (1만분의 719, half each), law.go.kr 현행 2026-12-01; monthly half truncated to 10 won (국민건강보험법 시행령 제33조? convention): "각각 1만분의 719로 한다.". Reviewed. -/
theorem anchor_KrGlobal_Y2026_Other_nhisMonthlyHealth : KrGlobal.Y2026.Other.nhisMonthlyHealth 3000000 = 3000000 * 719 / 10000 / 2 / 10 * 10 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lawgo/노인장기요양보험법시행령_20260512_286011.txt (sha256 48bed8390bb089ae, offset 1277), in force: 노인장기요양보험법 시행령 제4조, monthly, truncated to 10 won: "장기요양보험료율은 100만분의 9,448로 한다.". Reviewed. -/
theorem anchor_KrGlobal_Y2026_Other_nhisMonthlyLtc : KrGlobal.Y2026.Other.nhisMonthlyLtc 3000000 = 3000000 * 719 / 10000 / 2 / 10 * 10 * 9448 / 71900 / 10 * 10 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lawgo/상속세및증여세법_20260102.html (sha256 9f9bbd1d26fa42de, offset 93713), in force: 상속세및증여세법 제26조 표 (law.go.kr 현행 2026-01-02; also 제56조 for gifts), used for 2026 (.same): "<과세표준> <세 율> 1억원 이하 과세표준의 100분의 10 1억원 초과 5억원 이하 @@LATEX@@1천만원 + \left(1억원을초과하는금액의100분의20\right)@@/LATEX@@ 5억원 초과 10억원 이하 @@LATEX@@9천만원 + \left(5억원을초과하는금액의100분의30\right)@@/LATEX@@ 10억원 초과 30억원 이하 @@LATEX@@2억4천만원 + \left(10억원을초과하는금액의100분의40\right)@@/LATEX@@ 30억원 초과 @@LATEX@@10억4천만원 + \left(30억원을초과하는금액의100분의50". Reviewed. -/
theorem anchor_KrGlobal_Transfers_rates : KrGlobal.Transfers.rates = TaxKernel.Schedule.ofList [(0, 10 * 100), (100000000, 20 * 100), (500000000, 30 * 100), (1000000000, 40 * 100), (3000000000, 50 * 100)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lawgo/상속세및증여세법_20260102.txt (sha256 6b09a90ca22de875, offset 63769), in force: 상속세및증여세법 제53조 (증여재산 공제; adult recipients): "1. 배우자로부터 증여를 받은 경우: 6억원 2. 직계존속[수증자의 직계존속과 혼인(사실혼은 제외한다. 이하 이 조에서 같다) 중인 배우자를 포함한다. 이하 제53조의2에서 같다]으로부터 증여를 받은 경우: 5천만원. 다만, 미성년자가 직계존속으로부터 증여를 받은 경우에는 2천만원으로 한다. 3. 직계비속(수증자와 혼인 중인 배우자의 직계비속을 포함한다)으로부터 증여를 받은 경우: 5천만원 4. 제2호 및 제3호의 경우 외에 4촌 이내의 혈족, 3촌 이내의 인척으로부터 증여를 받은 경우: 1천만원". Reviewed. -/
theorem anchor_KrGlobal_Transfers_gift : (KrGlobal.Transfers.gift.classes.map (·.allowance)) = [600000000, 50000000, 10000000, 0] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lawgo/지방세법_20260701.html (sha256 b8c5617a608bb72f, offset 634504), in force: 지방세법 (law.go.kr 현행 from 2026-07-01, table read from the html img alt); 제111조 제1항 제3호 나목 (주택; rates in basis points): "과세표준 세율 6천만원 이하 1,000분의 1 6천만원 초과 1억5천만원 이하 @@LATEX@@60,000원 + 6천만원초과금액의1,000분의1.5@@/LATEX@@ 1억5천만원 초과 3억원 이하 @@LATEX@@195,000원 + 1억5천만원초과금액의1,000분의2.5@@/LATEX@@ 3억원 초과 @@LATEX@@570,000원 + 3억원초과금액의1,000분의4@@/LATEX@@". Reviewed. -/
theorem anchor_KrGlobal_Property_prop0 : KrGlobal.Property.prop0.sched = TaxKernel.Schedule.ofList [(0, 10), (60000000, 15), (150000000, 25), (300000000, 40)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lawgo/지방세법_20260701.html (sha256 b8c5617a608bb72f, offset 631390), in force: 지방세법 (law.go.kr 현행 from 2026-07-01, table read from the html img alt); 제111조 제1항 제1호 가목 (종합합산과세대상): "과세표준 세율 5,000만원 이하 1,000분의 2 5,000만원 초과 1억원 이하 @@LATEX@@10만원 + 5,000만원초과금액의1,000분의3@@/LATEX@@ 1억원 초과 @@LATEX@@25만원 + 1억원초과금액의1,000분의5@@/LATEX@@". Reviewed. -/
theorem anchor_KrGlobal_Property_propLand : KrGlobal.Property.propLand.sched = TaxKernel.Schedule.ofList [(0, 20), (50000000, 30), (100000000, 50)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lawgo/지방세법_20260701.html (sha256 b8c5617a608bb72f, offset 638430), in force: 지방세법 (law.go.kr 현행 from 2026-07-01, table read from the html img alt); 제111조의2 (1세대 1주택 특례): "과세표준 세율 6천만원 이하 1,000분의 0.5 6천만원 초과 1억5천만원 이하 @@LATEX@@30,000원 + 6천만원초과금액의1,000분의1@@/LATEX@@ 1억5천만원 초과 3억원 이하 @@LATEX@@120,000원 + 1억5천만원초과금액의1,000분의2@@/LATEX@@ 3억원 초과 @@LATEX@@420,000원 + 3억원초과금액의1,000분의3.5@@/LATEX@@". Reviewed. -/
theorem anchor_KrGlobal_Property_oneHomeSched : KrGlobal.Property.oneHomeSched = TaxKernel.Schedule.ofList [(0, 5), (60000000, 10), (150000000, 20), (300000000, 35)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lawgo/지방세법_20260701.txt (sha256 bfb8f4943d8b2661, offset 132489), in force: 지방세법 (law.go.kr 현행 from 2026-07-01); 제111조 제1항 제2호 다목: "다. 그 밖의 건축물: 과세표준의 1천분의 2.5". Reviewed. -/
theorem anchor_KrGlobal_Property_prop1_a : KrGlobal.Property.prop1.sched = TaxKernel.Schedule.flat 25 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lawgo/지방세법시행령_20261001.txt (sha256 2564a362d1ee4554, offset 147273), in force: 지방세법 시행령 (law.go.kr 현행 from 2026-10-01; 제109조 as amended 2026-05-29); 제109조 제1항 제1호: "1. 토지 및 건축물: 시가표준액의 100분의 70". Reviewed. -/
theorem anchor_KrGlobal_Property_prop1_b : KrGlobal.Property.prop1.ratioNum = 70 ∧ KrGlobal.Property.prop1.ratioDen = 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lawgo/지방세법_20260701.txt (sha256 bfb8f4943d8b2661, offset 132094), in force: 지방세법 (law.go.kr 현행 from 2026-07-01); 제111조 제1항 제1호 다목 1): "1) 제106조제1항제3호가목에 해당하는 전ㆍ답ㆍ과수원ㆍ목장용지 및 같은 호 나목에 해당하는 임야: 과세표준의 1천분의 0.7". Reviewed. -/
theorem anchor_KrGlobal_Property_propAgriLand : KrGlobal.Property.propAgriLand.sched = TaxKernel.Schedule.flat 7 ∧ KrGlobal.Property.propAgriLand.ratioNum = 70 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lawgo/지방세법시행령_20261001.txt (sha256 2564a362d1ee4554, offset 147448), in force: 지방세법 시행령 (law.go.kr 현행 from 2026-10-01; 제109조 as amended 2026-05-29); 제109조 제1항 제2호 단서 (2026년도 1세대 1주택): "가. 시가표준액이 3억원 이하인 주택: 시가표준액의 100분의 43 나. 시가표준액이 3억원을 초과하고 6억원 이하인 주택: 시가표준액의 100분의 44 다. 시가표준액이 6억원을 초과하는 주택: 시가표준액의 100분의 45". Reviewed. -/
theorem anchor_KrGlobal_Property_oneHomeRatio : KrGlobal.Property.oneHomeRatio 300000000 = 43 ∧ KrGlobal.Property.oneHomeRatio 300000001 = 44 ∧ KrGlobal.Property.oneHomeRatio 600000000 = 44 ∧ KrGlobal.Property.oneHomeRatio 600000001 = 45 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lawgo/지방세법_20260701.txt (sha256 bfb8f4943d8b2661, offset 143394), in force: 지방세법 [시행 2026. 7. 1.] 제127조①2호: 각 기분세액 = A/2 − (A/2 × 5/100)(n − 2), 2 ≤ n ≤ 12; the model keys the factor by age = 차령 − 1 for 차령 3..12: "자동차 1대의 각 기분세액 = A/2 - (A/2 × 5/100)( n - 2 ) A: 제1호에 따른 연세액 n: 차령 ( 2 ≤ n ≤ 12 )". Reviewed. -/
theorem anchor_KrGlobal_Consumption_krAge : KrGlobal.Consumption.krAge = ([3, 4, 5, 6, 7, 8, 9, 10, 11, 12] : List Int).map (fun n => (n - 1, 10000 - 10000 * 5 / 100 * (n - 2))) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lawgo/지방세법_20260701.html (sha256 b8c5617a608bb72f, offset 682428), in force: 지방세법 [시행 2026. 7. 1.] 제127조①1호 table, 비영업용 승용자동차: 80 / 140 / 200 won per cc to 1,000 / 1,600 cc and above (the 그 밖의 승용자동차 100,000원 row of 3호 not anchored): "영업용 배기량 시시당 세액 비영업용 배기량 시시당 세액 1,000시시 이하 18원 1,000시시 이하 80원 1,600시시 이하 18원 1,600시시 이하 140원 2,000시시 이하 19원 1,600시시 초과 200원 2,500시시 이하 19원 2,500시시 초과 24원". Reviewed. -/
theorem anchor_KrGlobal_Consumption_krVehicleTaxes : ((KrGlobal.Consumption.krVehicleTaxes.take 3).map fun t => t.parts.map fun p => TaxKernel.Global.QtyTable.amount p.2 1) = [[80], [140], [200]] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lawgo/소득세법_20260701.html (sha256 b79d732430f42b88, offset 481118), in force: 소득세법 [시행 2026. 7. 1.] law.go.kr, 제95조② 표1 (6 % at 3 years, +2 % a year, 30 % from 15 years) and 표2 (1세대 1주택: 보유 12-40 %, 거주 8 % at 2 years (보유 3년 이상), 12-40 %); points on a gain of 1억원: "표 1 보유기간 공제율 3년 이상 4년 미만 100분의 6 4년 이상 5년 미만 100분의 8 5년 이상 6년 미만100분의 10 6년 이상 7년 미만 100분의 12 7년 이상 8년 미만 100분의 14 8년 이상 9년 미만 100분의 16 9년 이상 10년 미만 100분의 18 10년 이상 11년 미만 100분의 20 11년 이상 12년 미만 100분의 22 12년 이상 13년 미만 100분의 24 13년 이상 14년 미만 100분의 26 14년 이상 15년 미만 100분의 28 15년 이상 100분의 30 " src="/LSW/flDownload.do?flSeq=39763405" /><br /><img alt="표 2 보유기간 공제율 거주기간 공제율 3년 이상 4년 미만 100분의 12 2년 이상 3년". Reviewed. -/
theorem anchor_KrGlobal_Cover_ltDeduction : KrGlobal.Cover.ltDeduction 100000000 2 0 false = 0 ∧ KrGlobal.Cover.ltDeduction 100000000 3 0 false = 6 * 100000000 / 100 ∧ KrGlobal.Cover.ltDeduction 100000000 15 0 false = 30 * 100000000 / 100 ∧ KrGlobal.Cover.ltDeduction 100000000 20 0 false = 30 * 100000000 / 100 ∧ KrGlobal.Cover.ltDeduction 100000000 3 2 true = (12 + 8) * 100000000 / 100 ∧ KrGlobal.Cover.ltDeduction 100000000 5 4 true = (20 + 16) * 100000000 / 100 ∧ KrGlobal.Cover.ltDeduction 100000000 10 10 true = (40 + 40) * 100000000 / 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lawgo/종합부동산세법_20260101.html (sha256 33344fc0007552d0, offset 27107), in force: 종합부동산세법 (law.go.kr text in force 1.1.2026) 제9조① 1호 (2주택 이하: 5 / 7 / 10 / 13 / 15 / 20 / 27 per mille) and 2호 (3주택 이상: 5 / 7 / 10 / 20 / 30 / 40 / 50 per mille); points at each band top, cumulative amounts as printed (150만 / 360만 / 960만 / 2천650만 / 6천400만 / 1억5천200만; 3천560만 / 1억1천60만 / 2억8천660만원): "과세표준 세율 3억원 이하 1천분의 5 3억원 초과 6억원 이하 @@LATEX@@150만원 + \left(3억원을초과하는금액의1천분의7\right)@@/LATEX@@ 6억원 초과 12억원 이하 @@LATEX@@360만원 + \left(6억원을 초과하는 금액의 1천분의 10\right)@@/LATEX@@ 12억원 초과 25억원 이하 @@LATEX@@960만원 + \left(12억원을 초과하는 금액의 1천분의 13\right)@@/LATEX@@ 25억원 초과 50억원 이하 @@LATEX@@2천650만원 + \left(25억원을 초과하는 금액의 1천분의 15\right)@@/LATEX@@ 50억원 초과 94억원 이하 @@LATEX@@6천400만원 + \left(50억원을 초과하는 금액의 1천분의 20\right)". Reviewed. -/
theorem anchor_KrGlobal_Cover_jbRate : KrGlobal.Cover.jbRate 300000000 false = 1500000 ∧ KrGlobal.Cover.jbRate 600000000 false = 3600000 ∧ KrGlobal.Cover.jbRate 1200000000 false = 9600000 ∧ KrGlobal.Cover.jbRate 2500000000 false = 26500000 ∧ KrGlobal.Cover.jbRate 5000000000 false = 64000000 ∧ KrGlobal.Cover.jbRate 9400000000 false = 152000000 ∧ KrGlobal.Cover.jbRate 10400000000 false = 152000000 + 27 * 1000000000 / 1000 ∧ KrGlobal.Cover.jbRate 1200000000 true = 9600000 ∧ KrGlobal.Cover.jbRate 2500000000 true = 35600000 ∧ KrGlobal.Cover.jbRate 5000000000 true = 110600000 ∧ KrGlobal.Cover.jbRate 9400000000 true = 286600000 ∧ KrGlobal.Cover.jbRate 10400000000 true = 286600000 + 50 * 1000000000 / 1000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lawgo/상속세및증여세법_20260102.txt (sha256 6b09a90ca22de875, offset 15184), in force: 상속세 및 증여세법 (law.go.kr text in force 2.1.2026) 제18조의2① 1-3호: 가업상속공제 한도 300억 / 400억 / 600억원 by years of management; points at each edge: "1. 피상속인이 10년 이상 20년 미만 계속하여 경영한 경우: 300억원 2. 피상속인이 20년 이상 30년 미만 계속하여 경영한 경우: 400억원 3. 피상속인이 30년 이상 계속하여 경영한 경우: 600억원". Reviewed. -/
theorem anchor_KrGlobal_Cover_bizCap : KrGlobal.Cover.bizCap 9 = 0 ∧ KrGlobal.Cover.bizCap 10 = 300 * 100000000 ∧ KrGlobal.Cover.bizCap 19 = 300 * 100000000 ∧ KrGlobal.Cover.bizCap 20 = 400 * 100000000 ∧ KrGlobal.Cover.bizCap 29 = 400 * 100000000 ∧ KrGlobal.Cover.bizCap 30 = 600 * 100000000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/basicpension_amount2026_20261126.txt (sha256 351c11b5b747eb5f, offset 823), in force: 보건복지부 「기초연금 지급대상자 선정기준액, 기준연금액 및 소득인정액 산정 세부기준에 관한 고시」 일부개정 (26.1.21 시행) as announced on basicpension.mohw.go.kr (list_no 21872): "2026년 기초연금 기준연금액: 월 349,700원". Reviewed. -/
theorem anchor_KrGlobal_Cover_bpBaseFor : KrGlobal.Cover.bpBaseFor 2026 = 349700 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lawgo/법인세법_20260701.html (sha256 7813325d7d78f887, offset 64848), in force: 법인세법 [시행 2026. 7. 1.] law.go.kr, 제18조의2①1호 table: 수입배당금 익금불산입률 100 % (50 % 이상), 80 % (20-50 %), 30 % (20 % 미만); stake and rate in bp (the tonnage and group parts of the record not anchored): "img alt="피출자법인에 대한 출자비율 익금불산입률 50퍼센트 이상 100퍼센트 20퍼센트 이상 50퍼센트 미만 80퍼센트 20퍼센트 미만 30퍼센트"". Reviewed. -/
theorem anchor_KrGlobal_CxeConcepts_params26 : (KrGlobal.CxeConcepts.params26.div.map fun d => d.tiers.map fun t => (t.1, t.2.2.2)) = some [(50 * 100, 100 * 100), (20 * 100, 80 * 100), (0, 30 * 100)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lawgo/소득세법_20260701.html (sha256 b79d732430f42b88, offset 183996), in force: 소득세법 [시행 2026. 7. 1.] law.go.kr, 제47조① table and proviso (cap 2천만원): 70 / 40 / 15 / 5 / 2 % with 350만 / 750만 / 1천200만 / 1천475만원; points at each band top and one above the cap: "근로소득이 있는 거주자에 대해서는 해당 과세기간에 받는 총급여액에서 다음의 금액을 공제한다. 다만, 공제액이 2천만원을 초과하는 경우에는 2천만원을 공제한다. <span class="sfon">&lt;개정 2012. 1. 1., 2014. 1. 1., 2019. 12. 31.&gt;</span> <br /><img alt="총급여액 공제액 500만원 이하 총 급여액의 100분의 70 500만원 초과 1천 500만원 이하 @@LATEX@@350만원 + \left(500만원을초과하는금액의100분의40\right)@@/LATEX@@ 1천 500만원 초과 4천 500만원 이하 @@LATEX@@750만원 + \left(1천500만원을초과하는금액의100분의15\right)@@/LATEX@@ 4천 500만원 초과 1억원". Reviewed. -/
theorem anchor_KrGlobal_MF_earnedDeduction : KrGlobal.MF.earnedDeduction 5000000 = 70 * 5000000 / 100 ∧ KrGlobal.MF.earnedDeduction 15000000 = 3500000 + 40 * 10000000 / 100 ∧ KrGlobal.MF.earnedDeduction 45000000 = 7500000 + 15 * 30000000 / 100 ∧ KrGlobal.MF.earnedDeduction 100000000 = 12000000 + 5 * 55000000 / 100 ∧ KrGlobal.MF.earnedDeduction 200000000 = 14750000 + 2 * 100000000 / 100 ∧ KrGlobal.MF.earnedDeduction 500000000 = 20000000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lawgo/법인세법시행규칙_20260701_287787.txt (sha256 518db019c2154366, offset 45933), in force: 법인세법 시행규칙 [시행 2026. 7. 1.] 제43조② (당좌대출이자율 연 1,000분의 46, last amended 2026. 1. 2.; law.go.kr text fetched 12.12.2026): "② 영 제89조 제3항 각 호 외의 부분 단서에서 “재정경제부령으로 정하는 당좌대출이자율”이란 연간 1,000분의 46을 말한다.". Reviewed. -/
theorem anchor_KrGlobal_OwnerLoans_params : KrGlobal.OwnerLoans.params.coDeemedRateBp = 46 * 10000 / 1000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lawgo/지방세법_20260701.txt (sha256 bfb8f4943d8b2661, offset 15429), in force: 지방세법 (law.go.kr text in force 1.7.2026) 제11조① 8호 가목 1천분의 10, 다목 1천분의 30 (the 나목 formula is printed as an image, not in the saved text); points 6억 and 10억, rates in bp: "가. 취득당시가액이 6억원 이하인 주택: 1천분의 10 나. 취득당시가액이 6억원을 초과하고 9억원 이하인 주택: 다음 계산식에 따라 산출한 세율. 이 경우 소수점이하 다섯째자리에서 반올림하여 소수점 넷째자리까지 계산한다. 다. 취득당시가액이 9억원을 초과하는 주택: 1천분의 30". Reviewed. -/
theorem anchor_KrGlobal_Property_homeRateBp : KrGlobal.Property.homeRateBp 600000000 = 10 * 10000 / 1000 ∧ KrGlobal.Property.homeRateBp 1000000000 = 30 * 10000 / 1000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lawgo/지방세법_20260701.html (sha256 b8c5617a608bb72f, offset 720909), in force: 지방세법 (law.go.kr text in force 1.7.2026) 제146조③ 1호 table: 소방분 지역자원시설세 4 / 5 / 6 / 8 / 10 / 12 per 10,000 above 0 / 600만 / 1,300만 / 2,600만 / 3,900만 / 6,400만원: "과세표준 세율 600만원 이하 10,000분의 4 600만원 초과 1,300만원 이하 @@LATEX@@2,400원 + 600만원초과금액의10,000분의5@@/LATEX@@ 1,300만원 초과 2,600만원 이하 @@LATEX@@5,900원 + 1,300만원초과금액의10,000분의6@@/LATEX@@ 2,600만원 초과 3,900만원 이하 @@LATEX@@13,700원 + 2,600만원초과금액의10,000분의8@@/LATEX@@ 3,900만원 초과 6,400만원 이하 @@LATEX@@24,100원 + 3,900만원초과금액의10,000분의10@@/LATEX@@ 6,400만원 초과 @@LATEX@@49,100원 + 6,400만원초과금액의10,000분의12". Reviewed. -/
theorem anchor_KrGlobal_Property_fireSched : KrGlobal.Property.fireSched = TaxKernel.Schedule.ofList [(0, 4), (6000000, 5), (13000000, 6), (26000000, 8), (39000000, 10), (64000000, 12)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lawgo/소득세법_20260701.html (sha256 b79d732430f42b88, offset 220419), in force: 소득세법 [시행 2026. 7. 1.] 법률 제21221호, law.go.kr, 제55조① table (same text as the KrTax26.natSched anchor): 6 / 15 / 24 / 35 / 38 / 40 / 42 / 45 %; points at each band top (the top row prints only the 45 % part; its base 3억8,406만원 follows from the 42 % row): "종합소득 과세표준 세율 1,400만원 이하 과세표준의 6퍼센트 1,400만원 초과 5,000만원 이하 @@LATEX@@84만원 + \left(1,400만원을초과하는금액의15퍼센트\right)@@/LATEX@@ 5,000만원 초과 8,800만원 이하 @@LATEX@@624만원 + \left(5,000만원을초과하는금액의24퍼센트\right)@@/LATEX@@ 8,800만원 초과 1억5천만원 이하 @@LATEX@@1,536만원 + \left(8,800만원을초과하는금액의35퍼센트\right)@@/LATEX@@ 1억5천만원 초과 3억원 이하 @@LATEX@@3,706만원 + \left(1억5천만원을초과하는금액의38퍼센트\right)@@/LATEX@@ 3억원 초과 5억원 이하 @@LATEX@@9,406만원 + \lef". Reviewed. -/
theorem anchor_KrGlobal_Cover_t55 : KrGlobal.Cover.t55 14000000 = 6 * 14000000 / 100 ∧ KrGlobal.Cover.t55 50000000 = 840000 + 15 * 36000000 / 100 ∧ KrGlobal.Cover.t55 88000000 = 6240000 + 24 * 38000000 / 100 ∧ KrGlobal.Cover.t55 150000000 = 15360000 + 35 * 62000000 / 100 ∧ KrGlobal.Cover.t55 300000000 = 37060000 + 38 * 150000000 / 100 ∧ KrGlobal.Cover.t55 500000000 = 94060000 + 40 * 200000000 / 100 ∧ KrGlobal.Cover.t55 1000000000 = 174060000 + 42 * 500000000 / 100 ∧ KrGlobal.Cover.t55 1200000000 = 384060000 + 45 * 200000000 / 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lawgo/상속세및증여세법_20260102.txt (sha256 6b09a90ca22de875, offset 23486), in force: 상속세 및 증여세법 (law.go.kr text in force 2.1.2026) 제26조: 10 / 20 / 30 / 40 / 50 % with 1천만 / 9천만 / 2억4천만 / 10억4천만원; points at each band top: "제26조(상속세 세율) 상속세는 제25조에 따른 상속세의 과세표준에 다음의 세율을 적용하여 계산한 금액(이하 “상속세산출세액”이라 한다)으로 한다. 1억원 이하 과세표준의 100분의 10 1억원 초과 5억원 이하 @@LATEX@@1천만원 + \left(1억원을초과하는금액의100분의20\right)@@/LATEX@@ 5억원 초과 10억원 이하 @@LATEX@@9천만원 + \left(5억원을초과하는금액의100분의30\right)@@/LATEX@@ 10억원 초과 30억원 이하 @@LATEX@@2억4천만원 + \left(10억원을초과하는금액의100분의40\right)@@/LATEX@@ 30억원 초과 @@LATEX@@10억4천만원 + \left(30억원을초과하는금액의100분의50". Reviewed. -/
theorem anchor_KrGlobal_Cover_t26 : KrGlobal.Cover.t26 100000000 = 10 * 100000000 / 100 ∧ KrGlobal.Cover.t26 500000000 = 10000000 + 20 * 400000000 / 100 ∧ KrGlobal.Cover.t26 1000000000 = 90000000 + 30 * 500000000 / 100 ∧ KrGlobal.Cover.t26 3000000000 = 240000000 + 40 * 2000000000 / 100 ∧ KrGlobal.Cover.t26 4000000000 = 1040000000 + 50 * 1000000000 / 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lawgo/지방세특례제한법_20260602.txt (sha256 b45ec463345996f5, offset 58546), in force: 지방세특례제한법 제36조의3 제1항 제1호 가목-라목, 제2호 (law.go.kr text of 2026-06-02; 1호 라목 인구감소지역 added from 2026-01-01 by 법률 제21309호, 부칙 제5조; 라목 not applied: no input key): "이 300만원 이하인 경우에는 취득세를 면제하고, 산출세액이 300만원을 초과하는 경우에는 산출세액에서 300만원을 공제한다. 가. 전용면적이 60제곱미터 이하이고 취득당시가액이 3억원(수도권은 6억원으로 한다) 이하인 공동주택(아파트는 제외한다) 나. 전용면적이 60제곱미터 이하이고 취득당시가액이 3억원(수도권은 6억원으로 한다) 이하인 「주택법」 제2조제20호에 따른 도시형 생활주택 다. 취득당시가액이 3억원(수도권은 6억원으로 한다) 이하인 「주택법」 제2조제2호에 따른 단독주택 중 다가구주택으로서 「건축법」 제38조에 따른 건축물대장에 호수별로 전용면적이 구분되어 기재되어 있는 다가구주택(전용면적이 60제곱미터 이하인 호수 부분으로 한정한다) 라. 인구감소지역에 소재하는 주택 2. 제1호 외의 주택에". Reviewed.Q2. -/
theorem anchor_KrGlobal_Property_firstHomeCreditOf_2026 : KrGlobal.Property.firstHomeCreditOf true = 3000000 ∧ KrGlobal.Property.firstHomeCreditOf false = 2000000 ∧ KrGlobal.Property.firstHomeSmallAreaM2 = 60 ∧ KrGlobal.Property.firstHomeSmallCap false = 300000000 ∧ KrGlobal.Property.firstHomeSmallCap true = 600000000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lawgo/지방세특례제한법_20250101_268023.txt (sha256 163e2224c28f0ad9, offset 57786), in force: 지방세특례제한법 제36조의3 제1항 제1호 가목-다목, 제2호 (시행 2025. 1. 1., 법률 제20632호, lsiSeq 268023): "이 300만원 이하인 경우에는 취득세를 면제하고, 산출세액이 300만원을 초과하는 경우에는 산출세액에서 300만원을 공제한다. 가. 전용면적이 60제곱미터 이하이고 취득당시가액이 3억원(수도권은 6억원으로 한다) 이하인 공동주택(아파트는 제외한다) 나. 전용면적이 60제곱미터 이하이고 취득당시가액이 3억원(수도권은 6억원으로 한다) 이하인 「주택법」 제2조제20호에 따른 도시형 생활주택 다. 취득당시가액이 3억원(수도권은 6억원으로 한다) 이하인 「주택법」 제2조제2호에 따른 단독주택 중 다가구주택으로서 「건축법」 제38조에 따른 건축물대장에 호수별로 전용면적이 구분되어 기재되어 있는 다가구주택(전용면적이 60제곱미터 이하인 호수 부분으로 한정한다) 2. 제1호 외의 주택에 대해서는 산출세액이 200만원 이". Reviewed.Q2. -/
theorem anchor_KrGlobal_Property_firstHomeCreditOf_2025 : KrGlobal.Property.firstHomeCreditOf true = 3000000 ∧ KrGlobal.Property.firstHomeCreditOf false = 2000000 ∧ KrGlobal.Property.firstHomeSmallAreaM2 = 60 ∧ KrGlobal.Property.firstHomeSmallCap false = 300000000 ∧ KrGlobal.Property.firstHomeSmallCap true = 600000000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lawgo/지방세특례제한법_20260602.txt (sha256 b45ec463345996f5, offset 58620), in force: 지방세특례제한법 [시행 2026. 6. 2.] 제36조의3①1호 (law.go.kr): "전용면적이 60제곱미터 이하이고 취득당시가액이 3억원(수도권은 6억원으로 한다) 이하인". Reviewed. -/
theorem anchor_KrGlobal_Property_firstHomeSmallCap : KrGlobal.Property.firstHomeSmallCap true = 6 * 100000000 ∧ KrGlobal.Property.firstHomeSmallCap false = 3 * 100000000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lawgo/소득세법_20260701.txt (sha256 f18fb67c74d3e4c4, offset 44491), in force: 소득세법 (law.go.kr, version in force from 2026-07-01, law/lawgo/소득세법_20260701.txt saved earlier, never compared for this definition): §50①2: 소득금액 합계액 100만원 이하: "2. 거주자의 배우자로서 해당 과세기간의 소득금액이 없거나 해당 과세기간의 소득금액 합계액이 100만원 이하인 사람". Reviewed. -/
theorem anchor_KrTax26_depIncomeLimit_a22 : KrTax26.depIncomeLimit = 100 * 10000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lawgo/소득세법_20260701.txt (sha256 f18fb67c74d3e4c4, offset 44555), in force: 소득세법 (law.go.kr, version in force from 2026-07-01, law/lawgo/소득세법_20260701.txt saved earlier, never compared for this definition): §50①2: 총급여액 500만원 이하의 근로소득만: "(총급여액 500만원 이하의 근로소득만 있는 배우자를 포함한다)". Reviewed. -/
theorem anchor_KrTax26_depWageLimit_a22 : KrTax26.depWageLimit = 500 * 10000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lawgo/소득세법_20260701.txt (sha256 f18fb67c74d3e4c4, offset 43102), in force: 소득세법 (law.go.kr, version in force from 2026-07-01, law/lawgo/소득세법_20260701.txt saved earlier, never compared for this definition): §47① 단서: 근로소득공제 at most 2천만원: "다만, 공제액이 2천만원을 초과하는 경우에는 2천만원을 공제한다.". Reviewed. -/
theorem anchor_KrTax26_earnedDedCap_a22 : KrTax26.earnedDedCap = 2000 * 10000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lawgo/소득세법_20260701.txt (sha256 f18fb67c74d3e4c4, offset 43634), in force: 소득세법 (law.go.kr, version in force from 2026-07-01, law/lawgo/소득세법_20260701.txt saved earlier, never compared for this definition): §47의2① 단서: 연금소득공제 at most 900만원: "다만, 공제액이 900만원을 초과하는 경우에는 900만원을 공제한다.". Reviewed. -/
theorem anchor_KrTax26_pensionDedCap_a22 : KrTax26.pensionDedCap = 900 * 10000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lawgo/소득세법_20260701.txt (sha256 f18fb67c74d3e4c4, offset 45724), in force: 소득세법 (law.go.kr, version in force from 2026-07-01, law/lawgo/소득세법_20260701.txt saved earlier, never compared for this definition): §51①3: 부녀자공제 연 50만원: "배우자가 있는 여성인 경우 연 50만원". Reviewed. -/
theorem anchor_KrTax26_womanDed_a22 : KrTax26.womanDed = 50 * 10000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lawgo/소득세법_20260701.txt (sha256 f18fb67c74d3e4c4, offset 45786), in force: 소득세법 [시행 2026. 7. 1.] 제51조①6호: "6. 해당 거주자가 배우자가 없는 사람으로서 기본공제대상자인 직계비속 또는 입양자가 있는 경우 연 100만원". Reviewed. -/
theorem anchor_KrTax26_singleParentDed_a28 : KrTax26.singleParentDed = 1000000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lawgo/아동수당법_20260910_286729.txt (sha256 be3d69620c4e46a1, offset 23568), in force: 아동수당법 부칙 <법률 제21489호, 2026. 3. 20.> 제2조①1호 (2026년: 9세, i.e. 9세 미만 under 제4조①) and ② (2017 cohort paid all 2026); model input is age at year end, so 2026 bound age <= 9: "제2조(아동수당의 지급대상 연령에 관한 적용 특례) ① 제4조제1항ㆍ제6항ㆍ제7항, 제5조제1항, 같은 조 제2항 전단, 제7조제5항 및 제10조제1항 본문의 개정규정에도 불구하고 2026년부터 2029년까지는 다음 각 호의 연도별 구분에 따른 연령으로 한다. 1. 2026년: 9세 2. 2027년: 10세 3. 2028년: 11세 4. 2029년: 12세 ② 제10조제1항 본문의 개정규정 및 제1항에도 불구하고 2017년도에 출생한 아동에게는 2026년부터 2029년까지 나이 도래와 관계없이 해당 연도의 1월분부터 12월분까지 매월 아동수당을 지급한다.". Reviewed. -/
theorem anchor_O7_KrTax26_childAllowanceMaxAge2026 : KrTax26.childAllowanceMaxAge2026 = 9 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lawgo/소득세법_20260701.txt (sha256 f18fb67c74d3e4c4, offset 349196), in force: 소득세법 부칙 <법률 제21548호, 2026. 4. 21.> 제2조②1호 (2026 과세기간: 9세 이상) and ③ (2017 cohort excluded, so 제59조의2① 13세 applies to it); with age at year end the 2017 cohort is 9, so 2026 minimum age 10: "1. 2026년 1월 1일부터 2026년 12월 31일까지의 과세기간분: 9세 이상 2. 2027년 1월 1일부터 2027년 12월 31일까지의 과세기간분: 10세 이상 3. 2028년 1월 1일부터 2028년 12월 31일까지의 과세기간분: 11세 이상 4. 2029년 1월 1일부터 2029년 12월 31일까지의 과세기간분: 12세 이상 ③ 2017년 1월 1일부터 2017년 12월 31일까지 출생한 자녀세액공제 공제대상자녀 및 손자녀에 대해서는 제2항을 적용하지 아니한다.". Reviewed. -/
theorem anchor_O7_KrTax26_childCreditMinAgeY_2026 : KrTax26.childCreditMinAgeY 2026 = 10 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mohw_notice_2025-24_pension_limits.txt (sha256 1548cdd419ab6c95, offset 655), in force: 보건복지부고시 제2025-24호 1.가 (2025-07 to 2026-06): "하한액 : 400천원 나. 상한액 : 6,370천원 2. 적용기간 : 2025년도 7월분부터 2026년도 6월분까지". Reviewed. -/
theorem anchor_O7_npFloorH1 : KrGlobal.Y2026.Social.npFloorH1 = 400000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mohw_notice_2025-24_pension_limits.txt (sha256 1548cdd419ab6c95, offset 670), in force: 보건복지부고시 제2025-24호 1.나 (2025-07 to 2026-06): "상한액 : 6,370천원 2. 적용기간 : 2025년도 7월분부터 2026년도 6월분까지". Reviewed. -/
theorem anchor_O7_npCeilH1 : KrGlobal.Y2026.Social.npCeilH1 = 6370000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mohw_notice_2026-31_pension_limits.html (sha256 8a9362d29784dd7d, offset 2303), in force: 보건복지부고시 제2026-31호 1.가 (적용기간 2026년도 7월분부터 2027년도 6월분까지): "하한액 : 410천원". Reviewed. -/
theorem anchor_O7_npFloorH2 : KrGlobal.Y2026.Social.npFloorH2 = 410000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mohw_notice_2026-31_pension_limits.html (sha256 8a9362d29784dd7d, offset 2348), in force: 보건복지부고시 제2026-31호 1.나 (2026-07 to 2027-06): "상한액 : 6,590천원<br /></p> <p class="pty1_p4"><b>2. 적용기간 : 2026년도 7월분부터 2027년도 6월분까지". Reviewed. -/
theorem anchor_O7_npCeilH2 : KrGlobal.Y2026.Social.npCeilH2 = 6590000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/moel_notice_2025-91_iac_rates_2026.html (sha256 f59311dad42f3d09, offset 1156), in force: 고용노동부고시 제2025-91호 (2026년도 산재보험료율): "평균 1.41%". Reviewed. -/
theorem anchor_O7_iacIndustryAvgBp2026 : KrGlobal.Social.iacIndustryAvgBp2026 = 141 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/moel_notice_2025-91_iac_rates_2026.html (sha256 f59311dad42f3d09, offset 1175), in force: 고용노동부고시 제2025-91호 (2026년도 산재보험료율): "출퇴근재해 요율(전 업종 동일): 0.06%". Reviewed. -/
theorem anchor_O7_iacCommuteBp2026 : KrGlobal.Social.iacCommuteBp2026 = 6 := by decide
