import KrGlobal.Y2026.Pit.Social
import KrGlobal.Y2026.WageWithholding

/- O7C pins, 2026 national pension limits (국민연금법 시행령 §5, 보건복지부 고시).
Texts held: law/mohw_notice_2025-24_pension_limits.txt (sha 1548cdd4..., 제2025-24호: "하한액 : 400천원",
"상한액 : 6,370천원", "적용기간 : 2025년도 7월분부터 2026년도 6월분까지") and law/mohw_notice_2026-31_pension_limits.html
(sha 8a9362d2..., 제2026-31호: "하한액 : 410천원", "상한액 : 6,590천원", "적용기간 : 2026년도 7월분부터 2027년도 6월분까지"). -/

/- provenance: statute (the two notices above, read for January-June and July-December 2026). -/
theorem pin_KrTax26_pensionLimits2026 :
    KrTax26.pensionLimits 2026 = ((400000, 6370000), (410000, 6590000)) := by decide

/- provenance: statute (the notices above; 국민연금법 부칙 제4조①1 9.5 %, employee half 4.75 %, as in anchor_KrTax26_pensionEmployee).
Wage 81 234 567 won a year: monthly 6 769 547 -> 6 769 000 (천원 미만 버림), above both ceilings.
Jan-Jun 6 370 000 x 4.75 % = 302 575; Jul-Dec 6 590 000 x 4.75 % = 313 025; 6 x (302 575 + 313 025) = 3 693 600. -/
#guard KrTax26.pensionEmployee 40 81234567 2026 == 3693600

/- provenance: statute (same). Wage 4 745 678 won: monthly 395 473 -> 395 000, below both floors.
400 000 x 4.75 % = 19 000; 410 000 x 4.75 % = 19 475; 6 x 38 475 = 230 850. -/
#guard KrTax26.pensionEmployee 40 4745678 2026 == 230850

/- O7C pins, 근로소득 간이세액표 (소득세법 시행령 §189 ① 별표 2), held text law/pdf/sitaxtable_36129.pdf
(ARCHIVE_INDEX line 5, sha256 97509d4a...), in force for 2026 (cells unchanged by 별표 2 <개정 2026. 2. 27.>).
Row "10,000천원  1,507,400 1,431,570 1,200,840 1,170,840 1,140,840 1,110,840 1,080,840 1,050,840 1,020,840 990,840 960,840". -/
/- provenance: statute (별표 2, the 10,000천원 row as printed). -/
#guard KrGlobal.Y2026.WageWithholding.t10 == [1507400, 1431570, 1200840, 1170840, 1140840, 1110840, 1080840, 1050840, 1020840, 990840, 960840]

/- provenance: statute (별표 2 note 6 "10,000천원 초과 ... 14,000천원 이하: (10,000천원인 경우의 해당 세액) + (10,000천원을 초과하는
금액에 98%를 곱한 금액의 35% 상당액) + (25,000원)"). w = 13,579,152, 4 persons: 3,579,152 x 0.98 x 0.35 = 1,227,649 (floor);
1,170,840 + 1,227,649 + 25,000 = 2,423,489 -> 2,423,480 (10원 미만 버림). -/
#guard KrGlobal.Y2026.WageWithholding.cell 13579152 4 == 2423480

/- provenance: statute ("14,000천원 초과 28,000천원 이하: (10,000천원인 경우의 해당 세액) + (1,397,000원) + (14,000천원을 초과하는 금액에
98%를 곱한 금액의 38% 상당액)"). w = 20,123,467, 1 person: 6,123,467 x 0.98 x 0.38 = 2,280,379; 1,507,400 + 1,397,000 + 2,280,379
= 5,184,779 -> 5,184,770. -/
#guard KrGlobal.Y2026.WageWithholding.cell 20123467 1 == 5184770

/- provenance: statute ("28,000천원 초과 30,000천원 이하: ... + (6,610,600원) + (28,000천원을 초과하는 금액에 98%를 곱한 금액의 40% 상당액)").
w = 29,345,687, 2 persons: 1,345,687 x 0.98 x 0.40 = 527,509; 1,431,570 + 6,610,600 + 527,509 = 8,569,679 -> 8,569,670. -/
#guard KrGlobal.Y2026.WageWithholding.cell 29345687 2 == 8569670

/- provenance: statute ("30,000천원 초과 45,000천원 이하: ... + (7,394,600원) + (30,000천원을 초과하는 금액의 40% 상당액)").
w = 37,654,323, 3 persons: 7,654,323 x 0.40 = 3,061,729; 1,200,840 + 7,394,600 + 3,061,729 = 11,657,169 -> 11,657,160. -/
#guard KrGlobal.Y2026.WageWithholding.cell 37654323 3 == 11657160

/- provenance: statute ("45,000천원 초과 87,000천원 이하: ... + (13,394,600원) + (45,000천원을 초과하는 금액의 42% 상당액)").
w = 61,234,570, 1 person: 16,234,570 x 0.42 = 6,818,519; 1,507,400 + 13,394,600 + 6,818,519 = 21,720,519 -> 21,720,510. -/
#guard KrGlobal.Y2026.WageWithholding.cell 61234570 1 == 21720510

/- provenance: statute ("87,000천원 초과: ... + (31,034,600원) + (87,000천원을 초과하는 금액의 45% 상당액)").
w = 93,456,798, 11 persons: 6,456,798 x 0.45 = 2,905,559; 960,840 + 31,034,600 + 2,905,559 = 34,900,999 -> 34,900,990. -/
#guard KrGlobal.Y2026.WageWithholding.cell 93456798 11 == 34900990

/- provenance: statute (별표 2 note 3 as held, in force January-February 2026: "가. ... 1명인 경우 : 12,500원 나. ... 2명인 경우 :
29,160원 다. ... 3명 이상인 경우 : 29,160원 + 2명 초과 자녀 1명당 25,000원"). w = 20,123,467, 6 persons, 4 children 8-20 (old note):
5,184,770 is the 1-person cell; here cell 6 = 1,110,840 + 1,397,000 + 2,280,379 = 4,788,219 -> 4,788,210; less 29,160 + 2 x 25,000 = 79,160
-> 4,709,050. One child: 4,788,210 - 12,500 = 4,775,710; two: 4,788,210 - 29,160 = 4,759,050. -/
#guard KrGlobal.Y2026.WageWithholding.monthly 20123467 6 4 false == 4709050
#guard KrGlobal.Y2026.WageWithholding.monthly 20123467 6 1 false == 4775710
#guard KrGlobal.Y2026.WageWithholding.monthly 20123467 6 2 false == 4759050

/- provenance: statute (별표 2 note 4: "11명인 경우의 세액" less "(10명인 경우의 세액 - 11명인 경우의 세액) × 11명을 초과하는 가족의 수").
w = 10,000,000, 13 persons: 960,840 - (990,840 - 960,840) x 2 = 900,840. -/
#guard KrGlobal.Y2026.WageWithholding.monthly 10000000 13 0 == 900840
