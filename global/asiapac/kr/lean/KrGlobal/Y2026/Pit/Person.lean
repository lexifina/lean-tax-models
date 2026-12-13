import KrGlobal.Y2026.Pit.Basic
import KrGlobal.Y2026.Pit.Social

-- Copied from the vendored 1.x `KrTax/Person.lean` by y2026/tools/pit_copy.py (namespace KrTax26); only the
-- 2026 parameters are patched (marked `-- Y2026`). Never edit the vendored original.
/-!
# The 종합소득세 of one resident (소득세법), 2025

Order of the statute (ITA §14, §15): 총급여액 → 근로소득공제 (§47) → 근로소득금액; 연금소득 (§47의2); 사업소득금액
(input = net business income, 장부 basis; `Owner.lean` for 경비율); 이자·배당 (§14③6 분리과세 up to 2천만원, above it
종합과세 with Gross-up §17③ and the §62 comparison) → 종합소득금액 → 인적공제 (§50, §51), 연금보험료공제 (§51의3),
특별소득공제 (§52) → 과세표준 → 산출세액 (§55, §62) → 배당세액공제 (§56), 근로소득세액공제 (§59), 자녀세액공제
(§59의2), 연금계좌세액공제 (§59의3), 특별세액공제 (기부금, §59의4④) or 표준세액공제 (§59의4⑨), limited to the 산출세액
(§61) → 결정세액. Amounts are cut to the won (원 미만 절사).
-/

namespace KrTax26
open TaxKernel

/-- §47: 근로소득공제 (capped at 2천만원 and at the 총급여액, §47③). -/
def earnedDeduction (w : Int) : Int := min (min (earnedDedSched.tax Rule.unitDown (pos w)) earnedDedCap) (pos w)
/-- §47의2: 연금소득공제 (capped at 900만원 and at the 총연금액). -/
def pensionDeduction (p : Int) : Int := min (min (pensionDedSched.tax Rule.unitDown (pos p)) pensionDedCap) (pos p)
/-- §55① 산출세액 on a 과세표준 (won, cut down). -/
def natTax (x : Int) : Int := natSched.tax Rule.unitDown (pos x)
/-- LTA §92① 개인지방소득세 산출세액. -/
def localTax (x : Int) : Int := localSched.tax Rule.unitDown (pos x)
/-- §59①: 근로소득세액공제 before the limit, on the 근로소득 산출세액. -/
def earnedCreditRaw (t : Int) : Int := earnedCreditSched.tax Rule.unitDown (pos t)
/-- §59: 근로소득세액공제 = min(§59①, §59② limit by 총급여액). -/
def earnedCredit (t w : Int) : Int := if w ≤ 0 then 0 else min (earnedCreditRaw t) (earnedCreditLimit w)

/-- What one resident brings to the computation. -/
structure PersonIn where
  age : Nat := 40
  wages : Int := 0
  biz : Int := 0              -- 사업소득금액 (net)
  pension : Int := 0          -- 총연금액 (public pensions)
  interest : Int := 0
  dividends : Int := 0        -- dividends that bore corporate tax (Gross-up applies)
  pensionContrib : Int := 0   -- 연금계좌 납입액
  charitable : Int := 0       -- 일반기부금
  spouse : Bool := false      -- claims the spouse (기본공제)
  spouseElderly : Bool := false
  kids : List Nat := []       -- ages of the children this person claims (each ≤ 20)
  births : List Nat := []     -- birth order of children born in 2025 that this person claims
  singleParent : Bool := false
  /-- `some true`: 표준세액공제; `some false`: itemise; `none`: the cheaper (the taxpayer's choice, §59의4⑨) -/
  standard : Option Bool := none
  /-- the OECD's social-insurance convention (validation only) -/
  oecdSocial : Bool := false
  /-- 국민건강보험법 §5② 피부양자 (직장가입자의 배우자 등, 지역보험료 부과 제외) -/
  nhiDependent : Bool := false
  /-- When stacking incremental 종합소득세 on rental income (`KrGlobal/MF.lean`), suppress uncharged regional NPS deduction (소득세법 §51의3) -/
  noSelfPension : Bool := false
  /-- 국민건강보험법 시행령 §9①: 1개월 소정근로시간 60시간 미만 단시간근로자 (직장가입자 제외, 지역가입자 적용) -/
  partTimeUnder60 : Bool := false
  /-- 고용보험법 §10② 괄호: 65세 전부터 피보험자격을 유지하고 계속 고용된 경우 -/
  hiredBefore65 : Bool := false
  /-- 국민건강보험법 시행령 §41①3: 과세대상 부동산임대 사업소득 (소득세법 §19①12, 비과세 1주택 ≤ 12억 제외) -/
  nhiRent : Int := 0
  /-- 보건복지부고시 제2025-69호 제6조 제1항 별표 2 제1호–제3호: 외국인 지역가입자 평균보험료 하한 적용 대상 (F-5/F-6/난민/미성년자 제외) -/
  foreignLocalMin : Bool := false
  /-- 국민건강보험법 시행령 제41조 제3항 제1호·제2호 (2025: 대통령령 제35054호, held `owners/KR/sources/nhis_decree2025_26.response.gz`, sha256 `fecf52ad088f7e0d`;
      2026: 대통령령 제35931호/제36675호, held `owners/KR/sources/nhis_decree_2026_body.html.gz`, sha256 `3c5e775cf9ba0206`):
      "1. 매년 1월부터 10월까지의 소득월액 산정 시: 소득월액보험료가 부과되는 연도의 전전년도 자료. 다만, 제1항제5호의 연금소득 자료는 ... 전년도 자료로 한다.
       2. 매년 11월 및 12월의 소득월액 산정 시: ... 전년도 자료".
      Optional `(T-2, T-1)` assessed income snapshots `(wages, biz+rent, pension, interest, dividends)`.
      When `none` and `nhiCurrentAdjust = false`, current-year T income does not enter year-T 소득월액. -/
  nhiHistory : Option ((Int × Int × Int × Int × Int) × (Int × Int × Int × Int × Int)) := none
  /-- 국민건강보험법 시행령 제41조의2 제1항·제2항 (2025 & 2026):
      "소득월액보험료가 부과되는 시점의 사업소득등 자료를 소득월액 산정에 반영하여 조정해 줄 것을 공단에 신청할 수 있다."
      When `true`, current-year income enters year-T 소득월액 under a §41조의2 adjustment application. -/
  nhiCurrentAdjust : Bool := false
  /-- tax year (2024 or 2025; tests round 2) -/
  year : Int := 2025
  deriving Repr, Inhabited

structure PersonOut where
  soc : SocialOut
  earnedDed : Int
  earnedInc : Int
  pensionInc : Int
  finSeparate : Int          -- 분리과세 이자·배당 (taxed at 14 % at source)
  grossUp : Int
  finInc : Int               -- 종합과세 이자·배당 incl. Gross-up
  comprehensive : Int        -- 종합소득금액
  personalDed : Int
  pensionPremDed : Int
  specialDed : Int
  taxable : Int              -- 과세표준
  calcTax : Int              -- 산출세액
  dividendCredit : Int
  earnedCr : Int
  childCr : Int
  pensionAcctCr : Int
  donationCr : Int
  stdCr : Int
  determined : Int           -- 결정세액
  sepTax : Int               -- 14 % on 분리과세 이자·배당
  usedStandard : Bool
  deriving Repr

/-- The tax of a resident for one choice of `standard` (§59의4⑨: 표준세액공제 excludes 특별소득공제 and 특별세액공제). -/
def personWith (p : PersonIn) (std : Bool) : PersonOut :=
  let soc0 := if p.oecdSocial ∧ p.wages > 0 then socialOecd p.age p.wages p.year
    else social p.age p.wages (if p.noSelfPension then 0 else p.biz) p.year
  let fin := pos p.interest + pos p.dividends
  let comp := decide (fin > finThreshold)
  -- 소득세법 §17③, STAD-style ordering (ITAD §116의2: interest first): Gross-up on dividends above the threshold
  let gu := if comp then mulDiv (min (pos p.dividends) (fin - finThreshold)) grossUpBp 10000 else 0
  -- 국민건강보험법 시행규칙 §44①2: 배당소득은 「소득세법」 제17조제3항에 따라 산정한 배당소득금액(배당가산액 포함)
  let finNhiOf (i d : Int) : Int :=
    let f := pos i + pos d
    let g := if (p.year = 2025 || p.year = 2026) && f > finThreshold then mulDiv (min (pos d) (f - finThreshold)) grossUpBp 10000 else 0
    f + g
  let finNhi := fin + (if p.year = 2025 || p.year = 2026 then gu else 0)
  let workplace := p.wages > 0 && (!p.partTimeUnder60 || p.oecdSocial)
  let emp0 := if !p.oecdSocial && eiExempt65 p.year p.age p.hiredBefore65 then 0 else soc0.employment
  let nhiBiz := pos p.biz + (if p.year = 2025 || p.year = 2026 then pos p.nhiRent else 0)
  let regFn (b : Int) : Int := if p.year = 2026 then healthSelfRegional2026 b p.foreignLocalMin else if p.year = 2025 then healthSelfRegional2025 b else healthSelf b
  let otherFn (b : Int) : Int := if p.year = 2026 then healthOnOther26Assessed b else healthOnOtherAssessed b
  -- 국민건강보험법 시행령 제41조 제3항 제1호(1-10월: 전전년도, 단 연금은 전년도)·제2호(11-12월: 전년도) 및 제41조의2(조정 신청 시 해당 연도 소득 반영)
  let (regHealth, empOther) := match p.nhiHistory with
    | none =>
      if p.nhiCurrentAdjust || p.oecdSocial || (p.year != 2025 && p.year != 2026) then
        (regFn (nhiRegionalIncome p.wages nhiBiz p.pension finNhi), otherFn (nhiEmployeeOtherBase nhiBiz p.pension finNhi))
      else
        (regFn 0, 0)
    | some ((w2, b2, _p2, i2, d2), (w1, b1, p1, i1, d1)) =>
      let f2 := finNhiOf i2 d2
      let f1 := finNhiOf i1 d1
      let h10 := regFn (nhiRegionalIncome w2 b2 p1 f2)
      let h2 := regFn (nhiRegionalIncome w1 b1 p1 f1)
      let o10 := otherFn (nhiEmployeeOtherBase b2 p1 f2)
      let o2 := otherFn (nhiEmployeeOtherBase b1 p1 f1)
      ((10 * h10 + 2 * h2) / 12, (10 * o10 + 2 * o2) / 12)
  -- 직장가입자: 국민건강보험법 §71①·시행령 §41①3·③·④·시행규칙 §44①-②; 60시간 미만 단시간근로자(시행령 §9①) 및 지역가입자: §71②·시행령 §41①·③·시행규칙 §44①-③; 보건복지부고시 제2025-69호 별표 2; 고용보험법 §10②
  -- Y2026: the 2026 rates on other income (healthOnOther26Assessed, healthSelfRegional2026)
  -- 국민연금법 §8①·§9①1, 시행령 §2 제4호: 1개월 소정근로시간 60시간 미만 단시간근로자는 사업장가입자 제외(근로소득 기준 사업장 국민연금 미부과; 사업소득이 있는 경우에만 지역가입자 부과)
  let nonWpPension := if p.noSelfPension then 0 else if p.year = 2026 then pensionSelf26 p.age p.biz else pensionSelf p.age p.biz
  let soc := if workplace then { soc0 with employment := emp0, healthOther := empOther }
    else if p.nhiDependent then { soc0 with pension := nonWpPension, health := 0, ltc := 0, employment := emp0 }
    else { soc0 with pension := nonWpPension, health := regHealth, ltc := 0, employment := emp0 }
  let employee := p.wages > 0
  let ed := earnedDeduction p.wages
  let ei0 := pos p.wages - ed
  let pinc0 := pos p.pension - pensionDeduction p.pension
  let fi0 := if comp then fin + gu else 0
  -- 소득세법 제45조 제1항·제2항·제5항 (2025 & 2026, held `law/lawgo/소득세법_20260701.txt`, sha256 f18fb67c74d3e4c4; §45①·⑤ 전문개정 2009.12.31., §45② 개정 2017.12.19.):
  -- 비치·기록한 장부에 의하여 계산한 일반(비부동산임대업) 사업소득 결손금은 근로소득금액·연금소득금액·(기타소득금액)·이자·배당소득금액(제62조 원천징수세율 적용분 제외)에서 순서대로 공제
  let bizLoss := pos (-p.biz)
  let lossEi := min bizLoss ei0
  let ei := ei0 - lossEi
  let rem1 := bizLoss - lossEi
  let lossPinc := min rem1 pinc0
  let pinc := pinc0 - lossPinc
  let rem2 := rem1 - lossPinc
  let lossFi := if comp then min rem2 (pos (fi0 - finThreshold)) else 0
  let fi := fi0 - lossFi
  let total := ei + pinc + pos p.biz + fi
  -- §50, §51 (인적공제, limited to 종합소득금액 by §51④)
  let nDep : Int := 1 + (if p.spouse then 1 else 0) + p.kids.length
  let extra := (if p.age ≥ 70 then elderlyDed else 0) + (if p.spouseElderly then elderlyDed else 0)
    + (if p.singleParent ∧ p.kids.length > 0 then singleParentDed else 0)
  let personal := min (basicDed * nDep + extra) total
  -- §51의3 연금보험료공제 (employee or 지역 contribution), §52 특별소득공제 (employee insurance), unless standard
  let ppd := soc.pension
  -- 소득세법 §52①: 직장가입자 건강·장기요양 및 근로자 부담 고용보험료만 근로소득금액에서 공제 (지역가입자 건강보험료 제외)
  let spd := if std then 0 else min (soc.special workplace + if employee && !workplace then soc.employment else 0) ei
  let ded := min (personal + ppd + spd) total
  let taxable := pos (total - ded)
  -- §55, §62 (소득세법 제62조, 시행령 제119조의3 제2항 원천징수세율 적용 금융소득 금액 wFin)
  let (ct, divCr, wFin) :=
    if comp then
      let a := (natSchedY p.year).tax Rule.unitDown (pos (taxable - finThreshold)) + mulDiv finThreshold finRateBp 10000
      let b := mulDiv fin finRateBp 10000 + (natSchedY p.year).tax Rule.unitDown (pos (taxable - fi))
      (max a b, if a > b then min gu (a - b) else 0, if a > b then finThreshold else fi)
    else ((natSchedY p.year).tax Rule.unitDown (pos taxable), 0, 0)
  -- §59: the 근로소득 산출세액 = 산출세액 × 근로소득금액 / 종합소득금액
  let earnedPart := if total > 0 then mulDiv ct ei total else 0
  let ec := if p.wages ≤ 0 then 0 else min (earnedCreditRaw earnedPart) (earnedCreditLimitY p.year p.wages)
  let nKids := (p.kids.filter (fun a => childCreditMinAgeY p.year ≤ a)).length
  let cc := childCreditY2 p.year nKids + (p.births.map birthCredit).foldl (· + ·) 0
  let rate := if total ≤ 45000000 ∨ (p.biz = 0 ∧ p.pension = 0 ∧ fi = 0 ∧ p.wages ≤ 55000000) then 1500 else 1200
  let pac := mulDiv (min (pos p.pensionContrib) pensionAcctCap) rate 10000
  -- §59의4④: 일반기부금, limited to 30 % of 소득금액; 15 % (30 % above 1천만원); not for business-only residents
  let don := min (pos p.charitable) (mulDiv total 30 100)
  let dc := if std ∨ (p.wages ≤ 0 ∧ p.pension ≤ 0 ∧ fi = 0) then 0
    else mulDiv (min don 10000000) 15 100 + mulDiv (pos (don - 10000000)) 30 100
  let sc := if employee then (if std then stdCreditEmployee else 0)
    else if total > 0 then stdCreditOther else 0
  -- 소득세법 제61조 제2항·제3항, 시행령 제119조의3 제2항: 제62조 원천징수세율 적용 이자·배당 산출세액은 자녀·연금계좌·특별(기부금·표준)세액공제 한도에서 제외
  let exclFinTax := if comp && total > 0 then mulDiv ct wFin total else 0
  let sec61Base := pos (ct - exclFinTax)
  let sec61Cred := min (cc + pac + dc + sc) sec61Base
  let det := pos (ct - divCr - ec - sec61Cred)
  { soc, earnedDed := ed, earnedInc := ei, pensionInc := pinc,
    finSeparate := if comp then 0 else fin, grossUp := gu, finInc := fi, comprehensive := total,
    personalDed := personal, pensionPremDed := ppd, specialDed := spd, taxable, calcTax := ct,
    dividendCredit := divCr, earnedCr := ec, childCr := cc, pensionAcctCr := pac, donationCr := dc, stdCr := sc,
    determined := det, sepTax := if comp then 0 else mulDiv fin finRateBp 10000, usedStandard := std }

/-- The resident's tax with the cheaper choice of 표준세액공제 (an employee's; others always have it). -/
def person (p : PersonIn) : PersonOut :=
  match p.standard with
  | some s => personWith p s
  | none =>
    let a := personWith p false
    let b := personWith p true
    if p.wages > 0 ∧ b.determined < a.determined then b else a

/-- The child credit a person actually used (for STAD §100의31②): what is left of the 산출세액 after the credits
the statute takes before it is the most that can be used (§61). -/
def childCreditUsed (o : PersonOut) : Int :=
  min o.childCr (pos (o.calcTax - o.dividendCredit - o.earnedCr))

/-- 개인지방소득세 of the resident: 10 % of the 결정세액 (LTA §92① = the national schedule / 10 (`Theorems.local_eq`),
local credits of 지방세특례제한법 assumed equal to 10 % of the national ones; LTA §103의13: 특별징수 "원천징수하는
소득세 … 의 100분의 10"), plus 1.4 % on 분리과세 이자·배당. -/
def localIncomeTax (o : PersonOut) : Int := o.determined / 10 + o.sepTax / 10

end KrTax26

-- B2 statute tests: begin (won, rounded down; expected values hand-computed from the brackets quoted in Basic.lean; not the model's output)
-- provenance: statute (소득세법 제55조①: 1,400만원 이하 6 %; 5,000만원 이하 84만원 + 15 %; 8,800만원 이하 624만원 + 24 %; 1억5천만원 이하 1,536만원 + 35 %; 3억원 이하 3,706만원 + 38 %; 5억원 이하 9,406만원 + 40 %; 10억원 이하 1억7,406만원 + 42 %; 초과 3억8,406만원 + 45 %; 지방세법 제92조① the same at one tenth, quoted): each bracket limit, 1,000 won above it
#guard KrTax26.natTax 14000000 == 840000
#guard KrTax26.natTax 14001000 == 840150
#guard KrTax26.natTax 50000000 == 6240000
#guard KrTax26.natTax 50001000 == 6240240
#guard KrTax26.natTax 88000000 == 15360000
#guard KrTax26.natTax 88001000 == 15360350
#guard KrTax26.natTax 150000000 == 37060000
#guard KrTax26.natTax 150001000 == 37060380
#guard KrTax26.natTax 300000000 == 94060000
#guard KrTax26.natTax 300001000 == 94060400
#guard KrTax26.natTax 500000000 == 174060000
#guard KrTax26.natTax 500001000 == 174060420
#guard KrTax26.natTax 1000000000 == 384060000
#guard KrTax26.natTax 1000001000 == 384060450
#guard KrTax26.localTax 14000000 == 84000
#guard KrTax26.localTax 88000000 == 1536000
#guard KrTax26.localTax 1000000000 == 38406000
#guard KrTax26.localTax 1000001000 == 38406045
-- B2 statute tests: end

-- B5 statute tests: begin (2026, won; expected values by arithmetic from the anchored amounts (Anchors.lean) and the quoted provisions; not the model's output)
-- provenance: statute (소득세법 §50① 기본공제 "1명당 연 150만원", §55① 1,400만원 초과 5,000만원 이하 "84만원 + 15 %", via anchor anchor_KrTax26_basicDed): business income 30,000,000, no dependants: 과세표준 28,500,000, 산출세액 840,000 + 15 % × 14,500,000
#guard (KrTax26.personWith { biz := 30000000, noSelfPension := true, year := 2026 } false).personalDed == 1500000
#guard (KrTax26.personWith { biz := 30000000, noSelfPension := true, year := 2026 } false).taxable == 28500000
#guard (KrTax26.personWith { biz := 30000000, noSelfPension := true, year := 2026 } false).calcTax == 3015000
-- provenance: statute (소득세법 §51①1 경로우대자 70세 이상 "1명당 연 100만원", via anchor anchor_KrTax26_addDed): age 69 / 70, and a spouse aged 70 or over: 인적공제 1,500,000 / 2,500,000 / 4,000,000
#guard (KrTax26.personWith { age := 69, biz := 30000000, noSelfPension := true, year := 2026 } false).personalDed == 1500000
#guard (KrTax26.personWith { age := 70, biz := 30000000, noSelfPension := true, year := 2026 } false).personalDed == 2500000
#guard (KrTax26.personWith { age := 70, biz := 30000000, noSelfPension := true, year := 2026 } false).calcTax == 2865000
#guard (KrTax26.personWith { biz := 30000000, spouse := true, spouseElderly := true, noSelfPension := true, year := 2026 } false).personalDed == 4000000
-- provenance: statute (소득세법 §59의4⑨2 표준세액공제 (사업자 외) "7만원", via anchor anchor_KrTax26_stdCreditOther; ⑨1 근로소득자 "연 13만원", via anchor anchor_KrTax26_stdCreditEmployee): non-employee 결정세액 3,015,000 - 70,000; employee claiming the standard credit
#guard (KrTax26.personWith { biz := 30000000, noSelfPension := true, year := 2026 } false).stdCr == 70000
#guard (KrTax26.personWith { biz := 30000000, noSelfPension := true, year := 2026 } false).determined == 2945000
#guard (KrTax26.personWith { wages := 30000000, year := 2026 } true).stdCr == 130000
-- provenance: statute (소득세법 §59의3① 연금계좌 "연 900만원" limit, 100분의 15 where 종합소득금액 ≤ 4,500만원, else 100분의 12, via anchor anchor_KrTax26_pensionAcctCap): contributions 8,000,000 / 9,000,000 / 10,000,000 at income 30,000,000; 10,000,000 at 50,000,000
#guard (KrTax26.personWith { biz := 30000000, pensionContrib := 8000000, noSelfPension := true, year := 2026 } false).pensionAcctCr == 1200000
#guard (KrTax26.personWith { biz := 30000000, pensionContrib := 9000000, noSelfPension := true, year := 2026 } false).pensionAcctCr == 1350000
#guard (KrTax26.personWith { biz := 30000000, pensionContrib := 10000000, noSelfPension := true, year := 2026 } false).pensionAcctCr == 1350000
#guard (KrTax26.personWith { biz := 50000000, pensionContrib := 10000000, noSelfPension := true, year := 2026 } false).pensionAcctCr == 1080000
-- provenance: statute (소득세법 §14③6 종합과세기준금액 "2천만원" and §129①1 원천징수세율 "100분의 14", via anchors anchor_KrTax26_finThreshold, anchor_KrTax26_finRateBp): interest 20,000,000 stays separate at 14 % (2,800,000); 20,000,001 is aggregated
#guard (KrTax26.personWith { interest := 20000000, year := 2026 } false).finSeparate == 20000000
#guard (KrTax26.personWith { interest := 20000000, year := 2026 } false).sepTax == 2800000
#guard (KrTax26.personWith { interest := 20000001, year := 2026 } false).finSeparate == 0
#guard (KrTax26.personWith { interest := 20000001, year := 2026 } false).finInc == 20000001
#guard (KrTax26.personWith { interest := 20000001, year := 2026 } false).calcTax == 2800000
-- provenance: statute (보건복지부고시 2026 지역가입자 최저보험료 월 20,160원 (소득월액 28만원 이하), 외국인 하한 월 158,630원, 상한 월 4,591,740원; 건강보험료율 1만분의 719; 장기요양 0.9448 / 7.19 of the health premium, via anchors anchor_KrTax26_healthFloorAnnual2026, anchor_KrTax26_foreignFloorAnnual2026, anchor_KrTax26_healthCapAnnual2026): yearly regional premium at assessed income 0, 3,360,000, 100,000,000, 1,000,000,000 and a foreign member at 0
#guard KrTax26.healthSelfRegional2026 0 == 273709
#guard KrTax26.healthSelfRegional2026 3360000 == 273709
#guard KrTax26.healthSelfRegional2026 100000000 == 8134800
#guard KrTax26.healthSelfRegional2026 1000000000 == 62341396
#guard KrTax26.healthSelfRegional2026 0 true == 1903560
-- B5 statute tests: end
