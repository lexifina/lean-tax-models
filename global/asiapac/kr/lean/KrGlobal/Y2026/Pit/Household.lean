import KrGlobal.Y2026.Pit.Person
import KrGlobal.Y2026.Pit.Incentive
import TaxKernel.Keys
import TaxKernel.KeyRead

-- Copied from the vendored 1.x `KrTax/Household.lean` by y2026/tools/pit_copy.py (namespace KrTax26); only the
-- 2026 parameters are patched (marked `-- Y2026`). Never edit the vendored original.
/-!
# A household: two separate returns, who claims whom, the 장려금 and 아동수당

Korea taxes each resident separately (no joint filing). The household chooses who claims the children
(§50③ "어느 한 거주자의 종합소득금액에서 공제"); a spouse can be claimed by the other spouse when the spouse's
소득금액 is at most 100만원 (or wages only, 총급여액 ≤ 500만원). Defaults (the OECD's convention): the first adult
claims every child; investment income is split equally between spouses; 연금계좌 and 기부금 are the first adult's.

Korea-only optional input fields (all optional):
* `krClaimant`: 0 or 1, which adult claims the children (default: higher 종합소득금액 per 소득세법 시행령 §106②2; 0 in `oecd` convention); `"best"` tries both.
* `krStandard`: `"auto"` (default; each employee takes the cheaper of itemising and the 13만원 표준세액공제),
  `"itemise"`, `"standard"`.
* `krNoIncentives`: true to leave out 근로·자녀장려금 (a household that does not apply, or fails the asset test).
* `krRegime`, `krSales`, `krExpenseRate`: the self-employment regime (`Owner.lean`).
-/

namespace KrTax26
open TaxKernel

/-- 소득금액 of an adult for the spouse test of §50①2 (wages enter through the 총급여액 test; 소득세법 제45조 제1항·제5항 결손금 공제 반영). -/
def depIncome (a : Adult) (inv : Int) : Int :=
  let ei0 := pos a.wages - earnedDeduction a.wages
  let pinc0 := pos a.pension - pensionDeduction a.pension
  let fi0 := if inv > finThreshold then inv else 0
  let bizLoss := pos (-a.selfEmployment)
  let lossEi := min bizLoss ei0
  let lossPinc := min (bizLoss - lossEi) pinc0
  let lossFi := if inv > finThreshold then min (bizLoss - lossEi - lossPinc) (pos (fi0 - finThreshold)) else 0
  (ei0 - lossEi) + pos a.selfEmployment + (pinc0 - lossPinc) + (fi0 - lossFi)

def spouseQualifies (a : Adult) (inv : Int) : Bool :=
  decide (depIncome a inv ≤ depIncomeLimit) ||
    (decide (a.selfEmployment = 0 ∧ a.pension = 0 ∧ inv ≤ finThreshold ∧ a.wages ≤ depWageLimit))

structure HhOut where
  persons : List (PersonIn × PersonOut)
  eitc : Int
  ctc : Int
  kind : Nat
  earnedTotal : Int      -- 총급여액 등
  totalIncome : Int      -- 연간 총소득
  childAllowance : Int
  deriving Repr

def kidAges (c : HouseholdLine) : List Nat := (c.children.filter (fun k => k.age ≤ childMaxAge)).map (·.age)

/-- Birth order of children born in the year (age 0), counting the older children first. -/
def birthOrders (c : HouseholdLine) : List Nat :=
  let older := (c.children.filter (fun k => k.age > 0)).length
  let born := (c.children.filter (fun k => k.age = 0)).length
  (List.range born).map (fun i => older + i + 1)

/-- Universal cash for children (contract `benefits`): 아동수당 100,000 won a month under 8 (CAA §4①); 부모급여
under 2 (CAA §4⑤ with 아동수당법 시행령 §2① (current text, 대통령령 제36668호; same amounts in 2025): "1세 미만의 아동: 매월 100만원", "1세 이상 2세 미만의 아동: 매월
50만원"; the same words in 제33715호 (2023. 9. 12., `refs/lawgo/아동수당법시행령_33715.txt`), which govern from
2024-01-01 because 아동수당법 부칙 (법률 제18579호) 제6조 as amended by 법률 제19455호 keeps a 고시 amount "2023년 12월 31일까지";
children born from 2022-01-01 only (부칙 제4조), so every child under 2 in 2024–2025; 2022–2023 (고시 amounts, not
located) are listed as unsupported, round 8; read with the child's age at the end of the year, 12 months); with `krHomeCare` (children not at a
어린이집/유치원), 양육수당 (영유아보육법 §34의2) of 100,000 won a month for children aged 2 to 7 (24–85 months; the amount
from the 보건복지부 guidance as reported in OECD TaxBEN Korea 2025 §4.3.2). -/
/- CAAAct21489of20March2026Supplement2-3:2026under9, plusall2017births
paidJanuary-Decemberretroactively. The existing yearendage convention makes that
cohort age9, hence ages0-9receive12months. Regional supplements and birthdate
proration are outside this Seoul/yearendage convention. -/
def childBenefits (c : HouseholdLine) : Int :=
  let home := (c.bool? "krHomeCare").getD false
  (c.children.map fun k =>
    (if k.age ≤ (if c.year = 2026 then childAllowanceMaxAge2026 else childAllowanceMaxAge) then childAllowanceMonthly * (if c.year = 2022 ∧ k.age = 7 then 9 else 12) else 0)
    + (if c.year = 2022 ∨ c.year = 2023 then 0 else if k.age = 0 then 1000000 * 12 else if k.age = 1 then 500000 * 12 else 0)
    + (if home ∧ 2 ≤ k.age ∧ k.age ≤ 7 then 100000 * 12 else 0)).foldl (· + ·) 0

/-- 소득세법 §50①·③, §59의2①, 소득세법 시행령 §106①·②2: 공제대상부양가족이 둘 이상의 거주자에게 해당하고
신고서 지정(`krClaimant`)이 없는 경우 해당 과세기간의 종합소득금액이 가장 많은 거주자의 공제대상부양가족으로 한다. -/
def defaultClaimant (c : HouseholdLine) : Nat :=
  match c.adult2? with
  | none => 0
  | some a2 =>
    let inv := c.interest / 2 + c.dividends / 2
    if depIncome a2 inv > depIncome c.adult1 inv then 1 else 0

def household (c : HouseholdLine) (claimant : Nat) (std : Option Bool) (incentives : Bool) : HhOut :=
  let a1 := c.adult1
  let couple := c.isCouple
  let kids := kidAges c
  let bo := birthOrders c
  let rawAdults := TaxKernel.K.«adults».arr c.raw
  let isOecd := c.str? "krConvention" == some "oecd"
  let hasMonthlyPay := TaxKernel.K.«krMonthlyPay».int c.raw > 0
  let optInt (j : Lean.Json) (k : String) : Option Int :=
    match j.getObjVal? k with | .ok (.num n) => some (numToInt n) | _ => none
  let adultHours (idx : Nat) : Option Int :=
    match optInt (rawAdults.getD idx Lean.Json.null) TaxKernel.K.«monthlyHours».name with
    | some h => some h
    | none => optInt c.raw TaxKernel.K.«monthlyHours».name
  let ptOf (idx : Nat) (a : Adult) : Bool :=
    !isOecd && isPartTimeUnder60 (c.year : Int) a.wages (adultHours idx) hasMonthlyPay
  let hb65Of (idx : Nat) : Bool :=
    TaxKernel.K.«hiredBefore65».bool (rawAdults.getD idx Lean.Json.null) || TaxKernel.K.«hiredBefore65».bool c.raw
  -- 국민건강보험법 시행령 §41①3 (held `nhis_decree_2026_body.html.gz`, 2025 & 2026): 과세대상 부동산임대 사업소득(소득세법 §19①12) 포함; 1주택 ≤ 12억 비과세(`krRentExempt`) 제외
  let rentExempt := (c.bool? "krRentExempt").getD false
  let rawRent := if rentExempt || isOecd then 0 else pos c.rentalIncome + pos (TaxKernel.K.«krIncomeRent».int c.raw)
  let optBool (j : Lean.Json) (k : String) : Option Bool :=
    match j.getObjVal? k with | .ok (.bool b) => some b | _ => none
  let optStr (j : Lean.Json) (k : String) : Option String :=
    match j.getObjVal? k with | .ok (.str s) => some s | _ => none
  let isForeign (idx : Nat) : Bool :=
    let aj := rawAdults.getD idx Lean.Json.null
    let natBool := (optBool aj TaxKernel.K.«national».name).orElse (fun _ => optBool c.raw TaxKernel.K.«national».name)
    let natStr := (optStr aj TaxKernel.K.«nationality».name).orElse (fun _ => optStr c.raw TaxKernel.K.«nationality».name)
    let fBool := (optBool aj TaxKernel.K.«foreign».name).orElse (fun _ => optBool c.raw TaxKernel.K.«foreign».name)
    match natBool with
    | some false => true
    | some true => false
    | none =>
      match natStr with
      | some s => s != "" && s.toUpper != "KR" && s.toUpper != "KOR"
      | none => fBool.getD false
  let visaOf (idx : Nat) : String :=
    let aj := rawAdults.getD idx Lean.Json.null
    let s := (((((optStr aj TaxKernel.K.«visa».name).orElse (fun _ => optStr aj TaxKernel.K.«visaType».name)).orElse
      (fun _ => optStr aj TaxKernel.K.«sojournStatus».name)).orElse
      (fun _ => optStr c.raw TaxKernel.K.«visa».name)).orElse (fun _ => optStr c.raw TaxKernel.K.«visaType».name)).orElse
      (fun _ => optStr c.raw TaxKernel.K.«sojournStatus».name)
    (s.getD "").toUpper
  -- 보건복지부고시 제2025-69호 제6조 제1항 별표 2 제1호·제3호: 영주(F-5)·결혼이민(F-6)·난민(F-2-4/F-1-16)·미성년자(19세 미만) 제외
  let foreignLocalMinOf (idx : Nat) (a : Adult) : Bool :=
    let v := visaOf idx
    !isOecd && isForeign idx && a.age ≥ 19 && v != "F-5" && v != "F-6" && v != "F-1-16" && v != "F-2-4"
  -- 국민건강보험법 시행령 §41③1-2: optional prior-year NHIS assessment snapshots (`nhiPriorYear`, `nhiTwoYearsAgo`)
  let optObj (j : Lean.Json) (k : String) : Option Lean.Json :=
    match j.getObjVal? k with | .ok v@(.obj _) => some v | _ => none
  let parseSnap (j : Lean.Json) : Int × Int × Int × Int × Int :=
    (pos (TaxKernel.K.«wages».int j),
     pos (TaxKernel.K.«selfEmployment».int j) + pos (TaxKernel.K.«biz».int j) + pos (TaxKernel.K.«rentalIncome».int j),
     pos (TaxKernel.K.«pension».int j), pos (TaxKernel.K.«interest».int j), pos (TaxKernel.K.«dividends».int j))
  let nhiHistOf (idx : Nat) : Option ((Int × Int × Int × Int × Int) × (Int × Int × Int × Int × Int)) :=
    if isOecd then none else
    let aj := rawAdults.getD idx Lean.Json.null
    let o1 := (optObj aj "nhiPriorYear").orElse (fun _ => optObj c.raw "nhiPriorYear")
    let o2 := (optObj aj "nhiTwoYearsAgo").orElse (fun _ => optObj c.raw "nhiTwoYearsAgo")
    match o2, o1 with
    | none, none => none
    | _, _ => some (parseSnap (o2.getD Lean.Json.null), parseSnap (o1.getD Lean.Json.null))
  let nhiCurrAdjOf (idx : Nat) : Bool :=
    TaxKernel.K.«nhiCurrentAdjust».bool (rawAdults.getD idx Lean.Json.null) || TaxKernel.K.«nhiCurrentAdjust».bool c.raw
  -- 조세특례제한법 제100조의3 제1항 제4호, 제100조의5 제4항, 제100조의28 제1항 제4호: 가구원 재산 합계액
  let assetTotal : Int :=
    let a0 := pos (TaxKernel.K.«krAssetTotal».int c.raw)
    let a1 := pos (TaxKernel.K.«totalAssets».int c.raw)
    let a2 := pos (TaxKernel.K.«assetsTotal».int c.raw)
    if a0 > 0 then a0 else if a1 > 0 then a1 else a2
  let krChildNat : Bool := (c.bool? "krChildNational").getD false
  -- 국민건강보험법 §5②1·§6②4·③·시행령 §9①1·시행규칙 §2①2·별표 1의2: 직장가입자 제외 단시간근로자(60시간 미만)를 포함하여 본인이 직장가입자가 아닌 배우자로서 사업소득이 없고 연간 합산소득(근로·연금·금융 등)이 2,000만원 이하이면 피부양자
  let nhiDepOf (m : Bool) (spWp : Bool) (selfWp : Bool) (self : Adult) (selfInv : Int) (selfRent : Int) : Bool :=
    m && spWp && !selfWp && self.selfEmployment ≤ 0 && selfRent ≤ 0 && pos self.wages + pos self.pension + pos selfInv ≤ 20000000
  let mk (idx : Nat) (a : Adult) (i d r : Int) (claims : Bool) (spouseOk : Bool) (spouseOld : Bool) (first : Bool) (nhiDep : Bool := false) : PersonIn :=
    { age := a.age, wages := a.wages, biz := a.selfEmployment, pension := a.pension,
      interest := i, dividends := d,
      pensionContrib := if first then c.pensionContributions else 0,
      charitable := if first then c.charitable else 0,
      spouse := spouseOk, spouseElderly := spouseOk && spouseOld,
      kids := if claims then kids else [], births := if claims then bo else [],
      singleParent := claims && !(c.married && couple), standard := std,
      oecdSocial := isOecd, nhiDependent := nhiDep,
      noSelfPension := (c.bool? "krNoSelfPension").getD false,
      partTimeUnder60 := ptOf idx a, hiredBefore65 := hb65Of idx,
      nhiRent := r, foreignLocalMin := foreignLocalMinOf idx a,
      nhiHistory := nhiHistOf idx, nhiCurrentAdjust := nhiCurrAdjOf idx,
      year := (c.year : Int) }
  match c.adult2? with
  | none =>
    let p := mk 0 a1 c.interest c.dividends rawRent true false false true
    let o := person p
    let earned := pos a1.wages + pos a1.selfEmployment
    -- 조세특례제한법 시행령 제100조의3 제1항 (대통령령 제36587호, lsiSeq=288915, sha256 5a1b7013..., 2025 & 2026):
    -- 각 호의 소득은 "그 수가 음수인 경우 영으로 본다. 다만, 비과세소득을 제외한다" (소득세법 제45조 제2항 부동산임대업 결손금 타소득 통산 금지, 제12조 제2호 나목 비과세 제외)
    let tot := earned + pos a1.pension + pos c.interest + pos c.dividends + (if rentExempt then 0 else pos c.rentalIncome)
    let nChild := (c.children.filter (fun k => k.age ≤ dependentChildMaxAge)).length
    let kind : Nat := if nChild > 0 then 1 else 0
    -- 조세특례제한법 제100조의3 제2항 제2호, 제100조의28 제2항 제1호: 대한민국 국적 없는 외국인 제외
    let natOk := !isForeign 0 || (nChild > 0 && krChildNat)
    let e := if incentives && natOk then eitcWithAssets kind earned tot assetTotal (c.year : Int) else 0
    let k := if incentives && natOk then ctcWithAssets kind nChild earned tot (childCreditUsed o) assetTotal (c.year : Int) else 0
    { persons := [(p, o)], eitc := e, ctc := k, kind, earnedTotal := earned, totalIncome := tot,
      childAllowance := childBenefits c }
  | some a2 =>
    let m := c.married
    let c0 := claimant == 0
    let i1 := if c0 then half1 c.interest else half2 c.interest
    let i2 := if c0 then half2 c.interest else half1 c.interest
    let dv1 := if c0 then half1 c.dividends else half2 c.dividends
    let dv2 := if c0 then half2 c.dividends else half1 c.dividends
    let inv1 := i1 + dv1
    let inv2 := i2 + dv2
    let r1 := if c0 then half1 rawRent else half2 rawRent
    let r2 := if c0 then half2 rawRent else half1 rawRent
    let s2ok := m && spouseQualifies a2 inv2
    let s1ok := m && spouseQualifies a1 inv1
    let wp1 := a1.wages > 0 && !ptOf 0 a1
    let wp2 := a2.wages > 0 && !ptOf 1 a2
    -- 국민건강보험법 §69⑤: 지역가입자 세대 단위 부과 — 소득 없는 배우자 1인을 세대 내 피부양·합산 처리 (claimant 기준으로 대칭 적용)
    let regUnitDep (a : Adult) (r inv : Int) : Bool :=
      m && !wp1 && !wp2 && a.wages ≤ 0 && a.selfEmployment ≤ 0 && r ≤ 0 && a.pension ≤ 0 && inv ≤ 10000000
    let d1 := nhiDepOf m wp2 wp1 a1 inv1 r1 || (!c0 && regUnitDep a1 r1 inv1)
    let d2 := nhiDepOf m wp1 wp2 a2 inv2 r2 || (c0 && regUnitDep a2 r2 inv2)
    let p1 := mk 0 a1 i1 dv1 r1 c0 s2ok (a2.age ≥ 70) c0 d1
    let p2 := mk 1 a2 i2 dv2 r2 (!c0) s1ok (a1.age ≥ 70) (!c0) d2
    let o1 := person p1
    let o2 := person p2
    let e1 := pos a1.wages + pos a1.selfEmployment
    let e2 := pos a2.wages + pos a2.selfEmployment
    -- 조세특례제한법 시행령 제100조의3 제1항 ("그 수가 음수인 경우 영으로 본다. 다만, 비과세소득을 제외한다")
    let rentTot := if rentExempt then 0 else pos c.rentalIncome
    let nChild := (c.children.filter (fun k => k.age ≤ dependentChildMaxAge)).length
    if m then
      let earned := e1 + e2
      let tot := earned + pos a1.pension + pos a2.pension + pos c.interest + pos c.dividends + rentTot
      let kind : Nat := if e1 ≥ dualEarnerMin ∧ e2 ≥ dualEarnerMin then 2 else 1
      let natOk := !isForeign 0 || !isForeign 1 || (nChild > 0 && krChildNat)
      let e := if incentives && natOk then eitcWithAssets kind earned tot assetTotal (c.year : Int) else 0
      let k := if incentives && natOk then ctcWithAssets kind nChild earned tot (childCreditUsed o1 + childCreditUsed o2) assetTotal (c.year : Int) else 0
      { persons := [(p1, o1), (p2, o2)], eitc := e, ctc := k, kind, earnedTotal := earned, totalIncome := tot,
        childAllowance := childBenefits c }
    else
      -- 조세특례제한법 §100의3③·§100의4⑤·§100의5·§100의28①, 시행령 §100의4①·§100의5·§100의31①4·②:
      -- 법률상 배우자가 아닌 동거인은 별도의 1세대; 부양자녀는 한 거주자(claimant)의 1세대에만 귀속되며 나머지 성인은 단독가구(kind=0)로 근로장려금을 별도 판정
      let eC := if c0 then e1 else e2
      let eO := if c0 then e2 else e1
      let totC := eC + (if c0 then pos a1.pension + pos i1 + pos dv1 + half1 rentTot
                        else pos a2.pension + pos i2 + pos dv2 + half1 rentTot)
      let totO := eO + (if c0 then pos a2.pension + pos i2 + pos dv2 + half2 rentTot
                        else pos a1.pension + pos i1 + pos dv1 + half2 rentTot)
      let kindC : Nat := if nChild > 0 then 1 else 0
      let otherIdx : Nat := if c0 then 1 else 0
      let natOkC := !isForeign claimant || (nChild > 0 && krChildNat)
      let natOkO := !isForeign otherIdx
      let oC := if c0 then o1 else o2
      let eitcC := if incentives && natOkC then eitcWithAssets kindC eC totC assetTotal (c.year : Int) else 0
      let eitcO := if incentives && natOkO then eitcWithAssets 0 eO totO assetTotal (c.year : Int) else 0
      let ctcC := if incentives && natOkC then ctcWithAssets kindC nChild eC totC (childCreditUsed oC) assetTotal (c.year : Int) else 0
      { persons := [(p1, o1), (p2, o2)], eitc := eitcC + eitcO, ctc := ctcC, kind := kindC,
        earnedTotal := eC + eO, totalIncome := totC + totO, childAllowance := childBenefits c }

/-- National tax of the household (결정세액 + 분리과세 withholding − 장려금). -/
def HhOut.incomeTax (h : HhOut) : Int :=
  (h.persons.map (fun (_, o) => o.determined + o.sepTax)).foldl (· + ·) 0 - h.eitc - h.ctc
def HhOut.localTax (h : HhOut) : Int := (h.persons.map (fun (_, o) => localIncomeTax o)).foldl (· + ·) 0
def HhOut.social (h : HhOut) : Int := (h.persons.map (fun (_, o) => o.soc.total)).foldl (· + ·) 0
def HhOut.net (h : HhOut) (gross : Int) : Int := gross - h.incomeTax - h.localTax - h.social + h.childAllowance

end KrTax26

-- B5 statute tests: begin (won; expected values by arithmetic from the anchored amounts (Anchors.lean) and the quoted provisions; not the model's output)
-- provenance: statute (소득세법 §50①3나: 직계비속 "20세 이하", via anchor anchor_KrTax26_childMaxAge): children aged 20, 21 and 5
#guard KrTax26.kidAges { id := "k", year := 2026, children := [{ age := 20 }, { age := 21 }, { age := 5 }] } == [20, 5]
-- provenance: statute (아동수당법 §4①: 아동수당 "매월 10만원", via anchor anchor_KrTax26_childAllowanceMonthly; §4⑤ with 시행령 §2① 부모급여 "1세 미만의 아동: 매월 100만원", "1세 이상 2세 미만의 아동: 매월 50만원"): a year for one child aged 0 / 1 / 5 / 10, 2026
#guard KrTax26.childBenefits { id := "k", year := 2026, children := [{ age := 0 }] } == 13200000
#guard KrTax26.childBenefits { id := "k", year := 2026, children := [{ age := 1 }] } == 7200000
#guard KrTax26.childBenefits { id := "k", year := 2026, children := [{ age := 5 }] } == 1200000
#guard KrTax26.childBenefits { id := "k", year := 2026, children := [{ age := 10 }] } == 0
-- provenance: statute (조세특례제한법 §100의28①2 자녀장려금 "연간 총소득의 합계액이 7천만원 미만", via anchor anchor_KrTax26_ctcLimit; §100의3①2 근로장려금 총소득기준금액 단독가구 2천200만원, 홑벌이 3천200만원, 맞벌이 4천400만원, via anchor anchor_KrTax26_eitcLimit): income year 2026
#guard KrTax26.ctcLimitY 2026 == 70000000
#guard KrTax26.eitcLimitY 2026 0 == 22000000
#guard KrTax26.eitcLimitY 2026 1 == 32000000
#guard KrTax26.eitcLimitY 2026 2 == 44000000
-- B5 statute tests: end
