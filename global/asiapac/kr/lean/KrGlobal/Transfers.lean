import KrGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed
import KrGlobal.FamilyIds

/-!
# Korea 2025: inheritance and gift tax (4300)
상속세 및 증여세법 (`kr/law/lawgo/상속세및증여세법_20260102.txt`):
* art. 26: 1억 이하 10 %; 5억 이하 20 %; 10억 이하 30 %; 30억 이하 40 %; above 50 % (art. 56: gifts, same table).
* art. 21 (1): lump-sum deduction 5억; art. 19 (4): spouse at least 5억 (spouse: 10억 in all).
* art. 53 (<개정 … 2025. 3. 14.>): gifts from a spouse 6억, from lineal ascendants 5천만 (minors 2천만), from lineal
  descendants 5천만, other relatives 1천만, over 10 years (the look-back).

FT review (2026-11-21, third pass). **art. 19 (1)**: "배우자가 실제 상속받은 금액의 경우 다음 각 호의 금액 중 작은 금액을 한도로
… 공제한다 … 1. 다음 계산식에 따라 계산한 한도금액 [the legal-share limit] 2. 30억원"; **(4)**: "실제 상속받은 금액이 없거나 …
5억원 미만이면 … 5억원을 공제한다". The spouse's deduction is the amount received, at least 5억 and at most 30억, on top of
the art. 21 lump sum 5억: for a spouse acquirer the deductions reach 35억 (the class allowance: below 30억 the deduction
covers the whole amount). The legal-share limit (1호, 민법 1009) needs the co-heirs, which the entity does not state, and
art. 19 (2) needs the division registered by its deadline: both taken as met (listed). **art. 69 (1), (2)** (3 % 신고세액공제)
is granted only when the return is filed under art. 67 / 68: not applied (a filing fact, not in the entity).
-/

namespace KrGlobal.Transfers
open TaxKernel TaxKernel.Global

def rates : Schedule := Schedule.ofList [(0, 1000), (100000000, 2000), (500000000, 3000), (1000000000, 4000), (3000000000, 5000)]

-- provenance: property (well-formedness of the parameter record)
theorem rates_valid : TaxKernel.Schedule.wf rates = true := by decide
def inh : InheritanceTax :=
  { name := "상속세", exemptRelations := [.charity], classOf := fun r => if r == .spouse then 1 else 0,
    classes := [{ allowance := 500000000, sched := rates }, { allowance := 3500000000, sched := rates }] }

-- provenance: property (well-formedness of the parameter record)
theorem inh_valid : TaxKernel.Global.InheritanceTax.wf inh = true := by decide
def gift : InheritanceTax :=
  { name := "증여세", exemptRelations := [.charity], lookbackYears := 10,
    classOf := fun r => match r with | .spouse => 0 | .child | .grandchild | .parent => 1 | .unrelated => 3 | _ => 2,
    classes := [{ allowance := 600000000, sched := rates }, { allowance := 50000000, sched := rates },
                { allowance := 10000000, sched := rates }, { allowance := 0, sched := rates }] }

-- provenance: property (well-formedness of the parameter record)
theorem gift_valid : TaxKernel.Global.InheritanceTax.wf gift = true := by decide
/-- Dated Act20777, effective2025-03-14, and Act21065, effective2026-01-02, arts53/55/56/26/57/68/69.
Both official texts and hashes: owners/KR/sources/gift_law6.json.
The legacy function/key spelling is retained; neutral giftFacts and giftFacts2026
accept the same complete factual profile on the appropriate year, without changing figures.
https://www.law.go.kr/LSW/lsInfoR.do?lsiSeq=269799&efYd=20250314&chrClsCd=010202
One ordinary resident cash gift, no earlier gifts, used deductions, fees or
other reliefs. Legal minority and return status are supplied explicitly.
The nearest descendant's death qualifies the art57 exception as stated.
Whole-KRW presentation uses down rounding; statutory fractional rounding
is not established here. The registered integer-value grid does not test it. -/
def statedCashGift25 (g : CanonGlobal) : Bool :=
  (g.year == 2025 || g.year == 2026) && g.entity == .household && g.transfers.length == 1 &&
    g.transfers.all (fun t => t.kind == .gift && t.prior.isEmpty && 0 <= t.statutoryValue &&
      [.child, .grandchild, .parent, .spouse, .sibling, .unrelated].contains t.relation) &&
    let raw := (TaxKernel.K.«transfers».arr g.raw).getD 0 Lean.Json.null
    let neutral := TaxKernel.K.«giftFacts».str raw
    let yearly := strField raw (if g.year == 2026 then "giftFacts2026" else "giftFacts2025")
    let facts := if !neutral.isEmpty then neutral else if !yearly.isEmpty then yearly else TaxKernel.K.«giftFacts2025».str raw
    facts == "ordinary_resident_cash" &&
      ["minor", "adult"].contains (TaxKernel.K.«giftRecipientMinorStatus».str raw) &&
      ["timely", "credit_not_claimed"].contains (TaxKernel.K.«giftReturnStatus».str raw) &&
      TaxKernel.K.«giftDeductionsPreviouslyUsed».int raw (-1) == 0 &&
      TaxKernel.K.«giftOtherCredits».int raw (-1) == 0 &&
      TaxKernel.K.«giftAppraisalFees».int raw (-1) == 0 &&
      TaxKernel.K.«giftMarriageBirthDeduction».int raw (-1) == 0 &&
      (match raw.getObjVal? TaxKernel.K.«giftParentDeceased».name >>= Lean.Json.getBool? with
        | .ok _ => true
        | .error _ => false)

def cashGiftAllowance25 (t : Transfer) (raw : Lean.Json) : Int :=
  if (t.relation == .child || t.relation == .grandchild) &&
      TaxKernel.K.«giftRecipientMinorStatus».str raw == "minor" then 20000000
  else (gift.classFor t).allowance

def cashGiftTax25 (t : Transfer) (raw : Lean.Json) : Int :=
  let base := pos (t.statutoryValue - cashGiftAllowance25 t raw)
  let tax := if base < 500000 then 0 else rates.tax {} base
  let added := if t.relation == .grandchild && !TaxKernel.K.«giftParentDeceased».bool raw then
    let bp := if TaxKernel.K.«giftRecipientMinorStatus».str raw == "minor" &&
        t.statutoryValue > 2000000000 then 4000 else 3000
    tax + divR .down (tax * bp) 10000
    else tax
  if TaxKernel.K.«giftReturnStatus».str raw == "timely" then
    pos (added - divR .down (added * 300) 10000)
  else added

def cashGiftCharges25 (g : CanonGlobal) : List Charge :=
  let raw := (TaxKernel.K.«transfers».arr g.raw).getD 0 Lean.Json.null
  g.transfers.map fun t => charge .estate gift.name t.statutoryValue
    (fun v => pos (v - cashGiftAllowance25 t raw))
    (fun _ => cashGiftTax25 t raw) (event := "gift 1")
    (statute := s!"상증법 dated{g.year} arts53/55/56/26/57/68/69; stated complete resident cash-gift facts")

/-- OWN3 2026-11-29. The categories of 상증법 제53조: 1호 배우자 (6억원), 2호 직계존속 (the donee is the donor's child or
grandchild: 5천만원, 미성년자 2천만원), 3호 직계비속 (the donee is the donor's parent: 5천만원), 4호 4촌 이내의 혈족·3촌 이내의
인척 (1천만원); 0: no deduction. -/
def giftCat53 : Relation → Nat
  | .spouse => 1
  | .child | .grandchild => 2
  | .parent => 3
  | .unrelated | .charity => 0
  | _ => 4

/-- Ordinary gifts: Act20777 (2025) and Act21065 (2026), arts53(2),55(2).
"미성년자가 직계존속으로부터 증여를 받은 경우에는 2천만원";
"과세표준이 50만원 미만이면 증여세를 부과하지 아니한다".
Civil Act4 (both dated texts): "사람은 19세로 성년에 이르게 된다";
art826-2: "미성년자가 혼인을 한 때에는 성년자로 본다".
Source URLs, original extracts, versions and hashes: owners/KR/GIFT_LAW.md.
Age is the recipient's supplied completed age at transfer. Marriage/deemed adulthood
can be stated by giftRecipientMarried or giftRecipientMinorStatus=adult.
No earlier gifts: apply the ordinary age-dependent deduction without a confirmation
flag. Earlier gifts retain the existing calculation; historical assessed tax and
deduction use are not reconstructed from the recipient's current age. -/
def ordinaryGiftCharges (g : CanonGlobal) : List Charge :=
  let ts := g.transfers.filter (·.kind == .gift)
  let rs := ((TaxKernel.K.«transfers».arr g.raw).toList).filter fun j => TaxKernel.K.«kind».str j == "gift"
  ts.zipIdx.flatMap fun (t, i) =>
    let raw := rs[i]?.getD Lean.Json.null
    let marriedAdult := TaxKernel.K.«married».bool g.household.raw &&
      (match g.household.adults[t.person]? with
        | some a => a.age == t.recipientAge
        | none => false)
    -- 상속세 및 증여세법 제47조 제2항: 해당 증여일 전 10년 이내의 증여만 합산 (yearsBefore > 10은 미합산).
    let noPriorIn10y := t.prior.all (fun p => p.2 > 10)
    let minor := noPriorIn10y && (t.relation == .child || t.relation == .grandchild) &&
      t.recipientAge < 19 && !marriedAdult && !TaxKernel.K.«giftRecipientMarried».bool raw &&
      TaxKernel.K.«giftRecipientMinorStatus».str raw != "adult"
    let it := if minor then { gift with extraAllowance := fun _ => -30000000 } else gift
    -- OWN3 2026-11-29: 상속세 및 증여세법 제53조 (version in force 2026-01-02, kr/law/lawgo; same text since 2025. 3. 14.):
    -- 「그 증여세 과세가액에서 공제받을 금액과 수증자가 그 증여를 받기 전 10년 이내에 공제받은 금액 … 을 합한 금액이 다음 각 호의
    -- 구분에 따른 금액을 초과하는 경우에는 그 초과하는 부분은 공제하지 아니한다」: one cap per donee and category, so the gifts
    -- earlier in this line to the same person in the same category use it up first, whoever the donor is (both keys).
    let cat := giftCat53 t.relation
    let cap := (it.classFor t).allowance + it.extraAllowance t
    let earlier := (ts.take i).filter (fun e => e.person == t.person && giftCat53 e.relation == cat)
    let used := if cat == 0 then 0 else earlier.foldl (fun u e => u + min (max 0 (cap - u)) (max 0 e.statutoryValue)) 0
    let it := if used == 0 then it else { it with extraAllowance := fun x => it.extraAllowance x - used }
    -- Act47(2), BOTH2025/2026: "해당 증여일 전 10년 이내 ... 1천만원 이상".
    -- Kernel y < lookbackYears: 11 includes supplied tenth-year gifts.
    -- Extend only ordinary classes with qualifying same-donor prior value; retain historical deduction calculation.
    -- Act57(2): grandchild prior-surcharge calculation is separate and remains unrepresented here.
    let priorValue := isum ((t.prior.filter fun p => p.2 ≤ 10).map Prod.fst)
    let it := if (g.year == 2025 || g.year == 2026) && t.relation != .grandchild && priorValue ≥ 10000000 then { it with lookbackYears := 11 } else it
    (it.charges [t] "상증법 arts. 47(2), 53, 56, 58; 2025/2026 qualifying prior gifts: 10년 이내").map fun c =>
      let c := { c with event := s!"gift {i + 1}" }
      let c := if minor then { c with statute := c.statute ++ "; 제53조 제2호: minor ascendant-gift deduction 2천만원; 민법 제4조ㆍ제826조의2" } else c
      let c := if c.relieved < 500000 && c.gross > 0 then
        { c with
          gross := 0,
          credit := 0,
          due := 0,
          statute := c.statute ++ "; 제55조 제2항: 과세표준이 50만원 미만" }
        else c
      -- Act57(1), BOTH2025/2026: "100분의30 ... 미성년자 ... 20억원을 초과 ... 100분의40".
      -- Decree46-3: with no prior gifts within 10 years (art. 47(2)), the numerator is the whole gift and prior surcharge is zero.
      if noPriorIn10y && t.relation == .grandchild && !TaxKernel.K.«giftParentDeceased».bool raw && c.gross > 0 then
        let rate := if minor && t.statutoryValue > 2000000000 then 40 else 30
        let addition := divR .down (c.gross * rate) 100
        { c with
          gross := c.gross + addition,
          due := c.due + addition,
          statute := c.statute ++ "; 제57조 제1항, 시행령 제46조의3: ordinary non-child descendant gift; nearest-child death exception not stated; no prior gifts" }
      else c

/-- Ordinary inheritance: 상속세 및 증여세법 제25조 제2항 (2025 법률 제20777호 lsiSeq=269799, 2026 법률 제21065호 lsiSeq=276123):
"과세표준이 50만원 미만이면 상속세를 부과하지 아니한다." Strict threshold: base < 500,000 KRW -> 0; base >= 500,000 KRW -> ordinary tax. -/
def ordinaryInhCharges (g : CanonGlobal) : List Charge :=
  let transfers := g.transfers.filter (·.kind == .inheritance)
  -- Act14(1)(2), Decree9(2)(1), 2025/2026: "그 금액이 500만원 미만인 경우에는 500만원으로".
  -- Ordinary resident estate, sole acquirer: the input value is the estate before funeral costs.
  -- Explicit decedentNonResident disables this resident-death deduction; additional costs need facts.
  -- Dated official texts, URLs and full hashes: jobs/ownkr/INHERITANCE_FIX.md.
  let minimumFuneral : Int := if (g.year == 2025 || g.year == 2026) && transfers.length == 1 &&
      !TaxKernel.K.«decedentNonResident».bool g.raw then 5000000 else 0
  let estateTax : InheritanceTax := { inh with classes := inh.classes.map fun (cls : TaxClass) =>
      -- 상증법 제21조 제2항 (2025 법률 제20777호, 2026 법률 제21065호): "배우자가 단독으로 상속받는 경우에는 제18조와 제20조제1항에 따른
      -- 공제액을 합친 금액으로만 공제한다": sole spouse = 2억 (art. 18) + art. 19 spouse deduction (<= 30억) = 32억, not 5억 + 30억.
      let soleSpouse := transfers.length == 1 && transfers.all (·.relation == .spouse)
      { cls with allowance := (if soleSpouse && cls.allowance == 3500000000 then 3200000000 else cls.allowance) + minimumFuneral } }
  (estateTax.charges transfers "상증법 arts. 14(1)(2), 19, 21, 26; 시행령 art. 9(2)(1)").map fun c =>
    if c.relieved < 500000 && c.gross > 0 then
      { c with
        gross := 0,
        credit := 0,
        due := 0,
        statute := c.statute ++ "; 제25조 제2항: 과세표준이 50만원 미만" }
    else c

def inhF : Family :=
  { name := "4300 상속세·증여세", id := some KrGlobal.FamilyIds.fam4300, covers := [.estate],
    run := fun _ g _ => ordinaryInhCharges g
      ++ (if statedCashGift25 g then cashGiftCharges25 g else
        ordinaryGiftCharges g) }

def families : List Family := [inhF]

def absent : List Absent :=
  [{ oecd := .wealth, why := "No net wealth tax (종합부동산세 is a property tax, 4100); grade B" }]

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  if statedCashGift25 g then
    ["resident cash gift: stated legal minority, parent-deceased exception and return status; arts53/55/56/26/57/69 applied; prior gifts, used deductions, other reliefs/credits require further facts; whole-KRW presentation rounding not independently validated"]
  else
  (if g.transfers.any (fun t => t.kind == .inheritance) then [if (TaxKernel.K.«transfers».arr g.raw).toList.any (fun j => TaxKernel.K.«qualifyingHomeValue».int j > 0) then "inheritance tax per acquirer on the acquirer's value (the estate-based total and shares and financial-asset deduction not modelled)" else "inheritance tax per acquirer on the acquirer's value (the estate-based total and shares, financial-asset and cohabiting-home deductions not modelled)"] else [])
  ++ (if (g.year == 2025 || g.year == 2026) && (g.transfers.filter (·.kind == .inheritance)).length == 1 && !TaxKernel.K.«decedentNonResident».bool g.raw then ["ordinary resident deceased and sole heir assumed; supplied inheritance value treated as estate before funeral expenses; Decree9(2)(1) minimum5000000 applied; greater direct costs and burial-facility costs need facts"] else [])
  ++ (if g.transfers.any (fun t => t.relation == .grandchild && (t.kind == .inheritance || !t.prior.isEmpty)) then ["generation-skipping surcharge on inheritance/prior gifts (art. 27, 57: 30 %/40 %) needs estate shares/historical surcharge; minor deduction on prior gifts needs historical deduction and tax facts"] else [])
  ++ (if g.transfers.any (fun t => t.kind == .inheritance && t.relation == .spouse) then ["spouse deduction (art. 19 (1)): the amount received, 5억 to 30억; the legal-share limit (co-heirs not in the entity) and the art. 19 (2) division deadline taken as met"] else [])
  ++ (if !g.transfers.isEmpty then ["신고세액공제 3 % (art. 69) not applied: it needs a return filed by the art. 67 / 68 deadline"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (inhF.run [] { id := "t", household := { id := "t" }, transfers := [{ kind := .inheritance, value := 1500000000, relation := .child }] } []).map (·.due) == [238500000]
#guard (inhF.run [] { id := "t", household := { id := "t" }, transfers := [{ kind := .gift, value := 150000000, relation := .child }] } []).map (·.due) == [10000000]
-- Act14/18/19/21(2)/26, Decree9(2)(1): sole spouse estate50억, deductions 32억 (2억 + 30억) plus minimum funeral500만원: 17.95억 taxed.
#guard (inhF.run [] { id := "t", household := { id := "t" }, transfers := [{ kind := .inheritance, value := 5000000000, relation := .spouse }] } []).map (·.due) == [558000000]
-- 상속세 및 증여세법 제25조 제2항 (2025 & 2026): 과세표준 50만원 미만 부과 제외, 50만원 이상 정상 과세
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (inhF.run [] { id := "t", year := 2025, household := { id := "t" }, transfers := [{ kind := .inheritance, value := 505499999, relation := .child }] } []).map (·.due) == [0]
#guard (inhF.run [] { id := "t", year := 2025, household := { id := "t" }, transfers := [{ kind := .inheritance, value := 505500000, relation := .child }] } []).map (·.due) == [50000]
#guard (inhF.run [] { id := "t", year := 2026, household := { id := "t" }, transfers := [{ kind := .inheritance, value := 505499999, relation := .child }] } []).map (·.due) == [0]
#guard (inhF.run [] { id := "t", year := 2026, household := { id := "t" }, transfers := [{ kind := .inheritance, value := 505500000, relation := .child }] } []).map (·.due) == [50000]

end KrGlobal.Transfers
