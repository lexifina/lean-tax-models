import KrGlobal.Place
import KrGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed
import KrGlobal.FamilyIds
import KrGlobal.ChargeIds

/-!
# Korea 2025: property tax and acquisition tax (4100, 4400)
지방세법 (`kr/law/lawgo/지방세법_20260701.txt`, <개정 … 2019. 12. 31.> for art. 111):
* art. 111 (1) 3: housing 0.1 % to 6,000만, 0.15 % to 1.5억, 0.25 % to 3억, 0.4 % above, on the 과세표준 = 공시가격 × 60 %
  (공정시장가액비율, 시행령 art. 109); art. 111 (1) 2 다: other buildings 0.25 %. The one-home special rate (art. 111-2) and
  종합부동산세 are not modelled.
* art. 11 (1) 8: 취득세 on housing by price: ≤ 6억 1 %; 6-9억 (price × 2/3억 − 3) %; > 9억 3 %; art. 11 (1) 7 나: other 4 %.
  Multi-home rates (art. 13-2: 8 %, 12 %) and the 지방교육세/농특세 surcharges not modelled.

FT review (2026-11-21, third pass). **지방세특례제한법 art. 36-3 (1)** (law.go.kr, `kr/law/lawgo/지방세특례제한법_20260602.txt`;
the version saved is the one in force from 2026-06-02, amendment notes ending <2025. 12. 31.>; the 2025 version was not
saved, so the paragraph is taken as in force through 2025 (B)): a first home of at most 12억 bought
by a Korean national (not a minor) for own residence: "2. 제1호 외의 주택에 대해서는 산출세액이 200만원 이하인 경우에는 취득세를
면제하고, 산출세액이 200만원을 초과하는 경우에는 산출세액에서 200만원을 공제한다". The 1호 small-home tier (300만원: ≤ 60 m²
and ≤ 3억 / 6억 in the capital region; homes in population-decline areas) needs the floor area and location: listed.

Session 10 (2025 texts). **지방세법** as in force from 2025-01-01 (law.go.kr lsiSeq 268065, Law No. 20630,
`kr/law/lawgo/지방세법_20250101_268065.txt`): art. 111 (1) 3 as above; **art. 111-2 (1)**: a one-household-one-home
(시행령 art. 110-2) with 시가표준액 at most 9억: 0.05 % to 6,000만, 0.1 % to 1.5억, 0.2 % to 3억, 0.35 % above.
**지방세법 시행령** as in force on the 2025-06-01 assessment date (lsiSeq 271283, amended 2025-05-27,
`kr/law/lawgo/지방세법_시행령_20250527_271283.txt`): **art. 109 (1) 2**: housing 60 %, but for the 2025 liability a
one-household-one-home's ratio is 43 % (시가표준액 ≤ 3억), 44 % (to 6억), 45 % (above, also above 9억).
Modelled: a household entity with exactly one home is taken as one household with one home (other members' homes and
the art. 110-2 exceptions are not in the entity); companies and households with two or more homes take 60 % and art. 111
(1) 3. Not modelled: the base cap (art. 110 (3), 시행령 art. 109-2: needs the previous year's base), the art. 111-2 (3)
comparison with a locally adjusted rate, 지방교육세 on 재산세 (art. 151 (1) 6) and the 도시지역분 (art. 112).
Session 11: **지방교육세 on 재산세** (지방세법 version in force 2025-01-01, Law 20630, lsiSeq 268065, `kr/law/lawgo/
지방세법_20250101_268065.txt`): art. 151 (1) 6 "납부하여야 할 재산세액(제112조제1항제2호 및 같은 조 제2항에 따른 재산세액은
제외한다)의 100분의 20" (art. 151 (1) notes end 2021-12-28): 20 % of each 재산세 charge (`eduF`), booked under 4100 as the
재산세 itself (as the 자동차세 30 % sits with 5200). art. 151 (2): a local ordinance may vary the rate by up to 50 % (the
standard rate is used). The 도시지역분 (art. 112 (1) 2, 0.14 % of the base in urban zones designated by the council) stays
unmodelled (grade C): the entity has no location.
-/

namespace KrGlobal.Property
open TaxKernel TaxKernel.Global

/-- 지방세법 art. 111 (1) 3 (housing) on 시가표준액 × 60 % (시행령 art. 109 (1) 2). -/
def prop0 : PropertyTax :=
  { name := "재산세 (주택)", chargeId := some KrGlobal.ChargeIds.HousingPropertyTax, sched := (Schedule.ofList [(0, 10), (60000000, 15), (150000000, 25), (300000000, 40)]), ratioNum := 60, ratioDen := 100, exempt := 0, kinds := [.home] }

-- provenance: property (well-formedness of the parameter record)
theorem prop0_valid : TaxKernel.Global.PropertyTax.wf prop0 = true := by decide

/-- 지방세법 art. 111 (1) 2 다 (other buildings 0.25 %) on 시가표준액 × 70 % (시행령 art. 109 (1) 1). -/
def prop1 : PropertyTax :=
  { name := "재산세 (건축물 0.25 %)", sched := Schedule.flat 25, ratioNum := 70, ratioDen := 100, exempt := 0, kinds := [.realEstate] }

-- provenance: property (well-formedness of the parameter record)
theorem prop1_valid : TaxKernel.Global.PropertyTax.wf prop1 = true := by decide

/-- 지방세법 제111조 제1항 제1호 가목 (종합합산과세대상 토지: 5,000만원 이하 0.2 %, 1억원 이하 0.3 %, 초과 0.5 %;
2025 lsiSeq 268065, 2026 lsiSeq 282559) on 시가표준액 × 70 % (시행령 제109조 제1항 제1호, 2025 lsiSeq 271283, 2026 lsiSeq 290815). -/
def propLand : PropertyTax :=
  { name := "재산세 (토지, 종합합산)", sched := Schedule.ofList [(0, 20), (50000000, 30), (100000000, 50)], ratioNum := 70, ratioDen := 100, exempt := 0, kinds := [.land] }

-- provenance: property (well-formedness of the parameter record)
theorem propLand_valid : TaxKernel.Global.PropertyTax.wf propLand = true := by decide

/-- 지방세법 제111조 제1항 제1호 다목 1) (분리과세대상 전·답·과수원·목장용지·임야: 과세표준의 1천분의 0.7 = 0.07 %;
2025 lsiSeq 268065 sha256 88736ea3, 2026 지방세법_20260701 sha256 bfb8f494) on 시가표준액 × 70 % (시행령 제109조 제1항 제1호). -/
def propAgriLand : PropertyTax :=
  { name := "재산세 (농지 등 분리과세 0.07 %)", sched := Schedule.flat 7, ratioNum := 70, ratioDen := 100, exempt := 0, kinds := [.land] }

-- provenance: property (well-formedness of the parameter record)
theorem propAgriLand_valid : TaxKernel.Global.PropertyTax.wf propAgriLand = true := by decide

/-- 지방세법 시행령 art. 109 (1) 2 단서 (2025-05-27 lsiSeq 271283 & 2026-05-29 lsiSeq 290815): a one-household-one-home's ratio. -/
def oneHomeRatio (v : Int) : Int := if v ≤ 300000000 then 43 else if v ≤ 600000000 then 44 else 45

/-- 지방세법 art. 111-2 (1): the one-household-one-home rates (시가표준액 ≤ 9억). -/
def oneHomeSched : Schedule := Schedule.ofList [(0, 5), (60000000, 10), (150000000, 20), (300000000, 35)]

-- provenance: property (well-formedness of the parameter record)
theorem oneHomeSched_valid : TaxKernel.Schedule.wf oneHomeSched = true := by decide

def oneHomeTax (v : Int) : PropertyTax :=
  { name := "재산세 (주택, 1세대 1주택)", chargeId := some KrGlobal.ChargeIds.HousingPropertyTax, sched := (if v ≤ 900000000 then oneHomeSched else prop0.sched),
    ratioNum := oneHomeRatio v, ratioDen := 100, exempt := 0, kinds := [.home] }

/-- A household entity holding exactly one home is taken as one household with one home. -/
def oneHomeValue (g : CanonGlobal) : Option Int :=
  match g.entity, g.assets.filter (·.kind == .home) with
  | .household, [a] => some a.statutoryValue
  | _, _ => none

def assetRecords (g : CanonGlobal) : List (Asset × Lean.Json) :=
  let rawAssets := (TaxKernel.K.«assets».arr g.raw).toList
  g.assets.zipIdx.map fun (a, i) => (a, rawAssets.getD i Lean.Json.null)

def hasExplicitLand (a : Asset) (j : Lean.Json) : Bool :=
  a.kind == .land && KrGlobal.KrPlace.ofText a.region != KrGlobal.KrPlace.unstated && TaxKernel.K.«krLandAggregate».bool j

def hasExplicitUrban (a : Asset) (j : Lean.Json) : Bool :=
  a.kind.isRealEstate && KrGlobal.KrPlace.ofText a.region != KrGlobal.KrPlace.unstated && TaxKernel.K.«krUrbanTaxable».bool j
    && 0 < TaxKernel.K.«krUrbanRateBp».int j && TaxKernel.K.«krUrbanRateBp».int j ≤ 23

def hasExplicitFire (a : Asset) (j : Lean.Json) : Bool :=
  KrGlobal.KrPlace.ofText a.region != KrGlobal.KrPlace.unstated && TaxKernel.K.«krFireTaxable».bool j
    && [1, 2, 3].contains (TaxKernel.K.«krFireMultiplier».int j)

def propF : Family :=
  { name := "4100 recurrent taxes on immovable property", covers := [.propertyRecurrent],
    run := fun _ g _ =>
      let defaultLandRecs := (assetRecords g).filter fun (a, j) => !hasExplicitLand a j
      let agriLandAssets := (defaultLandRecs.filter fun (a, j) => a.kind == .land && TaxKernel.K.«usePurpose».str j == "agricultural").map Prod.fst
      let genLandAssets := (defaultLandRecs.filter fun (a, j) => !(a.kind == .land && TaxKernel.K.«usePurpose».str j == "agricultural")).map Prod.fst
      (match oneHomeValue g with
       | some v => (oneHomeTax v).charges g.assets
           (if v ≤ 900000000 then "지방세법 art. 111-2 (1) (1세대 1주택, 시가표준액 9억 이하); 시행령 art. 109 (1) 2 단서 (2025/2026: 43 / 44 / 45 %)"
            else "지방세법 art. 111 (1) 3; 시행령 art. 109 (1) 2 단서 (2025/2026 one-home ratio 45 %)") (level := .local)
       | none => prop0.charges g.assets "지방세법 art. 111 (1) 3; 시행령 art. 109 (1) 2 (60 %)" (level := .local))
      ++ prop1.charges g.assets "지방세법 art. 111 (1) 2 다; 시행령 art. 109 (1) 1 (70 %)" (level := .local)
      ++ propAgriLand.charges agriLandAssets "지방세법 제111조 제1항 제1호 다목 1) (분리과세 농지 등 0.07 %); 시행령 제109조 제1항 제1호 (70 %)" (level := .local)
      ++ propLand.charges genLandAssets "지방세법 제111조 제1항 제1호 가목 (토지 종합합산); 시행령 제109조 제1항 제1호 (70 %)" (level := .local) }

/-- 지방세법 제11조 제1항 제8호 가·나·다목 (2025 lsiSeq 268065, 2026 지방세법_20260701):
6억 이하 1천분의 10 (100 bp); 9억 초과 1천분의 30 (300 bp); 6억 초과 9억 이하: (취득당시가액 × 2 / 3억원 − 3) × 1/100,
"소수점이하 다섯째자리에서 반올림하여 소수점 넷째자리까지 계산한다" (half-up at 5th decimal place to 0.0001 = 1 bp). -/
def homeRateBp (p : Int) : Int := if p ≤ 600000000 then 100 else if p > 900000000 then 300 else (p + 750000) / 1500000 - 300
-- 지방세법 제11조 제1항 제7호 가목(농지 1천분의 30 = 300bp)·나목(농지 외 1천분의 40 = 400bp), 제8호(주택 1~3%); 2025 & 2026 동일
def acqTaxWith (p : Purchase) (usePurpose : String := "") : Int :=
  let v := max p.price p.assessed
  if p.kind == .home then divR .down (homeRateBp v * v) BP
  else if usePurpose == "agricultural" then divR .down (300 * v) BP
  else divR .down (400 * v) BP
def acqTax (p : Purchase) : Int := acqTaxWith p ""
/-- 지방세특례제한법 제36조의3 제1항 제1호 (300만원) and 제2호 (200만원): "산출세액이 300만원 이하인 경우에는 취득세를 면제하고,
산출세액이 300만원을 초과하는 경우에는 산출세액에서 300만원을 공제한다" / "... 200만원 ...". Same words in the text in force
from 2025-01-01 (법률 제20632호, `law/lawgo/지방세특례제한법_20250101_268023.txt`) and in that of 2026-06-02
(`law/lawgo/지방세특례제한법_20260602.txt`). -/
def firstHomeCreditOf (tier1 : Bool) : Int := if tier1 then 3000000 else 2000000

/-- 제1호 가목-다목: "전용면적이 60제곱미터 이하이고 취득당시가액이 3억원(수도권은 6억원으로 한다) 이하인". -/
def firstHomeSmallAreaM2 : Int := 60
def firstHomeSmallCap (metropolitan : Bool) : Int := if metropolitan then 600000000 else 300000000

/-- 제1호 가목-다목 (2025 and 2026): a first home is in the 300만원 tier when the purchase states `homeKind`
`nonApartmentMultiUnit` (가: 공동주택, 아파트 제외: 연립·다세대), `urbanLivingHome` (나: 「주택법」 제2조제20호 도시형 생활주택) or
`multiHouseholdUnit` (다: a 다가구주택 unit recorded by 호수), an exclusive area (`exclusiveAreaM2`, else `areaM2` / `area`, as
the 농어촌특별세 line reads it) of at most 60 m2, and a value (취득당시가액) of at most 3억원, or 6억원 when `metropolitan`
(수도권). 라목 (2026 only: "인구감소지역에 소재하는 주택") has no declared input key and is not applied (listed in
`unsupported`). An unstated kind or area keeps 제2호 (200만원). -/
def firstHomeTier1 (j : Lean.Json) (p : Purchase) : Bool :=
  let area : Int := if TaxKernel.K.«exclusiveAreaM2».hasEntry j then TaxKernel.K.«exclusiveAreaM2».int j 0
    else if TaxKernel.K.«areaM2».hasEntry j then TaxKernel.K.«areaM2».int j 0 else TaxKernel.K.«area».int j 0
  ["nonApartmentMultiUnit", "urbanLivingHome", "multiHouseholdUnit"].contains (TaxKernel.K.«homeKind».str j)
    && 0 < area && area ≤ firstHomeSmallAreaM2
    && max p.price p.assessed ≤ firstHomeSmallCap (TaxKernel.K.«metropolitan».bool j)

/-- 지방세특례제한법 art. 36-3 (1) 2 (2025 lsiSeq 268023): "산출세액이 200만원 이하인 경우에는 취득세를 면제하고 ... 200만원을 공제한다."
2025 para. 1 requires no prior home ownership, paid acquisition and an adult acquirer; current tax residence is not an acquisition-time condition.
2026 eligibility was amended (lsiSeq 286607); the 2025 residence correction is confined to that year. -/
def firstHomeRelief (p : Purchase) (t : Int) (year : Nat) (j : Lean.Json := Lean.Json.null) : Int :=
  if p.kind == .home && p.firstHome && (year == 2025 || !p.nonResident) && max p.price p.assessed ≤ 1200000000 then
    max 0 (t - firstHomeCreditOf (firstHomeTier1 j p)) else t
def acqF : Family :=
  { name := "4400 취득세", id := some KrGlobal.FamilyIds.fam4400, covers := [.transactions],
    run := fun _ g _ =>
      let rps := (TaxKernel.K.«purchases».arr g.raw).toList
      g.purchases.zipIdx.map fun (p, i) =>
        let rj := rps.getD i Lean.Json.null
        let up := TaxKernel.K.«usePurpose».str rj
        -- 지방세특례제한법 제183조 제1항 (2025/2026): 감면 신청 또는 직권 감면.
        -- Explicit false states neither application nor authority grant; an unstated fact retains the ordinary first-home calculation.
        let reliefApplied := (rj.getObjVal? TaxKernel.K.«krFirstHomeReliefApplied».name >>= Lean.Json.getBool?).toOption.getD true
        charge .transactions "취득세" (max p.price p.assessed) id (fun _ => if reliefApplied then firstHomeRelief p (acqTaxWith p up) g.year rj else acqTaxWith p up) (event := s!"purchase {i + 1}") (level := .local) (statute := "지방세법 art. 11 (1) 7 가(농지 3%)·나(외 4%)·8(주택); 지방세특례제한법 art. 36-3 (1) 1 가-다 (first small non-apartment home: less 300만원) / 2 (other first home: less 200만원)") }

/-- 지방세법 제151조 제1항 제6호: 지방교육세 = 20 % of the 재산세 due (제112조 제1항 제2호 도시지역분 제외);
one charge per propF 재산세 charge, same event. -/
def eduF : Family :=
  { name := "4100 지방교육세 (재산세분)", covers := [.propertyRecurrent],
    run := fun y g acc => (propF.run y g acc).map fun c =>
      charge .propertyRecurrent "지방교육세 (재산세분, 20 %)" c.due id (fun b => divR .down (2000 * b) BP) (event := c.event) (level := .local)
        (statute := "지방세법 art. 151 (1) 6 (2025 lsiSeq 268065, 2026 lsiSeq 282559): 20 % of the 재산세 due (도시지역분 excluded); art. 151 (2) local variation not applied") }

/-- Tax base under 지방세법 제110조 and 시행령 제109조 for 도시지역분 (제112조 제1항 제2호). -/
def urbanBase (g : CanonGlobal) (a : Asset) : Int :=
  if a.kind == .home then
    match oneHomeValue g with
    | some v => (oneHomeTax v).base a
    | none => prop0.base a
  else if a.kind == .realEstate then prop1.base a
  else if a.kind == .land then propLand.base a
  else 0

/-- 지방세법 제112조 제1항 제2호 (2025 lsiSeq 268065, 2026 lsiSeq 282559): 재산세 도시지역분 = 과세표준의 1천분의 1.4 (0.14 %);
excluded from 지방교육세 base under 제151조 제1항 제6호. Skipped when explicit PropertyInputs urban override is supplied. -/
def urbanF : Family :=
  { name := "4100 재산세 도시지역분", covers := [.propertyRecurrent],
    run := fun _ g _ =>
      ((assetRecords g).zipIdx.filter fun ((a, j), _) => a.kind.isRealEstate && !hasExplicitUrban a j && 0 < urbanBase g a).map fun ((a, _), i) =>
        charge .propertyRecurrent "재산세 도시지역분 (0.14 %)" (urbanBase g a) id (fun b => divR .down (14 * b) BP)
          (event := s!"asset {i + 1}") (level := .local)
          (statute := "지방세법 제112조 제1항 제2호 (과세표준의 1천분의 1.4; 2025 lsiSeq 268065, 2026 lsiSeq 282559); 시행령 제109조; excluded from 제151조 제1항 제6호 지방교육세 base") }

/-- 지방세법 제146조 제3항 제1호 (2025 lsiSeq 268065, 2026 lsiSeq 282559): 소방분 지역자원시설세 표준세율
(600만원 이하 0.04 %, 1,300만원 이하 0.05 %, 2,600만원 이하 0.06 %, 3,900만원 이하 0.08 %, 6,400만원 이하 0.10 %, 초과 0.12 %). -/
def fireSched : Schedule :=
  Schedule.ofList [(0, 4), (6000000, 5), (13000000, 6), (26000000, 8), (39000000, 10), (64000000, 12)]

-- provenance: property (well-formedness of the parameter record)
theorem fireSched_valid : TaxKernel.Schedule.wf fireSched = true := by decide

/-- 지방세법 제146조 제3항 제1호·제4항 (2025 lsiSeq 268065, 2026 lsiSeq 282559): 소방분 지역자원시설세 on non-housing buildings (`.realEstate`, base = 시가표준액 × 70 %);
housing building-only portion requires `krFireBuildingAssessed` in PropertyInputs (제146조 제4항 단서). -/
def fireF : Family :=
  { name := "4100 지역자원시설세 (소방분)", covers := [.propertyRecurrent],
    run := fun _ g _ =>
      ((assetRecords g).zipIdx.filter fun ((a, j), _) => a.kind == .realEstate && !hasExplicitFire a j && 0 < prop1.base a).map fun ((a, _), i) =>
        charge .propertyRecurrent "지역자원시설세 (소방분)" (prop1.base a) id (fun b => fireSched.tax {} b)
          (event := s!"asset {i + 1}") (level := .local)
          (statute := "지방세법 제146조 제3항 제1호·제4항 (건축물 과세표준에 0.04~0.12 % 표준세율; 2025 lsiSeq 268065, 2026 lsiSeq 282559); 시행령 제109조 제1항 제1호 (70 %)") }

def families : List Family := [propF, acqF, eduF, urbanF, fireF]

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  (if g.assets.any (fun a => a.kind == .home && a.statutoryValue > 900000000) then ["종합부동산세 (above 9억; 12억 for one home) not modelled"] else [])
  ++ (if g.purchases.any (fun p => p.additionalHome) then ["multi-home acquisition rates (art. 13-2) and surcharges not modelled"] else [])
  ++ (if g.purchases.any (fun p => p.firstHome) then ["first home (지방세특례제한법 arts. 36-3, 183(1)): the 200만원 relief requires application or authority grant and qualifying eligibility (adult buyer, never owning a home; Korean citizenship and intended own residence for 2026); the 300만원 tier (1호 가-다) applies only when the purchase states homeKind, exclusiveAreaM2 and metropolitan; 1호 라목 (2026: homes in an 인구감소지역) has no input key: not applied"] else [])
  ++ (if (oneHomeValue g).isSome then ["재산세: the household's only home is taken as a 1세대 1주택 (시행령 art. 110-2; homes of household members outside the entity unknown); the base cap (art. 110 (3)) and the art. 111-2 (3) local-rate comparison not applied"] else [])
  ++ (if g.assets.any (fun a => a.kind == .home || a.kind == .realEstate || a.kind == .land) then ["도시지역분 (지방세법 art. 112 (1) 2: standard 0.14 % applied assuming urban zone; local ordinance rate up to 0.23 % (2) and non-urban exclusion require municipal inputs); 지방교육세 on 재산세 (art. 151 (1) 6) at standard 20 %"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard prop0.amount { kind := .home, value := 500000000 } == 570000
#guard homeRateBp 750000000 == 200
#guard homeRateBp 600749999 == 100
#guard homeRateBp 600750000 == 101
#guard homeRateBp 689976550 == 160
#guard acqTax { kind := .home, price := 659541555 } == 9233581
#guard acqTax { kind := .home, price := 500000000 } == 5000000
#guard firstHomeRelief { kind := .home, price := 500000000, firstHome := true } 5000000 2025 == 3000000
#guard firstHomeRelief { kind := .home, price := 150000000, firstHome := true } 1500000 2025 == 0
#guard firstHomeRelief { kind := .home, price := 1300000000, firstHome := true } 39000000 2025 == 39000000
-- provenance: regression (expected values computed by hand from art. 36-3 (1) 1 and 2; not read from the model)
-- 5억 도시형 생활주택 of 59 m2: 300만원 off in 수도권 (cap 6억), 200만원 off elsewhere (cap 3억); an apartment: 200만원
#guard firstHomeRelief { kind := .home, price := 500000000, firstHome := true } 5000000 2026
  (Lean.Json.mkObj [("homeKind", "urbanLivingHome"), ("exclusiveAreaM2", (59 : Int)), ("metropolitan", true)]) == 2000000
#guard firstHomeRelief { kind := .home, price := 500000000, firstHome := true } 5000000 2026
  (Lean.Json.mkObj [("homeKind", "urbanLivingHome"), ("exclusiveAreaM2", (59 : Int))]) == 3000000
#guard firstHomeRelief { kind := .home, price := 250000000, firstHome := true } 2500000 2025
  (Lean.Json.mkObj [("homeKind", "nonApartmentMultiUnit"), ("exclusiveAreaM2", (60 : Int))]) == 0
#guard firstHomeRelief { kind := .home, price := 500000000, firstHome := true } 5000000 2026
  (Lean.Json.mkObj [("homeKind", "apartment"), ("exclusiveAreaM2", (59 : Int)), ("metropolitan", true)]) == 3000000
#guard firstHomeRelief { kind := .home, price := 500000000, firstHome := true } 5000000 2026
  (Lean.Json.mkObj [("homeKind", "urbanLivingHome"), ("exclusiveAreaM2", (61 : Int)), ("metropolitan", true)]) == 3000000
-- one home, 시가표준액 5억: base 44 % = 2.2억; 120,000 + 7천만 x 0.2 % = 260,000
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (oneHomeTax 500000000).amount { kind := .home, value := 500000000 } == 260000
-- one home 2억: 43 % = 8,600만; 30,000 + 2,600만 x 0.1 % = 56,000
#guard (oneHomeTax 200000000).amount { kind := .home, value := 200000000 } == 56000
-- one home 12억 (above 9억): 45 % = 5.4억; standard rates 570,000 + 2.4억 x 0.4 % = 1,530,000
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (oneHomeTax 1200000000).amount { kind := .home, value := 1200000000 } == 1530000
#guard (propF.run [] { id := "t", household := { id := "t" }, assets := [{ kind := .home, value := 500000000 }, { kind := .home, value := 500000000 }] } []).map (·.due) == [570000, 570000]
#guard (eduF.run [] { id := "t", household := { id := "t" }, assets := [{ kind := .home, value := 500000000 }] } []).map (·.due) == [52000]
-- land 1억: base 70 % = 7천만; 100,000 + 2천만 x 0.3 % = 160,000
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard propLand.amount { kind := .land, value := 100000000 } == 160000
-- urban tax on one home 5억: base 2.2억 x 0.14 % = 308,000
#guard (urbanF.run [] { id := "t", household := { id := "t" }, assets := [{ kind := .home, value := 500000000 }] } []).map (·.due) == [308000]
-- fire tax on building 1억: base 7천만 -> 2,400 + 3,500 + 7,800 + 10,400 + 25,000 + 7,200 = 56,300
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (fireF.run [] { id := "t", household := { id := "t" }, assets := [{ kind := .realEstate, value := 100000000 }] } []).map (·.due) == [56300]

end KrGlobal.Property

-- B6 statute tests: begin (won; expected values from the anchored caps (KrGlobal/Anchors.lean) and 지방세특례제한법 제36조의3; not the model's output)
/- 지방세특례제한법 제36조의3 제1항 제1호 가목-다목: the 300만원 tier for a first home of 60 m2 or less (exclusive area) worth at most
   3억원, or 6억원 in the capital region: capital region 6억원 yes, 6억원 + 1 no; elsewhere 3억원 yes, 3억원 + 1 no; 61 m2 no. -/
-- provenance: statute (지방세특례제한법 제36조의3 제1항 제1호, via anchor anchor_KrGlobal_Property_firstHomeSmallCap)
#guard KrGlobal.Property.firstHomeTier1 (Lean.Json.mkObj [("homeKind", "nonApartmentMultiUnit"), ("exclusiveAreaM2", 59), ("metropolitan", true)]) { kind := .home, price := 600000000 } == true
#guard KrGlobal.Property.firstHomeTier1 (Lean.Json.mkObj [("homeKind", "nonApartmentMultiUnit"), ("exclusiveAreaM2", 59), ("metropolitan", true)]) { kind := .home, price := 600000001 } == false
#guard KrGlobal.Property.firstHomeTier1 (Lean.Json.mkObj [("homeKind", "nonApartmentMultiUnit"), ("exclusiveAreaM2", 59)]) { kind := .home, price := 300000000 } == true
#guard KrGlobal.Property.firstHomeTier1 (Lean.Json.mkObj [("homeKind", "nonApartmentMultiUnit"), ("exclusiveAreaM2", 59)]) { kind := .home, price := 300000001 } == false
#guard KrGlobal.Property.firstHomeTier1 (Lean.Json.mkObj [("homeKind", "nonApartmentMultiUnit"), ("exclusiveAreaM2", 61)]) { kind := .home, price := 300000000 } == false
-- B6 statute tests: end
