import CnGlobal.Pit

/-!
# China 2025 (Beijing): deed tax and house property tax (4400, 4100)
* 契税法 (2020) art. 3: 3-5 %, set by the province (Beijing 3 %); 财政部 税务总局 住房城乡建设部公告2024年第16号: an
  individual's only home ≤ 140 m² 1 %, larger 1.5 % (second home: 1 %/2 %): 2025 qualifying homes use explicit documented family-home count and floor area; otherwise no reduced-rate charge.
* 房产税暂行条例 (1986, amended 2011) arts. 3-5: 1.2 % of the original value less 10-30 % (Beijing 30 %); owner-occupied
  homes of individuals exempt (art. 5 (4)): non-home real estate only.
-/

namespace CnGlobal.Property
open TaxKernel TaxKernel.Global

def prop0 : PropertyTax :=
  { name := "房产税 (1.2 % of 70 % of value)", sched := Schedule.flat 120, ratioNum := 70, ratioDen := 100, exempt := 0, kinds := [.realEstate] }

/-!
China municipal housing pilot support (2025 and 2026).
Shanghai: 2011 measure 沪府发〔2011〕3号 numbered clauses 二 and 四至六; continued by 2024 notice 沪府〔2024〕72号.
Operative words: “房产税暂按应税住房市场交易价格的70%计算缴纳”; rate “暂定为0.6%” and where unit price is
“低于本市上年度新建商品住房平均销售价格2倍（含2倍）”, “税率暂减为0.4%”; local resident family area
“人均不超过60平方米（即免税住房面积，含60平方米）”.
Chongqing: 渝府令〔2024〕367号, consolidated pilot measures arts. 1–8.
Operative words: “房产税暂按房产交易价的70%计算缴纳”; “应税住房税率为0.5%”; annual amount =
“应税建筑面积×建筑面积交易单价×70%×税率”; applicable deduction is “180平方米”.
The city-specific classification and eligibility facts remain explicit inputs where current held sources do not establish
them; the calculation uses the facts only for CN-SH and CN-CQ9 property assets. -/

def cityPropertyBase (value area taxableArea : Int) : Int :=
  if area ≤ 0 || taxableArea ≤ 0 then 0
  else divR .down (pos value * taxableArea * 70) (area * 100)

def cityPropertyDue (base rateBp months : Int) : Int :=
  if rateBp ≤ 0 || months ≤ 0 then 0
  else
    let annual := divR .down (pos base * rateBp) 10000
    divR .down (annual * min 12 months) 12

def jsonHasField (j : Lean.Json) (key : String) : Bool :=
  match j.getObjVal? key with
  | .ok _ => true
  | .error _ => false

def shanghaiFactsComplete (j : Lean.Json) : Bool :=
  ["cnPropertyPilot", "cnShanghaiTaxableScope", "cnShanghaiFullRelief", "cnShanghaiLocalFamily",
   "cnShanghaiFamilyMembers", "cnShanghaiPriorAreaM2", "cnPropertyAreaM2", "cnShanghaiRateBp",
   "cnPropertyTaxMonths"].all (jsonHasField j)

def shanghaiTaxableArea (j : Lean.Json) : Int :=
  let area := pos (intField j "cnPropertyAreaM2")
  if !boolField j "cnShanghaiTaxableScope" || boolField j "cnShanghaiFullRelief" then 0
  else if boolField j "cnShanghaiLocalFamily" then
    let members := intField j "cnShanghaiFamilyMembers"
    let priorArea := intField j "cnShanghaiPriorAreaM2"
    if members ≤ 0 then 0 else
      let remainingAllowance := max 0 (60 * members - priorArea)
      min area (max 0 (area - remainingAllowance))
  else area

def shanghaiPilotCharges (g : CanonGlobal) : List Charge :=
  if !(g.year == 2025 || g.year == 2026) then [] else
  (g.assets.zipIdx.filter fun (a, _) => a.kind == .home && a.region == "CN-SH").map fun (a, i) =>
    let j := (arrField g.raw "assets").getD i Lean.Json.null
    let area := intField j "cnPropertyAreaM2"
    let taxableArea := shanghaiTaxableArea j
    let rateBp := intField j "cnShanghaiRateBp"
    let months := intField j "cnPropertyTaxMonths" 12
    let taxableBase := cityPropertyBase a.value area taxableArea
    let due := if rateBp == 40 || rateBp == 60 then cityPropertyDue taxableBase rateBp months else 0
    flatCharge .propertyRecurrent "上海市个人住房房产税试点" due
      (event := s!"asset {i + 1}") (level := .local)
      (statute := "沪府发〔2011〕3号 numbered clauses 二, 四至六; 沪府〔2024〕72号 continued measure; scope/relief/rate class are explicit inputs")
      (base := taxableBase)

def chongqingFactsComplete (j : Lean.Json) : Bool :=
  ["cnPropertyPilot", "cnChongqingCategory", "cnChongqingFullRelief", "cnChongqingExemptionAvailable",
   "cnPropertyAreaM2", "cnPropertyTaxMonths"].all (jsonHasField j)

def chongqingTaxableArea (j : Lean.Json) : Int :=
  let category := strField j "cnChongqingCategory"
  let area := pos (intField j "cnPropertyAreaM2")
  let inScope := category == "villa_existing" || category == "villa_new" ||
    category == "high_end_new" || category == "three_none_second"
  if !inScope || boolField j "cnChongqingFullRelief" then 0
  else
    let areaReliefCategory := category == "villa_existing" || category == "villa_new" || category == "high_end_new"
    let deduction := if areaReliefCategory && boolField j "cnChongqingExemptionAvailable" then 180 else 0
    max 0 (area - deduction)

def chongqingPilotCharges (g : CanonGlobal) : List Charge :=
  if !(g.year == 2025 || g.year == 2026) then [] else
  (g.assets.zipIdx.filter fun (a, _) => a.kind == .home && a.region == "CN-CQ9").map fun (a, i) =>
    let j := (arrField g.raw "assets").getD i Lean.Json.null
    let area := intField j "cnPropertyAreaM2"
    let taxableArea := chongqingTaxableArea j
    let months := intField j "cnPropertyTaxMonths" 12
    let taxableBase := cityPropertyBase a.value area taxableArea
    let due := cityPropertyDue taxableBase 50 months
    flatCharge .propertyRecurrent "重庆市个人住房房产税试点" due
      (event := s!"asset {i + 1}") (level := .local)
      (statute := "渝府令〔2024〕367号 consolidated pilot measures arts. 1–8; district/category/relief/allowance availability are explicit inputs")
      (base := taxableBase)

def famShanghaiPilot : Family :=
  { name := "4100 Shanghai personal housing property tax pilot",
    covers := [.propertyRecurrent],
    run := fun _ g _ => shanghaiPilotCharges g }

def famChongqingPilot : Family :=
  { name := "4100 Chongqing personal housing property tax pilot",
    covers := [.propertyRecurrent],
    run := fun _ g _ => chongqingPilotCharges g }

def cityPilotInputWarnings (g : CanonGlobal) : List String :=
  (if g.assets.zipIdx.any fun (a, i) =>
      a.region == "CN-SH" && !shanghaiFactsComplete ((arrField g.raw "assets").getD i Lean.Json.null) then
      ["4100 Shanghai pilot: missing explicit scope, relief, area, family-area, rate-band or month facts; no amount computed"]
   else []) ++
  (if g.assets.zipIdx.any fun (a, i) =>
      let j := (arrField g.raw "assets").getD i Lean.Json.null
      a.region == "CN-SH" && shanghaiFactsComplete j &&
        !(intField j "cnShanghaiRateBp" == 40 || intField j "cnShanghaiRateBp" == 60) then
      ["4100 Shanghai pilot: rate-band input must be 40 or 60 basis points; no amount computed"]
   else []) ++
  (if g.assets.zipIdx.any fun (a, i) =>
      a.region == "CN-CQ9" && !chongqingFactsComplete ((arrField g.raw "assets").getD i Lean.Json.null) then
      ["4100 Chongqing pilot: missing explicit district, category, relief, area, allowance-state or month facts; no amount computed"]
   else [])
#guard cityPropertyBase 1000000 100 20 == 140000
#guard cityPropertyDue 140000 40 12 == 560

def fam0 : Family :=
  { name := "4100 recurrent taxes on immovable property", covers := [.propertyRecurrent],
    run := fun _ g _ => 
      prop0.charges g.assets "房产税暂行条例 arts. 3-4 (Beijing deduction 30 %)" (level := .local) }

def duty0 : TransferDuty :=
  { name := "契税 (home, 1 %)", sched := Schedule.flat 100, kinds := [.home] }

def duty1 : TransferDuty :=
  { name := "契税 (Beijing 3 %)", sched := Schedule.flat 300, kinds := [.realEstate, .land] }

/-- Finance Ministry/STA/Housing Ministry2024No16I(1)-(3),III, effective2024-12-01:
https://szs.mof.gov.cn/zhengcefabu/202411/t20241113_3947450.htm
The current official notice, fetched 2026-11-26, states III: 本公告自2024年12月1日起执行, with no expiry; I(1)-(2) reads 140平方米及以下 1%, above 140 first home 1.5%, second home 2%. Applies in 2025 and 2026.
deedFamilyExistingHomes is the documented count for purchaser, spouse and minor children
before purchase. A buyer-only firstHome flag does not establish this statutory family fact.
areaM2 is the positive floor area. Other home counts require a read applicable local standard
rate, which is outside this reduced-rate implementation. The supplied price is the taxable
consideration; VAT/base derivation and other exemptions require further facts. -/
def homeDeedRate25 (raw : Lean.Json) : Int :=
  let n := intField raw "deedFamilyExistingHomes" (-1)
  let area := intField raw "areaM2" (-1)
  -- f35 (2026-11-26): the reduced rates are reliefs from 契税法 第三条 (税率为百分之三至百分之五; Beijing 3 %, `duty1`).
  -- A purchase that does not establish them (family count missing, or a third or later home) pays the standard
  -- rate: it returned 0, so the home paid no deed tax at all. With count 0 or 1 and no floor area the higher of the
  -- two reduced rates applies (the 1 % rate needs 140 平方米及以下).
  if n == 0 then (if 0 < area && area ≤ 140 then 100 else 150) else
  if n == 1 then (if 0 < area && area ≤ 140 then 100 else 200) else 300

def homeDeedCharges25 (g : CanonGlobal) : List Charge :=
  (g.purchases.zipIdx.filter fun (p, i) => p.kind == .home &&
    decide (0 < homeDeedRate25 ((arrField g.raw "purchases").getD i Lean.Json.null))).map fun (p, i) =>
    let raw := (arrField g.raw "purchases").getD i Lean.Json.null
    charge .transactions (if homeDeedRate25 raw == 300 then "契税 (home, Beijing 3 %)" else "契税 (qualifying residential purchase)") (pos p.price) id
      (fun v => divR .down (v * homeDeedRate25 raw) BP)
      (event := s!"purchase {i+1}") (level := .state)
      (statute := if homeDeedRate25 raw == 300 then "契税法 art. 3; 北京市契税适用税率 3 % (the reduced rates of 公告2024年第16号 need the family's home count 0 or 1: not established on the line)" else "财政部 税务总局 住房城乡建设部公告2024年第16号 I(1)-(3),III; supplied qualifying family-home count/floor area")

def fam1 : Family :=
  { name := "4400 transfer duties on property", covers := [.transactions],
    run := fun _ g _ => 
      (if g.year == 2025 || g.year == 2026 then homeDeedCharges25 g else
        duty0.charges g.purchases "契税法 art. 3; 公告2024年第16号" (level := .state))
      ++ duty1.charges g.purchases "契税法 art. 3; 北京市契税适用税率 3 %" (level := .state) }

def families : List Family := [fam0, famShanghaiPilot, famChongqingPilot, fam1]

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  (if g.year == 2025 || g.year == 2026 then
    (if g.purchases.zipIdx.any (fun (p, i) => p.kind == .home &&
      homeDeedRate25 ((arrField g.raw "purchases").getD i Lean.Json.null) == 0) then
      ["2025/2026 residential deed tax: documented deedFamilyExistingHomes0/1 and positive areaM2 are required for reduced rates; other/missing counts need a read local standard rate, no home charge computed"] else [])
    ++ (if g.purchases.zipIdx.any (fun (p, i) => p.kind == .home &&
      homeDeedRate25 ((arrField g.raw "purchases").getD i Lean.Json.null) == 300) then
      ["4400 契税: a home whose deedFamilyExistingHomes is missing or over 1 is charged the standard rate of Beijing (3 %); other provinces' rates (3-5 %) are not modelled"] else [])
   else (if g.purchases.any (fun p => p.kind == .home) then ["home deed tax by floor area (> 140 m² 1.5 %/2 %) not modelled"] else []))
  ++ (if g.disposals.any (fun d => d.kind.isRealEstate) then ["土地增值税 (30-60 %), 城镇土地使用税 and seller stamp duty not modelled"] else [])
  ++ cityPilotInputWarnings g

#guard duty0.amount { kind := .home, price := 3000000 } == 30000
#guard prop0.amount { kind := .realEstate, value := 1000000 } == 8400

end CnGlobal.Property
