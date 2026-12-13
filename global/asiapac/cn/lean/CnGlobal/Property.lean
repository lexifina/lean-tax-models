import CnGlobal.Place
import CnGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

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

-- provenance: property (well-formedness of the parameter record)
theorem prop0_valid : TaxKernel.Global.PropertyTax.wf prop0 = true := by decide

/-- Property situs selects the local rule: 房产税暂行条例 arts3/9;
契税法 arts3/14. Beijing 京政发〔2016〕24号 I supplies30%value deduction,
and the Beijing2021NPCStandingCommittee decision I supplies3%deed tax.
Both are current in2025/2026. An explicitly different place is uncomputed,
not assigned Beijing's tariff. The preexisting empty-place convention remains.
Official source URLs/quotes/hashes: owners/CN/PROPERTY_REGION_REVIEW.md. -/
def propertyPlace (g : CanonGlobal) (specific : String) : String :=
  if specific != "" then specific else TaxKernel.K.«region».str g.raw

def beijingPropertyPlace (g : CanonGlobal) (specific : String) : Bool :=
  let place := propertyPlace g specific
  place == "" || place == "CN-BJ"

/-- 公告2023年第12号 II: "自2023年1月1日至2027年12月31日" and
"对增值税小规模纳税人…减半征收…房产税"; IV permits stacking with
other established preferences. Existing valid VAT status covers the represented
property period; no status inferred from sales or a current CIT calculation.
Sources and remaining qualification routes: owners/CN/PROPERTY_SMALL_SCALE_REVIEW.md. -/
def propertySmallScale (g : CanonGlobal) : Bool :=
  (g.year == 2025 || g.year == 2026) && g.entity == .company &&
    TaxKernel.K.«vatSmallScale».bool (g.raw.getObjValD TaxKernel.K.«company».name)

def propertyPeriodDue (g : CanonGlobal) (ordinary : Int) : Int :=
  if propertySmallScale g then divR .down ordinary 2 else ordinary

def propertyPeriodCitation (g : CanonGlobal) (ordinary : String) : String :=
  ordinary ++ (if propertySmallScale g then
    "; 财政部 税务总局公告2023年第12号 II, IV: valid VAT small-scale status for this property period, property tax reduced by half, 2023-01-01 to 2027-12-31"
    else "")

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
   "cnShanghaiFamilyMembers", "cnShanghaiPriorAreaM2", "cnPropertyAreaM2",
   "cnPropertyTaxMonths"].all (jsonHasField j)

/-- Shanghai measure (沪府发〔2011〕3号) clause V: "适用税率暂定为0.6%";
the qualified price class is "税率暂减为0.4%". Continued by 沪府〔2024〕72号,
applicable in 2025 and 2026. The inclusive price condition in clause V must
be resolved explicitly: "低于本市上年度新建商品住房平均销售价格2倍（含2倍）".
Missing classification does not establish the ordinary band; it stays uncomputed,
as do invalid explicit rates. Annual statistics and scope: cover/Y26D/sources/cn_sh_rate_scope_read.json. -/
def shanghaiRateBp (j : Lean.Json) : Int :=
  if jsonHasField j "cnShanghaiRateBp" then TaxKernel.K.«cnShanghaiRateBp».int j
  else 0

def shanghaiTaxableArea (j : Lean.Json) : Int :=
  let area := pos (TaxKernel.K.«cnPropertyAreaM2».int j)
  if !TaxKernel.K.«cnShanghaiTaxableScope».bool j || TaxKernel.K.«cnShanghaiFullRelief».bool j then 0
  else if TaxKernel.K.«cnShanghaiLocalFamily».bool j then
    let members := TaxKernel.K.«cnShanghaiFamilyMembers».int j
    let priorArea := TaxKernel.K.«cnShanghaiPriorAreaM2».int j
    if members ≤ 0 then 0 else
      let remainingAllowance := max 0 (60 * members - priorArea)
      min area (max 0 (area - remainingAllowance))
  else area

def shanghaiPilotCharges (g : CanonGlobal) : List Charge :=
  if !(g.year == 2025 || g.year == 2026) then [] else
  (g.assets.zipIdx.filter fun (a, _) => a.kind == .home && CnGlobal.CnPlace.ofText a.region == CnGlobal.CnPlace.shanghai).map fun (a, i) =>
    let j := (TaxKernel.K.«assets».arr g.raw).getD i Lean.Json.null
    let area := TaxKernel.K.«cnPropertyAreaM2».int j
    let taxableArea := shanghaiTaxableArea j
    let rateBp := shanghaiRateBp j
    let months := TaxKernel.K.«cnPropertyTaxMonths».int j 12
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
  let category := TaxKernel.K.«cnChongqingCategory».str j
  let area := pos (TaxKernel.K.«cnPropertyAreaM2».int j)
  let inScope := category == "villa_existing" || category == "villa_new" ||
    category == "high_end_new" || category == "three_none_second"
  if !inScope || TaxKernel.K.«cnChongqingFullRelief».bool j then 0
  else
    let areaReliefCategory := category == "villa_existing" || category == "villa_new" || category == "high_end_new"
    let deduction := if areaReliefCategory && TaxKernel.K.«cnChongqingExemptionAvailable».bool j then 180 else 0
    max 0 (area - deduction)

def chongqingPilotCharges (g : CanonGlobal) : List Charge :=
  if !(g.year == 2025 || g.year == 2026) then [] else
  (g.assets.zipIdx.filter fun (a, _) => a.kind == .home && CnGlobal.CnPlace.ofText a.region == CnGlobal.CnPlace.chongqing).map fun (a, i) =>
    let j := (TaxKernel.K.«assets».arr g.raw).getD i Lean.Json.null
    let area := TaxKernel.K.«cnPropertyAreaM2».int j
    let taxableArea := chongqingTaxableArea j
    let months := TaxKernel.K.«cnPropertyTaxMonths».int j 12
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
      CnGlobal.CnPlace.ofText a.region == CnGlobal.CnPlace.shanghai && !shanghaiFactsComplete ((TaxKernel.K.«assets».arr g.raw).getD i Lean.Json.null) then
      ["4100 Shanghai pilot: missing explicit scope, relief, area, family-area, rate-band or month facts; no amount computed"]
   else []) ++
  (if g.assets.zipIdx.any fun (a, i) =>
      let j := (TaxKernel.K.«assets».arr g.raw).getD i Lean.Json.null
      CnGlobal.CnPlace.ofText a.region == CnGlobal.CnPlace.shanghai && shanghaiFactsComplete j &&
        !(shanghaiRateBp j == 40 || shanghaiRateBp j == 60) then
      ["4100 Shanghai pilot: rate-band input must be 40 or 60 basis points; no amount computed"]
   else []) ++
  (if g.assets.zipIdx.any fun (a, i) =>
      CnGlobal.CnPlace.ofText a.region == CnGlobal.CnPlace.chongqing && !chongqingFactsComplete ((TaxKernel.K.«assets».arr g.raw).getD i Lean.Json.null) then
      ["4100 Chongqing pilot: missing explicit district, category, relief, area, allowance-state or month facts; no amount computed"]
   else [])
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard cityPropertyBase 1000000 100 20 == 140000
#guard cityPropertyDue 140000 40 12 == 560

/-- Ordinary company-owned dwellings: 房产税暂行条例 arts.1-5,7,9;
Beijing 京政发〔2016〕24号 I. Original value and taxable-area facts are
required; market value alone does not establish the statutory base.
Both years and source conditions: owners/CN/COMPANY_HOME_REVIEW.md. -/
def companyHomeArea (raw : Lean.Json) : String := TaxKernel.K.«cnPropertyTaxArea».str raw

def companyHomeTaxArea (raw : Lean.Json) : Bool :=
  ["city", "countyTown", "designatedTown", "industrialMining"].contains (companyHomeArea raw)

def companyHomeOriginal (a : Asset) (raw : Lean.Json) : Int :=
  let original := TaxKernel.K.«cnPropertyOriginalValue».int raw
  if original > 0 then original else max 0 a.assessed

def companyHomeLet (raw : Lean.Json) : Bool :=
  TaxKernel.K.«let».bool raw || TaxKernel.K.«rent».int raw > 0 || TaxKernel.K.«annualValue».int raw > 0 ||
  TaxKernel.K.«tenantNationality».str raw != "" ||
  (match raw.getObjVal? TaxKernel.K.«lessee».name with | .ok (.obj _) => true | _ => false) ||
  (match raw.getObjVal? TaxKernel.K.«tenantNational».name with | .ok (.bool _) => true | _ => false) ||
  (match raw.getObjVal? TaxKernel.K.«tenantResident».name with | .ok (.bool _) => true | _ => false)

/-- 房产税暂行条例 arts.1,3,4,7: taxable places and annual rent at12%.
财税〔2016〕43号 II: "计征房产税的租金收入不含增值税".
Both2025/2026, ordinary non-home assets in the existing Beijing branch.
Source versions, hashes and remaining conditions: owners/CN/PROPERTY_RENT_REVIEW.md. -/
def ordinaryPropertyLet (raw : Lean.Json) : Bool :=
  companyHomeLet raw || TaxKernel.K.«cnPropertyRentExVat».int raw > 0

/-- Personal operating landlords: STA2016No16 art4(2) is in the small-scale
rental branch for2025; VATReg2026 art7: “自然人属于小规模纳税人”.
MOF/STA2023No12 II/IV: “减半征收…房产税”, preferences may stack, through2027.
Only actual rental liability is reduced here. Sources/conditions:
owners/CN/PERSONAL_RENTAL_PROPERTY_REVIEW.md. -/
def personalRentalPropertyDue (g : CanonGlobal) (ordinary : Int) : Int :=
  if g.entity == .household && (g.year == 2025 || g.year == 2026) then ordinary / 2
  else propertyPeriodDue g ordinary

def personalRentalPropertyCitation (g : CanonGlobal) (ordinary : String) : String :=
  if g.entity == .household && (g.year == 2025 || g.year == 2026) then
    ordinary ++ "; 财政部税务总局公告2023年第12号 II,IV (personal landlord small-scale property-tax half reduction,2023-2027); " ++
      (if g.year == 2025 then "国家税务总局公告2016年第16号 arts2,4(2),8 (other-natural-person operating landlord)"
       else "增值税法实施条例2026 art7 (natural-person small-scale status)")
  else propertyPeriodCitation g ordinary

/-- 房产税暂行条例 arts1-4,7,9: "依照房产租金收入计算缴纳的，税率为12%".
Shanghai ordinary non-home letting uses the national rent tariff, both2025/2026;
no Shanghai residual-value percentage is inferred. MOF/STA2023No12II/IV retains
existing eligible small-scale relief. Source/hash/conditions:
owners/CN/SHANGHAI_COMMERCIAL_RENT_REVIEW.md. -/
def ordinaryRentalPropertyPlace (g : CanonGlobal) (a : Asset) (raw : Lean.Json) : Bool :=
  beijingPropertyPlace g a.region ||
    (CnGlobal.CnPlace.ofText (propertyPlace g a.region) == CnGlobal.CnPlace.shanghai && ordinaryPropertyLet raw)

def beijingRecurrentCharges (g : CanonGlobal) : List Charge :=
  g.assets.zipIdx.filterMap fun (a, i) =>
    let raw := (TaxKernel.K.«assets».arr g.raw).getD i Lean.Json.null
    if !prop0.kinds.contains a.kind || !ordinaryRentalPropertyPlace g a raw ||
        companyHomeArea raw == "rural" then none else
    if ordinaryPropertyLet raw then
      let rent := TaxKernel.K.«cnPropertyRentExVat».int raw
      if !companyHomeTaxArea raw || rent <= 0 then none else
      some (charge .propertyRecurrent "房产税 (非住房租金 12 %)" rent id
        (fun b => personalRentalPropertyDue g (divR .down (1200 * b) BP))
        (event := s!"asset {i + 1}") (level := .local)
        (statute := personalRentalPropertyCitation g "房产税暂行条例 arts. 1-4, 7; 财税〔2016〕43号 II, V; ordinary non-home letting, annual actual rent excluding VAT; residential, special exemptions and mixed-use periods not computed"))
    else
      -- 房产税暂行条例 art.3; 京政发〔2016〕24号 I: supplied original tax value.
      let original := TaxKernel.K.«cnPropertyOriginalValue».int raw
      let valued := if original > 0 then { a with assessed := original } else a
      some (charge .propertyRecurrent prop0.name (prop0.value valued) (fun _ => prop0.base valued)
        (fun _ => propertyPeriodDue g (prop0.amount valued))
        (event := s!"asset {i + 1}") (level := .local)
        (statute := propertyPeriodCitation g "房产税暂行条例 arts. 3-4 (Beijing deduction 30 %)"))

def ordinaryPropertyWarnings (g : CanonGlobal) : List String :=
  g.assets.zipIdx.filterMap fun (a, i) =>
    let raw := (TaxKernel.K.«assets».arr g.raw).getD i Lean.Json.null
    if a.kind != .realEstate || !ordinaryRentalPropertyPlace g a raw ||
        companyHomeArea raw == "rural" || !ordinaryPropertyLet raw then none else
    if !companyHomeTaxArea raw || TaxKernel.K.«cnPropertyRentExVat».int raw <= 0 then
      some s!"4100 grade C: non-home lease, asset {i + 1}: needs a statutory cnPropertyTaxArea and positive annual cnPropertyRentExVat; no residual-value charge used for letting; zero-rent and mixed-use periods not computed"
    else none

/-- 公告2021年第24号 II: “向个人…出租住房的，减按4%的税率征收房产税”.
VII effective2021-10-01, repealing2008No24II(4); both2025/2026.
财税2016No43II/V: supplied annual actual rent excludes VAT unless exempt.
Sources, retained documents and remaining scope: owners/CN/COMPANY_RENTAL_HOME_REVIEW.md. -/
def companyHomeIndividualTenant (raw : Lean.Json) : Bool :=
  TaxKernel.K.«kind».str (raw.getObjValD TaxKernel.K.«lessee».name) == "individual"

def companyHomeRentalCharges (g : CanonGlobal) : List Charge :=
  if g.entity != .company then [] else
  g.assets.zipIdx.filterMap fun (a, i) =>
    let raw := (TaxKernel.K.«assets».arr g.raw).getD i Lean.Json.null
    let rent := TaxKernel.K.«cnPropertyRentExVat».int raw
    if a.kind != .home || !beijingPropertyPlace g a.region ||
        !companyHomeTaxArea raw || !companyHomeIndividualTenant raw || rent <= 0 then none else
    some (charge .propertyRecurrent "房产税 (企业向个人出租住房 4 %)" rent id
      (fun b => propertyPeriodDue g (divR .down (400 * b) BP))
      (event := s!"asset {i + 1}") (level := .local)
      (statute := propertyPeriodCitation g "财政部 税务总局 住房城乡建设部公告2021年第24号 II, VI-VII; 房产税暂行条例 arts.1-3,7,9; 财税2016年第43号 II,V; company-owned housing let to an individual, supplied actual annual VAT-exclusive rent, title/lease evidence retained"))

/-- 财税2008No24 II(3): “对个人出租住房，不区分用途…按4％的税率征收房产税”.
The2023No12 half reduction stacks with this housing rate, both2025/2026.
Actual annual VAT-exclusive rent and statutory urban place are required. -/
def personalHomeRentalCharges (g : CanonGlobal) : List Charge :=
  if g.entity != .household || !(g.year == 2025 || g.year == 2026) then [] else
  g.assets.zipIdx.filterMap fun (a, i) =>
    let raw := (TaxKernel.K.«assets».arr g.raw).getD i Lean.Json.null
    let rent := TaxKernel.K.«cnPropertyRentExVat».int raw
    if a.kind != .home || !beijingPropertyPlace g a.region ||
        !companyHomeTaxArea raw || rent <= 0 then none else
    some (charge .propertyRecurrent "房产税 (个人出租住房 4 %)" rent id
      (fun b => personalRentalPropertyDue g (divR .down (400 * b) BP))
      (event := s!"asset {i + 1}") (level := .local)
      (statute := personalRentalPropertyCitation g "财税2008年第24号 II(3); 房产税暂行条例 arts1-3,7,9; 财税2016年第43号 II,V; individual-owned housing operating lease regardless of tenant/use, supplied actual annual VAT-exclusive rent; special exemptions and mixed-use periods not computed"))

def personalHomeRentalWarnings (g : CanonGlobal) : List String :=
  if g.entity != .household then [] else
  g.assets.zipIdx.filterMap fun (a, i) =>
    let raw := (TaxKernel.K.«assets».arr g.raw).getD i Lean.Json.null
    if a.kind != .home || !beijingPropertyPlace g a.region ||
        companyHomeArea raw == "rural" || !ordinaryPropertyLet raw then none else
    if !companyHomeTaxArea raw || TaxKernel.K.«cnPropertyRentExVat».int raw <= 0 then
      some s!"4100 grade C: personal home lease, asset {i + 1}: needs statutory cnPropertyTaxArea and positive annual cnPropertyRentExVat; no property value substituted for rent; zero-rent and mixed-use periods not computed"
    else none

def companyHomeProperty : PropertyTax := { prop0 with kinds := [.home] }

-- provenance: property (well-formedness of the parameter record)
theorem companyHomeProperty_valid : TaxKernel.Global.PropertyTax.wf companyHomeProperty = true := by decide

def companyHomePropertyCharges (g : CanonGlobal) : List Charge :=
  if g.entity != .company then [] else
  (g.assets.zipIdx.filter fun (a, i) =>
    let raw := (TaxKernel.K.«assets».arr g.raw).getD i Lean.Json.null
    a.kind == .home && beijingPropertyPlace g a.region && companyHomeTaxArea raw &&
      !ordinaryPropertyLet raw && companyHomeOriginal a raw > 0).map fun (a, i) =>
    let raw := (TaxKernel.K.«assets».arr g.raw).getD i Lean.Json.null
    let valued := { a with assessed := companyHomeOriginal a raw }
    charge .propertyRecurrent companyHomeProperty.name (companyHomeProperty.value valued)
      (fun _ => companyHomeProperty.base valued) (fun _ => propertyPeriodDue g (companyHomeProperty.amount valued))
      (event := s!"asset {i + 1}") (level := .local)
      (statute := propertyPeriodCitation g "房产税暂行条例 arts. 1-5, 7, 9; 京政发〔2016〕24号 I; full-year ordinary company-owned dwelling, supplied original tax value and taxable area; special exemptions, reductions and partial-year tenure not computed")

def companyHomePropertyWarnings (g : CanonGlobal) : List String :=
  if g.entity != .company then [] else
  (g.assets.zipIdx.filter fun (a, _) => a.kind == .home).flatMap fun (a, i) =>
    let raw := (TaxKernel.K.«assets».arr g.raw).getD i Lean.Json.null
    let pre := s!"4100 grade C: company dwelling, asset {i + 1}: "
    if companyHomeArea raw == "rural" then [] else
    if !companyHomeTaxArea raw then
      [pre ++ "cnPropertyTaxArea must identify city, countyTown, designatedTown or industrialMining; no ordinary charge computed"]
    else if !beijingPropertyPlace g a.region then
      [pre ++ "ordinary local valuation rule not read for " ++ propertyPlace g a.region ++ "; no Beijing charge computed"]
    else if ordinaryPropertyLet raw then
      if companyHomeIndividualTenant raw && TaxKernel.K.«cnPropertyRentExVat».int raw > 0 then [] else
      [pre ++ "letting requires positive annual cnPropertyRentExVat and explicit lessee.kind=individual for the housing preference; organization-tenant treatment remains uncomputed; no residual-value charge computed"]
    else if companyHomeOriginal a raw <= 0 then
      [pre ++ "positive cnPropertyOriginalValue or assessed original value required; market value is not the tax basis"]
    else []

def fam0 : Family :=
  { name := "4100 recurrent taxes on immovable property", covers := [.propertyRecurrent],
    run := fun _ g _ => 
      beijingRecurrentCharges g ++ companyHomePropertyCharges g ++ companyHomeRentalCharges g ++ personalHomeRentalCharges g }

def duty0 : TransferDuty :=
  { name := "契税 (home, 1 %)", sched := Schedule.flat 100, kinds := [.home] }

-- provenance: property (well-formedness of the parameter record)
theorem duty0_valid : TaxKernel.Global.TransferDuty.wf duty0 = true := by decide

def duty1 : TransferDuty :=
  { name := "契税 (Beijing 3 %)", sched := Schedule.flat 300, kinds := [.realEstate, .land] }

-- provenance: property (well-formedness of the parameter record)
theorem duty1_valid : TaxKernel.Global.TransferDuty.wf duty1 = true := by decide

/-- Finance Ministry/STA/Housing Ministry2024No16I(1)-(3),III, effective2024-12-01:
https://szs.mof.gov.cn/zhengcefabu/202411/t20241113_3947450.htm
The current official notice, fetched 2026-11-26, states III: 本公告自2024年12月1日起执行, with no expiry; I(1)-(2) reads 140平方米及以下 1%, above 140 first home 1.5%, second home 2%. Applies in 2025 and 2026.
deedFamilyExistingHomes is the documented count for purchaser, spouse and minor children
before purchase. A buyer-only firstHome flag does not establish this statutory family fact.
areaM2 is the positive floor area. Other home counts require a read applicable local standard
rate, which is outside this reduced-rate implementation. The supplied price is the taxable
consideration; VAT/base derivation and other exemptions require further facts. -/
def homeDeedRate25 (raw : Lean.Json) : Int :=
  let n := TaxKernel.K.«deedFamilyExistingHomes».int raw (-1)
  let area := TaxKernel.K.«areaM2».int raw (-1)
  -- Missing family count or a third/later home retains the ordinary local rate.
  -- For a qualifying family count, area must establish the statutory rate band.
  if n == 0 || n == 1 then
    if area <= 0 then 0 else
    if area <= 140 then 100 else if n == 0 then 150 else 200
  else 300
/-- Announcement 2024 No.16 I(1)-(2) grants the home rates to "个人".
Deed Tax Law arts.1/3 and Beijing's 2021 decision I retain the ordinary rate
for a company buyer. Both 2025/2026; sources: owners/CN/DEED_BUYER_REVIEW.md. -/
def homeBuyerDeedRate (g : CanonGlobal) (raw : Lean.Json) : Int :=
  if g.entity == .company then 300 else homeDeedRate25 raw

/-- Announcement 2024 No.16 I(1)-(2) needs the actual area band.
An absent/nonpositive area does not establish the larger-area rate. -/
def homeDeedAreaWarnings (g : CanonGlobal) : List String :=
  if g.purchases.zipIdx.any (fun (p, i) => p.kind == .home &&
    homeBuyerDeedRate g ((TaxKernel.K.«purchases».arr g.raw).getD i Lean.Json.null) == 0) then
    ["4400 grade C: personal home purchase has qualifying family count but missing or nonpositive areaM2; the statutory floor-area rate band is unresolved, no home charge computed"]
  else []

def homeDeedCharges25 (g : CanonGlobal) : List Charge :=
  (g.purchases.zipIdx.filter fun (p, i) => p.kind == .home &&
    decide (0 < homeBuyerDeedRate g ((TaxKernel.K.«purchases».arr g.raw).getD i Lean.Json.null)) &&
    (homeBuyerDeedRate g ((TaxKernel.K.«purchases».arr g.raw).getD i Lean.Json.null) != 300 || beijingPropertyPlace g p.region)).map fun (p, i) =>
    let raw := (TaxKernel.K.«purchases».arr g.raw).getD i Lean.Json.null
    charge .transactions (if homeBuyerDeedRate g raw == 300 then "契税 (home, Beijing 3 %)" else "契税 (qualifying residential purchase)") (pos p.price) id
      (fun v => divR .down (v * homeBuyerDeedRate g raw) BP)
      (event := s!"purchase {i+1}") (level := .state)
      (statute := if homeBuyerDeedRate g raw == 300 then (if g.entity == .company && homeDeedRate25 raw != 300 then "契税法 arts. 1, 3; 北京市2021年契税决定 I: 3 %; 公告2024年第16号 I(1)-(2) personal-home rates do not apply to a company buyer" else "契税法 art. 3; 北京市契税适用税率 3 % (the reduced rates of 公告2024年第16号 need the family's home count 0 or 1: not established on the line)") else "财政部 税务总局 住房城乡建设部公告2024年第16号 I(1)-(3),III; supplied qualifying family-home count/floor area")

def beijingOrdinaryDeedCharges (g : CanonGlobal) : List Charge :=
  (g.purchases.zipIdx.filter fun (p, _) => duty1.kinds.contains p.kind && beijingPropertyPlace g p.region).map fun (p, i) =>
    charge .transactions duty1.name p.price (fun _ => duty1.base p) (fun _ => duty1.amount p)
      (event := s!"purchase {i + 1}") (level := .state)
      (statute := "契税法 art. 3; 北京市契税适用税率 3 %")

def propertyPlaceWarnings (g : CanonGlobal) : List String :=
  ((g.assets.zipIdx.filter fun (a, _) => a.kind == .realEstate && !beijingPropertyPlace g a.region).map fun (a, i) =>
    s!"4100 grade C: property location {propertyPlace g a.region}, asset {i + 1}: ordinary local valuation rule not read; no Beijing property charge computed") ++
  ((g.purchases.zipIdx.filter fun (p, i) => !beijingPropertyPlace g p.region &&
      (duty1.kinds.contains p.kind || (p.kind == .home && homeBuyerDeedRate g ((TaxKernel.K.«purchases».arr g.raw).getD i Lean.Json.null) == 300))).map fun (p, i) =>
    s!"4400 grade C: property location {propertyPlace g p.region}, purchase {i + 1}: ordinary local deed rate not read; no Beijing deed charge computed")

def fam1 : Family :=
  { name := "4400 transfer duties on property", covers := [.transactions],
    run := fun _ g _ => 
      (if g.year == 2025 || g.year == 2026 then homeDeedCharges25 g else
        duty0.charges g.purchases "契税法 art. 3; 公告2024年第16号" (level := .state))
      ++ beijingOrdinaryDeedCharges g }

def families : List Family := [fam0, famShanghaiPilot, famChongqingPilot, fam1]

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  (if g.year == 2025 || g.year == 2026 then
    homeDeedAreaWarnings g
    ++ (if g.purchases.zipIdx.any (fun (p, i) => p.kind == .home &&
      homeDeedRate25 ((TaxKernel.K.«purchases».arr g.raw).getD i Lean.Json.null) == 300 && beijingPropertyPlace g p.region) then
      ["4400 契税: a home whose deedFamilyExistingHomes is missing or over 1 is charged the standard rate of Beijing (3 %); other provinces' rates (3-5 %) are not modelled"] else [])
   else (if g.purchases.any (fun p => p.kind == .home) then ["home deed tax by floor area (> 140 m² 1.5 %/2 %) not modelled"] else []))
  ++ (if g.disposals.any (fun d => d.kind.isRealEstate) then ["土地增值税 (30-60 %), 城镇土地使用税 and seller stamp duty not modelled"] else [])
  ++ cityPilotInputWarnings g
  ++ propertyPlaceWarnings g
  ++ companyHomePropertyWarnings g
  ++ ordinaryPropertyWarnings g
  ++ personalHomeRentalWarnings g

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard duty0.amount { kind := .home, price := 3000000 } == 30000
#guard prop0.amount { kind := .realEstate, value := 1000000 } == 8400

end CnGlobal.Property
