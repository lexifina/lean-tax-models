import JpGlobal.Place
import JpGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# Japan 2025: fixed asset tax, city planning tax, real estate acquisition tax, registration tax, stamp tax (4100, 4400)
e-Gov asof 2025-07-01 (`chihozei_…`, `torokumenkyozei_…`).
* 地方税法 art. 350 (1): 固定資産税 "標準税率は、百分の一・四"; art. 702-4: 都市計画税 up to 0.3 % (Tokyo 23 wards 0.3 %),
  on the assessed value (`assessed`).
* art. 73-15 (1): 不動産取得税 "標準税率は、百分の四"; 附則 art. 11-2: 3 % for land and houses to 2027-03-31.
* 登録免許税法 別表第一 一 (二) ハ: transfer by sale 2 % of the assessed value; 租特 art. 72: land 1.5 % to 2026-03-31.
* 印紙税法 (e-Gov asof 2025-07-01, `inshizei_…`) 別表第一 第一号 1 "不動産 ... の譲渡に関する契約書", 課税標準及び税率 1:
  契約金額 "十万円以下のもの 二百円" ...; 非課税物件 1: 契約金額 "一万円未満のもの". **租特 art. 91 (1)** (`sozeitokubetsu_…`):
  不動産譲渡契約書 made "平成二十六年四月一日から令和九年三月三十一日までの間" with 契約金額 "十万円を超えるもの": 一通につき
  200 (to 50万円), 500 (100万円), 1,000 (500万円), 5,000 (1,000万円), 10,000 (5,000万円), 30,000 (1億円), 60,000 (5億円),
  160,000 (10億円), 320,000 (50億円), 480,000 (above). One copy (the buyer's) per purchase (FT review 2026-11-21).

**Convention (R3 session 9)**: 固定資産税 = 1.4 % (art. 350 (1) 標準税率; a municipality's own higher rate is not applied) of
the 課税標準, which is the price registered in the 固定資産課税台帳 (art. 349 (1)): read from the asset's `assessed` field
(the kernel's statutory value), else from `value`. Charged on the owner on the assessment date, 1 January (art. 343 (1),
art. 359). Not applied: the 免税点 of art. 351 (no tax when the aggregate 課税標準 of one owner's land in the municipality is
under 300,000 yen, houses under 200,000 yen: the canonical `home` does not split land from the house) and the residential
land reductions of art. 349-3-2 (1/6, 1/3).
-/

namespace JpGlobal.Property
open TaxKernel TaxKernel.Global

def prop0 : PropertyTax :=
  { name := "固定資産税 (1.4 %)", sched := Schedule.flat 140, ratioNum := 1, ratioDen := 1, exempt := 0, kinds := [.home, .realEstate, .land] }

-- provenance: property (well-formedness of the parameter record)
theorem prop0_valid : TaxKernel.Global.PropertyTax.wf prop0 = true := by decide

def prop1 : PropertyTax :=
  { name := "都市計画税 (Tokyo 0.3 %)", sched := Schedule.flat 30, ratioNum := 1, ratioDen := 1, exempt := 0, kinds := [.home, .realEstate, .land] }

-- provenance: property (well-formedness of the parameter record)
theorem prop1_valid : TaxKernel.Global.PropertyTax.wf prop1 = true := by decide

def fam0 : Family := Family.withFamilyId (
  { name := "4100 recurrent taxes on immovable property", covers := [.propertyRecurrent],
    run := fun _ g _ => 
      prop0.charges g.assets "地方税法 art. 350 (1)" (level := .local)
      ++ prop1.charges g.assets "地方税法 art. 702-4 (max 0.3 %)" (level := .local) }) ⟨"JpGlobal.Property.fam0"⟩

def duty0 : TransferDuty :=
  { name := "不動産取得税 (land, houses 3 %)", sched := Schedule.flat 300, higherOfAssessed := true, kinds := [.home, .land] }

-- provenance: property (well-formedness of the parameter record)
theorem duty0_valid : TaxKernel.Global.TransferDuty.wf duty0 = true := by decide

def duty1 : TransferDuty :=
  { name := "不動産取得税 (other buildings 4 %)", sched := Schedule.flat 400, higherOfAssessed := true, kinds := [.realEstate] }

-- provenance: property (well-formedness of the parameter record)
theorem duty1_valid : TaxKernel.Global.TransferDuty.wf duty1 = true := by decide

def duty2 : TransferDuty :=
  { name := "登録免許税 (land 1.5 %)", sched := Schedule.flat 150, higherOfAssessed := true, kinds := [.land] }

-- provenance: property (well-formedness of the parameter record)
theorem duty2_valid : TaxKernel.Global.TransferDuty.wf duty2 = true := by decide

def duty3 : TransferDuty :=
  { name := "登録免許税 (buildings 2 %)", sched := Schedule.flat 200, higherOfAssessed := true, kinds := [.home, .realEstate] }

-- provenance: property (well-formedness of the parameter record)
theorem duty3_valid : TaxKernel.Global.TransferDuty.wf duty3 = true := by decide

/-- Dated Tokyo standalone acquisitions, final statutory value and classifications.
Owner generator input: owners/JP/acquisition_core_patch.json; LAW_ACQUISITION.md.
Articles73-13,73-21,73-15-2,20-4-2; supplementary11-2,11-5. -/
def acquisitionDate (g : CanonGlobal) (j : Lean.Json) : Int := Id.run do
  let parts := (TaxKernel.K.«date».str j).splitOn "-"
  if parts.length != 3 then return 0
  let y := (parts[0]?.getD "").toNat?.getD 0
  let m := (parts[1]?.getD "").toNat?.getD 0
  let d := (parts[2]?.getD "").toNat?.getD 0
  if (y : Int) != g.year || (y != 2025 && y != 2026) || m < 1 || m > 12 then return 0
  let md := if m == 2 then 28 else if [4,6,9,11].contains m then 30 else 31
  if d < 1 || d > md then return 0
  return y * 10000 + m * 100 + d

def acquisitionFacts (g : CanonGlobal) (p : Purchase) (j : Lean.Json) : Bool :=
  g.purchases.length == 1 && (JpGlobal.JpPlace.ofText p.region == JpGlobal.JpPlace.tokyo || JpGlobal.JpPlace.ofText p.region == JpGlobal.JpPlace.tokyo) && p.assessed >= 0 && acquisitionDate g j > 0 &&
    (if p.kind == .land then ["宅地等", "その他"].contains (TaxKernel.K.«jpLandCategory».str j)
     else TaxKernel.K.«jpGetCause».str j == "新築以外" ||
       (TaxKernel.K.«jpGetCause».str j == "新築" &&
         (if p.kind == .home then ["住宅（自己居住用）", "住宅（自己居住用以外）"].contains (TaxKernel.K.«jpHouseUsage».str j)
          else TaxKernel.K.«jpHouseUsage».str j == "非住宅")))

/-- 地方税法 第73条の15の2第1項 (e-Gov text as of 2026-12-11, applied to acquisitions from 2026-04-01):
"土地の取得にあつては十六万円" (160,000 yen). -/
def exemptLand : Int := 160000
/-- 地方税法 第73条の15の2第1項: "家屋の取得のうち建築に係るものにあつては一戸…につき六十六万円" (660,000 yen). -/
def exemptBuilt : Int := 660000
/-- 地方税法 第73条の15の2第1項: "その他のものにあつては一戸につき三十四万円" (340,000 yen). -/
def exemptOther : Int := 340000

def acquisitionThreshold (g : CanonGlobal) (p : Purchase) (j : Lean.Json) : Int :=
  if p.kind == .land then (if acquisitionDate g j >= 20260401 then exemptLand else 100000)
  else if TaxKernel.K.«jpGetCause».str j == "新築" then (if acquisitionDate g j >= 20260401 then exemptBuilt else 230000)
  else (if acquisitionDate g j >= 20260401 then exemptOther else 120000)

/-- Final registered construction date, seismic date branch only (Order37-18(3)(1)). -/
def acquisitionBuiltDate (j : Lean.Json) : Int := Id.run do
  let parts := (TaxKernel.K.«jpBuiltDate».str j).splitOn "-"
  if parts.length != 3 then return 0
  let y := (parts[0]?.getD "").toNat?.getD 0
  let m := (parts[1]?.getD "").toNat?.getD 0
  let d := (parts[2]?.getD "").toNat?.getD 0
  if y < 1982 || y > 2026 || m < 1 || m > 12 then return 0
  let leap := y % 400 == 0 || (y % 4 == 0 && y % 100 != 0)
  let md := if m == 2 then (if leap then 29 else 28) else if [4,6,9,11].contains m then 30 else 31
  if d < 1 || d > md then return 0
  return y * 10000 + m * 100 + d

/-- Ordinary relief-claim convention (Q12); only explicit boolean false declines it.
Material eligibility remains in acquisitionHousingDeduction. -/
def acquisitionHousingClaimed (j : Lean.Json) : Bool :=
  match j.getObjVal? TaxKernel.K.«jpAcquisitionHousingReliefConfirmed».name with
  | .ok (.bool false) => false
  | _ => true

/-- Article73-14(3)-(5): qualifying relief is ordinarily claimed (Q12); explicit false declines.
Owner generator input: owners/JP/acquisition_claim_patch.json, after the earlier housing/scope inputs. -/
def acquisitionHousingDeduction (g : CanonGlobal) (p : Purchase) (j : Lean.Json) : Int :=
  let built := acquisitionBuiltDate j
  let date := acquisitionDate g j
  let area := TaxKernel.K.«areaM2».int j (-1)
  let minimum := if date >= 20260401 then 40 else 50
  if p.kind != .home || TaxKernel.K.«jpGetCause».str j != "新築以外" || TaxKernel.K.«entity».str g.raw != "household" ||
    TaxKernel.K.«jpHouseUsage».str j != "住宅（自己居住用）" ||
    !(acquisitionHousingClaimed j) || built == 0 || built > date ||
    area < minimum || area > 240 then 0
  else if built >= 19970401 then 12000000
  else if built >= 19890401 then 10000000
  else if built >= 19850701 then 4500000
  else 4200000

/-- 地方税法 第73条の14第1項 (e-Gov text as of 2026-12-11): 新築住宅 "一戸…について千二百万円を価格から控除するものとする"
(12,000,000 yen). -/
def newHousingDeduction : Int := 12000000

/-- 地方税法 附則第11条第8項 (e-Gov text as of 2026-12-11): 認定長期優良住宅 newly built by 令和13年3月31日,
"「千二百万円」とあるのは「千三百万円」とする" (13,000,000 yen). -/
def newHousingDeductionLongTerm : Int := 13000000

/-- 地方税法施行令 第37条の16第1号・第2号, 第37条の17 (e-Gov text as of 2026-12-11): floor area
"四十平方メートル以上二百四十平方メートル以下" (lower bound 40 m², used for acquisitions from 2026-04-01). -/
def newHousingFloorMinM2 : Int := 40

/-- 地方税法施行令 第37条の16, 第37条の17 (e-Gov text as of 2026-12-11): upper bound 240 m²
("四十平方メートル以上二百四十平方メートル以下"). -/
def newHousingFloorMaxM2 : Int := 240

/-- LocalAct73-14(1),supp11(8); Order37-16/17. Final new-dwelling classification.
Certification/rented-unit status are supplied statutory facts; ordinary relief is claimed.
Owner generator input owners/JP/acquisition_construction_patch.json. -/
def acquisitionNewHousingDeduction (g : CanonGlobal) (p : Purchase) (j : Lean.Json) : Int :=
  let date := acquisitionDate g j
  let usage := TaxKernel.K.«jpHouseUsage».str j
  let area := TaxKernel.K.«areaM2».int j (-1)
  let rentedUnit := usage == "住宅（自己居住用以外）" && TaxKernel.K.«jpAcquisitionRentalIndependentUnit».bool j
  let minimum := if date >= 20260401 || rentedUnit then newHousingFloorMinM2 else 50
  if p.kind != .home || TaxKernel.K.«jpGetCause».str j != "新築" ||
    !(["住宅（自己居住用）", "住宅（自己居住用以外）"].contains usage) ||
    !(acquisitionHousingClaimed j) || area < minimum || area > newHousingFloorMaxM2 then 0
  else
    let built := acquisitionBuiltDate j
    let windowEnd := if date >= 20260401 then 20310331 else 20260331
    if TaxKernel.K.«jpCertifiedLongTermNewHouse».bool j && built > 0 && built <= date &&
      built <= windowEnd && date <= windowEnd then newHousingDeductionLongTerm else newHousingDeduction

def acquisitionBase (g : CanonGlobal) (p : Purchase) (j : Lean.Json) : Int :=
  let value := if p.kind == .land && TaxKernel.K.«jpLandCategory».str j == "宅地等" then p.assessed / 2 else p.assessed
  let value := pos (value - acquisitionHousingDeduction g p j - acquisitionNewHousingDeduction g p j)
  if value < acquisitionThreshold g p j then 0 else value / 1000 * 1000

def acquisitionCharges (g : CanonGlobal) (other : Bool) : List Charge :=
  let raw := TaxKernel.K.«purchases».arr g.raw
  let duty := if other then duty1 else duty0
  (g.purchases.zipIdx.filter fun (p, _) => duty.kinds.contains p.kind).map fun (p, i) =>
    let j := raw[i]?.getD Lean.Json.null
    if acquisitionFacts g p j then
      let base := acquisitionBase g p j
      let tax := (base * (if other then 4 else 3) / 100) / 100 * 100
      charge .transactions duty.name p.assessed (fun _ => base) (fun _ => tax)
        (event := s!"purchase {i + 1}") (level := .state)
        (statute := "地方税法73-13,73-21,73-15,73-15-2,20-4-2;附則11-2,11-5;Tokyo standalone dated assessment" ++
          (if acquisitionHousingDeduction g p j > 0 then ";73-14(3)-(5),Order37-18 qualified existing-house relief;ordinary claim convention unless explicit false" else "") ++
          (if acquisitionNewHousingDeduction g p j > 0 then ";73-14(1),supp11(8),Order37-16/17 qualified new-dwelling relief" else ""))
    else
      charge .transactions duty.name p.price (fun _ => duty.base p) (fun _ => duty.amount p)
        (event := s!"purchase {i + 1}") (level := .state)
        (statute := if other then "地方税法 art. 73-15 (1)" else "地方税法 art. 73-15; 附則 11-2")

/-- model review, 2 Dec 2026 (BL-JP-07), e-Gov texts as of 2026-07-01. 登録免許税: the 課税標準 is the price registered in the
固定資産課税台帳 (登録免許税法 第十条第一項, 附則第七条 "固定資産課税台帳に登録された当該不動産の価格を基礎として"), read from the
purchase's `assessed` value when it is given (else the price), cut to 1,000 yen (国税通則法 第百十八条第一項) and never
under 1,000 yen (第十五条); the tax is cut to 100 yen (国税通則法 第百十九条第一項), at least 1,000 yen (第十九条).
Rates: land by sale 千分の十五 (租税特別措置法 第七十二条第一項第一号, registrations to 2029-03-31); a building by sale
2 % (別表第一 第一号 (二) ハ); the 保存登記 of a newly built building 0.4 % (同 (一)). A 住宅用家屋 of 50 m² or more that
the individual lives in (租特令 第四十一条): 保存 千分の一・五 (租特 第七十二条の二), 移転 by sale 千分の三 when built on or
after 1982-01-01 (租特 第七十三条, 租特令 第四十二条第一項第二号; both to 2027-03-31; the seismic-certificate branch needs a
fact the record does not carry). Facts read from purchases[]: `jpGetCause` (新築 / 新築以外), `jpHouseUsage`, `areaM2`,
`jpBuiltDate`; without them the ordinary 2 %. -/
def regCharges (g : CanonGlobal) : List Charge :=
  let raw := TaxKernel.K.«purchases».arr g.raw
  (g.purchases.zipIdx.filter fun (p, _) => duty2.kinds.contains p.kind || duty3.kinds.contains p.kind).map fun (p, i) =>
    let j := raw[i]?.getD Lean.Json.null
    let v := if p.assessed > 0 then p.assessed else p.price
    let base := if v ≤ 0 then 0 else max 1000 (v / 1000 * 1000)
    let own := p.kind == .home && TaxKernel.K.«entity».str g.raw == "household" &&
      TaxKernel.K.«jpHouseUsage».str j == "住宅（自己居住用）" && TaxKernel.K.«areaM2».int j (-1) ≥ 50
    let cause := TaxKernel.K.«jpGetCause».str j
    let r : Int × String × String :=
      if p.kind == .land then (1500, "登録免許税 (land 1.5 %)", "租税特別措置法 第七十二条第一項第一号")
      else if cause == "新築" then
        (if own then (150, "登録免許税 (住宅用家屋 保存登記 0.15 %)", "租税特別措置法 第七十二条の二; 同施行令 第四十一条")
         else (400, "登録免許税 (buildings 保存登記 0.4 %)", "登録免許税法 別表第一 第一号 (一)"))
      else if own && cause == "新築以外" && acquisitionBuiltDate j > 0 then
        (300, "登録免許税 (住宅用家屋 移転登記 0.3 %)", "租税特別措置法 第七十三条; 同施行令 第四十二条")
      else (2000, "登録免許税 (buildings 2 %)", "登録免許税法 別表第一 第一号 (二) ハ")
    let tax := if base ≤ 0 then 0 else max 1000 (base * r.1 / 100000 / 100 * 100)
    charge .transactions r.2.1 p.price (fun _ => base) (fun _ => tax)
      (event := s!"purchase {i + 1}") (level := .central)
      (statute := r.2.2 ++ "; 課税標準 登録免許税法 第十条第一項, 附則第七条 (固定資産課税台帳の価格)")

def fam1 : Family :=
  { name := "4400 transfer duties on property", covers := [.transactions],
    run := fun _ g _ =>
      acquisitionCharges g false
      ++ acquisitionCharges g true
      ++ regCharges g }

/-- 印紙税法 別表第一 第一号 (契約金額 1万円未満 非課税; 10万円以下 200円) and 租特 art. 91 (1) (reduced rates for
不動産譲渡契約書 made 2014-04-01 .. 2027-03-31), one copy, by the contract amount (the price). -/
def inshi (amt : Int) : Int :=
  if amt < 10000 then 0 else if amt ≤ 500000 then 200 else if amt ≤ 1000000 then 500
  else if amt ≤ 5000000 then 1000 else if amt ≤ 10000000 then 5000 else if amt ≤ 50000000 then 10000
  else if amt ≤ 100000000 then 30000 else if amt ≤ 500000000 then 60000 else if amt ≤ 1000000000 then 160000
  else if amt ≤ 5000000000 then 320000 else 480000
def inshiF : Family :=
  { name := "4400 印紙税 (不動産譲渡契約書)", covers := [.transactions],
    run := fun _ g _ => (g.purchases.zipIdx.filter fun (p, _) => p.kind.isRealEstate).map fun (p, i) =>
      charge .transactions "印紙税 (不動産譲渡契約書)" p.price id (fun _ => inshi p.price) (event := s!"purchase {i + 1}")
        (statute := "印紙税法 別表第一 第一号; 租税特別措置法 art. 91 (1) (one copy)") }

def families : List Family := [fam0, fam1, inshiF]

def acquisitionUnsupported (g : CanonGlobal) : List String :=
  if g.purchases.any (fun p => JpGlobal.JpPlace.ofText p.region == JpGlobal.JpPlace.tokyo || JpGlobal.JpPlace.ofText p.region == JpGlobal.JpPlace.tokyo) then
    ["Tokyo acquisition: complete standalone dated statutory assessment used for recognised profiles. Adjacent/integrated acquisitions within one year, ownership shares, exceptional valuation, housing deductions require final own-use/area/construction; qualifying relief is ordinarily claimed unless explicitly declined with boolean false; land housing credits need further facts. Other profiles retain the previous price-based convention; final assessed value/date/classification are required."] ++
      (if (TaxKernel.K.«purchases».arr g.raw).any (fun j => TaxKernel.K.«jpGetCause».str j == "新築") then
        ["Tokyo acquisition: new housing under73-14(1) does not require personal own-use. Supplied area is the final whole-unit statutory area; rented independent-unit and certified new long-term-house status require final legal classification. Certified13m branch needs registered construction date; mixed units, related acquisitions, additions/remodelling and new-construction registration treatment require further facts."] else [])
  else []

def absent : List Absent :=
  []

def notes : List String := ["JP 4100 convention: 固定資産税 1.4 % (地方税法 art. 350 (1)) of the 台帳 price (art. 349), input as the asset's `assessed` value (else `value`), on the owner at 1 January (art. 343, 359); art. 351 免税点 and art. 349-3-2 reductions not applied"]

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  acquisitionUnsupported g ++ (if g.assets.any (fun a => a.kind == .home || a.kind == .land) then ["residential land base reductions (地方税法 349-3-2: 1/6, 1/3) and new-house reductions not modelled"] else [])
  ++ (if !g.purchases.isEmpty then ["登録免許税: the base is the fixed-asset assessed value (`assessed`; the price when it is not given); 住宅用家屋 0.15 % / 0.3 % (租特 72の2, 73) need jpGetCause, jpHouseUsage, areaM2 and jpBuiltDate; 印紙税: one copy of the contract (the buyer's)"] else [])
  ++ (if g.assets.any (fun a => (a.kind == .home || a.kind == .land) && a.statutoryValue < 300000) then ["地方税法 art. 351 免税点 (land < 300,000, houses < 200,000 yen per owner and municipality) not applied: the canonical home does not split land and house"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard prop0.amount { kind := .home, value := 10000000 } == 140000
#guard duty0.amount { kind := .land, price := 10000000 } == 300000
-- 印紙税法 別表第一 第一号 and 租特 art. 91 (1): the band edges
#guard inshi 9999 == 0
#guard inshi 10000 == 200
#guard inshi 500000 == 200
#guard inshi 500001 == 500
#guard inshi 10000000 == 5000
#guard inshi 10000001 == 10000
#guard inshi 100000000 == 30000
#guard inshi 100000001 == 60000
#guard inshi 5000000001 == 480000

end JpGlobal.Property
