import VnGlobal.Pit
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# National special consumption tax on declared statutory events, 2025 and 2026

Held original Vietnamese texts:
* vn/law/sct/vn_vbhn08_2022_sct.pdf, 08/VBHN-VPQH, 25 January 2022,
  official Gazette 931+932, 21 December 2022, https://congbao.chinhphu.vn/
  SHA256 4aaca7a3929701712f2c504dde8b14e852dd02546c2a7fe2fc3572be7001ef7e.
  The archive records the Gazette edition but not its original deep download URL.
* vn/law/sct/vn_vbhn111_2026_sct_law66.docx, 111/VBHN-VPQH, 20 May 2026,
  https://congbaocdn.chinhphu.vn/180507251028987904/2026/6/2/469594-1780306662_1780362419_signed.docx
  SHA256 9000aa87086ff5d4b9d6da6f31947e776fd095be1fb7fc94e9dc5beac2e77bdb.
Law66 art11: "có hiệu lực thi hành từ ngày 01 tháng 01 năm 2026".

Conditions: [modelled] year, statutory goods/service class, engine/seats/fuel,
air-conditioner capacity, domestic-export exclusion, statutory rate.
[input flag] taxpayerScopeConfirmed declares the producer/importer/service-provider
liability under both texts art4: "tổ chức, cá nhân sản xuất ... nhập khẩu hàng hóa
và kinh doanh dịch vụ". statutoryBaseConfirmed declares the final art6 base in VND,
including retained surcharges, related-party floor, customs/additional duties where
applicable, excluding SCT/EPT/VAT: "chưa có thuế tiêu thụ đặc biệt, chưa có thuế bảo vệ
môi trường và chưa có thuế giá trị gia tăng". This is not consumer retail expenditure.
[input flag] noCreditOrReduction declares no art8-9 (2025)/art9-10 (2026) credit or
reduction. A false or absent declaration is unpriced, not a computed zero.
[input flag] directExportConfirmed declares all conditions of art3(1) 2025 or
art3(1)(a) 2026: "trực tiếp xuất khẩu ... hoặc bán, ủy thác ... để xuất khẩu".
[input flag] noOtherExemption (default false) is required unless direct export applies.
[not modelled] other art3 exemption eligibility, refunds, input/import credits,
related-party valuation itself, and petroleum (the existing dated family handles it).
Events must be additional transactions not duplicated in consumption. Both companies
and natural-person producers/providers use the same top-level vnSctEvents array.
All rules here are national; no local rate is inferred.
-/
namespace VnGlobal.CoverageSct
open TaxKernel TaxKernel.Global Lean

def events (g : CanonGlobal) : List Json := (TaxKernel.K.«vnSctEvents».arr g.raw).toList

/-- Both tables I.4(a): "từ 1.500 cm3 trở xuống 35"; "trên 1.500 ... 2.000 ... 40";
"trên 2.000 ... 2.500 ... 50"; "trên 2.500 ... 3.000 ... 60";
"trên 3.000 ... 4.000 ... 90"; "trên 4.000 ... 5.000 ... 110";
"trên 5.000 ... 6.000 ... 130"; "trên 6.000 cm3 150". Percent, 2025/2026. -/
def passengerBp (cc : Int) : Int :=
  if cc <= 1500 then 3500 else if cc <= 2000 then 4000 else if cc <= 2500 then 5000
  else if cc <= 3000 then 6000 else if cc <= 4000 then 9000 else if cc <= 5000 then 11000
  else if cc <= 6000 then 13000 else 15000

def vehicleBp (j : Json) : Option Int := do
  let seats := TaxKernel.K.«seats».int j
  let cc := TaxKernel.K.«engineCcm».int j
  let fuel := TaxKernel.K.«fuelClass».str j
  let mixed := TaxKernel.K.«vnSctClass».str j == "mixedPassengerCargo"
  if !mixed && seats <= 0 then none else
  -- Both art2/table I.4: "dưới 24 chỗ"; table I.4(b) "10 đến dưới 16 ... 15",
  -- I.4(c) "16 đến dưới 24 ... 10"; mixed I.4(d): "2.500 ... 15", "3.000 ... 20", ">3.000 ... 25".
  if !mixed && seats >= 24 then some 0 else
  if fuel == "battery" then
    -- 2025 I.4(g)(1), 2026 I.4(g): "9 chỗ trở xuống ... 3", "10 đến dưới 16 ... 2",
    -- "16 đến dưới 24 ... 1", mixed "vừa chở người, vừa chở hàng ... 2" (percent).
    some (if mixed then 200 else if seats <= 9 then 300 else if seats < 16 then 200 else 100)
  else if fuel == "otherElectric" then
    -- Both I.4(g), electric other: "9 chỗ ... 15", "10 ... 16 ... 10",
    -- "16 ... 24 ... 5", mixed "vừa chở người, vừa chở hàng ... 10".
    some (if mixed then 1000 else if seats <= 9 then 1500 else if seats < 16 then 1000 else 500)
  else if cc <= 0 then none else
    let ordinary := if mixed then (if cc <= 2500 then 1500 else if cc <= 3000 then 2000 else 2500)
      else if seats <= 9 then passengerBp cc else if seats < 16 then 1500 else 1000
    -- Both I.4(e): "Bằng 50% mức thuế suất ... cùng loại" for biofuel.
    -- Both I.4(dd): "Bằng 70% mức thuế suất ... cùng loại"; qualifying hybrid
    -- conditions differ: explicit year-specific legal classification required.
    if fuel == "ordinary" then some ordinary
    else if fuel == "biofuel" then some (ordinary / 2)
    else if fuel == "qualifiedHybrid" && TaxKernel.K.«yearSpecificHybridEligibilityConfirmed».bool j
      then some (ordinary * 7 / 10)
    else none

def rate (year : Nat) (j : Json) : Option Int :=
  match TaxKernel.K.«vnSctClass».str j with
  -- Both tables I.1 "xì gà ... chế phẩm khác ... 75"; 2026 absolute amounts begin 2027.
  | "tobaccoOther" | "cigar" => some 7500
  | "passengerCar" | "mixedPassengerCargo" => vehicleBp j
  -- Both tables I.4(h): "Xe ... nhà ở lưu động ... 75"; 2025 from 2018.
  | "motorhome" => some 7500
  -- Both art2(1)(dd) and table I.5: "dung tích xi lanh trên 125 cm3 ... 20".
  | "motorcycle" => if TaxKernel.K.«engineCcm».int j <= 0 then none
      else some (if TaxKernel.K.«engineCcm».int j <= 125 then 0 else 2000)
  -- Both table I.6/I.7: "Tàu bay [2026 Máy bay, trực thăng, tàu lượn] ... 30"; "Du thuyền ... 30".
  | "aircraft" | "yacht" => some 3000
  -- 2025 art2(1)(h)/I.9: "công suất từ 90.000 BTU trở xuống ... 10".
  -- 2026 art2(1)(h)/I.9: "công suất trên 24.000 BTU đến 90.000 BTU ... 10";
  -- transport-only design is excluded and must be explicitly declared.
  | "airConditioner" =>
      let btu := TaxKernel.K.«capacityBtu».int j
      if btu <= 0 then none else
      some (if btu > 90000 || (year == 2026 &&
        (btu <= 24000 || TaxKernel.K.«transportOnlyDesign».bool j)) then 0 else 1000)
  -- Both tables I.10 "Bài lá ... 40"; I.11 "Vàng mã, hàng mã ... 70".
  -- 2026 art2(1)(k): "không bao gồm ... đồ chơi trẻ em và đồ dùng dạy học".
  | "playingCards" => some 4000
  | "votivePaper" => some (if year == 2026 && TaxKernel.K.«childToyOrTeachingMaterial».bool j then 0 else 7000)
  -- Both tables II: "vũ trường 40"; "mát-xa, ka-ra-ô-kê 30"; "ca-si-nô ... 35";
  -- "đặt cược 30"; "gôn 20"; "xổ số 15". Percent, 2025/2026.
  | "dance" => some 4000
  | "massage" | "karaoke" => some 3000
  | "casino" => some 3500
  | "betting" => some 3000
  | "golf" => some 2000
  | "lottery" => some 1500
  | _ => none

/-- Art3 in both held texts begins "Hàng hóa ... khoản 1 Điều 2";
the direct-export exclusion does not cover the services in art2(2). -/
def goodsEvent (j : Json) : Bool :=
  !(["dance", "massage", "karaoke", "casino", "betting", "golf", "lottery"].contains (TaxKernel.K.«vnSctClass».str j))

def ready (g : CanonGlobal) (j : Json) : Bool :=
  (g.year == 2025 || g.year == 2026) && (rate g.year j).isSome &&
  (j.getObjValAs? Int "statutoryBase").isOk && TaxKernel.K.«statutoryBase».int j >= 0 &&
  TaxKernel.K.«statutoryBaseConfirmed».bool j && TaxKernel.K.«taxpayerScopeConfirmed».bool j &&
  TaxKernel.K.«noCreditOrReduction».bool j &&
  (!TaxKernel.K.«directExportConfirmed».bool j || goodsEvent j) &&
  (TaxKernel.K.«noOtherExemption».bool j || TaxKernel.K.«directExportConfirmed».bool j)

def families : List Family :=
  [{ name := "5121 statutory special consumption events", covers := [.excise],
     run := fun _ g _ => (events g).zipIdx.filterMap fun (j, i) =>
       if !ready g j then none else
       some (charge .excise "SCT statutory events / Thuế tiêu thụ đặc biệt" (TaxKernel.K.«statutoryBase».int j)
         (fun b => if TaxKernel.K.«directExportConfirmed».bool j then 0 else b)
         (fun b => divR .down (b * (rate g.year j).getD 0) BP)
         (event := s!"statutory event {i + 1}: {TaxKernel.K.«vnSctClass».str j}")
         (statute := if g.year == 2025 then "08/VBHN-VPQH2022 arts2-7; quoted held table and declared statutory base"
           else "111/VBHN-VPQH2026 arts2-8,11; quoted held table and declared statutory base")) }]

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  if (events g).any (fun j => !ready g j) then
    ["5121 statutory event unpriced: require year2025/2026, exact legal class/attributes, nonnegative statutory base, taxpayer and valuation confirmations, and no credit/reduction or other exemption; do not duplicate consumption"]
  else []
end VnGlobal.CoverageSct
