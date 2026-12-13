import VnGlobal.Sub
import VnGlobal.Model
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-! # Viet Nam 2026: VAT (5111), special consumption tax and environmental protection tax (5121). Builder 3, sixth session.
Research D2 (`y2026/research/vn.json` entries 3-4):
* VAT: rates and the 2-point cut to 8 % (Nghị quyết 204/2025/QH15, to 31.12.2026) as in the 2025 model's second period;
  petrol and diesel not subject to output VAT from 16.4.2026 (Nghị quyết 19/2026/QH16 art. 2, B; to 31.12.2026 by Nghị
  quyết 34/2026/NQ-CP and 43/2026/NQ-CP art. 2, A).
* SCT: Luật 66/2025/QH15 (from 1.1.2026), official consolidation111/VBHN-VPQH20May2026 art8(1), I.8:
  petrol10%, E5 8%, E10 7% read from the original table; other product rates not re-read here. Petrol 0 % from 16.4 to 30.6.2026 (Nghị quyết
  19/2026/QH16 art. 3, B) and from 1.11.2026 (Nghị quyết 45/2026/NQ-CP art. 1, A); the Law 66 rates from 1.7 to 31.10.2026.
* EPT: petrol 2,000, diesel 1,000 VND a litre to 15.4.2026 (Nghị quyết 109/2025/UBTVQH15, A); 0 from 16.4 to 31.12.2026
  (Nghị quyết 19/2026/QH16 art. 1; 34, 43/2026/NQ-CP). With EPT 0 and no VAT, the petrol SCT base from 1.7.2026 deducts
  neither (Điều 6). -/

namespace VnGlobal.Y2026
open TaxKernel TaxKernel.Global

def vatFuel0 : Vat :=
  { VnGlobal.Consumption.vat with
    name := "Thuế giá trị gia tăng (xăng, dầu không chịu thuế GTGT đầu ra từ 16/4/2026)",
    classOf := fun gd => match gd with
      | .petrol | .diesel => .zero
      | gd2 => VnGlobal.Consumption.vat.classOf gd2 }

-- provenance: property (well-formedness of the parameter record)
theorem vatFuel0_valid : TaxKernel.Global.Vat.wf vatFuel0 = true := by decide

def vatStatute26 : String := "Luật Thuế GTGT 48/2024/QH15 Điều 9 khoản 2-3; Nghị quyết 204/2025/QH15 (8 % to 31.12.2026)"

def vnVat26 : DatedVat :=
  { periods := [{ vat := VnGlobal.Consumption.vat, statute := vatStatute26 },
                { start := some (TaxKernel.Global.CalDay.ymd 2026 4 16), vat := vatFuel0,
                  statute := vatStatute26 ++ "; Nghị quyết 19/2026/QH16 art. 2, Nghị quyết 43/2026/NQ-CP art. 2: petrol and diesel nooutputVAT 16.4-31.12.2026 withinputVATcredit retained; readofficialMOIT15April2026 quotingResolution19/2026/QH16art2, extendedby34/43" }] }

/- Official111/VBHN-VPQH,20May2026, Law66 arts6,8(1), tableI.8:
"a) Xăng | 10"; "b) Xăng E5 | 8"; "c) Xăng E10 | 7" (table header: percent).
https://congbaocdn.chinhphu.vn/180507251028987904/2026/6/2/469594-1780306662_1780362419_signed.docx
Held official copy SHA2569000aa87086ff5d4b9d6da6f31947e776fd095be1fb7fc94e9dc5beac2e77bdb.
Article11(1)-(2) starts Law66 and repeals Law27 on1January2026;2025 rates remain under Law27. -/
def sctSt26 : String := "Luật Thuế tiêu thụ đặc biệt 66/2025/QH15, official111/VBHN-VPQH20May2026 arts6,8(1), tableI.8 (petrol rates read; other product rates not re-read) "

/-- Petrol SCT rules, Law 66 rates, in force on `[vf, vt)`; `ept` and `v` as the base deducts them on those dates. -/
def petrol26 (vf vt : Option TaxKernel.Global.CalDay) (note : String) (e5 e10 e0 : Int) (v : Vat) : List ExciseRule :=
  [({ VnGlobal.Consumption.sctRule .petrol "e5" "Thuế tiêu thụ đặc biệt (xăng E5)" "" 800 e5 with
      validFrom := vf, validTo := vt, statute := sctSt26 ++ "xăng E5 8 %" ++ note } : ExciseRule).withVat v,
   ({ VnGlobal.Consumption.sctRule .petrol "e10" "Thuế tiêu thụ đặc biệt (xăng E10)" "" 700 e10 with
      validFrom := vf, validTo := vt, statute := sctSt26 ++ "art8(1), tableI.8(c): xăng E10 7 %" ++ note } : ExciseRule).withVat v,
   ({ VnGlobal.Consumption.sctRule .petrol "" "Thuế tiêu thụ đặc biệt (xăng)" "" 1000 e0 with
      validFrom := vf, validTo := vt, statute := sctSt26 ++ "xăng 10 %" ++ note } : ExciseRule).withVat v]

def sctRules26 : List ExciseRule :=
  petrol26 none (some (TaxKernel.Global.CalDay.ymd 2026 4 16)) " (to 15.4.2026)" 1900 1800 2000 VnGlobal.Consumption.vat
  ++ petrol26 (some (TaxKernel.Global.CalDay.ymd 2026 7 1)) (some (TaxKernel.Global.CalDay.ymd 2026 11 1)) " (1.7-31.10.2026; 0 % 16.4-30.6.2026, Nghị quyết 19/2026/QH16 art. 3, and from 1.11.2026, Nghị quyết 45/2026/NQ-CP art. 1)" 0 0 0 vatFuel0
  ++ (VnGlobal.Consumption.sctRules.filter (·.good != .petrol)).map fun e =>
       { e with statute := e.statute ++ "; 2026: " ++ sctSt26 ++ "keeps the rate" }

def sctCharges26 (g : CanonGlobal) : List Charge :=
  (consumptionX g).flatMap fun (s, x) =>
    ((sctRules26.filter (·.appliesTo g.year s x)).take 1).map (VnGlobal.Consumption.sctCharge · g.year s x)

def eptSt26 : String := "Luật Thuế bảo vệ môi trường 57/2010/QH12; Nghị quyết 109/2025/UBTVQH15 Điều 1 (2026 amounts = 2025) to 15.4.2026; 0 from 16.4.2026 (Nghị quyết 19/2026/QH16 art. 1; 34, 43/2026/NQ-CP): "

def eptRules26 : List ExciseRule :=
  VnGlobal.Consumption.eptRules.map fun e =>
    { e with validTo := some (TaxKernel.Global.CalDay.ymd 2026 4 16), statute := e.statute.replace VnGlobal.Consumption.eptStatute eptSt26 }

/-- Law 48/2024/QH15 art. 9(2)(n) gives social-housing rent 5%.
Art. 9(4) requires supplies with different VAT rates to be stated by rate.
The existing dated VAT table supplies each ordinary line's 2026 rate. -/
def socialHousingActive26 (g : CanonGlobal) : Bool :=
  (consumptionX g).any fun (s, x) => s.good == .rent && VnGlobal.VnSub.ofText x.sub == VnGlobal.VnSub.«vnSocialHousing»

def vatDate26 (d : String) : Bool :=
  d.startsWith "2026-" && (dayOfYear? 2026 d).isSome

def socialHousingReady26 (g : CanonGlobal) : Bool :=
  let rows := consumptionX g
  let globalDate := TaxKernel.K.«date».str g.raw
  g.year == 2026 && !rows.isEmpty && socialHousingActive26 g &&
    rows.all (fun (s, x) =>
      let d := if x.date.text == TaxKernel.Global.DateIn.absent.text then globalDate else x.date.text
      s.amount >= 0 && !x.imported &&
      (VnGlobal.VnSub.ofText x.sub == VnGlobal.VnSub.unstated || (s.good == .rent &&
        (VnGlobal.VnSub.ofText x.sub == VnGlobal.VnSub.«vnSocialHousing» || VnGlobal.VnSub.ofText x.sub == VnGlobal.VnSub.«vnOrdinaryRealEstate»))) &&
      (if d == "" then s.good != .petrol && s.good != .diesel else vatDate26 d))

def socialHousingBasket26 (g : CanonGlobal) : List Charge :=
  if !socialHousingReady26 g then [] else
    let globalDate := TaxKernel.K.«date».str g.raw
    let due := isum ((consumptionX g).map fun (s, x) =>
      let d := if x.date.text == TaxKernel.Global.DateIn.absent.text then globalDate else x.date.text
      let v := if d == "" then VnGlobal.Consumption.vat else
        (vnVat26.vatOn 2026 d).getD VnGlobal.Consumption.vat
      let bp := if s.good == .rent && VnGlobal.VnSub.ofText x.sub == VnGlobal.VnSub.«vnSocialHousing» then 500 else v.rateOf s.good
      divR .down (s.amount * bp) (BP + bp))
    [charge .vat "Thuế giá trị gia tăng (nhà ở xã hội và hàng hóa, dịch vụ khác)"
      (isum (g.consumption.map (·.amount))) id (fun _ => due)
      (eventTag := some .basket) (bearer := .consumer)
      (statute := "Luật Thuế giá trị gia tăng 48/2024/QH15 Điều 9 khoản 2 điểm n, khoản 3-4; Nghị quyết 204/2025/QH15")]

/-- Law 48/2024 art. 9(3) keeps the 10% ordinary rate for products excluded
from the temporary reduction; Decree 174/2025 art. 1(1)(a) lists metal products.
This route prices one declared domestic metal-product basket line in 2026. -/
def metalProductActive26 (g : CanonGlobal) : Bool :=
  (consumptionX g).any fun (s, x) => s.good == .other && VnGlobal.VnSub.ofText x.sub == VnGlobal.VnSub.«vnMetalProduct»

def metalProductReady26 (g : CanonGlobal) : Bool :=
  let d := TaxKernel.K.«date».str g.raw
  g.year == 2026 && (d == "" || vatDate26 d) &&
    (consumptionX g).length == 1 &&
    (consumptionX g).all (fun (s, x) =>
      s.good == .other && VnGlobal.VnSub.ofText x.sub == VnGlobal.VnSub.«vnMetalProduct» &&
      s.amount >= 0 && !x.imported && (x.date.text == TaxKernel.Global.DateIn.absent.text || vatDate26 x.date.text))

def metalProductBasket26 (g : CanonGlobal) : List Charge :=
  if !metalProductReady26 g then [] else
    let due := isum ((consumptionX g).map fun (s, _) => divR .down (s.amount * 1000) 11000)
    [charge .vat "Thuế giá trị gia tăng (sản phẩm kim loại)"
      (isum (g.consumption.map (·.amount))) id (fun _ => due)
      (eventTag := some .basket) (bearer := .consumer)
      (statute := "Luật Thuế giá trị gia tăng 48/2024/QH15 Điều 9 khoản 3; Nghị định 174/2025/NĐ-CP Điều 1 khoản 1 điểm a: sản phẩm kim loại không thuộc nhóm giảm 8%")]

/-- Law 48/2024 art. 5(8), art. 9(3) and Decree 174/2025 art. 1(1)(a):
one declared ordinary nonlife insurance premium outside the exempt classes is 10%. -/
def nonlifeOrdinaryActive26 (g : CanonGlobal) : Bool :=
  VnGlobal.Consumption.vnNonlifeOrdinaryActive g

def nonlifeOrdinaryReady26 (g : CanonGlobal) : Bool :=
  let d := TaxKernel.K.«date».str g.raw
  g.year == 2026 && (d == "" || vatDate26 d) &&
    (consumptionX g).length == 1 &&
    (consumptionX g).all (fun (s, x) =>
      s.good == .insurance && VnGlobal.VnSub.ofText x.sub == VnGlobal.VnSub.«vnNonlifeOrdinary» &&
      s.amount >= 0 && !x.imported && (x.date.text == "" || vatDate26 x.date.text))

def nonlifeOrdinaryBasket26 (g : CanonGlobal) : List Charge :=
  if !nonlifeOrdinaryReady26 g then [] else
    let due := isum ((consumptionX g).map fun (s, _) => divR .down (s.amount * 1000) 11000)
    [charge .vat "Thuế giá trị gia tăng (bảo hiểm phi nhân thọ thông thường)"
      (isum (g.consumption.map (·.amount))) id (fun _ => due)
      (eventTag := some .basket) (bearer := .consumer)
      (statute := "Luật Thuế giá trị gia tăng 48/2024/QH15 Điều 5 khoản 8, Điều 9 khoản 3; Nghị định 174/2025/NĐ-CP Điều 1 khoản 1 điểm a: bảo hiểm không thuộc nhóm giảm 8%")]

/-- Law 48/2024 art. 5(15) excludes declared domestic textbook distribution
from VAT on the 2026 key, alongside the existing 2025 H2 scoped route. -/
def textbookActive26 (g : CanonGlobal) : Bool :=
  VnGlobal.Consumption.vnTextbookActive g

def textbookReady26 (g : CanonGlobal) : Bool :=
  let d := TaxKernel.K.«date».str g.raw
  g.year == 2026 && (d == "" || vatDate26 d) &&
    (consumptionX g).length == 1 &&
    (consumptionX g).all (fun (s, x) =>
      s.good == .books && VnGlobal.VnSub.ofText x.sub == VnGlobal.VnSub.«vnTextbook» &&
      s.amount >= 0 && !x.imported && (x.date.text == TaxKernel.Global.DateIn.absent.text || vatDate26 x.date.text))

def textbookBasket26 (g : CanonGlobal) : List Charge :=
  if !textbookReady26 g then [] else
    [charge .vat "Thuế giá trị gia tăng (sách giáo khoa)"
      (isum (g.consumption.map (·.amount))) id (fun _ => 0)
      (eventTag := some .basket) (bearer := .consumer)
      (statute := "Luật Thuế giá trị gia tăng 48/2024/QH15 Điều 5 khoản 15: phát hành sách giáo khoa không thuộc đối tượng chịu thuế")]

/-- Law 48/2024 art. 9(2)(a), (3) excludes bottled drinking water from the
clean-water 5% class; Decree 174/2025 art. 1 gives eligible supplies 8% in 2026. -/
def bottledWaterActive26 (g : CanonGlobal) : Bool :=
  VnGlobal.Consumption.vnBottledWaterActive g

def bottledWaterReady26 (g : CanonGlobal) : Bool :=
  let d := TaxKernel.K.«date».str g.raw
  g.year == 2026 && (d == "" || vatDate26 d) &&
    (consumptionX g).length == 1 &&
    (consumptionX g).all (fun (s, x) =>
      s.good == .water && VnGlobal.VnSub.ofText x.sub == VnGlobal.VnSub.«vnBottledWaterEligible» &&
      s.amount >= 0 && !x.imported && (x.date.text == TaxKernel.Global.DateIn.absent.text || vatDate26 x.date.text))

def bottledWaterBasket26 (g : CanonGlobal) : List Charge :=
  if !bottledWaterReady26 g then [] else
    let due := isum ((consumptionX g).map fun (s, _) => divR .down (s.amount * 800) 10800)
    [charge .vat "Thuế giá trị gia tăng (nước uống đóng chai đủ điều kiện)"
      (isum (g.consumption.map (·.amount))) id (fun _ => due)
      (eventTag := some .basket) (bearer := .consumer)
      (statute := "Luật Thuế giá trị gia tăng 48/2024/QH15 Điều 9 khoản 2 điểm a, khoản 3; Nghị định 174/2025/NĐ-CP Điều 1 khoản 2 điểm a: nhóm đủ điều kiện áp dụng 8%")]

/-- Law 48/2024 art. 5(16) excludes declared domestic public passenger
bus, tram and inland-waterway services from VAT on the 2026 key. -/
def publicTransitActive26 (g : CanonGlobal) : Bool :=
  (consumptionX g).any fun (s, x) =>
    s.good == .transport && VnGlobal.VnSub.ofText x.sub == VnGlobal.VnSub.«vnPublicBusTramInlandWaterway»

def publicTransitReady26 (g : CanonGlobal) : Bool :=
  let d := TaxKernel.K.«date».str g.raw
  g.year == 2026 && (d == "" || vatDate26 d) &&
    (consumptionX g).length == 1 &&
    (consumptionX g).all (fun (s, x) =>
      s.good == .transport && VnGlobal.VnSub.ofText x.sub == VnGlobal.VnSub.«vnPublicBusTramInlandWaterway» &&
      s.amount >= 0 && !x.imported && (x.date.text == TaxKernel.Global.DateIn.absent.text || vatDate26 x.date.text))

def publicTransitBasket26 (g : CanonGlobal) : List Charge :=
  if !publicTransitReady26 g then [] else
    [charge .vat "Thuế giá trị gia tăng (vận chuyển hành khách công cộng)"
      (isum (g.consumption.map (·.amount))) id (fun _ => 0)
      (eventTag := some .basket) (bearer := .consumer)
      (statute := "Luật Thuế giá trị gia tăng 48/2024/QH15 Điều 5 khoản 16: vận chuyển hành khách công cộng bằng xe buýt, tàu điện, phương tiện thủy nội địa không thuộc đối tượng chịu thuế")]

/-- Law 149/2025 art. 1(1)(a), effective 2026, preserves the exclusion for
the original producer's own unprocessed crop/livestock/fish supply. -/
def farmerOwnProductionActive26 (g : CanonGlobal) : Bool :=
  VnGlobal.Consumption.vnFarmerOwnProductionActive g

def farmerOwnProductionReady26 (g : CanonGlobal) : Bool :=
  let d := TaxKernel.K.«date».str g.raw
  g.year == 2026 && (d == "" || vatDate26 d) &&
    (consumptionX g).length == 1 &&
    (consumptionX g).all (fun (s, x) =>
      s.good == .food && VnGlobal.VnSub.ofText x.sub == VnGlobal.VnSub.«vnFarmerUnprocessed» &&
      s.amount >= 0 && !x.imported && (x.date.text == TaxKernel.Global.DateIn.absent.text || vatDate26 x.date.text))

def farmerOwnProductionBasket26 (g : CanonGlobal) : List Charge :=
  if !farmerOwnProductionReady26 g then [] else
    [charge .vat "Thuế giá trị gia tăng (sản phẩm chưa chế biến do người sản xuất bán ra)"
      (isum (g.consumption.map (·.amount))) id (fun _ => 0)
      (eventTag := some .basket) (bearer := .consumer)
      (statute := "Luật Thuế giá trị gia tăng 48/2024/QH15 Điều 5 khoản 1; Luật 149/2025/QH15 Điều 1 khoản 1 điểm a: sản phẩm chưa chế biến do tổ chức, cá nhân tự sản xuất bán ra không thuộc đối tượng chịu thuế")]

/-- Law 48/2024 art. 5(15) excludes publishing and distribution of a
declared newspaper in 2026. -/
def newspaperActive26 (g : CanonGlobal) : Bool :=
  VnGlobal.Consumption.vnNewspaperActive g

def newspaperReady26 (g : CanonGlobal) : Bool :=
  let d := TaxKernel.K.«date».str g.raw
  g.year == 2026 && (d == "" || vatDate26 d) &&
    (consumptionX g).length == 1 &&
    (consumptionX g).all (fun (s, x) =>
      s.good == .newspapers && VnGlobal.VnSub.ofText x.sub == VnGlobal.VnSub.«vnNewspaper» &&
      s.amount >= 0 && !x.imported && (x.date.text == TaxKernel.Global.DateIn.absent.text || vatDate26 x.date.text))

def newspaperBasket26 (g : CanonGlobal) : List Charge :=
  if !newspaperReady26 g then [] else
    [charge .vat "Thuế giá trị gia tăng (báo)"
      (isum (g.consumption.map (·.amount))) id (fun _ => 0)
      (eventTag := some .basket) (bearer := .consumer)
      (statute := "Luật Thuế giá trị gia tăng 48/2024/QH15 Điều 5 khoản 15: xuất bản, phát hành báo không thuộc đối tượng chịu thuế")]

def vatFamily26Base : Family :=
  { name := "5111 Thuế giá trị gia tăng (two periods)", covers := [.vat], run := fun opts g ctx =>
    let legacy := (vnVat26.family "Thuế giá trị gia tăng (two periods)").run opts g ctx
    if socialHousingActive26 g then
      (legacy.filter fun ch => !ch.isEvent .basket) ++ socialHousingBasket26 g
    else if metalProductActive26 g then
      (legacy.filter fun ch => !ch.isEvent .basket) ++ metalProductBasket26 g
    else if nonlifeOrdinaryActive26 g then
      (legacy.filter fun ch => !ch.isEvent .basket) ++ nonlifeOrdinaryBasket26 g
    else if textbookActive26 g then
      (legacy.filter fun ch => !ch.isEvent .basket) ++ textbookBasket26 g
    else if bottledWaterActive26 g then
      (legacy.filter fun ch => !ch.isEvent .basket) ++ bottledWaterBasket26 g
    else if publicTransitActive26 g then
      (legacy.filter fun ch => !ch.isEvent .basket) ++ publicTransitBasket26 g
    else if farmerOwnProductionActive26 g then
      (legacy.filter fun ch => !ch.isEvent .basket) ++ farmerOwnProductionBasket26 g
    else if newspaperActive26 g then
      (legacy.filter fun ch => !ch.isEvent .basket) ++ newspaperBasket26 g
    else legacy }

/-- Luật Thuế giá trị gia tăng 48/2024/QH15 Điều 5 khoản 8 lists the insurance outside the tax (life, health,
learner and other insurance of persons, livestock, crop and other agricultural insurance, fishing vessels and
gear, reinsurance, certain oil and gas insurance); other non-life insurance is taxed at the 10 % of Điều 9 khoản 3,
and Nghị quyết 204/2025/QH15 Điều 1 keeps insurance out of the reduction to 8 %. A company sale of good insurance
stated with `insuranceClass` "nonLife" (or `sub` "vnNonlifeOrdinary") is put in the 10 % class for this family;
insurance sales without it stay outside the tax. -/
def nonLifeSales26 (g : CanonGlobal) : CanonGlobal :=
  let raws := (TaxKernel.K.«sales».arr (g.raw.getObjValD TaxKernel.K.«company».name)).toList
  { g with company := { g.company with sales := g.company.sales.zipIdx.map fun (s, i) =>
      let r := raws.getD i Lean.Json.null
      if s.good == .insurance && (TaxKernel.K.«insuranceClass».str r == "nonLife" || TaxKernel.K.«sub».str r == "vnNonlifeOrdinary")
      then { s with good := .rent } else s } }

def vatFamily26 : Family :=
  { vatFamily26Base with run := fun opts g ctx => vatFamily26Base.run opts (nonLifeSales26 g) ctx }

def exciseFamily26 : Family :=
  { name := "5121 Thuế tiêu thụ đặc biệt; thuế bảo vệ môi trường", covers := [.excise],
    run := fun _ g _ => sctCharges26 g ++ exciseRuleCharges eptRules26 g (firstOnly := true) }

def p100 : Spend := { good := .petrol, amount := 2100000, quantity := 100000 }
-- petrol SCT on 2.1 m incl. taxes: to 15.4.2026 as 2025 (EPT 2,000 and VAT 8 % deducted from the base) = 158,585;
-- 1.7-31.10.2026 with neither deducted: 2,100,000 / 1.10 x 10 % = 190,909
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((sctRules26.filter (fun e => e.good == .petrol && e.sub == "")).map (fun e => e.adValorem p100 {})) == [158585, 190909]
#guard ((VnGlobal.Consumption.sctRules.find? (fun e => e.good == .petrol && e.sub == "")).map (fun e => e.adValorem p100 {})) == some 158585
-- the windows: no petrol SCT 16.4-30.6 and from 1.11; Law 66 rates 1.7-31.10
#guard (sctRules26.filter (·.appliesTo 2026 p100 { date := TaxKernel.Global.DateIn.ofString "2026-05-01" })).length == 0
#guard (sctRules26.filter (·.appliesTo 2026 p100 { date := TaxKernel.Global.DateIn.ofString "2026-03-01" })).length == 1
#guard (sctRules26.filter (·.appliesTo 2026 p100 { date := TaxKernel.Global.DateIn.ofString "2026-08-01" })).length == 1
#guard (sctRules26.filter (·.appliesTo 2026 p100 { date := TaxKernel.Global.DateIn.ofString "2026-11-01" })).length == 0
-- VAT on petrol: 8 % to 15.4.2026 (as 2025's second period), none from 16.4.2026; food 8 % throughout
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (vnVat26.vatOn 2026 "2026-04-15").map (fun v => v.rateOf .petrol) == some 800
#guard (vnVat26.vatOn 2026 "2026-05-01").map (fun v => v.rateOf .petrol) == some 0
#guard (vnVat26.vatOn 2026 "2026-05-01").map (fun v => v.rateOf .food) == some 800
#guard (VnGlobal.Consumption.vnVat.vatOn 2025 "2025-12-01").map (fun v => v.rateOf .petrol) == some 800
-- EPT: 2025 amounts to 15.4.2026, none after
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard eptRules26.all (·.validTo == some (TaxKernel.Global.CalDay.ymd 2026 4 16)) && eptRules26.length == VnGlobal.Consumption.eptRules.length
#guard (eptRules26.filter (fun e => e.good == .diesel)).map (fun e => e.dutyOn { good := .diesel, amount := 1000000, quantity := 50000 } {}) == [50000]

end VnGlobal.Y2026
