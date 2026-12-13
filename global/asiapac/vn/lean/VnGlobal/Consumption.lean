import VnGlobal.Sub
import VnGlobal.Pit
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# Vietnam 2025: value added tax (5111); special consumption tax and environmental protection tax (5121, session 9)

Source: Law on VAT No. 48/2024/QH15 (in force 1 July 2025), official consolidated text No. 12/VBHN-VPQH of 06/02/2026
(datafiles.chinhphu.vn, via the laptop route; `vn/law/vat/vbhn12_2026_law48.pdf`, sha256 in `SHA256SUMS`). The
consolidation marks each later amendment with its effective date; provisions changed by Law 149/2025/QH15 from
2026-01-01 are not used.
* **Điều 9 khoản 2**: 5 % on a) clean water, d) unprocessed crop and livestock products, h) medicines and medical devices,
  l) books (other than those of Điều 5 khoản 15); **khoản 3**: 10 % on everything else.
* **Footnote 5 (Nghị quyết số 204/2025/QH15, from 1 July 2025 to 31 December 2026)**: "Giảm 2% thuế suất … khoản 3
  Điều 9 … (còn 8%), trừ … viễn thông, hoạt động tài chính, ngân hàng, chứng khoán, bảo hiểm, kinh doanh bất động sản,
  sản phẩm kim loại, sản phẩm khai khoáng (trừ than), … hàng hóa và dịch vụ chịu thuế tiêu thụ đặc biệt (trừ xăng)".
* **Điều 5** not subject to VAT: 8. life and health insurance, 9. credit services, 10. medical services, 13. teaching.
First half of 2025: Resolution 174/2024/QH15 section 8 and Decree 180/2024/NĐ-CP arts. 1(1)(b), 1(2)(a), 2(1).
The decree says "Giảm ... mức thuế suất 10%, trừ ... Sản phẩm hàng hóa và dịch vụ chịu thuế tiêu thụ đặc biệt" and
"được áp dụng mức thuế suất thuế giá trị gia tăng 8%". The held official SCT consolidation 08/VBHN-VPQH art. 2(1)(g)
lists "Xăng các loại". Petrol therefore remains at 10% through 30 June 2025; Resolution 204/2025/QH15 and Decree
174/2025/NĐ-CP except petrol from that exclusion from 1 July 2025.
-/

namespace VnGlobal.Consumption
open TaxKernel TaxKernel.Global

def vat : Vat :=
  { name := "Thuế giá trị gia tăng", standard := 1000, reduced := 500, reduced2 := 800,
    classOf := fun gd => match gd with
      | .water | .medicines | .books | .newspapers => .reduced
      | .food | .nonAlcoholic | .clothing | .electricity | .gas | .petrol | .diesel | .heatingOil | .transport | .recreation | .restaurants | .hotels | .other => .reduced2
      | .rent => .standard -- ordinary real-estate rental; qualifying social housing has a scoped 5% route
      | .education | .health | .financial | .insurance => .exempt
      | _ => .standard }

-- provenance: property (well-formedness of the parameter record)
theorem vat_valid : TaxKernel.Global.Vat.wf vat = true := by decide

def vatStatute : String := "Luật Thuế GTGT 48/2024/QH15 Điều 5, Điều 9 khoản 2-3; Nghị quyết 204/2025/QH15 (8 % from 1 July 2025)"

def vatH1Base : Vat := { vat with name := "Thuế giá trị gia tăng (đến 30/6/2025)" }

-- provenance: property (well-formedness of the parameter record)
theorem vatH1Base_valid : TaxKernel.Global.Vat.wf vatH1Base = true := by decide
def vatH1 : Vat :=
  { vatH1Base with classOf := fun gd => if gd == .petrol then .standard else vat.classOf gd }

-- provenance: property (well-formedness of the parameter record)
theorem vatH1_valid : TaxKernel.Global.Vat.wf vatH1 = true := by decide

def vatStatuteH1 : String := "Luật Thuế GTGT 13/2008/QH12 (as amended); Nghị quyết 174/2024/QH15 mục 8; Nghị định 180/2024/NĐ-CP Điều 1(1)(b), 1(2)(a), 2(1): petrol subject to special consumption tax retains 10% through 30 June 2025"

/-- Kernel 2.1 `DatedVat`: Law 13/2008 with Resolution 174/2024 to 30 June 2025, Law 48/2024 with Resolution 204/2025 from
1 July 2025. Hand-edited: do not regenerate from `tools/specs/VN_cons.py`. -/
def vnVat : DatedVat :=
  { periods := [{ vat := vatH1, statute := vatStatuteH1 }, { start := some (TaxKernel.Global.CalDay.ymd 2025 7 1), vat := vat, statute := vatStatute }] }

/-- Law48/2024/QH15 arts5/9/11/12/18; Resolution204/2025 and Decree174/2025art1.
Official2024Act: https://congbaocdn.chinhphu.vn/CongBaoCP/VanBan/2024/11/43576/53720-1-20241527-152848-2024-qh15.pdf
Official2025decree: https://congbaocdn.chinhphu.vn/CongBaoCP/VanBan/2025/6/45374/57334-1-2025895-896174-2025-nd-cp.pdf
Only July-December2025. The original farmer exemption applies; the2026 trader
addition and household threshold are not carried backward. Product/provider facts
and actual credit method are explicit. Direct-enterprise method requires annual
sales belowVND1billion, no credit-method election, taxable nongold/silver/gem activity,
and compliant invoicing. Direct revenue is the invoice amount before the temporary
percentage concession, including retained surcharges; input purchases do not reduce
this direct-method charge. Reduction eligibility is supplied, not inferred fromGood.other. -/
def vnDate (date : String) : Bool :=
  match date.splitOn "-" with
  | [ys, ms, ds] =>
    let month := ms.toNat?.getD 0
    let day := ds.toNat?.getD 0
    let days : List Nat := [31,28,31,30,31,30,31,31,30,31,30,31]
    ys == "2025" && ms.length == 2 && ds.length == 2 && month >= 7 && month <= 12
    && day >= 1 && day <= (days[month-1]?).getD 0
  | _ => false

def vnRate (gd : Good) (sub : String) : Option Int :=
  match gd,sub with
  | .other, "vnOrdinaryEligible" | .water, "vnBottledWaterEligible" | .food, "vnProcessedEligible" => some 800
  | .other, "vnMetalProduct" | .communication, "vnTelecom" | .rent, "vnOrdinaryRealEstate"
  | .insurance, "vnNonlifeOrdinary" => some 1000
  | .rent, "vnSocialHousing" | .water, "vnCleanWater" | .medicines, "vnQualifyingMedicine"
  | .books, "vnOrdinaryBook" | .food, "vnTraderUnprocessed" => some 500
  | .books, "vnTextbook" | .newspapers, "vnNewspaper" | .food, "vnFarmerUnprocessed"
  | .insurance, "vnLifeHealth" | .health, "vnMedicalCare"
  | .transport, "vnPublicBusTramInlandWaterway" => some 0
  | _,_ => none

def vnScopedStatute : String := "Law48/2024arts5/9/11/12/18;Decree174/2025art1: explicitJuly-December2025products and accountingmethod; https://congbaocdn.chinhphu.vn/CongBaoCP/VanBan/2024/11/43576/53720-1-20241527-152848-2024-qh15.pdf ; https://congbaocdn.chinhphu.vn/CongBaoCP/VanBan/2025/6/45374/57334-1-2025895-896174-2025-nd-cp.pdf"
def vnBasketActive (g : CanonGlobal) : Bool := (consumptionX g).any fun (_,x) => VnGlobal.VnScope.ofText x.sub == .scoped
def vnRegime (g : CanonGlobal) : String := TaxKernel.K.«vatRegime».str (g.raw.getObjValD TaxKernel.K.«company».name)
def vnBusinessActive (g : CanonGlobal) : Bool := (vnRegime g).startsWith "vn"

/-- The amended Law 13/2008 art. 8(2)(q) taxes Housing-Law social housing at 5%
from 1 July 2013; art. 8(3) leaves ordinary real-estate rent at 10%.
Law 48/2024 art. 18(3) replaces that amended law on 1 July 2025.
Official consolidation: https://congbaocdn.chinhphu.vn/CongBaoCP/VanBan/2016/4/19582/14022-1-01vbhn-vpqh14103pdf -/
def vnH1SingleRentReady (g : CanonGlobal) : Bool :=
  let d := TaxKernel.K.«date».str g.raw
  let dateReady := d.startsWith "2025-" &&
    (match dayOfYear? 2025 d with
      | some day => day < startDay 2025 "2025-07-01"
      | none => false)
  g.year == 2025 && dateReady && (consumptionX g).length == 1 &&
    (consumptionX g).all (fun (s, x) =>
      s.good == .rent && (VnGlobal.VnSub.ofText x.sub == VnGlobal.VnSub.«vnSocialHousing» || VnGlobal.VnSub.ofText x.sub == VnGlobal.VnSub.«vnOrdinaryRealEstate») &&
      s.amount >= 0 && !x.imported && (x.date.text == TaxKernel.Global.DateIn.absent.text || x.date.text == d))

/-- Amended Law 13/2008 art. 8(3) keeps 10% on residual supplies;
Decree 180/2024 art. 1(1)(a) excludes metal products from the temporary 8% reduction.
The metal-product class must be declared for a single domestic H1 2025 basket line. -/
def vnH1SingleMetalReady (g : CanonGlobal) : Bool :=
  let d := TaxKernel.K.«date».str g.raw
  let dateReady := d.startsWith "2025-" &&
    (match dayOfYear? 2025 d with
      | some day => day < startDay 2025 "2025-07-01"
      | none => false)
  g.year == 2025 && dateReady && (consumptionX g).length == 1 &&
    (consumptionX g).all (fun (s, x) =>
      s.good == .other && VnGlobal.VnSub.ofText x.sub == VnGlobal.VnSub.«vnMetalProduct» &&
      s.amount >= 0 && !x.imported && (x.date.text == TaxKernel.Global.DateIn.absent.text || x.date.text == d))

/-- Amended Law 13/2008 art. 5(7), art. 8(3) and Decree 180/2024 art. 1(1)(a):
ordinary nonlife insurance outside the listed exemptions keeps 10% in H1 2025. -/
def vnNonlifeOrdinaryActive (g : CanonGlobal) : Bool :=
  (consumptionX g).any fun (s, x) => s.good == .insurance && VnGlobal.VnSub.ofText x.sub == VnGlobal.VnSub.«vnNonlifeOrdinary»

def vnH1SingleNonlifeReady (g : CanonGlobal) : Bool :=
  let d := TaxKernel.K.«date».str g.raw
  let dateReady := d.startsWith "2025-" &&
    (match dayOfYear? 2025 d with
      | some day => day < startDay 2025 "2025-07-01"
      | none => false)
  g.year == 2025 && dateReady && (consumptionX g).length == 1 &&
    (consumptionX g).all (fun (s, x) =>
      s.good == .insurance && VnGlobal.VnSub.ofText x.sub == VnGlobal.VnSub.«vnNonlifeOrdinary» &&
      s.amount >= 0 && !x.imported && (x.date.text == TaxKernel.Global.DateIn.absent.text || x.date.text == d))

/-- Amended Law 13/2008 art. 5(15) excludes the domestic publishing or
distribution of a declared textbook from VAT in the first half of 2025. -/
def vnTextbookActive (g : CanonGlobal) : Bool :=
  (consumptionX g).any fun (s, x) => s.good == .books && VnGlobal.VnSub.ofText x.sub == VnGlobal.VnSub.«vnTextbook»

def vnH1SingleTextbookReady (g : CanonGlobal) : Bool :=
  let d := TaxKernel.K.«date».str g.raw
  let dateReady := d.startsWith "2025-" &&
    (match dayOfYear? 2025 d with
      | some day => day < startDay 2025 "2025-07-01"
      | none => false)
  g.year == 2025 && dateReady && (consumptionX g).length == 1 &&
    (consumptionX g).all (fun (s, x) =>
      s.good == .books && VnGlobal.VnSub.ofText x.sub == VnGlobal.VnSub.«vnTextbook» &&
      s.amount >= 0 && !x.imported && (x.date.text == TaxKernel.Global.DateIn.absent.text || x.date.text == d))

/-- Circular 219/2013 art. 10(1) places bottled drinking water outside the
clean-water 5% class; Decree 180/2024 art. 1 gives eligible supplies 8% in H1 2025. -/
def vnBottledWaterActive (g : CanonGlobal) : Bool :=
  (consumptionX g).any fun (s, x) => s.good == .water && VnGlobal.VnSub.ofText x.sub == VnGlobal.VnSub.«vnBottledWaterEligible»

def vnH1SingleBottledReady (g : CanonGlobal) : Bool :=
  let d := TaxKernel.K.«date».str g.raw
  let dateReady := d.startsWith "2025-" &&
    (match dayOfYear? 2025 d with
      | some day => day < startDay 2025 "2025-07-01"
      | none => false)
  g.year == 2025 && dateReady && (consumptionX g).length == 1 &&
    (consumptionX g).all (fun (s, x) =>
      s.good == .water && VnGlobal.VnSub.ofText x.sub == VnGlobal.VnSub.«vnBottledWaterEligible» &&
      s.amount >= 0 && !x.imported && (x.date.text == TaxKernel.Global.DateIn.absent.text || x.date.text == d))

/-- `vnFarmerUnprocessed` declares the original producer selling their own
crop/livestock/fish product without processing beyond ordinary preliminary steps.
Amended Law 13/2008 art. 5(1) excludes this declared supply in H1 2025. -/
def vnFarmerOwnProductionActive (g : CanonGlobal) : Bool :=
  (consumptionX g).any fun (s, x) => s.good == .food && VnGlobal.VnSub.ofText x.sub == VnGlobal.VnSub.«vnFarmerUnprocessed»

def vnH1SingleFarmerReady (g : CanonGlobal) : Bool :=
  let d := TaxKernel.K.«date».str g.raw
  let dateReady := d.startsWith "2025-" &&
    (match dayOfYear? 2025 d with
      | some day => day < startDay 2025 "2025-07-01"
      | none => false)
  g.year == 2025 && dateReady && (consumptionX g).length == 1 &&
    (consumptionX g).all (fun (s, x) =>
      s.good == .food && VnGlobal.VnSub.ofText x.sub == VnGlobal.VnSub.«vnFarmerUnprocessed» &&
      s.amount >= 0 && !x.imported && (x.date.text == TaxKernel.Global.DateIn.absent.text || x.date.text == d))

/-- `vnNewspaper` declares publishing or distribution of a listed newspaper.
Amended Law 13/2008 art. 5(15) excludes this supply in H1 2025. -/
def vnNewspaperActive (g : CanonGlobal) : Bool :=
  (consumptionX g).any fun (s, x) => s.good == .newspapers && VnGlobal.VnSub.ofText x.sub == VnGlobal.VnSub.«vnNewspaper»

def vnH1SingleNewspaperReady (g : CanonGlobal) : Bool :=
  let d := TaxKernel.K.«date».str g.raw
  let dateReady := d.startsWith "2025-" &&
    (match dayOfYear? 2025 d with
      | some day => day < startDay 2025 "2025-07-01"
      | none => false)
  g.year == 2025 && dateReady && (consumptionX g).length == 1 &&
    (consumptionX g).all (fun (s, x) =>
      s.good == .newspapers && VnGlobal.VnSub.ofText x.sub == VnGlobal.VnSub.«vnNewspaper» &&
      s.amount >= 0 && !x.imported && (x.date.text == TaxKernel.Global.DateIn.absent.text || x.date.text == d))

/-- Amended Law 13/2008 art. 8(2)(a): declared clean water for production
or domestic use is in the 5% VAT class in the first half of 2025. -/
def vnH1SingleCleanWaterReady (g : CanonGlobal) : Bool :=
  let d := TaxKernel.K.«date».str g.raw
  let dateReady := d.startsWith "2025-" &&
    (match dayOfYear? 2025 d with
      | some day => day < startDay 2025 "2025-07-01"
      | none => false)
  g.year == 2025 && dateReady && (consumptionX g).length == 1 &&
    (consumptionX g).all (fun (s, x) =>
      s.good == .water && VnGlobal.VnSub.ofText x.sub == VnGlobal.VnSub.«vnCleanWater» &&
      s.amount >= 0 && !x.imported && (x.date.text == TaxKernel.Global.DateIn.absent.text || x.date.text == d))

def vnBasketReady (g : CanonGlobal) : Bool :=
  g.year == 2025 && (vnH1SingleRentReady g || vnH1SingleMetalReady g || vnH1SingleNonlifeReady g || vnH1SingleTextbookReady g || vnH1SingleBottledReady g || vnH1SingleFarmerReady g || vnH1SingleNewspaperReady g || vnH1SingleCleanWaterReady g ||
    (vnDate (TaxKernel.K.«date».str g.raw) &&
      (consumptionX g).all (fun (s,x) => s.amount >= 0 && !x.imported
        && (x.date == TaxKernel.Global.DateIn.absent || vnDate x.date.text) && (vnRate s.good x.sub).isSome)))

def vnBasket (g : CanonGlobal) : List Charge :=
  if !vnBasketActive g || g.consumption.isEmpty || !vnBasketReady g then [] else
  let due := isum ((consumptionX g).map fun (s,x) =>
    let bp := (vnRate s.good x.sub).getD 0
    divR .down (s.amount*bp) (BP+bp))
  [charge .vat vat.name (isum (g.consumption.map (·.amount))) id (fun _ => due)
    (eventTag := some .basket) (bearer := .consumer)
    (statute := if vnH1SingleRentReady g then
      "Luật Thuế giá trị gia tăng 13/2008/QH12 (01/VBHN-VPQH 2016) Điều 8 khoản 2 điểm q, khoản 3; Nghị định 180/2024/NĐ-CP Điều 1(1)(a)"
      else if vnH1SingleMetalReady g then
      "Luật Thuế giá trị gia tăng 13/2008/QH12 (01/VBHN-VPQH 2016) Điều 8 khoản 3; Nghị định 180/2024/NĐ-CP Điều 1 khoản 1 điểm a: kim loại và sản phẩm từ kim loại đúc sẵn không thuộc nhóm giảm 8%"
      else if vnH1SingleNonlifeReady g then
      "Luật Thuế giá trị gia tăng 13/2008/QH12 (01/VBHN-VPQH 2016) Điều 5 khoản 7, Điều 8 khoản 3; Nghị định 180/2024/NĐ-CP Điều 1 khoản 1 điểm a: bảo hiểm không thuộc nhóm giảm 8%"
      else if vnH1SingleTextbookReady g then
      "Luật Thuế giá trị gia tăng 13/2008/QH12 (01/VBHN-VPQH 2016) Điều 5 khoản 15: phát hành sách giáo khoa không thuộc đối tượng chịu thuế"
      else if vnH1SingleBottledReady g then
      "Luật Thuế giá trị gia tăng 13/2008/QH12 Điều 8 khoản 2 điểm a, khoản 3; Thông tư 219/2013/TT-BTC Điều 10 khoản 1: nước uống đóng chai thuộc nhóm 10%; Nghị định 180/2024/NĐ-CP Điều 1 khoản 2 điểm a: nhóm đủ điều kiện còn 8%"
      else if vnH1SingleFarmerReady g then
      "Luật Thuế giá trị gia tăng 13/2008/QH12 (01/VBHN-VPQH 2016) Điều 5 khoản 1: sản phẩm chưa chế biến do tổ chức, cá nhân tự sản xuất bán ra không thuộc đối tượng chịu thuế"
      else if vnH1SingleNewspaperReady g then
      "Luật Thuế giá trị gia tăng 13/2008/QH12 (01/VBHN-VPQH 2016) Điều 5 khoản 15: xuất bản, phát hành báo không thuộc đối tượng chịu thuế"
      else if vnH1SingleCleanWaterReady g then
      "Luật Thuế giá trị gia tăng 13/2008/QH12 (01/VBHN-VPQH 2016) Điều 8 khoản 2 điểm a: nước sạch phục vụ sản xuất và sinh hoạt chịu thuế suất 5%"
      else vnScopedStatute)]

def vnRates (g : CanonGlobal) : List (Option Int) :=
  let raw := TaxKernel.K.«sales».arr (g.raw.getObjValD TaxKernel.K.«company».name)
  g.company.sales.zipIdx.map fun (s,i) => vnRate s.good (strField ((raw[i]?).getD Lean.Json.null) "sub")

def vnDirectBp (co : Lean.Json) : Option Int :=
  match TaxKernel.K.«vatDirectActivity».str co with
  | "distribution" => some 100
  | "servicesWithoutMaterials" => some 500
  | "productionTransportWithGoods" => some 300
  | "otherBusiness" => some 200
  | _ => none

def vnBusinessReady (g : CanonGlobal) : Bool :=
  let co := g.raw.getObjValD TaxKernel.K.«company».name
  let annual := TaxKernel.K.«vatAnnualSales».int co (-1)
  let revenue := TaxKernel.K.«vatDirectRevenueBeforeReduction».int co (-1)
  g.year == 2025 && vnDate (TaxKernel.K.«date».str g.raw)
  && g.company.sales.all (fun s => s.net >= 0 && !s.exported)
  && (if vnRegime g == "vnDirectEnterprise2025" then
      annual >= 0 && annual < 1000000000 && revenue >= 0 && revenue <= annual
      && revenue == isum (g.company.sales.map (·.net))
      && (co.getObjValAs? Bool "vatCreditMethodElected").isOk
      && !TaxKernel.K.«vatCreditMethodElected».bool co true
      && (co.getObjValAs? Bool "vatDirectReductionEligible").isOk
      && TaxKernel.K.«vatDirectInvoiceCompliant».bool co false && (vnDirectBp co).isSome
      && g.company.sales.all (fun s => s.good == .other)
      && (TaxKernel.K.«sales».arr co).toList.all (fun j => TaxKernel.K.«sub».str j == "vnDirectTaxableActivity")
      && g.company.inputs.all (fun s => s.net >= 0 && !s.exported)
    else vnRegime g == "vnCreditMethod2025" && g.company.inputs.isEmpty
      && TaxKernel.K.«inputVat».int co 0 == 0 && (vnRates g).all (·.isSome))

def vnBusiness (g : CanonGlobal) : List Charge :=
  if g.entity != .company || !vnBusinessActive g || g.company.sales.isEmpty || !vnBusinessReady g then [] else
  let co := g.raw.getObjValD TaxKernel.K.«company».name
  let due := if vnRegime g == "vnDirectEnterprise2025" then
      let bp := (vnDirectBp co).getD 0
      let reduced := if TaxKernel.K.«vatDirectReductionEligible».bool co false then bp*80/100 else bp
      divR .down (TaxKernel.K.«vatDirectRevenueBeforeReduction».int co 0 * reduced) BP
    else isum ((g.company.sales.zip (vnRates g)).map fun (s,r) => divR .down (s.net*r.getD 0) BP)
  [charge .vat vat.name (isum (g.company.sales.map (·.net))) id (fun _ => due)
    (eventTag := some .supplies) (bearer := .consumer) (statute := vnScopedStatute)]

def vnQualifiedFamily : Family :=
  { name := "5111 Thuế giá trị gia tăng (two periods)", covers := [.vat], run := fun opts g ctx =>
    let legacy := (vnVat.family "Thuế giá trị gia tăng (two periods)").run opts g ctx
    (legacy.filter fun ch => !(ch.isEvent .basket && vnBasketActive g)
      && !(ch.isEvent .supplies && vnBusinessActive g)) ++ vnBasket g ++ vnBusiness g }

/-! ## R3 session 9: SCT and EPT (5121), grade A
**Thuế tiêu thụ đặc biệt**: Luật 27/2008/QH12 as amended by Laws 70/2014, 71/2014, 106/2016, 03/2022 (official consolidation
**08/VBHN-VPQH**, Công báo 931+932 of 21-12-2022, congbao.chinhphu.vn; `vn/law/sct/vn_vbhn08_2022_sct.pdf`); in force to
31 Dec 2025 (Law 66/2025/QH15 from 1 Jan 2026, consolidation 111/VBHN-VPQH of 2026). **Điều 6**: the base is the selling
price before SCT, environmental protection tax and VAT; **Điều 7** (Biểu thuế, rates in force from 2018/2019): I.1
cigarettes 75 %, I.2 a) spirits from 20° 65 %, b) below 20° 35 %, I.3 beer 65 %, I.8 a) petrol 10 %, b) E5 8 %, c) E10 7 %.
**Thuế bảo vệ môi trường**: Law 57/2010/QH12; **Nghị quyết 60/2024/UBTVQH15** (Công báo 41+42 of 11-01-2025) Điều 1 khoản 1:
from 1 Jan to 31 Dec 2025 petrol except ethanol 2 000 đồng/lít, diesel 1 000 đồng/lít (Nghị quyết 109/2025/UBTVQH15 sets
2026 and repeals it from 1 Jan 2026). Kernel `.beforeTax` base: the basket price net of VAT, less the EPT (as the rule's
specific part), divided by (1 + SCT rate); the SCT charge books only the ad valorem part, the EPT is its own charge.
Flagged: the statute's base is the producer's or importer's price (Điều 6 khoản 1-2), here read from the retail price;
EPT on E5/E10 on the petrol share at the nominal 95 % / 90 %. -/

def sctStatute : String := "Luật Thuế tiêu thụ đặc biệt 27/2008/QH12 (VBHN 08/VBHN-VPQH 2022) Điều 6, Điều 7 Biểu thuế "

def sctRule (g : Good) (sub nm st : String) (bp ept : Int) (minAbv : Int := -1) (maxAbv : Int := 100000) : ExciseRule :=
  ({ good := g, sub := sub, name := nm, adValoremBp := bp, valueBase := .beforeTax, perUnitNum := ept, perUnitDen := 1,
     minAbvBp := minAbv, maxAbvBp := maxAbv, statute := sctStatute ++ st } : ExciseRule).withVat vat

def sctRules : List ExciseRule :=
  [sctRule .petrol "e5" "Thuế tiêu thụ đặc biệt (xăng E5)" "I.8 b): 8 %" 800 1900,
   sctRule .petrol "e10" "Thuế tiêu thụ đặc biệt (xăng E10)" "I.8 c): 7 %" 700 1800,
   sctRule .petrol "" "Thuế tiêu thụ đặc biệt (xăng)" "I.8 a): 10 %" 1000 2000,
   sctRule .cigarettes "" "Thuế tiêu thụ đặc biệt (thuốc lá điếu)" "I.1 (từ 01/01/2019): 75 %" 7500 0,
   sctRule .beer "" "Thuế tiêu thụ đặc biệt (bia)" "I.3 (từ 01/01/2018): 65 %" 6500 0,
   sctRule .spirits "" "Thuế tiêu thụ đặc biệt (rượu dưới 20 độ)" "I.2 b) (từ 01/01/2018): 35 %" 3500 0 0 1999,
   sctRule .spirits "" "Thuế tiêu thụ đặc biệt (rượu từ 20 độ)" "I.2 a) (từ 01/01/2018): 65 %" 6500 0,
   sctRule .wine "" "Thuế tiêu thụ đặc biệt (rượu từ 20 độ)" "I.2 a) (từ 01/01/2018): 65 %" 6500 0 1999,
   sctRule .wine "" "Thuế tiêu thụ đặc biệt (rượu dưới 20 độ)" "I.2 b) (từ 01/01/2018): 35 %" 3500 0]

/-- The SCT part of a rule only: the EPT in the rule lowers the base (Điều 6) and is charged by `eptRules`. -/
def sctCharge (e : ExciseRule) (year : Nat) (s : Spend) (x : SpendX) : Charge :=
  let sx := e.scaled year s x
  charge .excise e.name sx.1.amount (fun _ => e.value sx.1 sx.2) (fun _ => e.adValorem sx.1 sx.2)
    (event := if VnGlobal.VnSub.ofText x.sub == VnGlobal.VnSub.unstated then s.good.name else x.sub) (bearer := .consumer) (statute := e.statute)

/-- For 2025 petrol, remove the VAT of the same period from the retail-price proxy
used for the SCT base. An undated annual basket follows the VAT period split.
Decree 180/2024/NĐ-CP arts. 1-2: petrol retains 10% VAT through 30 June 2025;
Decree 174/2025/NĐ-CP arts. 1-2: petrol has 8% from 1 July 2025. -/
def sctCharges (g : CanonGlobal) : List Charge :=
  (consumptionX g).flatMap fun (s, x) =>
    ((sctRules.filter (·.appliesTo g.year s x)).take 1).flatMap fun e =>
      if g.year == 2025 && s.good == .petrol then
        match dayOfYear? g.year x.date.text with
        | some d =>
          [sctCharge (if d < startDay g.year "2025-07-01" then e.withVat vatH1 else e) g.year s x]
        | none =>
          let n := daysInYear g.year
          let h1 := startDay g.year "2025-07-01"
          let s1 : Spend := { s with amount := scaleDays s.amount h1 n, quantity := scaleDays s.quantity h1 n }
          let s2 : Spend := { s with amount := scaleDays s.amount (n - h1) n, quantity := scaleDays s.quantity (n - h1) n }
          [sctCharge (e.withVat vatH1) g.year s1 x, sctCharge e g.year s2 x]
      else [sctCharge e g.year s x]

def eptStatute : String := "Luật Thuế bảo vệ môi trường 57/2010/QH12; Nghị quyết 60/2024/UBTVQH15 Điều 1 khoản 1 (01/01/2025-31/12/2025): "

def eptRules : List ExciseRule :=
  [{ good := .petrol, sub := VnGlobal.VnSub.«e5».text, name := "Thuế bảo vệ môi trường (xăng E5)", perUnitNum := 1900, statute := eptStatute ++ "xăng, trừ etanol 2.000 đồng/lít on the 95 % petrol share" },
   { good := .petrol, sub := VnGlobal.VnSub.«e10».text, name := "Thuế bảo vệ môi trường (xăng E10)", perUnitNum := 1800, statute := eptStatute ++ "xăng, trừ etanol 2.000 đồng/lít on the 90 % petrol share" },
   { good := .petrol, name := "Thuế bảo vệ môi trường (xăng)", perUnitNum := 2000, statute := eptStatute ++ "xăng, trừ etanol 2.000 đồng/lít" },
   { good := .diesel, name := "Thuế bảo vệ môi trường (dầu diesel)", perUnitNum := 1000, statute := eptStatute ++ "dầu diesel 1.000 đồng/lít" },
   { good := .heatingOil, name := "Thuế bảo vệ môi trường (dầu hỏa)", perUnitNum := 600, statute := eptStatute ++ "dầu hỏa 600 đồng/lít" }]

def vnExciseCharges (g : CanonGlobal) : List Charge := sctCharges g ++ exciseRuleCharges eptRules g (firstOnly := true)

def families : List Family := [vnQualifiedFamily,
  { name := "5121 Thuế tiêu thụ đặc biệt; thuế bảo vệ môi trường", covers := [.excise], run := fun _ g _ => vnExciseCharges g }]

def absent : List Absent :=
  []

def notes : List String := ["VN 5111: Resolution 174/2024/QH15 and Decree 180/2024/NĐ-CP to 30 June 2025; Law 48/2024/QH15 and Resolution 204/2025/QH15 from 1 July 2025", "VN 5121: SCT Law 27/2008/QH12 (08/VBHN-VPQH) Điều 6-7; EPT Resolution 60/2024/UBTVQH15 (2025)"]

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  (if vnBasketActive g && !g.consumption.isEmpty && !vnBasketReady g then
    ["5111 grade C: explicit 2025 domestic product/date classification required; first-half rent or metal product needs one classified item; unknown, imported or mixed first-half items unpriced"] else []) ++
  (if vnBusinessActive g && g.entity == .company && !g.company.sales.isEmpty && !vnBusinessReady g then
    ["5111 grade C: validJuly-December2025 creditmethod/product or direct-enterprise annualsales/activity/invoice facts required; unknowns,creditmethod inputs,exports and out-of-period dates unpriced"] else []) ++
  (if !g.consumption.isEmpty && !vnBasketActive g then ["first half of 2025: ordinary product classes beyond petrol retain the later-period approximation; product-level exclusions require a supplied classification"] else [])
  ++ (if g.consumption.any (fun s => s.good == .beer || s.good == .wine || s.good == .spirits || s.good == .cigarettes || s.good == .tobaccoOther || s.good == .petrol || s.good == .diesel) then ["special consumption tax read on the retail price net of VAT and EPT (Điều 6: the producer's or importer's selling price); other tobacco, vehicles and other SCT goods/services require separate declared statutory vnSctEvents"] else [])
  ++ (if !vnBasketActive g && g.consumption.any (fun s => s.good == .food) then ["food taken at the reduced 8 % (processed food); unprocessed produce is 5 % (Điều 9 khoản 2 d)"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard vat.embedded { good := .clothing, amount := 10800 } == 800
#guard vat.embedded { good := .rent, amount := 110000 } == 10000
#guard vatH1.embedded { good := .rent, amount := 110000 } == 10000
#guard vat.embedded { good := .beer, amount := 11000 } == 1000
#guard vat.embedded { good := .water, amount := 10500 } == 500
#guard vat.embedded { good := .health, amount := 10500 } == 0

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (vnVat.vatOn 2025 "2025-03-01").map (·.reduced2) == some 800
#guard (vnVat.vatOn 2025 "2025-06-30").map (·.rateOf .petrol) == some 1000
#guard (vnVat.vatOn 2025 "2025-07-01").map (·.rateOf .petrol) == some 800
#guard (vnVat.vatOn 2025 "2025-06-30").map (·.rateOf .clothing) == some 800
#guard ((sctRules.find? (fun e => e.good == .petrol && e.sub == "")).map (fun e => e.adValorem { good := .petrol, amount := 2100000, quantity := 100000 } {})) == some 158585
#guard ((sctRules.find? (fun e => e.good == .beer)).map (fun e => e.adValorem { good := .beer, amount := 50000, quantity := 1000 } {})) == some 17905
#guard ((eptRules.find? (fun e => e.good == .diesel)).map (fun e => e.dutyOn { good := .diesel, amount := 1000000, quantity := 50000 } {})) == some 50000

end VnGlobal.Consumption


-- B1 helper tests: begin (behavioural tests of the shared helpers in this file; expected values fixed outside the model)
-- provenance: property (independent expected value: Gregorian calendar, 2025 is not a leap year; month lengths 31, 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31; dates are YYYY-MM-DD as the input schema documents)
#guard (VnGlobal.Consumption.vnDate "2025-07-31") && !(VnGlobal.Consumption.vnDate "2025-07-32")
#guard (VnGlobal.Consumption.vnDate "2025-08-31") && !(VnGlobal.Consumption.vnDate "2025-08-32")
#guard (VnGlobal.Consumption.vnDate "2025-09-30") && !(VnGlobal.Consumption.vnDate "2025-09-31")
#guard (VnGlobal.Consumption.vnDate "2025-10-31") && !(VnGlobal.Consumption.vnDate "2025-10-32")
#guard (VnGlobal.Consumption.vnDate "2025-11-30") && !(VnGlobal.Consumption.vnDate "2025-11-31")
#guard (VnGlobal.Consumption.vnDate "2025-12-31") && !(VnGlobal.Consumption.vnDate "2025-12-32")
-- provenance: property (independent expected value: calendar, there is no month 13 and no day 0)
#guard !(VnGlobal.Consumption.vnDate "2025-13-01") && !(VnGlobal.Consumption.vnDate "2025-07-00")
-- B1 helper tests: end
