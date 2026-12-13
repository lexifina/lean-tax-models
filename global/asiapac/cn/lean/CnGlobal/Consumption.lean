import CnGlobal.Pit
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# China 2025: value added tax (5111) and the urban maintenance and construction tax on it (5120); consumption tax on refined oil (5121, session 9)

Sources: 国家法律法规数据库 flk.npc.gov.cn official docx texts (`cn/law/flk/`, sha256 in `SHA256SUMS`). In 2025 VAT is
governed by the **增值税暂行条例** (2017 revision; the VAT Law of 2024-12-25 applies from 2026-01-01, not to 2025):
* **第二条**: goods 17 %, (二) transport, basic telecom, construction, leasing of immovable property, and listed goods
  (grain and other agricultural products, edible oil; tap water, heating, gas; books, newspapers, magazines) 11 %,
  (三) services 6 %, exports 0; "税率的调整，由国务院决定". The 2025 rates 13 % / 9 % / 6 % come from the State Council's
  adjustments (财政部 税务总局 海关总署公告2019年第39号), read from the official State Council republication by ot1 on 2026-11-26.
* **第十二条**: small-scale taxpayers 3 % (1 % under MOF/SAT 2023 no19, read by ot1); **第十五条** exemptions (agricultural
  producers' own products …), "除前款规定外，增值税的免税、减税项目由国务院规定": the exemptions of education and medical
  services (营改增 rules) are applied but not read (flagged).
* **城市维护建设税法 第二条, 第四条 (一)**: 7 % of the VAT and consumption tax actually paid where the taxpayer is in a city
  district (Beijing urban districts, the R3 reference area).

**消费税 on refined oil (session 9, grade A)**: 消费税暂行条例 第二条 (税目税率表; 调整由国务院决定), 第五条 从量定额 (tax =
quantity × unit amount); 财税〔2015〕11号 (MOF): **汽油 1.52 元/升**, **柴油 1.20 元/升** from 13 January 2015. No later
change to these unit amounts was found (2025 in force: no amending notice located; the 2008 table's 0.20 / 0.10 元/升 is
superseded). Levied on the producer or importer and carried into the retail price (charged here per litre of the basket).
Not modelled: cigarettes (ad valorem on the producer and wholesale prices, plus 0.003 + 0.005 元/支), spirits (20 % on
the producer price + 0.5 元/500 ml), beer (250 / 220 元/吨: the tonne-litre conversion of the 实施细则 not read), wine 10 %
(producer price).
-/

namespace CnGlobal.Consumption
open TaxKernel TaxKernel.Global

def vat : Vat :=
  { name := "增值税", standard := 1300, reduced := 900, reduced2 := 600,
    classOf := fun gd => match gd with
      | .food | .water | .gas | .books | .newspapers | .transport | .rent | .communication => .reduced
      | .financial | .insurance | .restaurants | .hotels | .recreation => .reduced2
      | .education | .health => .exempt
      | _ => .standard }

-- provenance: property (well-formedness of the parameter record)
theorem vat_valid : TaxKernel.Global.Vat.wf vat = true := by decide

def vatStatute : String := "增值税暂行条例 第二条 (rates adjusted to 13 % / 9 % / 6 % by 公告2019年第39号), 第十五条"

/-- 城市维护建设税法 第四条 (一): 7 % of the VAT, in a city district. -/
def urbanBp : Int := 700

def basketCharges (g : CanonGlobal) : List Charge :=
  if g.consumption.isEmpty then [] else
  let v := vat.basket g.consumption
  [vat.basketCharge g.consumption vatStatute,
   charge .goodsOther "城市维护建设税" v id (fun x => divR .down (x * urbanBp) BP) (eventTag := some .basket) (level := .local)
     (bearer := .consumer) (statute := "城市维护建设税法 第二条, 第四条 (一) (市区 7 %; VAT inside the basket)")]

/-- Valid small-scale status, for one complete month/quarter of ordinary domestic goods.
Interim VAT Regulations arts11-12 (no input deduction), MOF/SAT2023no19 paras1-3,
SAT2023no1 paras1,4,5,8 (period/elections); all facts refer to the represented supplies.
https://www.gov.cn/zhengce/zhengceku/202308/content_6896287.htm
https://www.gov.cn/zhengce/zhengceku/2023-01/10/content_5736056.htm -/
def smallFlag (g : CanonGlobal) (k : String) : Bool := boolField (g.raw.getObjValD TaxKernel.K.«company».name) k false

def smallActive (g : CanonGlobal) : Bool := g.entity == .company && smallFlag g "vatSmallScale"

def smallMonths (g : CanonGlobal) : Int := TaxKernel.K.«vatTaxPeriodMonths».int (g.raw.getObjValD TaxKernel.K.«company».name) 0

def smallSales (g : CanonGlobal) : Int := isum (g.company.sales.map (·.net))

/-- 起征点 per month, 元: 公告2026年第10号 一(一) “起征点为月销售额10万元” (2026-01-01 to 2027-12-31);
2025: 公告2023年第19号 “10万元以下（含本数）”. A quarter (“季度销售额30万元”) = 3 months x 100000. -/
def smallMonthlyThreshold : Int := 100000

/-- 公告2026年第10号 三(三)6: “依照3%征收率减按1%征收率征收增值税” (bp). -/
def smallReducedRateBp : Int := 100

/-- 增值税法 第十一条: “征收率为百分之三” (bp). -/
def smallLevyRateBp : Int := 300

/-- 2025: 公告2023年第19号 I “10万元以下（含本数）”.
2026: 增值税法 art23 “未达到起征点” / “达到起征点 ... 全额”; 公告2026年第10号
I(1) “月销售额10万元” / “季度销售额30万元”, effective2026-01-01.
https://szs.mof.gov.cn/zhengcefabu/202601/t20260131_3983036.htm -/
def smallBelowLimit (g : CanonGlobal) : Bool :=
  if g.year == 2026 then decide (smallSales g < smallMonthlyThreshold * smallMonths g)
  else decide (smallSales g <= smallMonthlyThreshold * smallMonths g)

def smallReady (g : CanonGlobal) : Bool :=
  (g.year == 2025 || g.year == 2026) && (smallMonths g == 1 || smallMonths g == 3)
  && g.company.sales.all (fun s => s.good == .other && !s.exported && decide (s.net >= 0))
  && g.company.inputs.all (fun s => decide (s.net >= 0))
  && !(smallFlag g "vatRateReductionWaived" && !smallFlag g "vatExemptionWaived"
    && smallBelowLimit g)

def smallVatDue (g : CanonGlobal) : Int :=
  if smallBelowLimit g && !smallFlag g "vatExemptionWaived" then 0 else
  divR .down (smallSales g * (if smallFlag g "vatRateReductionWaived" then smallLevyRateBp else smallReducedRateBp)) BP

def smallCharges (g : CanonGlobal) : List Charge :=
  if !smallReady g then [] else
  let v := smallVatDue g
  [charge .vat "增值税 (small-scale)" (smallSales g) id (fun _ => v) (eventTag := some .supplies)
     (bearer := .consumer) (statute := if g.year == 2026 then
       "增值税法 arts8/9/11/14/17/22/23/27/30; MOF/STA2026no10 I(1),III(3)(6),VI: below month100000/quarter300000;1% or valid3% election; no input deduction; https://szs.mof.gov.cn/zhengcefabu/202601/t20260131_3983036.htm"
       else "增值税暂行条例 arts11-12; MOF/SAT2023no19 paras1-3; SAT2023no1 paras1/4/5/8: month100000/quarter300000, inclusive;1% or valid3% election; no input deduction"),
   charge .goodsOther "城市维护建设税" v id (fun x => divR .down (pos x * 350) BP)
     (eventTag := some .supplies) (level := .local) (bearer := .consumer)
     (statute := "城市维护建设税法 arts2/4(1): urban7%; MOF/SAT2023no12 para2: small-scale half rate through2027; https://www.gov.cn/zhengce/zhengceku/202308/content_6896379.htm")]

/-- 2025 VATReg art4: “其不足部分可以结转下期继续抵扣”.
2026 VATLaw art21: “选择结转下期继续抵扣或者申请退还”.
The represented period balance does not establish a refund application/approval.
Sources and uncomputed credit/refund conditions: owners/CN/VAT_CREDIT_REVIEW.md. -/
def generalVatBalance (co : Company) : Int :=
  -- 增值税法 第二十二条 (二): input tax "免征增值税项目对应的进项税额" is not credited; 实施条例 第二十三条: only input tax
  -- that cannot be divided between taxed and exempt items is apportioned by sales. An input tagged `"use": "taxable"`
  -- is credited in full, `"exempt"` not at all, an untagged or `"mixed"` input by the sales pro rata.
  vat.outputTax co.sales - { vat with attributeInputs := true }.deductible co

def generalVatDue (co : Company) : Int := pos (generalVatBalance co)

def generalCreditWarnings (g : CanonGlobal) : List String :=
  if g.entity == .company && !smallActive g && !g.company.sales.isEmpty && generalVatBalance g.company < 0 then
    [s!"5111 grade C: supplied eligible input tax exceeds output tax by {- (generalVatBalance g.company)}; current VAT payable is0, remaining credit carryforward and any approved refund are not computed (2025 VATReg art4;2026 VATLaw art21)"]
  else []

def businessCharges (g : CanonGlobal) : List Charge :=
  if smallActive g then smallCharges g else
  if g.entity == .company && !g.company.sales.isEmpty then
    let n := generalVatDue g.company
    [charge .vat vat.name (isum (g.company.sales.map (·.net))) id (fun _ => n) (eventTag := some .supplies) (bearer := .consumer) (statute := vatStatute),
     charge .goodsOther "城市维护建设税" n id (fun x => divR .down (pos x * urbanBp) BP) (eventTag := some .supplies) (level := .local)
       (bearer := .consumer) (statute := "城市维护建设税法 第二条, 第四条 (一) (市区 7 %)")]
  else []

/-- 消费税暂行条例 第二条, 第五条; 财税〔2015〕11号: per litre on refined oil. -/
def cnFuelRules : List ExciseRule :=
  [{ good := .petrol, name := "消费税 (汽油)", perUnitNum := 152, perUnitDen := 100,
     statute := "消费税暂行条例 第二条, 第五条; 财税〔2015〕11号 一: 汽油 1.52 元/升 (from 2015-01-13)" },
   { good := .diesel, name := "消费税 (柴油)", perUnitNum := 120, perUnitDen := 100,
     statute := "消费税暂行条例 第二条, 第五条; 财税〔2015〕11号 二: 柴油 1.20 元/升 (from 2015-01-13)" }]

def cnExciseCharges (g : CanonGlobal) : List Charge := exciseRuleCharges cnFuelRules g (firstOnly := true)

def families : List Family :=
  [{ name := "5111 增值税, 5120 城市维护建设税; 5121 消费税 (成品油)", covers := [.vat, .goodsOther, .excise],
     run := fun _ g _ =>
       basketCharges g
       ++ businessCharges g
       ++ cnExciseCharges g }]

def absent : List Absent :=
  []

def notes : List String := ["CN 5111/5120: 增值税暂行条例 (2017), 城市维护建设税法 (2020); Beijing urban district", "CN 5121: 消费税 on petrol 1.52 and diesel 1.20 元/升 (消费税暂行条例 第二条, 第五条; 财税〔2015〕11号)"]

def smallInputWarnings (g : CanonGlobal) : List String :=
  if smallActive g && !smallReady g then
    [(if g.year == 2026 then
      "5111 grade C: valid small-scale status needs a complete1/3-month2026period of ordinary domestic goods (other), nonnegative amounts and consistent uniform exemption/rate elections"
      else "5111 grade C: valid small-scale status needs a complete1/3-month2025period of ordinary domestic goods (other), nonnegative amounts and consistent uniform exemption/rate elections"),
     "5120 grade C: urban construction tax follows unresolved small-scale VAT"] else []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  smallInputWarnings g ++ generalCreditWarnings g ++
  (if g.consumption.any (fun s => s.good == .food) then ["food taken at 9 % (agricultural products, edible oil); processed food is 13 %"] else [])
  ++ (if g.consumption.any (fun s => s.good == .communication) then ["telecom taken at 9 % (basic telecom); value-added telecom services are 6 %"] else [])
  ++ (if !g.consumption.isEmpty then ["教育费附加 3 % and 地方教育附加 2 % on VAT are fees, not taxes: not booked"] else [])
  ++ (if g.consumption.any (fun s => s.good == .spirits || s.good == .wine || s.good == .beer || s.good == .cigarettes || s.good == .tobaccoOther) then ["消费税 on tobacco and alcohol not modelled: ad valorem on the producer's (and for cigarettes the wholesaler's) price, not in the basket; beer per tonne (tonne-litre conversion not read)"] else [])
  ++ (if g.consumption.any (fun s => s.good == .petrol || s.good == .diesel) then ["城市维护建设税 on the 消费税 (城市维护建设税法 第二条: VAT and consumption tax paid) not added to its base"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard vat.embedded { good := .clothing, amount := 11300 } == 1300
#guard vat.embedded { good := .food, amount := 10900 } == 900
#guard vat.embedded { good := .restaurants, amount := 10600 } == 600
#guard (basketCharges { id := "x", household := { id := "x" }, consumption := [{ good := .clothing, amount := 113000 }] }).map (·.due) == [13000, 910]
#guard (cnFuelRules.find? (fun e => e.good == .petrol)).map (fun e => e.dutyOn { good := .petrol, amount := 800, quantity := 100000 } {}) == some 152
#guard (cnFuelRules.find? (fun e => e.good == .diesel)).map (fun e => e.dutyOn { good := .diesel, amount := 400, quantity := 50000 } {}) == some 60

end CnGlobal.Consumption
