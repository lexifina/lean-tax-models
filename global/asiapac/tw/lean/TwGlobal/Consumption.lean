import TwGlobal.Sub
import TaxKernel.Global2
import TwGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed
import TwGlobal.ChargeIds

/-!
# Taiwan 2025: business tax (VAT, 5111), tobacco and alcohol tax and commodity tax on fuel (5121)

Sources: law.moj.gov.tw (全國法規資料庫) current texts, saved in `tw/law/moj/` (sha256 in `SHA256SUMS`):
* **加值型及非加值型營業稅法** (G0340080, 修正 民國114年05月28日): **第10條** "營業稅稅率…最低不得少於百分之五，最高不得超過百分之十；其
  徵收率，由行政院定之" (the rate in force, 5 %, is the Executive Yuan's: not read here, value flagged B). **第8條** exempt
  三、medical services and drugs of hospitals and clinics; 五、education by schools; 九、newspapers and publications of
  registered publishers. **第11條**: banks' and insurers' core business at 5 % / other financial at 2 % of gross
  receipts (non-value-added business tax, not inside household prices: financial services are taken as exempt).
* **菸酒稅法** (G0330010, 修正 民國114年01月24日): **第7條** 一、紙菸 "每千支徵收新臺幣一千五百九十元"; **第8條** 一（一）啤酒 "每公升
  徵收新臺幣二十六元", 二、蒸餾酒類 "每公升按酒精成分每度徵收新臺幣二點五元".
* **貨物稅條例** (G0340076, 修正 民國114年12月30日; 第10條 unchanged in that amendment): **第10條** 一、汽油 "每公秉徵收新臺幣六千八百三十元",
  二、柴油 "每公秉徵收新臺幣三千九百九十元".
-/

namespace TwGlobal.Consumption
open TaxKernel TaxKernel.Global

def vat : Vat :=
  { name := "營業稅 (加值型)", standard := 500,
    classOf := fun gd => match gd with
      | .health | .medicines | .education | .newspapers | .books | .financial | .insurance => .exempt
      | _ => .standard }

-- provenance: property (well-formedness of the parameter record)
theorem vat_valid : TaxKernel.Global.Vat.wf vat = true := by decide

def vatStatute : String := "加值型及非加值型營業稅法 第10條 (行政院 5 %), 第8條 三、五、九; 第11條"

/-- Business Tax Act8(1)(3)/(6)/(9)/(19)/(21),10,13-16,23-27:
https://law.moj.gov.tw/ENG/LawClass/LawAll.aspx?pcode=G0340080
Official May28,2025 consolidation. Scoped June-December2025 domestic facts.
The Ministry eTax cross-border VAT guide, updated for April7,2025, confirms5%:
https://www.etax.nat.gov.tw/etwmain/en/cbec-tax-area/business-tax/taxation-system-intro
Its fixing ExecutiveYuan order itself is not read. Explicit general status means
registered ordinary taxation with no Art8 exemption waiver. Each line is one invoice.
Qualifying medicine is supplied by a hospital/clinic/sanatorium; qualifying textbooks
are publisher-issued and education-authority approved; qualifying press is its own
publication sold by a legally registered press business. Ordinary counterparts assert
that none of those exemptions applies. No imports or mixed input-credit computation.
Assessed statuses mean the authority has established Art13/23 eligibility and taxable
sales above the Art26 minimum, with no general-taxation election. Annual turnover does
not establish these facts. Art25 permits only10% of properly documented/filed business
input tax. Excess is carried forward legally; this interface returns current due only.
Non-integral assessed tax/credit amounts remain unpriced (assessment rounding unread). -/
def twDate (date : String) : Bool :=
  match date.splitOn "-" with
  | [ys, ms, ds] =>
    let month := ms.toNat?.getD 0
    let day := ds.toNat?.getD 0
    let days : List Nat := [31,28,31,30,31,30,31,31,30,31,30,31]
    ((ys == "2025" && month >= 6) || ys == "2026") && ms.length == 2 && ds.length == 2 && month >= 1 && month <= 12
    && day >= 1 && day <= (days[month-1]?).getD 0
  | _ => false

/-- Qualified domestic invoices for the matching rule year: June-December 2025,
all of 2026. Business Tax Act arts. 8, 10, 13-16, 23-27 remain unchanged.
Official history: EY75台財1279 (1986-01-20), 「稅率訂為百分之五」;
the 2025 amendment effective 2026 changes only art. 58 (invoice-lottery funding).
https://law.moj.gov.tw/LawClass/LawHistory.aspx?pcode=G0340080
SHA256 cc5316f378e634ea56f846e259ea6d89f79fe8ce63e6050d31ccf98de5faeb60.
Art13 「百分之一」 / 「百分之零點一」; art25 「進項稅額百分之十」.
Art14 「尾數不滿通用貨幣一元者，按四捨五入計算」.
Original qualification facts above remain required; no turnover-based inference.
Generated through owners/TW/tools/generate_vat26.py. -/
def twDateFor (g : CanonGlobal) (date : String) : Bool :=
  (g.year == 2025 || g.year == 2026) && date.startsWith s!"{g.year}-" && twDate date

def twVatEvidence (g : CanonGlobal) (s : String) : String :=
  if g.year == 2026 then s ++ "; 2026: same operative arts8/10/13-16/23-27; official MOJ history read2026-11-26, EY75台財1279 fixes5%; explicit2026 invoice/eligibility facts required. Assessed credit excess carried forward, current due only."
  else s

def twRate (good : Good) (sub : String) : Option Int :=
  match good, sub with
  | .other, "twOrdinaryDomestic" => some 500
  | .medicines, "twHospitalMedicine" => some 0
  | .medicines, "twOrdinaryRetailMedicine" => some 500
  | .books, "twApprovedSchoolTextbook" => some 0
  | .books, "twOrdinaryBook" => some 500
  | .newspapers, "twRegisteredPressPublication" => some 0
  | .newspapers, "twUnregisteredPressPublication" => some 500
  | .food, "twUnprocessedFreshProduce" | .food, "twRiceOrFlour" => some 0
  | .food, "twProcessedNonexemptFood" => some 500
  | _, _ => none

def twRound (n d : Int) : Int := divR .down (2*n+d) (2*d)

def twBasketActive (g : CanonGlobal) : Bool :=
  (consumptionX g).any (fun (_,x) => TwGlobal.TwScope.ofText x.sub == .scoped)

def twBasketReady (g : CanonGlobal) : Bool :=
  (g.year == 2025 || g.year == 2026) && (consumptionC g).all (fun (s,x,c) =>
    s.amount >= 0 && !x.imported && c.origin == TaxKernel.Global.OriginIn.absent && twDateFor g x.date.text && (twRate s.good x.sub).isSome)

def twBasket (g : CanonGlobal) : List Charge :=
  if g.consumption.isEmpty then [] else
  if !twBasketActive g then [vat.basketCharge g.consumption vatStatute] else
  if !twBasketReady g then [] else
  let due := isum ((consumptionX g).map fun (s,x) =>
    let rate := (twRate s.good x.sub).getD 0
    twRound (s.amount*rate) (BP+rate))
  [charge .vat vat.name (isum (g.consumption.map (·.amount))) id (fun _ => due)
    (eventTag := some .basket) (bearer := .consumer)
    (statute := twVatEvidence g "BusinessTaxAct8(1)(3)/(6)/(9)/(19)/(21),10/14; explicit domestic product/supplier qualification and nearestNTD; https://law.moj.gov.tw/ENG/LawClass/LawAll.aspx?pcode=G0340080")]

def twRegime (g : CanonGlobal) : String := TaxKernel.K.«vatRegime».str (g.raw.getObjValD TaxKernel.K.«company».name)
def twGeneral (g : CanonGlobal) : Bool := twRegime g == s!"twGeneral{g.year}"
def twBusinessActive (g : CanonGlobal) : Bool := (twRegime g).startsWith "tw"
def twFact (g : CanonGlobal) (key : String) : Int := intField (g.raw.getObjValD TaxKernel.K.«company».name) key (-1)
def twSalesRates (g : CanonGlobal) : List (Option Int) :=
  let raw := TaxKernel.K.«sales».arr (g.raw.getObjValD TaxKernel.K.«company».name)
  g.company.sales.zipIdx.map fun (s,i) =>
    twRate s.good (strField ((raw[i]?).getD Lean.Json.null) "sub")

def twAssessedBp (g : CanonGlobal) : Option Int :=
  if twRegime g == s!"twAssessedSmall{g.year}" then some 100
  else if twRegime g == s!"twAssessedAgricultural{g.year}" then some 10
  else none

def twBusinessReady (g : CanonGlobal) : Bool :=
  let co := g.raw.getObjValD TaxKernel.K.«company».name
  twDateFor g (TaxKernel.K.«date».str g.raw) && g.company.inputs.isEmpty
  && TaxKernel.K.«inputVat».int co 0 == 0
  && g.company.sales.all (fun s => s.net >= 0 && !s.exported)
  && (if twGeneral g then (twSalesRates g).all (·.isSome)
      else (twAssessedBp g).isSome && TaxKernel.K.«vatAssessmentAboveMinimum».bool co false
        && twFact g "vatAssessedSales" >= 0 && twFact g "vatAssessedEligibleInputTax" >= 0
        && g.company.sales.all (fun s => s.good == .other)
        && isum (g.company.sales.map (·.net)) <= twFact g "vatAssessedSales"
        && (twFact g "vatAssessedSales" * (twAssessedBp g).getD 0) % BP == 0
        && twFact g "vatAssessedEligibleInputTax" % 10 == 0)

def twBusiness (g : CanonGlobal) : List Charge :=
  if g.entity != .company || g.company.sales.isEmpty then [] else
  if !twBusinessActive g then [vat.businessCharge g.company vatStatute] else
  if !twBusinessReady g then [] else
  if twGeneral g then
    let due := isum ((g.company.sales.zip (twSalesRates g)).map fun (s,r) => twRound (s.net*r.getD 0) BP)
    [charge .vat vat.name (isum (g.company.sales.map (·.net))) id (fun _ => due)
      (eventTag := some .supplies) (bearer := .consumer)
      (statute := twVatEvidence g "BusinessTaxAct8/10/14/16: qualified domestic single-line invoices, nearestNTD; no input claim; https://law.moj.gov.tw/ENG/LawClass/LawAll.aspx?pcode=G0340080")]
  else
    let assessed := twFact g "vatAssessedSales"
    let due := max 0 (divR .down (assessed*(twAssessedBp g).getD 0) BP
      - divR .down (twFact g "vatAssessedEligibleInputTax") 10)
    [charge .vat "營業稅 (查定課徵)" assessed id (fun _ => due)
      (eventTag := some .supplies) (bearer := .consumer)
      (statute := twVatEvidence g "BusinessTaxAct13/23/25/26: authority-assessed eligible small business1% or agricultural0.1%,10%documented input tax deduction capped at current due; https://law.moj.gov.tw/ENG/LawClass/LawAll.aspx?pcode=G0340080")]

def excise : Excise :=
  { rates := [
      { good := .cigarettes, name := "菸酒稅 (紙菸)", perUnitNum := 1590, perUnitDen := 1000, statute := "菸酒稅法 第7條 一 (每千支1 590元)" },
      { good := .beer, name := "菸酒稅 (啤酒)", perUnitNum := 26, statute := "菸酒稅法 第8條 一（一）(每公升26元)" },
      { good := .spirits, name := "菸酒稅 (蒸餾酒類)", perUnitNum := 250, onPureAlcohol := true, statute := "菸酒稅法 第8條 二 (每公升每度2.5元)" },
      { good := .petrol, name := "貨物稅 (汽油)", perUnitNum := 6830, perUnitDen := 1000, statute := "貨物稅條例 第10條 一 (每公秉6 830元)" },
      { good := .diesel, name := "貨物稅 (柴油)", perUnitNum := 3990, perUnitDen := 1000, statute := "貨物稅條例 第10條 二 (每公秉3 990元)" }] }

-- provenance: property (well-formedness of the parameter record)
theorem excise_valid : TaxKernel.Global.Excise.wf excise = true := by decide

/-- TobaccoAlcoholTaxAct8(1)(2): other fermented wine7NTD per litre per degree.
TobaccoHazardsPreventionAct4(1)(1),6 and TobaccoAlcoholTaxAct22:
health and welfare surcharge1000NTD/1000cigarettes, collected with tobacco tax.
Read official MOJ texts (taxact amended2025-01-24; healthact2023-02-15).
https://law.moj.gov.tw/LawClass/LawAll.aspx?pcode=G0330010
https://law.moj.gov.tw/LawClass/LawAll.aspx?pcode=L0070021 -/
def additional2025 : Excise :=
  { rates := [
      { good := .wine, name := "菸酒稅 (其他釀造酒)", perUnitNum := 700, onPureAlcohol := true,
        statute := "菸酒稅法 第2條三、第8條一（二）:other fermented wine7NTD/L/degree; alcohol over0.5%; https://law.moj.gov.tw/LawClass/LawAll.aspx?pcode=G0330010" },
      { good := .cigarettes, name := "菸品健康福利捐 (紙菸)", chargeId := some TwGlobal.ChargeIds.tax, perUnitNum := 1000, perUnitDen := 1000,
        statute := "菸害防制法 第4條一、第6條; 菸酒稅法第22條:1000NTD/1000cigarettes, additional to tobacco tax; https://law.moj.gov.tw/LawClass/LawAll.aspx?pcode=L0070021" }] }

-- provenance: property (well-formedness of the parameter record)
theorem additional2025_valid : TaxKernel.Global.Excise.wf additional2025 = true := by decide

def families : List Family :=
  [{ name := "5111 營業稅, 5121 菸酒稅・貨物稅 (油氣類)", covers := [.vat, .excise],
     run := fun _ g _ =>
       twBasket g
       ++ twBusiness g
       ++ excise.charges g.consumption
       ++ (if g.year == 2025 then additional2025.charges (g.consumption.filter (fun s => s.good != .wine || s.abvBp > 50)) else []) }]

def absent : List Absent :=
  []

def notes : List String := ["TW 5111/5121: law.moj.gov.tw current texts (amended 2025)"]

def vatUnsupported (g : CanonGlobal) : List String :=
  if g.year == 2026 then
    (if twBasketActive g && !twBasketReady g then ["5111: qualified domestic VAT needs valid matching2026 invoice dates and product/supplier facts; imports and unknown classes require separate assessment."] else []) ++
    (if g.entity == .company && twBusinessActive g && !g.company.sales.isEmpty && !twBusinessReady g then ["5111: explicit2026 general invoices or established assessed eligibility/sales/documented input tax required; unknown qualification, imports, exports, general input claims and fractional assessments require separate assessment."] else [])
  else
    (if twBasketActive g && !twBasketReady g then ["5111 grade C: explicit June-December2025 domestic product/supplier facts and valid invoice date required; unknown sub/imports unpriced"] else []) ++
    (if g.entity == .company && twBusinessActive g && !g.company.sales.isEmpty && !twBusinessReady g then ["5111 grade C: valid June-December2025 general invoices or established assessed status, assessed sales and eligible documented input tax required; threshold eligibility, fractional assessments, exports and ordinary input claims unpriced"] else [])

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  vatUnsupported g ++
  (if g.consumption.any (fun s => s.good == .cigarettes) then ["菸品健康福利捐 (Tobacco Hazards Prevention Act) is a surcharge, not modelled"] else [])
  ++ (if g.consumption.any (fun s => s.good == .wine) then ["other brewed alcohol (菸酒稅法 第8條 一（二）, 7元 per degree per litre) needs the line's strength: wine is not modelled"] else [])
  ++ (if g.consumption.any (fun s => s.good == .rent) then ["house rent from individual landlords bears no business tax (not a business): the basket's rent is taken at 5 % only if the landlord is a business"] else [])
  ++ (if !twBasketActive g && g.consumption.any (fun s => s.good == .food) then ["unprocessed agricultural products (第8條) taken at the standard rate"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard vat.embedded { good := .clothing, amount := 10500 } == 500
#guard excise.duty { good := .cigarettes, amount := 125, quantity := 20000 } == 31
#guard excise.duty { good := .spirits, amount := 1000, quantity := 1000, abvBp := 4000 } == 100
#guard excise.duty { good := .petrol, amount := 3000, quantity := 100000 } == 683

-- provenance: independent (secondary: PwC, Worldwide Tax Summaries: Taiwan, 2026)
#guard vat.standard == 500
-- provenance: independent (secondary: PwC, Worldwide Tax Summaries: Taiwan, 2026)
#guard twRate .food "twProcessedNonexemptFood" == some 500

end TwGlobal.Consumption
