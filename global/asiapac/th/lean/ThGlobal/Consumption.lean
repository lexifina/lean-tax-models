import ThGlobal.Sub
import ThGlobal.Pit
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# Thailand 2025: value added tax (5111); excise (5121)

Source: Revenue Code, Chapter 4 ss. 80-82 as published by the Revenue Department (rd.go.th/5206.html, current text
with its amendment notes; `th/law/rd/rd_5206.html`, sha256 in `SHA256SUMS`).
* **s. 80**: "ให้ใช้อัตราภาษีร้อยละ 10.0 … อัตราภาษีตามวรรคหนึ่งให้ลดลงได้โดยตราเป็นพระราชกฤษฎีกา"; the reduction to 7 % for 2025 is
  by Royal Decree: **พระราชกฤษฎีกา ... ว่าด้วยการลดอัตราภาษีมูลค่าเพิ่ม (ฉบับที่ 790) พ.ศ. 2567** (ราชกิจจานุเบกษา เล่ม 141
  ตอนที่ 57 ก, 20 Sep 2024; in force 1 Oct 2024) replaces มาตรา 4 of decree No. 646: "ร้อยละหกจุดสาม" (6.3 %) for liabilities
  from 1 Oct 2017 to 30 Sep 2025; **ฉบับที่ 799 พ.ศ. 2568** (เล่ม 142 ตอนที่ 59 ก, 14 Sep 2025; in force 1 Oct 2025) the same
  6.3 % to 30 Sep 2026 (rd.go.th `fileadmin/user_upload/kormor/newlaw/dc790.pdf`, `dc799.pdf`, read on the page images;
  `th/law/rd/rd_dc790.pdf`, `rd_dc799.pdf`). So 6.3 % all of 2025 (no split); with the local-government VAT of one ninth
  (6.3 % x 1/9 = 0.7 %, not read: registry) the 7 % charged. Grade B (the local share and s. 81/1 decree not read).
* **s. 81 (1)** exempt: (ก)/(ข) unprocessed agricultural and animal products; (ฉ) newspapers, magazines, textbooks;
  (ช) education by schools; (ญ) medical care by hospitals; (ณ) domestic transport; (ต) letting of immovable property.
* **s. 81/1**: small businesses below the Royal Decree amount (at least 600 000 baht a year) are exempt; the decree's
  1 800 000 baht is used (flagged).
Financial services are under the specific business tax (Chapter 5), not VAT: exempt here.

**ภาษีสรรพสามิต (session 8, grade A)**: พ.ร.บ.ภาษีสรรพสามิต พ.ศ. 2560 มาตรา 5 (rates by ministerial regulation within the
Act's schedule) and **มาตรา 17 (1)**: the ad valorem part is levied on the suggested retail price **excluding VAT**
(`valueBase := .netOfVat`, VAT 7 %); rates from กฎกระทรวงกำหนดพิกัดอัตราภาษีสรรพสามิต พ.ศ. 2560 as amended, read in the
Excise Department's law database (consolidated schedule and the texts of each amending regulation):
* **01.01 petrol** (baht per litre): gasohol E10 5.850 (ฉบับที่ 36, from 1 Feb 2024; restated with the carbon price by
  ฉบับที่ 41 from 29 Mar 2025) and 6.750 from 7 May 2025 (ฉบับที่ 42); benzine (line `"sub": "benzine"`) 6.500 / 7.500;
  E20 (`"sub": "e20"`) 5.200 / 6.000. **01.05 diesel** (1)-(2): 6.440 (ฉบับที่ 38, from 20 Apr 2024; ฉบับที่ 41) and 7.440
  from 7 May 2025 (ฉบับที่ 42).
* **13.01 (1) (ก) beer** 22 % + 430 baht per litre of pure alcohol; **(ข) grape wine and sparkling wine** 5 % + 1 000
  (ฉบับที่ 39, from 23 Feb 2024); **13.02 (2) (ข) 2) distilled spirits** 20 % + 255; **(ก) white spirit** (line `"sub":
  "white"`) 2 % + 155.
* **14.01 (1) cigarettes** (ฉบับที่ 17, from 1 Oct 2021): suggested retail price up to 72 baht a pack 25 % + 1.25 baht a
  stick; above 72 baht 42 % + 1.25 (tier read on the pack of 20 at the line's price, VAT included: the Act's
  "ราคาขายปลีกแนะนำ" is the price to consumers, s. 4).
Not modelled: the surcharge for local government (มาตรา 150: rate by Royal Decree, at most 10 % of the tax; decree not
read) and the earmarked levies on alcohol and tobacco (health promotion, broadcasting, sports, elderly funds: their Acts
not read).

**Annual vehicle tax (5200, session 10, grade B)**: Motor Vehicle Act B.E. 2522 annual tax as set out by the Department of
Land Transport ("annual tax payment" page, dated 9 June 2016): private passenger cars of up to 7 seats by engine capacity,
0.50 baht per cc for the first 600 cc, 1.50 baht per cc from 601 to 1,800 cc, 4.00 baht per cc above 1,800 cc; twice that
for a car of a juristic person other than a hire-purchase lessor; a car registered for 5 years gets 10 % off in its 6th
year, 20 % in the 7th, 30 % in the 8th, 40 % in the 9th, 50 % from the 10th (the tax paid in 2025 is for registration year
2025 − first registration year + 1). Private motorcycles 100 baht each. Not modelled: cars of more than 7 seats, pickups
and trucks (by weight), electric vehicles (by weight, with temporary reductions not read).
-/

namespace ThGlobal.Consumption
open TaxKernel TaxKernel.Global

def vat : Vat :=
  { name := "ภาษีมูลค่าเพิ่ม", standard := 700, threshold := 1800000,
    classOf := fun gd => match gd with
      | .food | .newspapers | .books | .education | .health | .transport | .rent | .financial | .insurance => .exempt
      | _ => .standard }

-- provenance: property (well-formedness of the parameter record)
theorem vat_valid : TaxKernel.Global.Vat.wf vat = true := by decide

def vatStatute : String := "ประมวลรัษฎากร มาตรา 80 (10 %; 6.3 % by พ.ร.ฎ. ฉบับที่ 790 (to 30 Sep 2025) and 799 (1 Oct 2025 - 30 Sep 2026)) + local VAT 1/9 = 7 %, มาตรา 81 (1), มาตรา 81/1"

/-- RevenueCode81(1)(a)/(f),81/1,81/3; RoyalDecree432/2548arts4/5.
https://www.rd.go.th/5206.html ; https://www.rd.go.th/22646.html
The small-enterprise limit is inclusiveTHB1.8million taxablebase per corporate
accountingperiod. A registered enterprise remains taxable until authorised withdrawal;
small status therefore requires an explicit no-earlier-registration-liability fact.
Qualified exempt products explicitly assert no81/3election. Combined7% follows official
RevenueDepartment https://www.rd.go.th/english/6043.html ; the primary local levy
provision remains unread. No input credits, imports or intra-period crossing allocation. -/
/- Both2025/2026 qualified domestic baskets and actual registered supplies.
RevenueCode80,81(1)(a)/(f),81/3 and decrees790/799/807; same existing combined rate.
Registered supplies stay taxable below/above the small-enterprise limit. Qualified small
status applies in both years; crossing timing remains unpriced. owners/TH/TH26_SOURCE_REVIEW.md. -/
def thDate (date : String) (year : Nat := 2025) : Bool :=
  match date.splitOn "-" with
  | [ys, ms, ds] =>
    let month := ms.toNat?.getD 0
    let day := ds.toNat?.getD 0
    let days : List Nat := [31,28,31,30,31,30,31,31,30,31,30,31]
    ys == toString year && ms.length == 2 && ds.length == 2 && month >= 1 && month <= 12
    && day >= 1 && day <= (days[month-1]?).getD 0
  | _ => false

def thRate (gd : Good) (sub : String) : Option Int :=
  match gd, sub with
  | .other, "thOrdinaryDomestic" | .food, "thOrdinaryProcessedFood"
  | .books, "thOrdinaryNontextbook" => some 700
  | .food, "thUnprocessedAgricultureNoElection" | .books, "thTextbookNoElection"
  | .newspapers, "thNewspaperNoElection" => some 0
  | _, _ => none

def thScopedStatute : String := "RevenueCode81(1)(a)/(f),81/1,81/3;RoyalDecree432/2548arts4/5; combined7%RDguidance: https://www.rd.go.th/5206.html ; https://www.rd.go.th/22646.html ; https://www.rd.go.th/english/6043.html"

def thBasketActive (g : CanonGlobal) : Bool :=
  (consumptionX g).any fun (_,x) => ThGlobal.ThScope.ofText x.sub == .scoped

/-- Use the explicit transaction year for VAT and its status notes; annual PIT may use another year. -/
def thVatYear (g : CanonGlobal) : Nat :=
  match (TaxKernel.K.«date».str g.raw).splitOn "-" with
  | [ys, _, _] => ys.toNat?.getD g.year
  | _ => g.year

def thBasketReady (g : CanonGlobal) : Bool :=
  (thVatYear g == 2025 || thVatYear g == 2026) && thDate (TaxKernel.K.«date».str g.raw) (thVatYear g)
  && (consumptionX g).all (fun (s,x) => s.amount >= 0 && !x.imported
    && (x.date == TaxKernel.Global.DateIn.absent || thDate x.date.text (thVatYear g)) && (thRate s.good x.sub).isSome)

def thBasket (g : CanonGlobal) : List Charge :=
  if g.consumption.isEmpty then [] else
  if !thBasketActive g then [vat.basketCharge g.consumption vatStatute] else
  if !thBasketReady g then [] else
  let due := isum ((consumptionX g).map fun (s,x) =>
    let bp := (thRate s.good x.sub).getD 0
    divR .down (s.amount*bp) (BP+bp))
  [charge .vat vat.name (isum (g.consumption.map (·.amount))) id (fun _ => due)
    (eventTag := some .basket) (bearer := .consumer) (statute := thScopedStatute)]

def thRegime (g : CanonGlobal) : String := TaxKernel.K.«vatRegime».str (g.raw.getObjValD TaxKernel.K.«company».name)
def thBusinessActive (g : CanonGlobal) : Bool := (thRegime g).startsWith "th"

/-- Code81/1 and Decree432 arts4-5: the existing qualified status is dated by its event year. -/
def thSmallStatus (g : CanonGlobal) : Bool :=
  thRegime g == s!"thSmallExempt{thVatYear g}"

def thRates (g : CanonGlobal) : List (Option Int) :=
  let raw := TaxKernel.K.«sales».arr (g.raw.getObjValD TaxKernel.K.«company».name)
  g.company.sales.zipIdx.map fun (s,i) => thRate s.good (strField ((raw[i]?).getD Lean.Json.null) "sub")

def thBusinessReady (g : CanonGlobal) : Bool :=
  let co := g.raw.getObjValD TaxKernel.K.«company».name
  let annual := TaxKernel.K.«vatAnnualTaxableBase».int co (-1)
  (thVatYear g == 2025 || thVatYear g == 2026) && thDate (TaxKernel.K.«date».str g.raw) (thVatYear g)
  && g.company.inputs.isEmpty && TaxKernel.K.«inputVat».int co 0 == 0
  && g.company.sales.all (fun s => s.net >= 0 && !s.exported)
  && (thRates g).all (·.isSome)
  && (if thSmallStatus g then
      annual >= 0 && annual <= 1800000 && annual >= isum (g.company.sales.map (·.net))
      && TaxKernel.K.«vatNoPriorRegistrationLiability».bool co false
      && (thRates g).all (· == some 700)
    else thRegime g == s!"thRegistered{thVatYear g}")

def thBusiness (g : CanonGlobal) : List Charge :=
  if g.entity != .company || g.company.sales.isEmpty then [] else
  if !thBusinessActive g then [vat.businessCharge g.company vatStatute] else
  if !thBusinessReady g then [] else
  let due := if thSmallStatus g then 0 else
    isum ((g.company.sales.zip (thRates g)).map fun (s,r) => divR .down (s.net*r.getD 0) BP)
  [charge .vat vat.name (isum (g.company.sales.map (·.net))) id (fun _ => due)
    (eventTag := some .supplies) (bearer := .consumer) (statute := thScopedStatute)]

/-- พ.ร.บ.ภาษีสรรพสามิต 2560 มาตรา 17 (1): ad valorem on the retail price net of VAT 7 %. -/
def thRule (g : Good) (sub nm st : String) (adv perNum perDen : Int) (pure : Bool := false) (fr to : Option TaxKernel.Global.CalDay := none) : ExciseRule :=
  { good := g, sub := sub, name := nm, adValoremBp := adv, valueBase := .netOfVat, vatBp := 700,
    perUnitNum := perNum, perUnitDen := perDen, onPureAlcohol := pure, validFrom := fr, validTo := to,
    statute := "พ.ร.บ.ภาษีสรรพสามิต พ.ศ. 2560 มาตรา 5, 17 (1); กฎกระทรวงกำหนดพิกัดอัตราภาษีสรรพสามิต พ.ศ. 2560 " ++ st }

def thFuel (fr to : Option TaxKernel.Global.CalDay) (e10 benz e20 dsl : Int) (reg : String) : List ExciseRule :=
  [thRule .petrol "benzine" "ภาษีสรรพสามิต (น้ำมันเบนซิน)" s!"ประเภทที่ 01.01 (1), {reg}: {benz}/1000 บาทต่อลิตร" 0 benz 1000 false fr to,
   thRule .petrol "e20" "ภาษีสรรพสามิต (แก๊สโซฮอล์ อี 20)" s!"ประเภทที่ 01.01 (4), {reg}: {e20}/1000 บาทต่อลิตร" 0 e20 1000 false fr to,
   thRule .petrol "" "ภาษีสรรพสามิต (แก๊สโซฮอล์ อี 10)" s!"ประเภทที่ 01.01 (3), {reg}: {e10}/1000 บาทต่อลิตร" 0 e10 1000 false fr to,
   thRule .diesel "" "ภาษีสรรพสามิต (น้ำมันดีเซล)" s!"ประเภทที่ 01.05 (1)-(2), {reg}: {dsl}/1000 บาทต่อลิตร" 0 dsl 1000 false fr to]

def thDrinksTobacco : List ExciseRule :=
  [thRule .beer "" "ภาษีสรรพสามิต (เบียร์)" "ประเภทที่ 13.01 (1) (ก) (ฉบับที่ 39): ร้อยละ 22 และ 430 บาทต่อลิตรแห่งแอลกอฮอล์บริสุทธิ์" 2200 430 1 true,
   thRule .wine "" "ภาษีสรรพสามิต (ไวน์)" "ประเภทที่ 13.01 (1) (ข) (ฉบับที่ 39): ร้อยละ 5 และ 1,000 บาทต่อลิตรแห่งแอลกอฮอล์บริสุทธิ์" 500 1000 1 true,
   thRule .spirits "white" "ภาษีสรรพสามิต (สุราขาว)" "ประเภทที่ 13.02 (2) (ก): ร้อยละ 2 และ 155 บาทต่อลิตรแห่งแอลกอฮอล์บริสุทธิ์" 200 155 1 true,
   thRule .spirits "" "ภาษีสรรพสามิต (สุรากลั่น)" "ประเภทที่ 13.02 (2) (ข) 2): ร้อยละ 20 และ 255 บาทต่อลิตรแห่งแอลกอฮอล์บริสุทธิ์" 2000 255 1 true,
   { thRule .cigarettes "" "ภาษีสรรพสามิต (บุหรี่ซิกาแรต)" "ประเภทที่ 14.01 (1) (ก) (ฉบับที่ 17): ราคาขายปลีกแนะนำไม่เกินซองละ 72 บาท ร้อยละ 25 และ 1.25 บาทต่อมวน" 2500 125 100 with
       priceQty := 20000, maxUnitPrice := 72 },
   { thRule .cigarettes "" "ภาษีสรรพสามิต (บุหรี่ซิกาแรต)" "ประเภทที่ 14.01 (1) (ข) (ฉบับที่ 17): ราคาขายปลีกแนะนำเกินซองละ 72 บาท ร้อยละ 42 และ 1.25 บาทต่อมวน" 4200 125 100 with
       priceQty := 20000, minUnitPrice := 72 }]

def thPeriods : List (List ExciseRule) :=
  [thFuel none (some (TaxKernel.Global.CalDay.ymd 2025 5 7)) 5850 6500 5200 6440 "ฉบับที่ 36, 38, 41",
   thFuel (some (TaxKernel.Global.CalDay.ymd 2025 5 7)) none 6750 7500 6000 7440 "ฉบับที่ 42 (from 7 May 2025)",
   thDrinksTobacco]

/-- ExciseAct2560arts16-17; MR42/2568items01.01,01.05 explicitly count
fractional litres as one litre. Schedules13-14 combine specific and retail components.
Published7percentVAT: https://www.rd.go.th/english/6043.html
ExciseDepartment official legislation: https://www.excise.go.th/
Keep component fractions until wholeTHB output. Undatedfuel retains calendarallocation. -/
def thMeasuredDue2025 (r : ExciseRule) (s : Spend) : Int :=
  let fuel := s.good == .petrol || s.good == .diesel
  let q := if fuel then divR .up (pos s.quantity) 1000 * 1000 else pos s.quantity
  let unitsNum := if r.onPureAlcohol then q * pos s.abvBp else q
  let unitsDen := if r.onPureAlcohol then 10000000 else 1000
  let specDen := unitsDen * r.perUnitDen
  let vatDen := BP + r.vatBp
  divR .down (unitsNum * r.perUnitNum * vatDen + pos s.amount * r.adValoremBp * specDen)
    (specDen * vatDen)

def thExciseCharges (g : CanonGlobal) : List Charge :=
  thPeriods.flatMap fun rs =>
    (consumptionX g).flatMap fun (s,x) =>
      ((rs.filter (fun r => r.appliesTo g.year s x)).take 1).map fun r =>
        if g.year != 2025 || (!r.openWindow && !thDate x.date.text) then r.toCharge g.year s x else
        charge .excise r.name s.amount (fun _ => r.value s x)
          (fun _ => thMeasuredDue2025 r s)
          (event := if ThGlobal.ThSub.ofText x.sub == ThGlobal.ThSub.unstated then s.good.name else x.sub) (bearer := .consumer)
          (statute := r.statute ++ "; ExciseAct2560arts16-17; exactcomponent sum; fuel fractional litres count as one litre (MR42/2568); https://www.excise.go.th/")

def thVehSt : String := "Motor Vehicle Act B.E. 2522 annual tax (Department of Land Transport rate page, 2016): "

/-- Private passenger car (up to 7 seats), by cc; × 2 for a juristic person; reduction from the 6th registration year. -/
def thCarTax (company : Bool) : VehicleTax :=
  { name := if company then "ภาษีรถประจำปี (รถยนต์นั่งส่วนบุคคล, นิติบุคคล)" else "ภาษีรถประจำปี (รถยนต์นั่งส่วนบุคคล)",
    kinds := [.car], fuels := [.petrol, .diesel, .hybrid, .lpg, .cng],
    parts := [(.engineCcm, { steps := [(0, 50), (600, 150), (1800, 400)], den := 100 })],
    ageFactors := [(5, 9000), (6, 8000), (7, 7000), (8, 6000), (9, 5000)],
    multiplierBp := if company then 20000 else 10000,
    statute := thVehSt ++ "first 600 cc 0.50, 601-1,800 cc 1.50, above 1,800 cc 4.00 baht per cc"
      ++ (if company then "; juristic person: twice" else "") ++ "; 6th-10th registration year 10-50 % off" }

def thMotoTax : VehicleTax :=
  { name := "ภาษีรถประจำปี (รถจักรยานยนต์ส่วนบุคคล)", kinds := [.motorcycle], fixed := 100,
    statute := thVehSt ++ "private motorcycle 100 baht" }

def thVeh (g : CanonGlobal) : List VehicleTax := [thCarTax (g.entity == .company), thMotoTax]

def families : List Family :=
  [{ name := "5111 ภาษีมูลค่าเพิ่ม; 5121 ภาษีสรรพสามิต", covers := [.vat, .excise, .useOfGoods],
     run := fun _ g _ =>
       thBasket g
       ++ thBusiness g
       ++ thExciseCharges g
       ++ vehicleTaxCharges (thVeh g) g (firstOnly := true) }]

def absent : List Absent :=
  []

def notes : List String := ["TH 5111: Revenue Code ss. 80-81/1 (rd.go.th); 7 % by Royal Decree", "TH 5121: Excise Act 2560 s. 17 (1); กฎกระทรวงกำหนดพิกัดอัตราภาษีสรรพสามิต 2560 as amended (ฉบับที่ 17, 36, 38, 39, 41, 42), Excise Department law database", "TH 5200: annual vehicle tax (Motor Vehicle Act B.E. 2522) by cc via kernel VehicleTax (DLT rate page, B)"]

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  (if thBasketActive g && !g.consumption.isEmpty && !thBasketReady g then
    [if thVatYear g == 2026 then "5111 grade C: explicit2026domestic product qualification/noelection and valid date required; unknown or mixed unqualified basket unpriced" else "5111 grade C: explicit2025domestic product qualification/noelection and valid date required; unknown or mixed unqualified basket unpriced"] else []) ++
  (if thBusinessActive g && g.entity == .company && !g.company.sales.isEmpty && !thBusinessReady g then
    [if thVatYear g == 2026 then "5111 grade C: established2026registered status or eligible annual taxablebase/no earlier registration liability required; inputs,exports,unknown status and invalid date unpriced" else "5111 grade C: established2025registered status or eligible annual taxablebase/no earlier registration liability required; inputs,exports,unknown status and invalid date unpriced"] else []) ++
  (if g.consumption.any (fun s => s.good == .financial || s.good == .insurance) then ["specific business tax (Revenue Code Chapter 5) on banking and finance not modelled"] else [])
  ++ (if !thBasketActive g && g.consumption.any (fun s => s.good == .food) then ["food taken as unprocessed agricultural and animal products (exempt); processed food is taxable"] else [])
  ++ (if g.consumption.any (fun s => s.good == .spirits || s.good == .wine || s.good == .beer || s.good == .cigarettes || s.good == .tobaccoOther || s.good == .petrol || s.good == .diesel) then ["the surcharge for local government (Excise Act 2560 s. 150, Royal Decree rate up to 10 % of the excise) and the earmarked health, broadcasting, sports and elderly-fund levies on alcohol and tobacco are not modelled"] else [])
  ++ (if g.consumption.any (fun s => s.good == .petrol) then ["petrol taken as gasohol E10 unless the line has \"sub\": \"benzine\" or \"e20\""] else [])
  ++ (if g.consumption.any (fun s => s.good == .tobaccoOther) then ["excise on cut tobacco and cigars (per gram, items 14.01 (2), (5), (6)) not modelled (no mass rule written)"] else [])
  ++ (if g.consumption.any (fun s => s.good == .cigarettes) then ["the 72-baht tier is read on the line's price per pack of 20 (VAT included); a line without a quantity is in no tier"] else [])
  ++ vehicleTaxUnknown "annual vehicle tax" (thVeh g) g
  ++ vehicleTaxUnmatched "annual vehicle tax" (thVeh g) g
  ++ (if g.vehicles.isEmpty then [] else ["annual vehicle tax: a car is read as a private passenger car of up to 7 seats; cars of more than 7 seats, pickups and trucks (by weight) and electric vehicles (by weight, temporary reductions) not modelled"])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard vat.embedded { good := .clothing, amount := 10700 } == 700
#guard vat.embedded { good := .rent, amount := 10700 } == 0
#guard vat.net { turnover := 1800000, sales := [{ good := .other, net := 1800000 }] } == 0
#guard thPeriods.length == 3
#guard ((thPeriods.getD 0 []).find? (fun e => e.good == .petrol && e.sub == "")).map (fun e => e.dutyOn { good := .petrol, amount := 3500, quantity := 100000 } {}) == some 585
#guard ((thPeriods.getD 1 []).find? (fun e => e.good == .diesel)).map (fun e => e.dutyOn { good := .diesel, amount := 3300, quantity := 100000 } {}) == some 744
#guard (thDrinksTobacco.find? (fun e => e.good == .beer)).map (fun e => e.dutyOn { good := .beer, amount := 107, quantity := 1000, abvBp := 500 } {}) == some 43
#guard ((thDrinksTobacco.filter (fun e => e.good == .cigarettes)).getD 1 default).dutyOn { good := .cigarettes, amount := 107, quantity := 20000 } {} == 67
#guard ((thCarTax false).parts.map (fun (_, t) => t.amount 1500)) == [1650]
#guard ((thCarTax false).parts.map (fun (_, t) => t.amount 2400)) == [4500]

/- "The standard rate of VAT is 10%, but the rate is currently reduced to 7% until 30 September 2027" (PwC Thailand, Corporate - Other taxes, last reviewed 24 Aug 2026). Rate only; the threshold and the classes are not checked here. -/
-- provenance: independent (secondary: PwC, Worldwide Tax Summaries Thailand, 2026)
#guard vat.standard == 700

end ThGlobal.Consumption


-- B1 helper tests: begin (behavioural tests of the shared helpers in this file; expected values fixed outside the model)
-- provenance: property (independent expected value: Gregorian calendar, 2025 is not a leap year; month lengths 31, 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31; dates are YYYY-MM-DD as the input schema documents)
#guard (ThGlobal.Consumption.thDate "2025-01-31") && !(ThGlobal.Consumption.thDate "2025-01-32")
#guard (ThGlobal.Consumption.thDate "2025-02-28") && !(ThGlobal.Consumption.thDate "2025-02-29")
#guard (ThGlobal.Consumption.thDate "2025-03-31") && !(ThGlobal.Consumption.thDate "2025-03-32")
#guard (ThGlobal.Consumption.thDate "2025-04-30") && !(ThGlobal.Consumption.thDate "2025-04-31")
#guard (ThGlobal.Consumption.thDate "2025-05-31") && !(ThGlobal.Consumption.thDate "2025-05-32")
#guard (ThGlobal.Consumption.thDate "2025-06-30") && !(ThGlobal.Consumption.thDate "2025-06-31")
#guard (ThGlobal.Consumption.thDate "2025-07-31") && !(ThGlobal.Consumption.thDate "2025-07-32")
#guard (ThGlobal.Consumption.thDate "2025-08-31") && !(ThGlobal.Consumption.thDate "2025-08-32")
#guard (ThGlobal.Consumption.thDate "2025-09-30") && !(ThGlobal.Consumption.thDate "2025-09-31")
#guard (ThGlobal.Consumption.thDate "2025-10-31") && !(ThGlobal.Consumption.thDate "2025-10-32")
#guard (ThGlobal.Consumption.thDate "2025-11-30") && !(ThGlobal.Consumption.thDate "2025-11-31")
#guard (ThGlobal.Consumption.thDate "2025-12-31") && !(ThGlobal.Consumption.thDate "2025-12-32")
-- provenance: property (independent expected value: calendar, there is no month 13 and no day 0)
#guard !(ThGlobal.Consumption.thDate "2025-13-01") && !(ThGlobal.Consumption.thDate "2025-01-00")
-- B1 helper tests: end
