import CnGlobal.Y2026.Model
import TaxKernel.Global2

/-!
# China: optional statutory inputs (absent by default)

A line without these keys computes exactly as before.

* **全年一次性奖金** (财政部 税务总局公告 2023年第30号, to 31 December 2027): the annual one-off bonus (`annualBonus` on an
  adult) may be taxed on its own: the bonus divided by 12 picks the rate and quick deduction of the monthly table
  (3 % to 3,000; 10 % less 210 to 12,000; 20 % less 1,410 to 25,000; 25 % less 2,660 to 35,000; 30 % less 4,410 to
  55,000; 35 % less 7,160 to 80,000; 45 % less 15,160), applied to the whole bonus; or it may be added to comprehensive
  income (个人所得税法 6条, the 1.x model). The cheaper option is taken (an election).
* **经营所得** of a sole proprietorship or individual business (`incomes[]` kind `soleProprietorRevenue`: `amount`
  revenue, `costs`, `deemed` with `deemedRateBp`): 个人所得税法 3条, 附表二 (5 % to 30,000; 10 % less 1,500 to 90,000;
  20 % less 10,500 to 300,000; 30 % less 40,500 to 500,000; 35 % less 65,500); deemed assessment (核定征收,
  国税发〔2000〕16号 7条) taxes revenue × the deemed profit rate instead of revenue less costs; individual businesses
  (`individualBusiness`) pay half on taxable income up to 2,000,000 (财政部 税务总局公告 2023年第12号); small-scale VAT 1 %
  on revenue (公告 2023年第19号), nil when monthly sales are at most 100,000 (公告 2023年第1号).
* **Personal imports** (`consumption[]` lines with `personalLuggage` or `crossBorderEcommerce`): 进境物品进口税
  (海关总署公告 2010年第54号: residents' goods up to 5,000 per entry free, `trips`; above, 税委会〔2019〕17号 rates 13 / 20 /
  50 % by `postalRateClass`); cross-border e-commerce retail imports (财关税〔2016〕18号, 财关税〔2018〕49号): no duty and
  70 % of import VAT (13 %) within 5,000 per order and 26,000 a year. Such lines are left out of the domestic basket and
  of the customs family.
-/

namespace CnGlobal.Cover
open TaxKernel TaxKernel.Global Lean

def jArr (j : Json) (k : String) : List Json := (arrField j k).toList
def has (j : Json) (k : String) : Bool := match j.getObjVal? k with | .ok _ => true | _ => false
def incomesOf (g : CanonGlobal) (k : String) : List Json := (jArr g.raw "incomes").filter (strField · "kind" == k)
def sumI (l : List Json) (f : Json → Int) : Int := l.foldl (fun a x => a + f x) 0

def bonusTax (b : Int) : Int :=
  if b ≤ 0 then 0 else if b ≤ 36000 then b * 3 / 100 else if b ≤ 144000 then b * 10 / 100 - 210
  else if b ≤ 300000 then b * 20 / 100 - 1410 else if b ≤ 420000 then b * 25 / 100 - 2660
  else if b ≤ 660000 then b * 30 / 100 - 4410 else if b ≤ 960000 then b * 35 / 100 - 7160 else b * 45 / 100 - 15160

def bizTax (x : Int) : Int :=
  if x ≤ 0 then 0 else if x ≤ 30000 then x * 5 / 100 else if x ≤ 90000 then x * 10 / 100 - 1500
  else if x ≤ 300000 then x * 20 / 100 - 10500 else if x ≤ 500000 then x * 30 / 100 - 40500 else x * 35 / 100 - 65500

def withWages (c : Canon) (i : Nat) (d : Int) : Canon :=
  { c with adults := c.adults.zipIdx.map (fun (a, k) => if k == i then { a with wages := a.wages + d } else a),
           raw := let as := arrField c.raw "adults"
                  if i < as.size then c.raw.setObjVal! "adults" (Json.arr (as.modify i fun a => a.setObjVal! "wages" (toJson (intField a "wages" + d)))) else c.raw }

def bonusCharges (pit : List String → Canon → Int) (args : List String) (g : CanonGlobal) : List Charge :=
  ((arrField g.household.raw "adults").toList.zipIdx.filter (fun (a, _) => has a "annualBonus")).map fun (a, i) =>
    let b := pos (intField a "annualBonus")
    let sep := bonusTax b
    let comp := pit args (withWages g.household i b) - pit args g.household
    flatCharge .pit s!"全年一次性奖金 (adult {i + 1}: {if sep ≤ comp then "separate" else "in comprehensive income"})" (min sep comp) (base := b)
      (statute := "财政部 税务总局公告 2023年第30号 (separate, monthly table) or 个人所得税法 6条 (comprehensive income): the cheaper")

def soleCharges (g : CanonGlobal) : List Charge :=
  (incomesOf g "soleProprietorRevenue").zipIdx.flatMap fun (j, i) =>
    let rev := pos (intField j "amount")
    let taxable := if boolField j "deemed" then rev * intField j "deemedRateBp" 1000 / 10000 else pos (rev - intField j "costs")
    let t0 := bizTax taxable
    let t := if boolField j "individualBusiness" && taxable ≤ 2000000 then t0 / 2 else t0
    let vat := if rev ≤ 1200000 then 0 else rev / 100
    [flatCharge .pit s!"经营所得 (business {i + 1})" t (base := taxable)
       (statute := "个人所得税法 3条, 附表二; 国税发〔2000〕16号 7条 (核定征收); 财政部 税务总局公告 2023年第12号 (个体工商户 halved)"),
     flatCharge .vat s!"增值税 (小规模纳税人, business {i + 1})" vat (base := rev)
       (statute := "财政部 税务总局公告 2023年第19号 (1 %), 2023年第1号 (monthly 100,000)")]

def personalLine (j : Json) : Bool := boolField j "personalLuggage" || boolField j "crossBorderEcommerce"

def importCharges (g : CanonGlobal) : List Charge :=
  let rs := (jArr g.raw "consumption").filter personalLine
  let lug := rs.filter (boolField · "personalLuggage")
  let trips := max 1 (intField g.raw "trips" 1)
  let lugAmt := sumI lug (fun j => pos (intField j "amount"))
  let free := 5000 * trips
  let excess := pos (lugAmt - free)
  let rate := sumI lug (fun j => intField j "postalRateClass" 20) / max 1 lug.length
  let ecom := rs.filter (boolField · "crossBorderEcommerce")
  let ecAmt := sumI ecom (fun j => pos (intField j "amount"))
  let ecIn := min ecAmt 26000
  (if lug.isEmpty then [] else [flatCharge .goodsOther "进境物品进口税 (personal luggage)" (excess * rate / 100) (base := lugAmt)
      (statute := "海关总署公告 2010年第54号 (5,000 per entry); 税委会〔2019〕17号 (13 / 20 / 50 %)")])
  ++ (if ecom.isEmpty then [] else [flatCharge .vat "跨境电商零售进口 (import VAT × 70 %)" (ecIn * 91 / 1000 + pos (ecAmt - ecIn) * 13 / 100) (base := ecAmt)
      (statute := "财关税〔2016〕18号; 财关税〔2018〕49号 (5,000 / 26,000; 0 duty; 70 % of VAT 13 %)")])

def dropPersonal (g : CanonGlobal) : CanonGlobal :=
  let rs := jArr g.raw "consumption"
  if !(rs.any personalLine) then g else
  let keep := (g.consumption.zipIdx.filter fun (_, i) => !(personalLine (rs.getD i Json.null))).map (·.1)
  let raw := g.raw.setObjVal! "consumption" (Json.arr (rs.filter (fun j => !(personalLine j))).toArray)
  { g with consumption := keep, raw := raw }

def wrap (f : Family) : Family :=
  if f.name.startsWith "5111" || f.name.startsWith "5123" then { f with run := fun a g p => f.run a (dropPersonal g) p } else f

def family (pit : List String → Canon → Int) : Family :=
  { name := "optional statutory inputs (CN)", covers := [],
    run := fun args g _ => if g.companyOnly then [] else bonusCharges pit args g ++ soleCharges g ++ importCharges g }


def vehiclePurchaseCharges (g : CanonGlobal) : List Charge :=
  if intField g.raw "year" != 2025 then [] else
  ((jArr g.raw "assets").filter (fun j =>
      strField j "kind" == "vehicle" &&
      ["car", "truck", "bus", "trailer", "motorcycle"].contains (strField j "vehicleKind") &&
      strField j "purchaseMethod" == "buy" &&
      (strField j "purchaseDate").startsWith "2025-" &&
      !(boolField j "firstTaxedBefore") && has j "purchasePriceExVat" &&
      intField j "purchasePriceExVat" > 0)).zipIdx.map fun (j, i) =>
    let price := intField j "purchasePriceExVat"
    let normal := price / 10
    let exemption := ["diplomatic", "military", "fire_rescue", "fixed_equipment", "urban_bus"].contains (strField j "exemptionCode")
    let qualified := strField j "vehicleKind" == "car" && strField j "fuel" == "electric" && boolField j "qualifyingNEV"
    let due := if exemption then 0 else if qualified then max 0 (normal - 30000) else normal
    flatCharge .useOfGoods s!"车辆购置税 (vehicle {i + 1})" due (base := price)
      (statute := "中华人民共和国车辆购置税法 arts. 1-6, 9, 12; 财政部 税务总局 工业和信息化部公告2023年第10号 (2024-25 qualified passenger vehicles, CNY30,000 cap)")

def vehiclePurchaseFamily : Family :=
  { name := "5200 车辆购置税 (2025 purchases)", covers := [.useOfGoods],
    run := fun _ g _ => vehiclePurchaseCharges g }

def withVehiclePurchase (m : GlobalModel) : GlobalModel :=
  { m with families := m.families ++ [vehiclePurchaseFamily] }

def withCover (m : GlobalModel) : GlobalModel :=
  { m with families := m.families.map wrap ++ [family (fun args c => jsonIncomeTax (m.pit args c))] }

def dated : DatedModel := { base := withVehiclePurchase (withCover CnGlobal.model), years := [withCover CnGlobal.Y2026.model] }

#guard modelledYears dated.forYear == [2025, 2026]
#guard bonusTax 36000 == 1080
#guard bonusTax 36001 == 3390
#guard bonusTax 36001 - bonusTax 36000 == 2310
#guard bizTax 100000 == 9500

end CnGlobal.Cover
