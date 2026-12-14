import CnGlobal.Y2026.Model
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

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

def withWages (c : HouseholdLine) (i : Nat) (d : Int) : HouseholdLine :=
  { c with adults := c.adults.zipIdx.map (fun (a, k) => if k == i then { a with wages := a.wages + d } else a),
           raw := let as := TaxKernel.K.«adults».arr c.raw
                  if i < as.size then c.raw.setObjVal! TaxKernel.K.«adults».name (Json.arr (as.modify i fun a => a.setObjVal! TaxKernel.K.«wages».name (toJson (TaxKernel.K.«wages».int a + d)))) else c.raw }

def bonusCharges (pit : List String → HouseholdLine → Int) (args : List String) (g : CanonGlobal) : List Charge :=
  ((TaxKernel.K.«adults».arr g.household.raw).toList.zipIdx.filter (fun (a, _) => TaxKernel.K.«annualBonus».hasEntry a)).map fun (a, i) =>
    let b := pos (TaxKernel.K.«annualBonus».int a)
    let sep := bonusTax b
    -- MOF/STA2023No30 II: "并入当年综合所得"; IIT6(1) deducts actual premiums.
    -- The bonus is already in wages in this alternative: clear its separate component
    -- so Beijing assessed remuneration is counted once. Both2025/2026.
    -- Sources/conditions: owners/CN/BONUS_EMPLOYEE_ASSESSMENT_REVIEW.md.
    let combined := withWages g.household i b
    let rawAdults := TaxKernel.K.«adults».arr combined.raw
    let combinedRaw := combined.raw.setObjVal! TaxKernel.K.«adults».name (Json.arr (rawAdults.modify i fun a => a.setObjVal! TaxKernel.K.«annualBonus».name (toJson (0 : Int))))
    let combined := { combined with raw := combinedRaw }
    let comp := pit args combined - pit args g.household
    -- 公告2023年第30号 一: "不并入当年综合所得 ... 单独计算纳税"; 二: "也可以选择并入当年综合所得计算纳税".
    -- Adult input `bonusMergeElection` (2025 and 2026 keys; notice in force to 2027-12-31): true = merged (二),
    -- false = separate (一); absent = separate (一 is the rule, 二 "也可以选择" is the taxpayer's election).
    let useSep := match a.getObjVal? TaxKernel.K.«bonusMergeElection».name with
      | .ok (Json.bool true) => false
      | .ok (Json.bool false) => true
      | _ => true
    flatCharge .pit s!"全年一次性奖金 (adult {i + 1}: {if useSep then "separate" else "in comprehensive income"})" (if useSep then sep else comp) (base := b)
      (statute := "财政部 税务总局公告 2023年第30号 I (separate), II (comprehensive), III (through 2027); 个人所得税法 6条(1): the cheaper")

/- 实施条例 art.15 (2018-12-18; effective2019-01-01, both2025/2026):
“取得经营所得的个人，没有综合所得的…应当减除费用6万元”.
Apply once for the supported single-owner, single actual-accounting record. Other
income/assessment combinations retain the explicit deduction-sequencing limitation.
Source hashes, operative text and conditions: owners/CN/BUSINESS_BASIC_REVIEW.md. -/
def soleBasicReady (g : CanonGlobal) : Bool :=
  g.entity == .household && (jArr g.household.raw "adults").length == 1 &&
  -- 2026-11-30: one or more actual-accounting records of the one owner (two or more are combined in `soleCombined`).
  g.household.adults.length == 1 && 1 ≤ (incomesOf g "soleProprietorRevenue").length &&
  g.household.adults.all (fun a => a.wages == 0 && a.selfEmployment == 0) &&
  (jArr g.household.raw "adults").all (fun a => TaxKernel.K.«annualBonus».int a == 0 && TaxKernel.K.«employeeShareBenefit».int a == 0 && !CnTax.otherComprehensivePresent a) &&
  (jArr g.raw "incomes").all (fun j => if TaxKernel.K.«kind».str j == "cnLotteryPrize" then
    (j.getObjValD TaxKernel.K.«amount».name).getInt?.toOption == some 0 || CnGlobal.Capital.lotteryInputReady g else
    TaxKernel.K.«kind».str j == "soleProprietorRevenue" ||
    TaxKernel.K.«amount».int j == 0 || ["interest", "dividend", "dividends", "rent", "rentalIncome"].contains (TaxKernel.K.«kind».str j) ||
    (TaxKernel.K.«kind».str j == "cnPersonalPensionDistribution" && TaxKernel.K.«person».int j == 0 && (CnGlobal.Capital.personalPensionDistributionBase j).isSome)) &&
  (incomesOf g "soleProprietorRevenue").all (fun j => !TaxKernel.K.«deemed».bool j && TaxKernel.K.«person».int j == 0)

/-- MOF/STA2019No99 III(2)/(3),VI and2018Reg art19: ordinary annual business
charity limit30% of income before donation; no deduction under deemed assessment.
Use the supported single-owner business-only case; other income needs allocation facts.
Original text/hash/conditions: owners/CN/BUSINESS_DONATION_REVIEW.md. -/
def soleDonationReady (g : CanonGlobal) : Bool :=
  soleBasicReady g && g.household.interest == 0 && g.household.dividends == 0 &&
  g.household.rentalIncome == 0 && g.household.capitalGains == 0 && g.disposals.isEmpty &&
  (jArr g.raw "incomes").all (fun j => TaxKernel.K.«kind».str j == "soleProprietorRevenue" || TaxKernel.K.«amount».int j == 0)

/-- 公告2024年第21号 I-II permits an actual annual contribution selected
for business income, including a person with separate comprehensive income.
Only one actual-accounting owner/record is supported; no duplicate adult business path. -/
def solePensionReady (g : CanonGlobal) : Bool :=
  g.entity == .household && (jArr g.household.raw "adults").length == 1 &&
  g.household.adults.length == 1 && (incomesOf g "soleProprietorRevenue").length == 1 &&
  g.household.adults.all (fun a => a.selfEmployment == 0) &&
  (jArr g.raw "incomes").all (fun j => if TaxKernel.K.«kind».str j == "cnLotteryPrize" then
    (j.getObjValD TaxKernel.K.«amount».name).getInt?.toOption == some 0 || CnGlobal.Capital.lotteryInputReady g else
    TaxKernel.K.«kind».str j == "soleProprietorRevenue" || TaxKernel.K.«amount».int j == 0 ||
    ["interest", "dividend", "dividends", "rent", "rentalIncome", "cnPersonalPensionDistribution"].contains (TaxKernel.K.«kind».str j)) &&
  (incomesOf g "soleProprietorRevenue").all (fun j => !TaxKernel.K.«deemed».bool j && TaxKernel.K.«person».int j == 0)

def soleChargesEach (g : CanonGlobal) : List Charge :=
  (incomesOf g "soleProprietorRevenue").zipIdx.flatMap fun (j, i) =>
    let rev := pos (TaxKernel.K.«amount».int j)
    -- Art15: “专项附加扣除在办理汇算清缴时减除”; existing declared child claim, both years.
    -- Original sources/conditions: owners/CN/BUSINESS_CHILD_REVIEW.md.
    let childDed := if soleBasicReady g then CnTax.childAnnual g.household else 0
    let medicalDed := if soleBasicReady g then CnTax.medicalSelfClaim ((TaxKernel.K.«adults».arr g.household.raw).getD 0 Json.null) + CnTax.medicalFamilyDeduction g.household 0 else 0
    let degreeDed := if soleBasicReady g then CnTax.continuingDegreeDeduction ((TaxKernel.K.«adults».arr g.household.raw).getD 0 Json.null) else 0
    let certificateDed := if soleBasicReady g then CnTax.continuingCertificateDeduction g.year ((TaxKernel.K.«adults».arr g.household.raw).getD 0 Json.null) else 0
    let elderDed := if soleBasicReady g then CnTax.elderSupportDeduction ((TaxKernel.K.«adults».arr g.household.raw).getD 0 Json.null) else 0
    let loanDed := if soleBasicReady g then CnTax.homeLoanDeduction g.household 0 else 0
    let taxableBeforePension := if TaxKernel.K.«deemed».bool j then rev * TaxKernel.K.«deemedRateBp».int j 1000 / 10000 else pos (rev - TaxKernel.K.«costs».int j - (if soleBasicReady g then 60000 else 0) - childDed - medicalDed - degreeDed - certificateDed - elderDed - loanDed)
    let pensionDed := if solePensionReady g then min taxableBeforePension (CnTax.personalPensionBusiness ((TaxKernel.K.«adults».arr g.household.raw).getD 0 Json.null)) else 0
    let taxable0 := taxableBeforePension - pensionDed
    -- “当年经营所得应纳税所得额的百分之三十”; both2025/2026.
    let donationDed := if soleDonationReady g then min (pos g.household.charitable) (taxable0 * 30 / 100) else 0
    let taxable := taxable0 - donationDed
    let t0 := bizTax taxable
    -- No12 I: “不超过200万元的部分，减半征收”; effective through2027-12-31.
    -- Keep ordinary tax on the excess. Ceil the whole-CNY relief to preserve existing below-limit flooring.
    let t := if TaxKernel.K.«individualBusiness».bool j then t0 - (bizTax (min taxable 2000000) + 1) / 2 else t0
    let vat := if rev ≤ 1200000 then 0 else rev / 100
    [flatCharge .pit s!"经营所得 (business {i + 1})" t (base := taxable)
       (statute := "个人所得税法 3条, 附表二; 国税发〔2000〕16号 7条 (核定征收); 财政部 税务总局公告 2023年第12号 (个体工商户 halved)" ++ (if soleBasicReady g then "; 个人所得税法实施条例15条 (annual basic deduction CNY60000)" else "") ++ (if childDed > 0 then "; 国发〔2018〕41号 arts5-7/25/30; 国发〔2022〕8号; 国发〔2023〕13号 (declared child deduction)" else "") ++ (if medicalDed > 0 then (if CnTax.medicalFamilyDeduction g.household 0 > 0 then "; 国发〔2018〕41号 arts11-13/25/29/30; 实施条例15条 (explicit medical claimant, separate patient threshold15000/cap80000, annual expenses after reimbursement)" else "; 国发〔2018〕41号 arts11-13/25/30; 实施条例15条 (own-patient annual medical expenses after reimbursement, self claim, threshold15000/cap80000)") else "") ++ (if degreeDed > 0 then "; 国发〔2018〕41号 arts8-9/25/30; 实施条例15条 (continuing-degree own claim, China study,400 monthly with48-month period ceiling)" else "") ++ (if certificateDed > 0 then "; 国发〔2018〕41号 arts8/10/25/30; 实施条例15条 (own qualifying continuing-education certificate,3600 in award year)" else "") ++ (if elderDed > 0 then "; 国发〔2018〕41号 arts22-23/25/29/30; 国发〔2023〕13号 III-V; 实施条例15条 (elderly support,3000 monthly total/1500 shared-person ceiling)" else "") ++ (if loanDed > 0 then "; 国发〔2018〕41号 arts14-16/20/25/30; 实施条例15条 (one full home-loan claimant,1000 monthly within240 months, no rental claim)" else "") ++ (if donationDed > 0 then "; 财政部 税务总局公告2019年第99号 III/VI; 实施条例19条 (ordinary annual business charitable deduction)" else "") ++ (if pensionDed > 0 then "; 财政部 税务总局公告2024年第21号 I-II (actual personal-pension contribution selected for business income, annual personal limit12000)" else "")),
     flatCharge .vat s!"增值税 (小规模纳税人, business {i + 1})" vat (base := rev)
       (statute := "财政部 税务总局公告 2023年第19号 (1 %), 2023年第1号 (monthly 100,000)")]

/-- 2026-11-30: 国家税务总局公告2023年第12号 二: "若个体工商户从两处以上取得经营所得，需在办理年度汇总纳税申报时，合并
个体工商户经营所得年应纳税所得额，重新计算减免税额，多退少补" (with 财政部 税务总局公告2023年第12号 一: the part up to
2,000,000 halved); 个人所得税法 附表二 and 实施条例 15条 (one 60,000 deduction): a person's two or more actual-accounting
`soleProprietorRevenue` records are one annual taxable income, one ladder, one 2,000,000 halving limit (the 个体工商户
records' share of the combined net income). Deemed (核定) records stay per record; the pension and donation deductions
are not applied to a combined income. VAT stays per record (each registered business is its own small-scale taxpayer). -/
def soleCombined (g : CanonGlobal) (p : Int) : List Charge :=
  let recs := ((incomesOf g "soleProprietorRevenue").zipIdx).filter (fun (j, _) => !TaxKernel.K.«deemed».bool j && TaxKernel.K.«person».int j == p)
  if recs.length < 2 then [] else
  let netOf := fun (j : Json) => pos (TaxKernel.K.«amount».int j) - TaxKernel.K.«costs».int j
  let net := sumI (recs.map (·.1)) netOf
  let ibNet := sumI ((recs.filter (fun (j, _) => TaxKernel.K.«individualBusiness».bool j)).map (·.1)) netOf
  let a0 := (TaxKernel.K.«adults».arr g.household.raw).getD 0 Json.null
  let ded := if soleBasicReady g then 60000 + CnTax.childAnnual g.household + CnTax.medicalSelfClaim a0 +
      CnTax.medicalFamilyDeduction g.household 0 + CnTax.continuingDegreeDeduction a0 +
      CnTax.continuingCertificateDeduction g.year a0 + CnTax.elderSupportDeduction a0 + CnTax.homeLoanDeduction g.household 0
    else 0
  let taxable := pos (net - ded)
  let t0 := bizTax taxable
  let relief := if 0 < net && 0 < ibNet then (bizTax (min taxable 2000000) * min ibNet net / net + 1) / 2 else 0
  let names := String.intercalate ", " (recs.map (fun (_, i) => toString (i + 1)))
  [flatCharge .pit s!"经营所得 (businesses {names} combined)" (t0 - relief) (base := taxable)
    (statute := "个人所得税法 3条, 附表二; 实施条例15条; 国家税务总局公告2023年第12号 二 (两处以上 合并 重新计算减免税额); 财政部 税务总局公告2023年第12号 一 (个体工商户 不超过200万元 减半)")]

def soleCharges (g : CanonGlobal) : List Charge :=
  let recs := (incomesOf g "soleProprietorRevenue").zipIdx
  let nd := recs.filter (fun (j, _) => !TaxKernel.K.«deemed».bool j)
  let multiP : List Int := ((nd.map (fun (j, _) => TaxKernel.K.«person».int j)).eraseDups).filter
    (fun p => 2 ≤ (nd.filter (fun (j, _) => TaxKernel.K.«person».int j == p)).length)
  let multiIdx : List Nat := (nd.filter (fun (j, _) => multiP.contains (TaxKernel.K.«person».int j))).map (·.2)
  let each := (soleChargesEach g).filter (fun c => !(multiIdx.any (fun i => c.tax == s!"经营所得 (business {i + 1})")))
  each ++ multiP.flatMap (soleCombined g)

def personalLine (j : Json) : Bool := TaxKernel.K.«personalLuggage».bool j || TaxKernel.K.«crossBorderEcommerce».bool j

def importCharges (g : CanonGlobal) : List Charge :=
  let rs := (jArr g.raw "consumption").filter personalLine
  let lug := rs.filter (boolField · "personalLuggage")
  let trips := max 1 (TaxKernel.K.«trips».int g.raw 1)
  let lugAmt := sumI lug (fun j => pos (TaxKernel.K.«amount».int j))
  let free := 5000 * trips
  let excess := pos (lugAmt - free)
  let rate := sumI lug (fun j => TaxKernel.K.«postalRateClass».int j 20) / max 1 lug.length
  let ecom := rs.filter (boolField · "crossBorderEcommerce")
  let ecAmt := sumI ecom (fun j => pos (TaxKernel.K.«amount».int j))
  let ecIn := min ecAmt 26000
  (if lug.isEmpty then [] else [flatCharge .goodsOther "进境物品进口税 (personal luggage)" (excess * rate / 100) (base := lugAmt)
      (statute := "海关总署公告 2010年第54号 (5,000 per entry); 税委会〔2019〕17号 (13 / 20 / 50 %)")])
  ++ (if ecom.isEmpty then [] else [flatCharge .vat "跨境电商零售进口 (import VAT × 70 %)" (ecIn * 91 / 1000 + pos (ecAmt - ecIn) * 13 / 100) (base := ecAmt)
      (statute := "财关税〔2016〕18号; 财关税〔2018〕49号 (5,000 / 26,000; 0 duty; 70 % of VAT 13 %)")])

def dropPersonal (g : CanonGlobal) : CanonGlobal :=
  let rs := jArr g.raw "consumption"
  if !(rs.any personalLine) then g else
  let keep := (g.consumption.zipIdx.filter fun (_, i) => !(personalLine (rs.getD i Json.null))).map (·.1)
  let raw := g.raw.setObjVal! TaxKernel.K.«consumption».name (Json.arr (rs.filter (fun j => !(personalLine j))).toArray)
  { g with consumption := keep, raw := raw }

def wrap (f : Family) : Family :=
  if f.covers.contains .vat || f.covers.contains .goodsOther then { f with run := fun a g p => f.run a (dropPersonal g) p } else f

def family (pit : List String → HouseholdLine → Int) : Family :=
  { name := "optional statutory inputs (CN)", covers := [],
    run := fun args g _ => if g.companyOnly then [] else bonusCharges pit args g ++ soleCharges g ++ importCharges g }


/- Vehicle Purchase Tax Law (2018-12-29), arts.1-6,9,12; Announcement2023 No10 I-III.
Official held pages, hashes, Chinese quotations and conditions: owners/CN/FIXES.md.
Art.4: “税率为百分之十”; art.6(1): “不包括增值税税款” (both years).
2025: “每辆新能源乘用车免税额不超过3万元”; 2026: “减半征收” and
“每辆新能源乘用车减税额不超过1.5万元”. The amounts cap relief, not liability. -/
def purchaseItems (g : CanonGlobal) : List Json :=
  (jArr g.raw "assets").filter (strField · "kind" == "vehicle") ++
    jArr (g.raw.getObjValD TaxKernel.K.«company».name) "vehicles"

def purchaseYear (j : Json) : Option Nat :=
  (Qualification.dateParts (TaxKernel.K.«purchaseDate».str j)).map (·.1)

def purchasePrice (j : Json) : Option Int := do
  if TaxKernel.K.«purchasePriceExVat».hasEntry j then
    let n ← (j.getObjValD TaxKernel.K.«purchasePriceExVat».name).getInt?.toOption
    if n < 0 then none else some n
  else
    let gross ← (j.getObjValD TaxKernel.K.«purchasePriceInclVat».name).getInt?.toOption
    let vat ← (j.getObjValD TaxKernel.K.«purchaseVatAmount».name).getInt?.toOption
    if gross < 0 || vat < 0 || vat > gross then none else some (gross - vat)

def purchaseDue (year : Nat) (j : Json) : Option Int := do
  if year != 2025 && year != 2026 then none else do
  if purchaseYear j != some year || TaxKernel.K.«purchaseMethod».str j != "buy" then none else do
  let kind := TaxKernel.K.«vehicleKind».str j
  if !["car", "truck", "bus", "trailer", "motorcycle", "tram"].contains kind then none else do
  -- Art.1: “排气量超过一百五十毫升的摩托车”.
  if kind == "motorcycle" then
    let cc ← (j.getObjValD TaxKernel.K.«engineCcm».name).getInt?.toOption
    if cc < 0 then none else if cc ≤ 150 then return 0
  if TaxKernel.K.«firstTaxedBefore».bool j then return 0
  if ["diplomatic", "military", "fire_rescue", "fixed_equipment", "urban_bus"].contains
      (TaxKernel.K.«exemptionCode».str j) then return 0
  let price ← purchasePrice j
  if !TaxKernel.K.«qualifyingNEV».bool j then return price / 10
  if !["car", "bus", "truck"].contains kind then none else do
  let passenger ← if kind == "truck" then some false else do
    let seats ← (j.getObjValD TaxKernel.K.«seats».name).getInt?.toOption
    if seats < 1 then none else some (seats ≤ 9)
  if year == 2025 then return if passenger then max 0 (price / 10 - 30000) else 0
  -- Compute the half-rate before flooring to whole CNY; 100010 / 20 = 5000.
  return if passenger then max (price / 20) (max 0 (price / 10 - 15000)) else price / 20

def vehiclePurchaseCharges (g : CanonGlobal) : List Charge :=
  (purchaseItems g).zipIdx.filterMap fun (j, i) =>
    (purchaseDue g.year j).map fun due =>
      flatCharge .useOfGoods s!"车辆购置税 (vehicle {i + 1})" due
        (base := (purchasePrice j).getD 0)
        (statute := "中华人民共和国车辆购置税法 arts.1-6,9,12; 财政部 税务总局 工业和信息化部公告2023年第10号 I-III (2025 exemption, passenger relief cap CNY30000; 2026 half-rate, passenger relief cap CNY15000)")

def purchaseWarnings (g : CanonGlobal) : List String :=
  (purchaseItems g).zipIdx.flatMap fun (j, i) =>
    if !TaxKernel.K.«purchaseDate».hasEntry j && !TaxKernel.K.«purchaseMethod».hasEntry j then []
    else if (purchaseYear j).isSome && purchaseYear j != some g.year then []
    else if (purchaseDue g.year j).isNone then
      [s!"5200 vehicle purchase {i + 1}: unsupported acquisition method, date, category or missing price/measurement facts; no purchase amount computed"]
    else [s!"5200 vehicle purchase {i + 1}: domestic purchase for own use assumed from owned asset; eligibility codes assert full statutory conditions; reassessment, currency conversion, separated battery invoices, change-of-use recapture and refunds not modelled"]

def vehiclePurchaseFamily : Family :=
  { name := "5200 车辆购置税 (2025-2026 purchases)", covers := [.useOfGoods],
    run := fun _ g _ => vehiclePurchaseCharges g }

def withVehiclePurchase (m : GlobalModel) : GlobalModel :=
  { m with
    families := m.families ++ [vehiclePurchaseFamily]
    unsupported := fun args g => m.unsupported args g ++ purchaseWarnings g }


def withCover (m : GlobalModel) : GlobalModel :=
  { m with
    families := m.families.map wrap ++ [family (fun args c => jsonIncomeTax (m.pit args c))]
    unsupported := fun args g => m.unsupported args g ++
      (if !(incomesOf g "soleProprietorRevenue").isEmpty && CnTax.homeLoanRequested g.household && !soleBasicReady g then ["1100 grade C: home-loan-interest deduction on a business revenue record needs the supported single-owner actual-accounting path without comprehensive income; no home-loan deduction on this record"] else []) ++
      (if !(incomesOf g "soleProprietorRevenue").isEmpty && (jArr g.household.raw "adults").any CnTax.elderSupportRequested && !soleBasicReady g then ["1100 grade C: elderly-support deduction on a business revenue record needs the supported single-owner actual-accounting path without comprehensive income; no elderly-support deduction on this record"] else []) ++
      (if !(incomesOf g "soleProprietorRevenue").isEmpty && (jArr g.household.raw "adults").any CnTax.continuingCertificateRequested && !soleBasicReady g then ["1100 grade C: continuing-certificate deduction on a business revenue record needs the supported single-owner actual-accounting path without comprehensive income; no certificate deduction on this record"] else []) ++
      (if !(incomesOf g "soleProprietorRevenue").isEmpty && (jArr g.household.raw "adults").any CnTax.continuingDegreeRequested && !soleBasicReady g then ["1100 grade C: continuing-degree deduction on a business revenue record needs the supported single-owner actual-accounting path without comprehensive income; no degree deduction on this record"] else []) ++
      (if !(incomesOf g "soleProprietorRevenue").isEmpty && ((jArr g.household.raw "adults").any (fun a => CnTax.medicalSelfClaimAmount a > 0) || CnTax.medicalFamilyRequested g.household) && !soleBasicReady g then [if CnTax.medicalFamilyRequested g.household then "1100 grade C: medical family election on a business revenue record needs the supported single-owner actual-accounting path without comprehensive income; no medical deduction on this record" else "1100 grade C: medical self claim on a business revenue record needs the supported single-owner actual-accounting path without comprehensive income; no medical deduction on this record"] else []) ++
      (if !(incomesOf g "soleProprietorRevenue").isEmpty && (jArr g.household.raw "adults").any (fun a => TaxKernel.K.«cnPersonalPensionBusinessPaid».int a > 0) && !solePensionReady g then ["1100 grade C: selected business personal-pension contribution on a record requires one owner, one actual-accounting business, person0 and no concurrent adult business path; record deduction not computed"] else []) ++
      (if soleDonationReady g && g.household.charitable > 0 then ["1100 business charitable deduction: qualifying donation at statutory value limited to30% of annual base before donation; recipient/evidence/year/ownership facts supplied, no duplicate cost deduction; full-deduction regimes and other-income allocation not computed"] else []) ++
      (if (incomesOf g "soleProprietorRevenue").isEmpty then [] else
        if soleBasicReady g then [(if CnTax.childAnnual g.household > 0 then "1100 business-income path: single-owner actual-accounting basic and declared child deductions applied; full-year child eligibility/claim is an input assumption; other deductions, loss carryover and multiple-business aggregation not computed" else "1100 business-income path: single-owner actual-accounting annual basic deduction applied; special/additional/other deductions, loss carryover and multiple-business aggregation not computed")] else ["1100 business-income path: input net/deemed base used per record; personal-relief sequencing, multi-business/person aggregation, loss carryover and all statutory base deductions not computed"]) }

def dated : DatedModel := { base := withVehiclePurchase (withCover CnGlobal.model), years := [withVehiclePurchase (withCover CnGlobal.Y2026.model)] }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard modelledYears dated.forYear == [2025, 2026]
#guard bonusTax 36000 == 1080
#guard bonusTax 36001 == 3390
#guard bonusTax 36001 - bonusTax 36000 == 2310
#guard bizTax 100000 == 9500

-- provenance: property (L057 reviewer D14: the typed family test agrees with the name test it replaced on every family of the base and 2026 models)
#guard (CnGlobal.Cover.dated.base.families ++ CnGlobal.Cover.dated.years.flatMap (·.families)).all fun f => (f.name.startsWith "5111" || f.name.startsWith "5123") == (f.covers.contains .vat || f.covers.contains .goodsOther)

/- PwC WWTS China, Individual - Taxes on personal income (last reviewed 22 July 2026), Table II:
   "Over 3,000 to 12,000 10 210": annual-bonus method on 100,000 / 12 = 8,333 -> 10 %, quick deduction 210:
   100,000 x 10 % - 210 = 9,790. -/
-- provenance: independent (secondary: PwC, Worldwide Tax Summaries: China, People's Republic of, 2026)
#guard bonusTax 100000 == 9790
/- Same source, business income: "0 to 30,000 5; Over 30,000 to 90,000 10; Over 90,000 to 300,000 20":
   30,000 x 5 % + 60,000 x 10 % + 10,000 x 20 % = 9,500. -/
-- provenance: independent (secondary: PwC, Worldwide Tax Summaries: China, People's Republic of, 2026)
#guard bizTax 100000 == 9500

end CnGlobal.Cover
