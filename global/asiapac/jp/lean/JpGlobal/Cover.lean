import JpGlobal.Y2026.Model
import TaxKernel.Global2
import JpGlobal.ResidentialUnitValuation

/-!
# Japan: optional statutory inputs (absent by default)

A line without these keys computes exactly as before: the wrapped families run on the unchanged entity and the added
family books nothing. Tax year 2025 (calendar) for the 2025 key, 2026 for the 2026 key.

**Income tax**
* 所得税法 30条 (退職所得): (allowance − 退職所得控除) × 1/2, the deduction 40万 × years up to 20 years, then 800万 +
  70万 × (years − 20), at least 80万 (30条 3項-5項); no halving for 特定役員退職手当等 (officers, 5 years or less) and,
  for other service of 5 years or less, halving only on the first 300万 (30条 2項); taxed separately at the 89条 table,
  復興特別所得税 2.1 % (復興財源確保法 13条), residence tax 10 % (地方税法 50条の4, 328条の3). Adult keys
  `retirementAllowance`, `serviceYears`, `officer`.
* 租税特別措置法 41条 (住宅借入金等特別控除): 0.7 % of the year-end balance up to the cap for the home's kind and the
  year of entry (2024-2025: 認定住宅 4,500万, ZEH 3,500万, 省エネ基準 3,000万, households raising children or young
  couples 5,000万 / 4,500万 / 4,000万; other new homes 0; existing homes 3,000万 certified, 2,000万 other; 2022-2023:
  5,000万 / 4,500万 / 4,000万 / 3,000万); 13 years for new homes, 10 for existing; total income at most 2,000万;
  credit against income tax, the remainder against residence tax up to 5 % of taxable income and 97,500円 (地方税法
  附則 5条の4の2). Adult keys `mortgageBalance`, `homeKind`, `homeMovedInYear`, `childRearing`.
* 所得税基本通達 36-37 (2021): an insurance policy a company transfers to an officer or employee is valued at its
  surrender value, but at the amount the company carries as an asset when the surrender value is under 70 % of it; the
  difference from the price paid is salary. `incomes[]` kind `insurancePolicyTransfer` (`assetValue`, `surrenderValue`,
  `paid`).
* 耐用年数省令 3条 1項 2号: a used asset's life is the statutory life less the elapsed years plus 20 % of them (20 % of
  the life when fully elapsed), at least 2 years; 租税特別措置法 41条の4の3: the part of a real-estate loss from
  depreciation of a used building abroad computed that way is disregarded. `incomes[]` kind `rentalBuilding` (`cost`,
  `lifeYears`, `elapsedYears`, `used`, `foreign`, `rent`).
**National pension and health insurance** (household flag `nationalInsurance`): 国民年金法 87条: monthly premium
16,980円 (FY2024), 17,510円 (FY2025), 17,920円 (FY2026) for adults 20-59 who are not insured employees (厚生年金保険法
12条: monthly wage under 88,000円) and not dependent spouses (国民年金法 7条 1項 3号; 健康保険法 3条 7項: annual income
under 130万); 国民健康保険 (国民健康保険法 76条, 地方税法 703条の4) at the municipality's income rate `nhiIncomeRateBp`
on income less 43万 plus `nhiPerCapita`, at most 109万 (令 29条の7).
**Inheritance and gift tax** (相続税法): with `statutoryHeirs` on an inheritance: basic exemption 3,000万 + 600万 per
statutory heir (15条), adopted children counted up to one when a natural child exists, two otherwise (15条 2項;
`adoptedChildren`, `naturalChildren`); death benefits exempt up to 500万 per statutory heir (12条 1項 5号,
`lifeInsurance`); total tax from each heir's statutory share (16条: the spouse half with `spouseHeir`, the rest
equally) at the 16条 table, shared by the acquired value (`estateValue`); 20 % more for an heir other than a spouse,
parent or child (18条, `relation`); spouse credit (19条の2) up to 1億6,000万 or the statutory share. Small residential
land (租税特別措置法 69条の4): 80 % off up to 330 m² for a home site, 400 m² business, 50 % off up to 200 m² rented
(`homeLandValue`, `homeLandM2`, `landUse`). Condominium units: statutory value at least 60 % of `marketValue` (財産評価
基本通達, 2024 区分所有補正, `condominium`). Gifts: 租税特別措置法 70条の2の2 (education funds in trust to a lineal
descendant under 30, up to 1,500万, made by 31 March 2026) and 70条の2の3 (marriage and childcare, up to 1,000万, by 31
March 2025) (`educationTrust`, `weddingTrust`, `date`). 相続税法 1条の3, 1条の4: assets abroad given to a recipient
abroad are outside the tax only if the recipient has had no domicile in Japan for 10 years (or is not a national) and
the donor has had none for 10 years (`foreignAsset`, `recipientYearsAbroad`, `recipientNational`, `donorYearsAbroad`).
**Companies**: 租税特別措置法 59条の3 (innovation box, fiscal years from 1 April 2025): 30 % of the income from
qualifying patents and software, times the share of qualifying R&D (`qualifyingIpIncome`, `nexusBp`), is deducted;
67条の5 (SMEs): assets under 30万円 each deducted at once, up to 300万円 a year (`smallAssetsCost`,
`smallAssetsLifeYears`); 法人税基本通達 9-3-5の2: term insurance with a peak surrender ratio over 50 % is carried as an
asset for 40 % (to 70 %), 60 % (to 85 %), or the ratio × 90 % of the premium (`insurancePremium`, `peakSurrenderBp`);
法人税法 23条, 61条の2 17項: a deemed dividend on a buy-back is excluded and, in a wholly-owned group, the capital loss is
not recognised (`buybackDeemedDividend`, `buybackCapitalLoss`, `whollyOwnedGroup`). Consumption tax: 消費税法 37条
(簡易課税: base-period taxable sales up to 5,000万, deemed purchase rates 90/80/70/60/50/40 % by business type 1-6;
`simplifiedMethod`, `businessType`, `baseSales`); 30条 10項 (no input credit for residential rental buildings of 1,000万
or more, from 1 October 2020; `inputs[]` with `residentialRentalBuilding`).
-/

namespace JpGlobal.Cover
open TaxKernel TaxKernel.Global Lean

def jArr (j : Json) (k : String) : List Json := (arrField j k).toList
def has (j : Json) (k : String) : Bool := match j.getObjVal? k with | .ok _ => true | _ => false
def coRaw (g : CanonGlobal) : Json := match g.raw.getObjVal? "company" with | .ok j => j | _ => Json.null
def hhRaw (g : CanonGlobal) : Json := g.household.raw
def incomesOf (g : CanonGlobal) (k : String) : List Json := (jArr g.raw "incomes").filter (strField · "kind" == k)
def sumI (l : List Json) (f : Json → Int) : Int := l.foldl (fun a x => a + f x) 0
def mulBp (x bp : Int) : Int := (x * bp + 5000) / 10000
/-- concept `lawAsOf` (CXX): the date whose law applies, read on the line, the household or the company; `lawDate` is its alias -/
def lawDate (g : CanonGlobal) : String :=
  strField g.raw "lawAsOf" (strField g.household.raw "lawAsOf" (strField (g.raw.getObjValD "company") "lawAsOf" (strField g.raw "lawDate" "9999-12-31")))
def down (x u : Int) : Int := if x ≤ 0 then x else x / u * u
def bumpAdult (h : Json) (i : Nat) (k : String) (d : Int) : Json :=
  if d == 0 then h else
  let as := arrField h "adults"
  if i < as.size then h.setObjVal! "adults" (Json.arr (as.modify i fun a => a.setObjVal! k (toJson (intField a k + d))))
  else h
def bumpTop (h : Json) (k : String) (d : Int) : Json := if d == 0 then h else h.setObjVal! k (toJson (intField h k + d))
def adults (g : CanonGlobal) : List Json := (arrField (hhRaw g) "adults").toList
def pitTax (pit : List String → Json → Json) (args : List String) (h : Json) : Int := jsonIncomeTax (pit args h)

/-! ## 退職所得 -/

def retireDeduction (y : Int) : Int :=
  let y := max 1 y
  max 800000 (if y ≤ 20 then 400000 * y else 8000000 + 700000 * (y - 20))

def retireTaxable (a : Json) : Int :=
  let amt := pos (intField a "retirementAllowance")
  let y := intField a "serviceYears" 1
  let x := pos (amt - retireDeduction y)
  let t := if y ≤ 5 then (if boolField a "officer" then x else min x 3000000 / 2 + pos (x - 3000000)) else x / 2
  down t 1000

/-- 所得税法 89条 (quick-deduction form of the table) -/
def table89 (x : Int) : Int :=
  if x ≤ 1950000 then x * 5 / 100 else if x ≤ 3300000 then x * 10 / 100 - 97500
  else if x ≤ 6950000 then x * 20 / 100 - 427500 else if x ≤ 9000000 then x * 23 / 100 - 636000
  else if x ≤ 18000000 then x * 33 / 100 - 1536000 else if x ≤ 40000000 then x * 40 / 100 - 2796000
  else x * 45 / 100 - 4796000

def retireTax (a : Json) : Int :=
  let t := retireTaxable a
  let it := table89 t
  let rec_ := it * 21 / 1000
  down (it + rec_) 100 + down (t / 10) 100

/-! ## 住宅借入金等特別控除 -/

def loanCap (a : Json) : Int :=
  let k := strField a "homeKind" "other"
  let yr := intField a "homeMovedInYear" 2024
  let cr := boolField a "childRearing"
  if yr ≤ 2023 then
    match k with
    | "certified" => 50000000 | "zeh" => 45000000 | "energy" => 40000000 | "existingCertified" => 30000000
    | "existing" => 20000000 | _ => 30000000
  else
    match k with
    | "certified" => if cr then 50000000 else 45000000
    | "zeh" => if cr then 45000000 else 35000000
    | "energy" => if cr then 40000000 else 30000000
    | "existingCertified" => 30000000 | "existing" => 20000000 | _ => 0

def loanYears (a : Json) : Int := if (strField a "homeKind" "other").startsWith "existing" then 10 else 13

def loanCredit (yr : Nat) (a : Json) : Int :=
  let since := (yr : Int) - intField a "homeMovedInYear" 2024
  if since < 0 || since ≥ loanYears a then 0 else
  down (mulBp (min (pos (intField a "mortgageBalance")) (loanCap a)) 70) 100

/-! ## National pension and health insurance -/

def kyuyoKojo (w : Int) : Int :=
  if w ≤ 0 then 0 else if w ≤ 1900000 then min w 650000 else if w ≤ 3600000 then w * 30 / 100 + 80000
  else if w ≤ 6600000 then w * 20 / 100 + 440000 else if w ≤ 8500000 then w * 10 / 100 + 1100000 else 1950000

def npPremium (yr : Nat) : Int := if yr ≥ 2026 then 3 * 17510 + 9 * 17920 else 3 * 16980 + 9 * 17510

def insuredEmployee (a : Json) : Bool := intField a "wages" ≥ 1056000

def incomeOf (a : Json) : Int := pos (intField a "wages" - kyuyoKojo (intField a "wages")) + pos (intField a "selfEmployment")

def dependentSpouse (g : CanonGlobal) (i : Nat) (a : Json) : Bool :=
  boolField (hhRaw g) "married" && i == 1 && insuredEmployee ((adults g).getD 0 Json.null)
    && intField a "wages" + intField a "selfEmployment" < 1300000

def niCharges (yr : Nat) (g : CanonGlobal) : List Charge :=
  if !(boolField (hhRaw g) "nationalInsurance") then [] else
  (adults g).zipIdx.flatMap fun (a, i) =>
    if insuredEmployee a || dependentSpouse g i a then [] else
    let age := intField a "age" 40
    let np := if 20 ≤ age && age ≤ 59 then npPremium yr else 0
    let nhi := if has a "nhiIncomeRateBp" then
        min 1090000 (mulBp (pos (incomeOf a - 430000)) (intField a "nhiIncomeRateBp") + pos (intField a "nhiPerCapita")) else 0
    [flatCharge .sscSelf s!"国民年金保険料 (adult {i + 1})" np (statute := "国民年金法 7条 1項 1号, 87条 (FY premium by month)") (level := .social),
     flatCharge .sscSelf s!"国民健康保険 (adult {i + 1})" nhi (level := .local) (statute := "国民健康保険法 76条; 地方税法 703条の4 (municipal rate input); 令 29条の7 (109万)")]

/-! ## Income-tax family -/

/-- the 70 % test applies to transfers from 1 July 2021 (line key `lawDate`: before, the surrender value) -/
def policyBenefit (ld : String) (j : Json) : Int :=
  let av := pos (intField j "assetValue")
  -- the record's `amount` (the value transferred) stands for the surrender value when that is not given
  let sv := pos (intField j "surrenderValue" (intField j "amount"))
  let v := if ld ≥ "2021-07-01" && sv * 10 < av * 7 then av else sv
  pos (v - intField j "paid")

def usedLife (j : Json) : Int :=
  let l := max 2 (intField j "lifeYears" 22)
  let e := pos (intField j "elapsedYears")
  if !(boolField j "used") then l else max 2 (if e ≥ l then l * 20 / 100 else l - e + e * 20 / 100)

def bldgDep (j : Json) : Int := pos (intField j "cost") / usedLife j

/-- rental income change of one building record: rent less depreciation, the foreign used-building loss disregarded -/
def bldgNet (j : Json) : Int :=
  let r := pos (intField j "rent")
  let n := r - bldgDep j
  if boolField j "foreign" && boolField j "used" then max 0 n else n

def anyPit (g : CanonGlobal) : Bool :=
  !(incomesOf g "insurancePolicyTransfer").isEmpty || !(incomesOf g "rentalBuilding").isEmpty

def adjustedHousehold (g : CanonGlobal) : Json :=
  let h1 := (incomesOf g "insurancePolicyTransfer").foldl (fun h j => bumpAdult h (natField j "person") "wages" (policyBenefit (lawDate g) j)) (hhRaw g)
  bumpTop h1 "rentalIncome" (sumI (incomesOf g "rentalBuilding") bldgNet)

def pitFamily (yr : Nat) (pit : List String → Json → Json) : Family :=
  { name := "optional statutory inputs (JP, individuals)", covers := [],
    run := fun args g _ =>
      if g.companyOnly then [] else
      let h := hhRaw g
      let adj := if anyPit g then [flatCharge .pit "所得税・住民税: optional inputs (給与 benefit, 不動産所得)" (pitTax pit args (adjustedHousehold g) - pitTax pit args h)
          (statute := "所得税基本通達 36-37; 耐用年数省令 3条 1項 2号; 租税特別措置法 41条の4の3; rates: 1.x model")] else []
      let ret := (adults g).zipIdx.filter (fun (a, _) => has a "retirementAllowance") |>.map fun (a, i) =>
        flatCharge .pit s!"退職所得 (adult {i + 1})" (retireTax a) (base := retireTaxable a)
          (statute := "所得税法 30条, 89条; 復興財源確保法 13条 (2.1 %); 地方税法 50条の4, 328条の3 (10 %)")
      let hl := (adults g).zipIdx.filter (fun (a, _) => has a "mortgageBalance") |>.map fun (a, i) =>
        let cr := loanCredit yr a
        let pj := pit args (if anyPit g then adjustedHousehold g else h)
        let it := pos (intField pj "incomeTax")
        let fromIt := min cr (it * 1000 / 1021)
        let fromRes := min (cr - fromIt) 97500
        flatCharge .pit s!"住宅借入金等特別控除 (adult {i + 1})" (-(fromIt * 1021 / 1000 + fromRes))
          (statute := "租税特別措置法 41条, 41条の2の2; 地方税法 附則 5条の4の2 (97,500円)")
      adj ++ ret ++ hl ++ niCharges yr g }

/-! ## Inheritance and gift tax -/

def inhTable (x : Int) : Int :=
  if x ≤ 0 then 0 else if x ≤ 10000000 then x / 10 else if x ≤ 30000000 then x * 15 / 100 - 500000
  else if x ≤ 50000000 then x * 20 / 100 - 2000000 else if x ≤ 100000000 then x * 30 / 100 - 7000000
  else if x ≤ 200000000 then x * 40 / 100 - 17000000 else if x ≤ 300000000 then x * 45 / 100 - 27000000
  else if x ≤ 600000000 then x * 50 / 100 - 42000000 else x * 55 / 100 - 72000000

def legacyStatValue (j : Json) (t : Transfer) : Int :=
  let base := if t.assessed ≥ 0 then t.assessed else t.value
  let b1 := if boolField j "condominium" && has j "marketValue" then max base (intField j "marketValue" * 60 / 100) else base
  let lv := pos (intField j "homeLandValue")
  let m2 := max 1 (intField j "homeLandM2" 330)
  let (lim, rate) := match strField j "landUse" "residence" with
    | "business" => ((400 : Int), (8000 : Int)) | "rental" => (200, 5000) | _ => (330, 8000)
  let red := if lv == 0 then 0 else mulBp (lv * min m2 lim / m2) rate
  pos (b1 - red)

def statValue (j : Json) (t : Transfer) : Int :=
  match ResidentialUnitValuation.total? j with
  | some v => v
  | none => legacyStatValue j t


def heirsCounted (j : Json) : Int :=
  let n := max 0 (intField j "statutoryHeirs" 1)
  let ad := pos (intField j "adoptedChildren")
  n + min ad (if intField j "naturalChildren" 1 > 0 then 1 else 2)

def outsideScope (j : Json) : Bool :=
  boolField j "foreignAsset" &&
    (intField j "heirYearsNonResident" (intField j "recipientYearsAbroad" 0) > 10 || !(boolField j "recipientNational" true))
      && intField j "donorYearsNonResident" (intField j "donorYearsAbroad" 0) > 10

def inhTax (j : Json) (t : Transfer) : Int :=
  if outsideScope j then 0 else
  let n := heirsCounted j
  let mine := statValue j t
  let est := max mine (intField j "estateValue" mine)
  let ins := min (pos (intField j "lifeInsurance")) (5000000 * n)
  let estTaxable := pos (est - ins - (30000000 + 6000000 * n))
  let sp := boolField j "spouseHeir"
  let others := if sp then n - 1 else n
  let shareOther := if others ≤ 0 then 0 else (if sp then estTaxable / 2 else estTaxable) / others
  -- 相続税法 15条, 16条: with no statutory heir the basic exemption is 3,000万 and the total tax is the table applied
  -- to the whole taxable amount (one share)
  let total := if n ≤ 0 then inhTable (down estTaxable 1000) else
    (if sp then inhTable (down (estTaxable / 2) 1000) else 0) + others * inhTable (down shareOther 1000)
  let myAcq := pos (mine - (if est == 0 then 0 else ins * mine / est))
  let estNet := pos (est - ins)
  let my := if estNet == 0 then 0 else total * myAcq / estNet
  let my2 := if [Relation.spouse, .child, .parent].contains t.relation then my else my * 12 / 10
  let spouseCredit := if t.relation == .spouse && estNet > 0 then
      min my2 (total * min myAcq (max 160000000 (estNet / 2)) / estNet) else 0
  down (pos (my2 - spouseCredit)) 100

def giftExempt (j : Json) (t : Transfer) : Int :=
  let d := strField j "date" "2025-06-30"
  let ed := if boolField j "educationTrust" && t.recipientAge < 30 && d ≤ "2026-03-31" then 15000000 else 0
  let wd := if boolField j "weddingTrust" && t.recipientAge < 50 && d ≤ "2025-03-31" then 10000000 else 0
  if outsideScope j then t.value else min t.value (ed + wd)

def inhKeys : List String := ["statutoryHeirs", "homeLandValue", "condominium", "foreignAsset", "lifeInsurance"]
def giftKeys : List String := ["educationTrust", "weddingTrust", "foreignAsset"]

def keyed (j : Json) (t : Transfer) : Bool :=
  (t.kind == .inheritance && (inhKeys.any (has j ·) || (ResidentialUnitValuation.present j "residentialUnitValuation" && (ResidentialUnitValuation.total? j).isSome))) || (t.kind == .gift && giftKeys.any (has j ·))

def wrapTransfers (f : Family) : Family :=
  { f with run := fun a g p =>
      let rs := jArr g.raw "transfers"
      if !(g.transfers.zipIdx.any fun (t, i) => keyed (rs.getD i Json.null) t) then f.run a g p else
      let ts := g.transfers.zipIdx.map fun (t, i) =>
        let j := rs.getD i Json.null
        if !(keyed j t) then t
        else if t.kind == .inheritance then { t with value := 0, assessed := 0 }
        else { t with value := t.value - giftExempt j t, assessed := if t.assessed ≥ 0 then pos (t.assessed - giftExempt j t) else t.assessed }
      let own := g.transfers.zipIdx.filterMap fun (t, i) =>
        let j := rs.getD i Json.null
        if keyed j t && t.kind == .inheritance then
          some (flatCharge .estate s!"相続税 (transfer {i + 1}, statutory-share method)" (inhTax j t) (base := statValue j t)
            (statute := "相続税法 1条の3, 12条 1項 5号, 15条, 16条, 18条, 19条の2; 租税特別措置法 69条の4; 財産評価基本通達 (区分所有補正)" ++ (if ResidentialUnitValuation.present j "residentialUnitValuation" then "; NTA4667; 令5課評2-74 (explicit unit valuation facts)" else "")))
        else none
      f.run a { g with transfers := ts } p ++ own }

/-! ## Companies -/

def ipDed (c : Json) : Int := mulBp (mulBp (pos (intField c "qualifyingIpIncome")) (min 10000 (intField c "nexusBp" 10000))) 3000

def smallDed (c : Json) : Int :=
  let x := min (pos (intField c "smallAssetsCost")) 3000000
  x - x / max 1 (intField c "smallAssetsLifeYears" 4)

def insAsset (c : Json) : Int :=
  let pr := pos (intField c "insurancePremium")
  let r := intField c "peakSurrenderBp"
  if r ≤ 5000 then 0 else if r ≤ 7000 then pr * 40 / 100 else if r ≤ 8500 then pr * 60 / 100 else mulBp pr (r * 90 / 100)

/-- 法人税法 61条の2 17項 applies from 1 October 2010 (line key `lawDate`: before, the loss was recognised) -/
def buybackAdj (ld : String) (c : Json) : Int :=
  if boolField c "whollyOwnedGroup" && ld ≥ "2010-10-01" then 0 else -(pos (intField c "buybackCapitalLoss"))

def coKeys : List String :=
  ["qualifyingIpIncome", "smallAssetsCost", "insurancePremium", "buybackCapitalLoss", "buybackDeemedDividend"]

def profitAdj (g : CanonGlobal) : Int :=
  let c := coRaw g
  insAsset c + buybackAdj (lawDate g) c - ipDed c - smallDed c

def wrapCit (f : Family) : Family :=
  { f with run := fun a g p =>
      if g.entity != .company || !(coKeys.any (has (coRaw g) ·)) then f.run a g p else
      f.run a { g with company := { g.company with profit := g.company.profit + profitAdj g } } p }

def simpleRate (t : Int) : Int :=
  match t with | 1 => 9000 | 2 => 8000 | 3 => 7000 | 4 => 6000 | 5 => 5000 | _ => 4000

def vatAdj (g : CanonGlobal) : Int :=
  let c := coRaw g
  let v := JpGlobal.Consumption.vat
  let co := g.company
  let denied := if lawDate g < "2020-10-01" then 0 else sumI ((jArr c "inputs").filter (boolField · "residentialRentalBuilding")) fun j =>
    (v.rateOf (Good.ofString (strField j "good")) * pos (intField j "net")) / 10000
  let simple := if boolField c "simplifiedMethod" && intField c "baseSales" 0 ≤ 50000000 then
      let out := v.outputTax co.sales
      (out - mulBp out (simpleRate (intField c "businessType" 5))) - (out - v.inputTax co.inputs)
    else 0
  denied + simple

def coFamily : Family :=
  { name := "optional statutory inputs (JP, companies)", covers := [],
    run := fun _ g _ =>
      if g.entity != .company then [] else
      let a := vatAdj g
      (if a != 0 then [flatCharge .vat "消費税: 簡易課税 (37条) / 居住用賃貸建物 (30条 10項)" a (statute := "消費税法 30条 10項, 37条; 消費税法施行令 57条")] else []) }

def wrap (f : Family) : Family :=
  if f.name == "1200 corporate income tax and withholding" then wrapCit f
  else if f.name == "4300 相続税・贈与税" then wrapTransfers f else f

def withCover (m : GlobalModel) (yr : Nat) (pit : List String → Json → Json) : GlobalModel :=
  { m with families := m.families.map wrap ++ [pitFamily yr pit, coFamily], unsupported := fun args g => m.unsupported args g ++ ResidentialUnitValuation.diagnostics g }

def dated : DatedModel :=
  { base := withCover JpGlobal.model 2025 JpGlobal.pitLine,
    years := [withCover JpGlobal.Y2026.model 2026 JpGlobal.Y2026.pitLine26] }

#guard modelledYears dated.forYear == [2025, 2026]
#guard retireDeduction 30 == 15000000
#guard retireDeduction 1 == 800000
#guard table89 10000000 == 1764000
#guard inhTable 100000000 == 23000000
#guard heirsCounted (Json.mkObj [("statutoryHeirs", (1 : Nat)), ("adoptedChildren", (3 : Nat))]) == 2
#guard heirsCounted (Json.mkObj [("statutoryHeirs", (1 : Nat)), ("adoptedChildren", (3 : Nat)), ("naturalChildren", (0 : Nat))]) == 3
#guard ipDed (Json.mkObj [("qualifyingIpIncome", (100000000 : Nat)), ("nexusBp", (10000 : Nat))]) == 30000000
#guard simpleRate 5 == 5000

end JpGlobal.Cover
