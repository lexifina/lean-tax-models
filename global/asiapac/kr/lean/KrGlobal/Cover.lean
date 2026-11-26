import KrGlobal.Y2026.Model
import TaxKernel.Global2
import TaxKernel.Global2.Benefits

/-!
# Korea: optional statutory inputs (absent by default)

A line without these keys computes exactly as before. Calendar tax year 2025 / 2026.

**양도소득세 on homes** (disposals of kind `home` carrying `homesOwned`): 소득세법 89조 1항 3호 and 시행령 154조, 160조:
one home of a household (1세대) held 2 years (and lived in 2 years when bought in a regulated area, `regulatedArea`,
`residedMonths`) is exempt up to a price of 12억; above, the gain × (price − 12억) / price is taxed; 시행령 155조 20항:
registered rental homes (`registeredRentalHomes`) are not counted for the residence; 95조 2항 장기보유특별공제 (table 1:
2 % a year from 3 years, at most 30 %; table 2 for the one home: 4 % a year held and 4 % a year lived, at most 40 % each);
103조 2,500,000 basic deduction; 104조 rates: 70 % under 1 year, 60 % under 2 years, else the 55조 table; the surcharges for
several homes (104조 7항) are suspended to 9 May 2026 (시행령 167조의3, 167조의10) and not applied; local income tax 10 %
(지방세법 103조의3).
**종합부동산세** (line key `homesOwned`): 종부세법 8조: official values of the homes less 9억 (12억 for one home of a
household), × 60 % (시행령 2조의4); 9조 rates (two homes or fewer: 0.5-2.7 %; three or more: 0.5-5.0 %; companies 2.7 %
/ 5.0 % on the whole value); registered rental homes excluded (8조 2항, assets `registeredRental`); a home in trust is
the settlor's (7조 2항, from 2021); 재산세 on the same base credited (9조 3항, apportioned); 농어촌특별세 20 % (농특세법
5조 1항 8호).
**취득세 on homes** (purchases with `homesAfter` or `buyerCompany`): 지방세법 13조의2: companies 12 %; individuals in a
regulated area 8 % for the second home and 12 % from the third, elsewhere 8 % for the third and 12 % from the fourth;
otherwise 11조 1항 8호.
**상속세·증여세** (상속세 및 증여세법): 18조의2 가업상속공제 (business assets of a business run 10 / 20 / 30 years: up to
300억 / 400억 / 600억; `businessYears`, kernel `businessValue`); 16조 (shares given to a public-interest foundation are
exempt up to 10 % of the company's shares, 5 % for a foundation in a large group, 20 % when it does not vote them;
`companyShareBp`, `foundationLimitBp`); 47조 1항 (a gift with debt the recipient assumes is taxed net of the debt;
`debtAssumed`), the debt part a sale by the donor (소득세법 88조 1호); 63조 (listed shares: the average closing price of
two months before and after; 20 % more for the largest shareholder of a company that is not an SME;
`averagePrice4Months`, `largestShareholder`, `sme`); 40조 (gain on converting bonds below the share value, taxed when
it is 30 % of the conversion price or 1억; `conversionPrice`, `sharesConverted`, `marketValue` per share); 35조 (buying
from a related person below market value: the shortfall above the lesser of 30 % of the value and 3억; purchases
`marketValue`, `relatedParty`); 41조의4 (interest-free loans: 4.6 % less the interest paid, when 1,000만 a year or more;
`incomes[]` kind `familyLoan`); 45조의3 (after-tax operating profit × (related-company sales share − the normal share) ×
(controlling stake − the threshold stake): large companies 5 % / 0 %, mid-size 20 % / 5 %, SMEs 50 % / 10 %;
`incomes[]` kind `relatedPartyTrade`); 45조의5 (a gift to a company held 30 % or more by the donor's family: the gift
less the company's tax on it, by stake, when 1억 or more; `incomes[]` kind `giftToFamilyCompany`).
**조합 예탁금** (조세특례제한법 89조의3): interest on up to 3,000만 deposited with a member co-operative is free of income
tax; 농어촌특별세 1.4 % (농특세법 5조 1항 7호) (`incomes[]` kind `cooperativeDeposit`).
-/

namespace KrGlobal.Cover
open TaxKernel TaxKernel.Global Lean

def jArr (j : Json) (k : String) : List Json := (arrField j k).toList
def has (j : Json) (k : String) : Bool := match j.getObjVal? k with | .ok _ => true | _ => false
def incomesOf (g : CanonGlobal) (k : String) : List Json := (jArr g.raw "incomes").filter (strField · "kind" == k)
def sumI (l : List Json) (f : Json → Int) : Int := l.foldl (fun a x => a + f x) 0
def mulBp (x bp : Int) : Int := (x * bp + 5000) / 10000
/-- concept `lawAsOf` (CXX): the date whose law applies, read on the line, the household or the company; `lawDate` is its alias -/
def lawDate (g : CanonGlobal) : String :=
  strField g.raw "lawAsOf" (strField g.household.raw "lawAsOf" (strField (g.raw.getObjValD "company") "lawAsOf" (strField g.raw "lawDate" "9999-12-31")))

/-- 소득세법 55조 1항 -/
def t55 (x : Int) : Int :=
  if x ≤ 0 then 0 else if x ≤ 14000000 then x * 6 / 100 else if x ≤ 50000000 then x * 15 / 100 - 1260000
  else if x ≤ 88000000 then x * 24 / 100 - 5760000 else if x ≤ 150000000 then x * 35 / 100 - 15440000
  else if x ≤ 300000000 then x * 38 / 100 - 19940000 else if x ≤ 500000000 then x * 40 / 100 - 25940000
  else if x ≤ 1000000000 then x * 42 / 100 - 35940000 else x * 45 / 100 - 65940000

/-- 상증법 26조 / 56조 -/
def t26 (x : Int) : Int :=
  if x ≤ 0 then 0 else if x ≤ 100000000 then x / 10 else if x ≤ 500000000 then x * 20 / 100 - 10000000
  else if x ≤ 1000000000 then x * 30 / 100 - 60000000 else if x ≤ 3000000000 then x * 40 / 100 - 160000000
  else x * 50 / 100 - 460000000

/-! ## 양도소득세 on homes -/

def ltDeduction (gain : Int) (heldY residY : Int) (oneHome : Bool) : Int :=
  if heldY < 3 then 0 else
  if oneHome then
    let h := min 4000 (400 * heldY)
    let r := if residY ≥ 3 then min 4000 (400 * residY) else if residY ≥ 2 then 800 else 0
    mulBp gain (h + r)
  else mulBp gain (min 3000 (200 * heldY))

def homeCgt (j : Json) (d : Disposal) : Int :=
  let gain := d.proceeds - d.cost - d.costs
  if gain ≤ 0 then 0 else
  let homes := intField j "homesOwned" 1 - pos (intField j "registeredRentalHomes")
  let resid := natField j "residedMonths" d.heldMonths
  let oneHome := homes ≤ 1 && d.heldMonths ≥ 24 && (!(boolField j "regulatedArea") || resid ≥ 24)
  if oneHome && d.proceeds ≤ 1200000000 then 0 else
  let g1 := if oneHome then gain * (d.proceeds - 1200000000) / d.proceeds else gain
  let taxable := pos (g1 - ltDeduction g1 (d.heldMonths / 12) (resid / 12) oneHome - 2500000)
  let t := if d.heldMonths < 12 then taxable * 70 / 100 else if d.heldMonths < 24 then taxable * 60 / 100 else t55 taxable
  t + t / 10

def cgtCharges (g : CanonGlobal) : List Charge :=
  let rs := jArr g.raw "disposals"
  g.disposals.zipIdx.filterMap fun (d, i) =>
    let j := rs.getD i Json.null
    if d.kind == .home && has j "homesOwned" then
      some (flatCharge .pit s!"양도소득세·지방소득세 (disposal {i + 1}, home)" (homeCgt j d) (base := d.proceeds - d.cost - d.costs)
        (event := s!"disposal {i + 1}")
        (statute := "소득세법 89조 1항 3호, 95조 2항, 103조, 104조, 55조; 시행령 154조, 155조 20항, 160조; 지방세법 103조의3 (10 %)"))
    else none

/-! ## 종합부동산세 -/

def jbRate (x : Int) (many : Bool) : Int :=
  let s : List (Int × Int) := if many then [(300000000, 50), (600000000, 70), (1200000000, 100), (2500000000, 200), (5000000000, 300), (9400000000, 400)]
    else [(300000000, 50), (600000000, 70), (1200000000, 100), (2500000000, 130), (5000000000, 150), (9400000000, 200)]
  let top : Int := if many then 500 else 270
  let rec go (lo : Int) (l : List (Int × Int)) : Int :=
    match l with
    | [] => (pos (x - lo)) * top / 10000
    | (hi, r) :: t => (pos (min x hi - lo)) * r / 10000 + (if x > hi then go hi t else 0)
  go 0 s

def jbCharges (g : CanonGlobal) (prior : List Charge) : List Charge :=
  if !(has g.raw "homesOwned") then [] else
  let ra := jArr g.raw "assets"
  let pre := lawDate g < "2021-01-01"
  let homes := g.assets.zipIdx.filter fun (a, i) => a.kind == .home && !(boolField (ra.getD i Json.null) "registeredRental")
    && !(pre && boolField (ra.getD i Json.null) "heldInTrust")
  let total := homes.foldl (fun s (a, _) => s + (if a.assessed ≥ 0 then a.assessed else a.value)) 0
  let n := intField g.raw "homesOwned" 1
  let corp := (boolField g.raw "buyerCompany" || g.entity == .company) && !pre
  let base := if corp then total * 60 / 100 else pos (total - (if n ≤ 1 then 1200000000 else 900000000)) * 60 / 100
  let gross := if corp then base * (if n ≥ 3 then 500 else 270) / 10000 else jbRate base (n ≥ 3)
  let jae := (prior.filter (fun c => c.tax.startsWith "재산세 (주택")).foldl (fun s c => s + c.due) 0
  let credit := if total == 0 then 0 else min gross (jae * base / max 1 (total * 60 / 100))
  let due := pos (gross - credit)
  if total == 0 then [] else
  [flatCharge .propertyRecurrent "종합부동산세 (주택)" due (base := base) (statute := "종합부동산세법 7조, 8조, 9조; 시행령 2조의4 (60 %), 4조의3 (재산세 credit, apportioned)"),
   flatCharge .propertyRecurrent "농어촌특별세 (종부세분 20 %)" (due / 5) (statute := "농어촌특별세법 5조 1항 8호")]

/-! ## 취득세 on homes -/

def acqRate (j : Json) (p : Purchase) : Int :=
  let n := intField j "homesAfter" 1
  let reg := boolField j "regulatedArea"
  if boolField j "buyerCompany" then 1200
  else if reg && n ≥ 3 then 1200 else if reg && n == 2 then 800
  else if !reg && n ≥ 4 then 1200 else if !reg && n == 3 then 800
  else KrGlobal.Property.homeRateBp (max p.price p.assessed)

def wrapAcq (f : Family) : Family :=
  { f with run := fun a g p =>
      let rs := jArr g.raw "purchases"
      let keyed := fun (i : Nat) => let j := rs.getD i Json.null; has j "homesAfter" || has j "buyerCompany"
      if !(g.purchases.zipIdx.any fun (pp, i) => pp.kind == .home && keyed i) then f.run a g p else
      let rest := g.purchases.zipIdx.filter (fun (pp, i) => !(pp.kind == .home && keyed i)) |>.map (·.1)
      let own := g.purchases.zipIdx.filterMap fun (pp, i) =>
        if pp.kind == .home && keyed i then
          let v := max pp.price pp.assessed
          some (charge .transactions "취득세 (주택, 13조의2)" v id (fun b => b * acqRate (rs.getD i Json.null) pp / 10000)
            (event := s!"purchase {i + 1}") (level := .local) (statute := "지방세법 11조 1항 8호, 13조의2 1항 (법인 12 %; 조정대상지역 2주택 8 %, 3주택 이상 12 %; 그 밖의 지역 3주택 8 %, 4주택 이상 12 %)"))
        else none
      f.run a { g with purchases := rest } p ++ own }

/-! ## 상속세·증여세 -/

def bizCap (y : Int) : Int := if y ≥ 30 then 60000000000 else if y ≥ 20 then 40000000000 else if y ≥ 10 then 30000000000 else 0

def cbGain (j : Json) : Int :=
  let mv := pos (intField j "marketValue")
  let cp := pos (intField j "conversionPrice")
  let n := pos (intField j "sharesConverted")
  let gain := pos (mv - cp) * n
  if (mv - cp) * 10 ≥ cp * 3 || gain ≥ 100000000 then gain else 0

def shareValue (j : Json) (t : Transfer) : Int :=
  if !(has j "averagePrice4Months") then t.value else
  let v := pos (intField j "averagePrice4Months")
  if boolField j "largestShareholder" && !(boolField j "sme") then v * 12 / 10 else v

def transferKeys : List String :=
  ["businessYears", "companyShareBp", "debtAssumed", "averagePrice4Months", "conversionPrice"]

def adjustT (ld : String) (j : Json) (t : Transfer) : Transfer :=
  let v0 := if has j "conversionPrice" then (if ld < "1997-01-01" then 0 else cbGain j) else shareValue j t
  let v1 := if t.kind == .inheritance && has j "businessYears" then pos (v0 - min (pos t.businessValue) (bizCap (intField j "businessYears"))) else v0
  let v2 := if t.kind == .gift then pos (v1 - pos (intField j "debtAssumed")) else v1
  let v3 := if t.relation == .charity && has j "companyShareBp" then
      let s := max 1 (intField j "companyShareBp")
      let lim := intField j "foundationLimitBp" 1000
      if s ≤ lim then 0 else v2 * (s - lim) / s
    else v2
  let rel := if t.relation == .charity && has j "companyShareBp" then Relation.otherRelative else t.relation
  { t with value := v3, assessed := if t.assessed ≥ 0 && v3 != t.value then v3 else t.assessed, relation := rel }

def wrapTransfers (f : Family) : Family :=
  { f with run := fun a g p =>
      let rs := jArr g.raw "transfers"
      if !(rs.any fun j => transferKeys.any (has j ·)) then f.run a g p else
      f.run a { g with transfers := g.transfers.zipIdx.map fun (t, i) =>
        let j := rs.getD i Json.null
        if transferKeys.any (has j ·) then adjustT (lawDate g) j t else t } p }

def deemed (g : CanonGlobal) : List (String × Int) :=
  (incomesOf g "familyLoan").map (fun j =>
      let b := pos (mulBp (pos (intField j "amount")) 460 - intField j "interestPaid")
      ("증여세: 금전 무상대출 (41조의4)", if b ≥ 10000000 then b else 0))
  ++ (incomesOf g "relatedPartyTrade").map (fun j =>
      let (n, l) : Int × Int := match strField j "size" "large" with | "sme" => (5000, 1000) | "mid" => (2000, 500) | _ => (500, 0)
      let b := pos (intField j "afterTaxOperatingProfit") * pos (intField j "relatedSalesBp" - n) / 10000 * pos (intField j "stakeBp" - l) / 10000
      ("증여세: 특수관계법인 거래 (45조의3)", if lawDate g < "2012-01-01" then 0 else b))
  ++ (incomesOf g "giftToFamilyCompany").map (fun j =>
      let b := pos (intField j "amount" - intField j "companyTaxOnGift") * pos (intField j "stakeBp") / 10000
      ("증여세: 특정법인 증여 (45조의5)", if b ≥ 100000000 && (lawDate g ≥ "2019-01-01" || boolField j "lossCompany") then b else 0))
  ++ (g.purchases.zipIdx.filterMap fun (p, i) =>
      let j := (jArr g.raw "purchases").getD i Json.null
      if boolField j "relatedParty" && has j "marketValue" then
        let mv := pos (intField j "marketValue")
        some ("증여세: 저가양수 (35조)", pos (mv - p.price - min (mv * 30 / 100) 300000000))
      else none)

def deemedCharges (g : CanonGlobal) : List Charge :=
  (deemed g).zipIdx.map fun ((n, b), i) =>
    flatCharge .estate s!"{n} ({i + 1})" (t26 b) (base := b) (statute := "상속세 및 증여세법 35조, 41조의4, 45조의3, 45조의5, 56조; 시행령 31조의4 (4.6 %), 34조의3")

def coopCharges (g : CanonGlobal) : List Charge :=
  (incomesOf g "cooperativeDeposit").zipIdx.map fun (j, i) =>
    let it := pos (intField j "amount")
    let dep := max 1 (intField j "deposit" 30000000)
    let exempt := if dep ≤ 30000000 then it else it * 30000000 / dep
    flatCharge .pit s!"조합 예탁금 이자 (deposit {i + 1})" (exempt * 14 / 1000 + (it - exempt) * 154 / 1000) (base := it)
      (statute := "조세특례제한법 89조의3 (3,000만 이하 비과세); 농어촌특별세법 5조 1항 7호 (1.4 %); 소득세법 129조 (14 %) + 지방소득세 1.4 % on the rest")

def family : Family :=
  { name := "optional statutory inputs (KR)", covers := [],
    run := fun _ g prior => cgtCharges g ++ jbCharges g prior ++ deemedCharges g ++ coopCharges g }

def wrap (f : Family) : Family :=
  if f.name == "4300 상속세·증여세" then wrapTransfers f
  else if f.name == "4400 취득세" then wrapAcq f else f


/-! ## 기초연금 (kernel 2.18.0 benefits channel)

기초연금법 3조 (selection: 65 or over, 소득인정액 at most the 선정기준액), 5조 (기준연금액; for a National Pension
recipient: (기준연금액 − 2/3 × A급여액) + 부가연금액 (half the 기준연금액), at least the 부가연금액 and at most the
기준연금액; the full 기준연금액 when the National Pension benefit is at most 150 % of it, and 250 % of the 기준연금액 less
that benefit when larger), 8조 (20 % less each when both spouses receive it); 시행령 2조-4조 (소득인정액: 70 % of earned
income above the work deduction, other income, and property converted at 4 % a year after the basic deduction), for a
line that claims it (`basicPension` true on the line or household). Inputs on the adult: `nationalPensionBenefit`
(monthly), `nationalPensionA` (the A급여액, monthly; default half the benefit). Parameters (2025): 기준연금액 342,510
a month; 선정기준액 2,280,000 single, 3,648,000 couple; work deduction 1,120,000 a month; property deduction 135,000,000
(large city) and financial 20,000,000. **Unverified**: the act's text on law.go.kr is served by script and was not
obtained; the 2026 key keeps the 2025 parameters (the 2026 notice was not read).
-/

def bpBase : Int := 342510
def bpAmount (nps a : Int) : Int :=
  if nps ≤ bpBase * 3 / 2 then bpBase else
  let f := bpBase - a * 2 / 3 + bpBase / 2
  let g := bpBase * 5 / 2 - nps
  min bpBase (max (bpBase / 2) (max f g))

def basicPension : BenefitRule :=
  { name := "기초연금",
    statute := "기초연금법 3조, 5조, 8조; 시행령 2조-4조 (2025 parameters; unverified)",
    amount := fun g =>
      if !(boolField g.raw "basicPension" || boolField g.household.raw "basicPension") then none else
      let as := (arrField g.household.raw "adults").toList
      let el := as.filter fun a => intField a "age" 0 ≥ 65
      if el.isEmpty then some 0 else
      let couple := as.length == 2 && boolField g.household.raw "married"
      let wagesM := as.foldl (fun s a => s + intField a "wages") 0 / 12
      let otherM := as.foldl (fun s a => s + intField a "selfEmployment" + intField a "pension" + intField a "nationalPensionBenefit" * 12) 0 / 12
      let fin := g.assets.foldl (fun s a => s + (if [AssetKind.deposits, .listedShares, .bonds].contains a.kind then a.value else 0)) 0
      let prop := g.assets.foldl (fun s a => s + pos (a.value - a.debt)) 0
      let conv := pos (prop - 135000000 - min fin 20000000) * 4 / 100 / 12
      let ria := pos (wagesM - 1120000) * 7 / 10 + otherM + conv
      if ria > (if couple then 3648000 else 2280000) then some 0 else
      let each := el.map fun a => bpAmount (intField a "nationalPensionBenefit") (intField a "nationalPensionA" (intField a "nationalPensionBenefit" / 2))
      let tot := each.foldl (· + ·) 0
      let tot2 := if couple && el.length == 2 then tot * 8 / 10 else tot
      some (tot2 * 12) }

#guard bpAmount 0 0 == 342510
#guard bpAmount 513765 0 == 342510
#guard bpAmount 800000 600000 == 171255
#guard bpAmount 600000 300000 == 342510 - 200000 + 171255

def withCover (m : GlobalModel) : GlobalModel := ({ m with families := m.families.map wrap ++ [family] }).withBenefits [basicPension]

def dated : DatedModel := { base := withCover KrGlobal.model, years := [withCover KrGlobal.Y2026.model] }

#guard modelledYears dated.forYear == [2025, 2026]
#guard t55 100000000 == 19560000
#guard t26 1000000000 == 240000000
#guard jbRate 300000000 false == 1500000
#guard jbRate 1300000000 true == 1500000 + 2100000 + 6000000 + 2000000
#guard bizCap 25 == 40000000000
#guard homeCgt (Json.mkObj [("homesOwned", (1 : Nat))]) { kind := .home, proceeds := 1100000000, cost := 500000000, heldMonths := 60 } == 0

end KrGlobal.Cover
