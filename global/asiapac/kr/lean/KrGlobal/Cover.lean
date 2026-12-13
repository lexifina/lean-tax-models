import KrGlobal.Y2026.Model
import TaxKernel.Global2
import TaxKernel.Global2.Benefits
import TaxKernel.Keys
import TaxKernel.KeyRead
import KrGlobal.FamilyIds

/-!
# Korea: optional statutory inputs (absent by default)

A line without these keys computes exactly as before. Calendar tax year 2025 / 2026.

**양도소득세 on homes** (disposals of kind `home` carrying `homesOwned`): 소득세법 89조 1항 3호 and 시행령 154조, 160조:
one home of a household (1세대) held 2 years (and lived in 2 years when bought in a regulated area, `regulatedArea`,
`residedMonths`) is exempt up to a price of 12억; above, the gain × (price − 12억) / price is taxed; 시행령 155조 20항:
registered rental homes (`registeredRentalHomes`) are not counted for the residence; 95조 2항 장기보유특별공제 (table 1:
2 % a year from 3 years, at most 30 %; table 2 for the one home: 4 % a year held and 4 % a year lived, at most 40 % each);
103조 2,500,000 basic deduction; 104조 rates: 70 % under 1 year, 60 % under 2 years, else the 55조 table; the surcharges for
several homes (104조 7항) add20/30percentage points with no long-holding deduction. Suspension requires holding at
least2years and sale by9May2026; explicit statutory exception/transition facts are separate inputs. A long-held2026
regulated multi-home disposal without an actual transaction date is unresolved. Local income tax10 %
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
  TaxKernel.K.«lawAsOf».str g.raw (TaxKernel.K.«lawAsOf».str g.household.raw (TaxKernel.K.«lawAsOf».str (g.raw.getObjValD TaxKernel.K.«company».name) (TaxKernel.K.«lawDate».str g.raw "9999-12-31")))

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
  -- 소득세법 시행령159조의4: 보유기간 중 거주기간이2년 이상 (2025/2026).
  if oneHome && residY ≥ 2 then
    let h := min 4000 (400 * heldY)
    let r := if residY ≥ 3 then min 4000 (400 * residY) else if residY ≥ 2 then 800 else 0
    mulBp gain (h + r)
  else mulBp gain (min 3000 (200 * heldY))

/-- 시행령167조의3/10 제1항12의2 나목: named city/district six-month transition regions. -/
def homeCgtSixMonthRegion (j : Json) : Bool :=
  ["서울특별시 성동구", "서울특별시 마포구", "서울특별시 강동구", "서울특별시 영등포구",
   "서울특별시 양천구", "서울특별시 동작구", "서울특별시 광진구", "서울특별시 중구",
   "서울특별시 종로구", "서울특별시 서대문구", "서울특별시 강서구", "서울특별시 노원구",
   "서울특별시 성북구", "서울특별시 구로구", "서울특별시 동대문구", "서울특별시 관악구",
   "서울특별시 은평구", "서울특별시 중랑구", "서울특별시 금천구", "서울특별시 강북구",
   "서울특별시 도봉구", "경기도 수원시 장안구", "경기도 수원시 팔달구", "경기도 수원시 영통구",
   "경기도 성남시 수정구", "경기도 성남시 중원구", "경기도 성남시 분당구", "경기도 안양시 동안구",
   "경기도 과천시", "경기도 용인시 수지구", "경기도 광명시", "경기도 하남시", "경기도 의왕시"].contains
    (TaxKernel.K.«homeCgtTransitionLocality».str j)

/-- Actual disposal date, never lawAsOf. A present malformed date does not fall back to another date. -/
def homeCgtDate (g : CanonGlobal) (j : Json) : String :=
  if TaxKernel.K.«date».hasEntry j then TaxKernel.K.«date».str j else TaxKernel.K.«date».str g.raw

/-- 소득세법104(7), 시행령167-3/10: ordinary rule; separate flags only for statutory exceptions.
    Count is the household's statutory domestic-home count, not a deduction for merely registered rentals. -/
def homeCgtSurcharge (g : CanonGlobal) (j : Json) (d : Disposal) : Option Int :=
  let dt := homeCgtDate g j
  if dt != "" && (!validDate dt || (dateKey? dt).getD 0 / 10000 != g.year) then none else
  if TaxKernel.K.«date».hasEntry j && dt == "" then none else
  let homes := TaxKernel.K.«homeCgtSurchargeHomes».int j (TaxKernel.K.«homesOwned».int j 1)
  if homes < 2 || !TaxKernel.K.«regulatedArea».bool j || TaxKernel.K.«homeCgtSurchargeExempt».bool j then some 0 else
  let rate := if homes ≥ 3 then 3000 else 2000
  if d.heldMonths < 24 then some rate else
  if g.year == 2025 then some 0 else
  if dt == "" then none else
  if dt ≤ "2026-05-09" then some 0 else
  -- Qualified means ALL relative-deadline, evidenced-contract and applicable permit conditions.
  let lastDate := if homeCgtSixMonthRegion j then "2026-11-09" else "2026-09-09"
  if TaxKernel.K.«homeCgtTransitionQualified».bool j && dt ≤ lastDate then some 0 else some rate

def homeCgt (j : Json) (d : Disposal) (surchargeBp : Int := 0) : Int :=
  let gain := d.proceeds - d.cost - d.costs
  if gain ≤ 0 then 0 else
  let homes := TaxKernel.K.«homesOwned».int j 1 - pos (TaxKernel.K.«registeredRentalHomes».int j)
  let resid := TaxKernel.K.«residedMonths».nat j d.heldMonths
  let acquiredRegulated := TaxKernel.K.«acquisitionRegulatedArea».bool j (TaxKernel.K.«regulatedArea».bool j)
  let oneHome := surchargeBp == 0 && homes ≤ 1 && d.heldMonths ≥ 24 && (!acquiredRegulated || resid ≥ 24)
  if oneHome && d.proceeds ≤ 1200000000 then 0 else
  let g1 := if oneHome then gain * (d.proceeds - 1200000000) / d.proceeds else gain
  -- 소득세법95(2): 제104조제7항 각 호에 따른 자산은 장기보유 특별공제에서 제외.
  let deduction := if surchargeBp > 0 then 0 else ltDeduction g1 (d.heldMonths / 12) (resid / 12) oneHome
  let taxable := pos (g1 - deduction - 2500000)
  let ordinary := t55 taxable + taxable * surchargeBp / 10000
  let short := if d.heldMonths < 12 then taxable * 70 / 100 else if d.heldMonths < 24 then taxable * 60 / 100 else 0
  let t := max ordinary short
  t + t / 10

def isHomeCgtDisposal (d : Disposal) (j : Json) : Bool :=
  (d.kind == .home || TaxKernel.K.«assetKind».str j == "immovable")
    && (TaxKernel.K.«homesOwned».hasEntry j || TaxKernel.K.«usePurpose».str j == "mainHome")

def cgtCharges (g : CanonGlobal) : List Charge :=
  let rs := jArr g.raw "disposals"
  g.disposals.zipIdx.filterMap fun (d, i) =>
    let j := rs.getD i Json.null
    if isHomeCgtDisposal d j then
      (homeCgtSurcharge g j d).map fun bp =>
        flatCharge .pit s!"양도소득세·지방소득세 (disposal {i + 1}, home)" (homeCgt j d bp) (base := d.proceeds - d.cost - d.costs)
          (event := s!"disposal {i + 1}") (onDisposal := true)
          (statute := s!"소득세법 89조 1항 3호, 95조 2항, 103조, 104조, 55조; 시행령 154조, 155조 20항, 160조, 167조의3/10; 지방세법 103조의3 (10 %); {g.year} surcharge {bp}bp")
    else none

def cgtNotes (g : CanonGlobal) : List String :=
  let rs := jArr g.raw "disposals"
  (g.disposals.zipIdx.filter fun (d, i) => isHomeCgtDisposal d (rs.getD i Json.null) &&
    (homeCgtSurcharge g (rs.getD i Json.null) d).isNone).map fun (_, i) =>
      s!"1100 KR home capital gain (disposal {i + 1}): actual valid same-year disposal date required; 2026 multi-home suspension and transition cannot be determined; not computed"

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
  if !(TaxKernel.K.«homesOwned».hasEntry g.raw) then [] else
  let ra := jArr g.raw "assets"
  let pre := lawDate g < "2021-01-01"
  let homes := g.assets.zipIdx.filter fun (a, i) => a.kind == .home && !(TaxKernel.K.«registeredRental».bool (ra.getD i Json.null))
    && !(pre && TaxKernel.K.«heldInTrust».bool (ra.getD i Json.null))
  let total := homes.foldl (fun s (a, _) => s + (if a.assessed ≥ 0 then a.assessed else a.value)) 0
  let n := TaxKernel.K.«homesOwned».int g.raw 1
  let corp := (TaxKernel.K.«buyerCompany».bool g.raw || g.entity == .company) && !pre
  let base := if corp then total * 60 / 100 else pos (total - (if n ≤ 1 then 1200000000 else 900000000)) * 60 / 100
  let gross := if corp then base * (if n ≥ 3 then 500 else 270) / 10000 else jbRate base (n ≥ 3)
  let jae := (prior.filter (fun c => c.isId KrGlobal.ChargeIds.HousingPropertyTax)).foldl (fun s c => s + c.due) 0
  let credit := if total == 0 then 0 else min gross (jae * base / max 1 (total * 60 / 100))
  let due := pos (gross - credit)
  if total == 0 then [] else
  [flatCharge .propertyRecurrent "종합부동산세 (주택)" due (base := base) (statute := "종합부동산세법 7조, 8조, 9조; 시행령 2조의4 (60 %), 4조의3 (재산세 credit, apportioned)"),
   flatCharge .propertyRecurrent "농어촌특별세 (종부세분 20 %)" (due / 5) (statute := "농어촌특별세법 5조 1항 8호")]

/-! ## 취득세 on homes -/

def acqRate (j : Json) (p : Purchase) : Int :=
  -- `dwellings` (homes of the household counting this one) is read as `homesAfter` when that key is absent (model review, 2 Dec 2026)
  let n := if TaxKernel.K.«homesAfter».hasEntry j then TaxKernel.K.«homesAfter».int j 1 else TaxKernel.K.«dwellings».int j 1
  let reg := TaxKernel.K.«regulatedArea».bool j
  if TaxKernel.K.«buyerCompany».bool j then 1200
  else if reg && n ≥ 3 then 1200 else if reg && n == 2 then 800
  else if !reg && n ≥ 4 then 1200 else if !reg && n == 3 then 800
  else KrGlobal.Property.homeRateBp (max p.price p.assessed)

/-- model review, 2 Dec 2026 (BL-KR-04; X-18c52207, X-8b088195, X-444f6610; owner decision of 2 Dec). The two surtaxes on
an acquisition of real estate, each on its own line under heading 6000 so that heading 4400 holds 취득세 alone (the
acquisition-tax reference grids compare 4400 with 취득세 only).

**지방교육세**, 지방세법 제151조 제1항 제1호 (held `law/lawgo/지방세법_20260701.txt`): 20 % of the amount at the 제11조 제1항
제1호-제7호 rate less 1천분의 20 (other real estate 4 % -> 0.4 %, farmland 3 % -> 0.2 %); housing of 제11조 제1항 제8호:
20 % of the amount at half the rate (1 % -> 0.1 %, 3 % -> 0.3 %); 나목, a 제13조의2 acquisition (company, multi-home):
(4 % − 2 %) × 20 % = 0.4 %; 다목: where the 취득세 is reduced (first home, 지방세특례제한법 제36조의3) the 지방교육세 is
reduced in the same proportion.

**농어촌특별세**, 농어촌특별세법 제5조 제1항 제6호 (held `law/lawgo/농어촌특별세법_20260512.html`): "「지방세법」 제11조 및
제12조의 표준세율을 100분의 2로 적용하여 ... 산출한 취득세액" × 100분의 10: 0.2 % of the value; a 제13조의2 acquisition at
8 % (2 % + 2 × 2 %) 0.6 %, at 12 % (2 % + 4 × 2 %) 1.0 %; reduced in the proportion of a 취득세 reduction (the 20 % on the
reduced amount of 제5조 제1항 제1호 is not computed). 제4조 제11호 exempts "서민주택 및 농가주택에 대한 취득세": a dwelling of
국민주택규모 (85 m² or less). The area is read from `areaM2` (or `exclusiveAreaM2`, `area`) on the purchase; a home with
no area stated is taken as 85 m² or less (no 농어촌특별세, see the note in the statute field of the 지방교육세 line). -/
def acqSur (g : CanonGlobal) : List Charge :=
  let rs := jArr g.raw "purchases"
  g.purchases.zipIdx.flatMap fun (pp, i) =>
    let j := rs.getD i Json.null
    let v := max pp.price pp.assessed
    let keyed := pp.kind == .home && (TaxKernel.K.«homesAfter».hasEntry j || TaxKernel.K.«dwellings».hasEntry j || TaxKernel.K.«buyerCompany».hasEntry j)
    let up := TaxKernel.K.«usePurpose».str j
    let realty := pp.kind == .home || ["realEstate", "land", "commercial", "building"].contains (TaxKernel.K.«kind».str j)
    let r := acqRate j pp
    let edu : Int :=
      if keyed && r ≥ 800 then v * 40 / 10000
      else if pp.kind == .home then v * KrGlobal.Property.homeRateBp v / 100000
      else if up == "agricultural" then v * 20 / 10000 else v * 40 / 10000
    let rural : Int :=
      if keyed && r ≥ 1200 then v * 100 / 10000 else if keyed && r ≥ 800 then v * 60 / 10000 else v * 20 / 10000
    let area : Int := if TaxKernel.K.«areaM2».hasEntry j then TaxKernel.K.«areaM2».int j 0 else if TaxKernel.K.«exclusiveAreaM2».hasEntry j then TaxKernel.K.«exclusiveAreaM2».int j 0
      else TaxKernel.K.«area».int j 0
    let small := pp.kind == .home && area ≤ 85
    let t0 := KrGlobal.Property.acqTaxWith pp up
    let relief := (j.getObjVal? TaxKernel.K.«krFirstHomeReliefApplied».name >>= Json.getBool?).toOption.getD true
    let t1 := if !keyed && relief then KrGlobal.Property.firstHomeRelief pp t0 g.year j else t0
    let cut := fun (x : Int) => if t0 > 0 && t1 < t0 then x * t1 / t0 else x
    if !realty then [] else
    (if cut edu > 0 then
      [flatCharge .other "지방교육세 (취득세분)" (cut edu) (event := s!"purchase {i + 1}") (level := .local)
        (statute := "지방세법 제151조 제1항 제1호 (20 % of the amount at the acquisition rate less 2 %; housing: at half the rate; 제13조의2: 0.4 %); 농어촌특별세 of 농어촌특별세법 제5조 제1항 제6호 is on its own line, none for a dwelling of 85 m² or less (제4조 제11호; a home with no area stated is taken as such)") (base := v)]
     else []) ++
    (if !small && cut rural > 0 then
      [flatCharge .other "농어촌특별세 (취득세분)" (cut rural) (event := s!"purchase {i + 1}")
        (statute := "농어촌특별세법 제5조 제1항 제6호 (10 % of the 취득세 computed with a standard rate of 2 %: 0.2 %; 제13조의2: 0.6 % or 1.0 %); 제4조 제11호 (dwellings of 85 m² or less exempt)") (base := v)]
     else [])

def wrapAcq (f : Family) : Family :=
  { f with run := fun a g p =>
      let rs := jArr g.raw "purchases"
      let keyed := fun (i : Nat) => let j := rs.getD i Json.null; TaxKernel.K.«homesAfter».hasEntry j || TaxKernel.K.«dwellings».hasEntry j || TaxKernel.K.«buyerCompany».hasEntry j
      if !(g.purchases.zipIdx.any fun (pp, i) => pp.kind == .home && keyed i) then f.run a g p ++ acqSur g else
      let rest := g.purchases.zipIdx.filter (fun (pp, i) => !(pp.kind == .home && keyed i)) |>.map (·.1)
      let own := g.purchases.zipIdx.filterMap fun (pp, i) =>
        if pp.kind == .home && keyed i then
          let v := max pp.price pp.assessed
          some (charge .transactions "취득세 (주택, 13조의2)" v id (fun b => b * acqRate (rs.getD i Json.null) pp / 10000)
            (event := s!"purchase {i + 1}") (level := .local) (statute := "지방세법 11조 1항 8호, 13조의2 1항 (법인 12 %; 조정대상지역 2주택 8 %, 3주택 이상 12 %; 그 밖의 지역 3주택 8 %, 4주택 이상 12 %)"))
        else none
      f.run a { g with purchases := rest } p ++ own ++ acqSur g }

/-! ## 상속세·증여세 -/

def bizCap (y : Int) : Int := if y ≥ 30 then 60000000000 else if y ≥ 20 then 40000000000 else if y ≥ 10 then 30000000000 else 0

def cbGain (j : Json) : Int :=
  let mv := pos (TaxKernel.K.«marketValue».int j)
  let cp := pos (TaxKernel.K.«conversionPrice».int j)
  let n := pos (TaxKernel.K.«sharesConverted».int j)
  let gain := pos (mv - cp) * n
  if (mv - cp) * 10 ≥ cp * 3 || gain ≥ 100000000 then gain else 0

def shareValue (j : Json) (t : Transfer) : Int :=
  if !(TaxKernel.K.«averagePrice4Months».hasEntry j) then t.value else
  let v := pos (TaxKernel.K.«averagePrice4Months».int j)
  if TaxKernel.K.«largestShareholder».bool j && !(TaxKernel.K.«sme».bool j) then v * 12 / 10 else v

def transferKeys : List String :=
  ["businessYears", "companyShareBp", "debtAssumed", "averagePrice4Months", "conversionPrice"]

def adjustT (ld : String) (j : Json) (t : Transfer) : Transfer :=
  let v0 := if TaxKernel.K.«conversionPrice».hasEntry j then (if ld < "1997-01-01" then 0 else cbGain j) else shareValue j t
  let v1 := if t.kind == .inheritance && TaxKernel.K.«businessYears».hasEntry j then pos (v0 - min (pos t.businessValue) (bizCap (TaxKernel.K.«businessYears».int j))) else v0
  let v2 := if t.kind == .gift then pos (v1 - pos (TaxKernel.K.«debtAssumed».int j)) else v1
  let v3 := if t.relation == .charity && TaxKernel.K.«companyShareBp».hasEntry j then
      let s := max 1 (TaxKernel.K.«companyShareBp».int j)
      let lim := TaxKernel.K.«foundationLimitBp».int j 1000
      if s ≤ lim then 0 else v2 * (s - lim) / s
    else v2
  let rel := if t.relation == .charity && TaxKernel.K.«companyShareBp».hasEntry j then Relation.otherRelative else t.relation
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
      let b := pos (mulBp (pos (TaxKernel.K.«amount».int j)) 460 - TaxKernel.K.«interestPaid@amount».int j)
      ("증여세: 금전 무상대출 (41조의4)", if b ≥ 10000000 then b else 0))
  ++ (incomesOf g "relatedPartyTrade").map (fun j =>
      let (n, l) : Int × Int := match TaxKernel.K.«size».str j "large" with | "sme" => (5000, 1000) | "mid" => (2000, 500) | _ => (500, 0)
      let b := pos (TaxKernel.K.«afterTaxOperatingProfit».int j) * pos (TaxKernel.K.«relatedSalesBp».int j - n) / 10000 * pos (TaxKernel.K.«stakeBp».int j - l) / 10000
      ("증여세: 특수관계법인 거래 (45조의3)", if lawDate g < "2012-01-01" then 0 else b))
  ++ (incomesOf g "giftToFamilyCompany").map (fun j =>
      let b := pos (TaxKernel.K.«amount».int j - TaxKernel.K.«companyTaxOnGift».int j) * pos (TaxKernel.K.«stakeBp».int j) / 10000
      ("증여세: 특정법인 증여 (45조의5)", if b ≥ 100000000 && (lawDate g ≥ "2019-01-01" || TaxKernel.K.«lossCompany».bool j) then b else 0))
  ++ (g.purchases.zipIdx.filterMap fun (p, i) =>
      let j := (jArr g.raw "purchases").getD i Json.null
      if TaxKernel.K.«relatedParty».bool j && TaxKernel.K.«marketValue».hasEntry j then
        let mv := pos (TaxKernel.K.«marketValue».int j)
        some ("증여세: 저가양수 (35조)", pos (mv - p.price - min (mv * 30 / 100) 300000000))
      else none)

def deemedCharges (g : CanonGlobal) : List Charge :=
  (deemed g).zipIdx.map fun ((n, b), i) =>
    flatCharge .estate s!"{n} ({i + 1})" (t26 b) (base := b) (statute := "상속세 및 증여세법 35조, 41조의4, 45조의3, 45조의5, 56조; 시행령 31조의4 (4.6 %), 34조의3")

def coopCharges (g : CanonGlobal) : List Charge :=
  (incomesOf g "cooperativeDeposit").zipIdx.map fun (j, i) =>
    let it := pos (TaxKernel.K.«amount».int j)
    let dep := max 1 (TaxKernel.K.«deposit@amount».int j 30000000)
    let exempt := if dep ≤ 30000000 then it else it * 30000000 / dep
    flatCharge .pit s!"조합 예탁금 이자 (deposit {i + 1})" (exempt * 14 / 1000 + (it - exempt) * 154 / 1000) (base := it)
      (statute := "조세특례제한법 89조의3 (3,000만 이하 비과세); 농어촌특별세법 5조 1항 7호 (1.4 %); 소득세법 129조 (14 %) + 지방소득세 1.4 % on the rest")

def family : Family :=
  { name := "optional statutory inputs (KR)", covers := [],
    run := fun _ g prior => cgtCharges g ++ jbCharges g prior ++ deemedCharges g ++ coopCharges g }

def wrap (f : Family) : Family :=
  if f.id == some KrGlobal.FamilyIds.fam4300 then wrapTransfers f
  else if f.id == some KrGlobal.FamilyIds.fam4400 then wrapAcq f else f


/-! ## 기초연금
National benefit, claimed by basicPension. Official annual notices2025-4/2026-10 arts2/3/6,
Act5(2) (January-December), Act8 and decrees34258/35948/36371 art11. Full dated original
words, URLs, hashes and limits: owners/KR/BASIC_PENSION_LAW.md. No assumed municipal
property deduction or assumed half-of-NPS A component. The caller can state actual
statutory monthly household recognized income; complex property/income cases otherwise
remain uncomputed. Ordinary asset-free wage/business/pension profiles use per-adult
earned-income deductions. Legal pension exclusion/full-amount exceptions are separate facts.
-/

def bpBase : Int := 342510

/-- 고시2025-4 제3조:34만2천5백1십원;2026-10 제3조:34만9천7백원. -/
def bpBaseFor (year : Nat) : Int := if year == 2026 then 349700 else bpBase

/-- 기초연금법24: 기초연금액 ... 산정 ... 10원 미만은 계산하지 아니한다.
    Official2025/2026 guides pp5/118-122: component amounts and each recipient's payment. -/
def bpWon10 (x : Int) : Int := pos x / 10 * 10

def bpAmountFor (year : Nat) (nps a : Int) : Int :=
  let b := bpBaseFor year
  if nps ≤ bpWon10 (b * 3 / 2) then b else
  -- Keep the2/3 subtraction exact until division; premature division of A can add a won.
  let f := bpWon10 (pos (b * 3 - a * 2) / 3 + bpWon10 (b / 2))
  let alternative := if nps ≤ b * 2 then bpWon10 (bpWon10 (b * 5 / 2) - nps) else 0
  min b (max f alternative)

def bpAmount (nps a : Int) : Int := bpAmountFor 2025 nps a

def bpNonnegativeField (j : Json) (k : String) : Option Int :=
  match j.getObjVal? k with
  | .ok (.num n) =>
    let unit : Int := (10 : Int) ^ n.exponent
    if n.mantissa ≥ 0 && n.mantissa % unit == 0 then some (n.mantissa / unit) else none
  | _ => none

def bpClaimed (g : CanonGlobal) : Bool := TaxKernel.K.«basicPension».bool g.raw || TaxKernel.K.«basicPension».bool g.household.raw

/-- Complete statutory recognized income can include actual property, assessed values and regional deductions.
    Without it, do not assign the large-city deduction to an unstated place. -/
def bpRecognizedIncome (g : CanonGlobal) : Option Int :=
  if TaxKernel.K.«basicPensionIncomeRecognizedMonthly».hasEntry g.raw then bpNonnegativeField g.raw "basicPensionIncomeRecognizedMonthly" else
  if g.assets.any (fun a => a.value > 0) || (jArr g.raw "incomes").any (fun j => TaxKernel.K.«amount».int j > 0) then none else
  let as := jArr g.household.raw "adults"
  if as.any (fun a => ["interest", "dividends", "rents", "capitalIncome"].any (fun k => intField a k > 0)) then none else
  -- 고시6(2): 부부 각각의 근로소득에 대하여 ... 각각 산정한다 (both years).
  let work := if g.year == 2026 then 1160000 else 1120000
  let earned := as.foldl (fun total a => total + pos (TaxKernel.K.«wages».int a / 12 - work) * 7 / 10) 0
  let other := as.foldl (fun total a => total + TaxKernel.K.«selfEmployment».int a / 12 +
    TaxKernel.K.«pension».int a / 12 + TaxKernel.K.«nationalPensionBenefit».int a) 0
  some (earned + other)

def basicPension : BenefitRule :=
  { name := "기초연금",
    statute := "기초연금법3/5/6/7/8/24; 시행령4/10/11; 고시2025-4/2026-10 제2/3/6조; supplied statutory household facts",
    amount := fun g =>
      if !bpClaimed g then none else
      let as := jArr g.household.raw "adults"
      let married := TaxKernel.K.«married».bool g.household.raw
      -- Act3(1): absent or unreadable completed age cannot establish the65-year condition.
      if as.isEmpty || as.any (fun a => (bpNonnegativeField a "age").isNone) then none else
      if as.length > 2 || (as.length == 2 && !married) || (as.length == 1 && married) then none else
      let couple := as.length == 2 && married
      -- Act3(3): legally excluded occupational pension recipient and spouse; exceptions need separate classification.
      if as.any (fun a => TaxKernel.K.«basicPensionExcluded».bool a) then some 0 else
      let el := as.filter fun a => TaxKernel.K.«age».int a 0 ≥ 65
      if el.isEmpty then some 0 else
      let b := bpBaseFor g.year
      if el.any (fun a => TaxKernel.K.«nationalPensionBenefit».int a > bpWon10 (b * 3 / 2) &&
        !TaxKernel.K.«basicPensionFullAmount».bool a && (bpNonnegativeField a "nationalPensionA").isNone) then none else
      match bpRecognizedIncome g with
      | none => none
      | some ria =>
        let cutoff := if g.year == 2026 then (if couple then 3952000 else 2470000)
          else (if couple then 3648000 else 2280000)
        if ria > cutoff then some 0 else
        let each := el.map fun a =>
          if TaxKernel.K.«basicPensionFullAmount».bool a then b else
          bpAmountFor g.year (TaxKernel.K.«nationalPensionBenefit».int a) (TaxKernel.K.«nationalPensionA».int a)
        let both := couple && el.length == 2
        let reduced := each.map fun x => if both then bpWon10 (x * 8 / 10) else x
        let total := reduced.foldl (· + ·) 0
        -- 시행령11(1)/(2)/(5): income-boundary reduction and proportional minimum per recipient.
        let pay := if ria + total ≤ cutoff then total else
          if both then
            let target := min total (max (2 * bpWon10 (b / 10)) (cutoff - ria))
            reduced.foldl (fun acc x => acc + bpWon10 (min x (max (bpWon10 (b / 10)) (target * x / max 1 total)))) 0
          else bpWon10 (min total (max (bpWon10 (b / 10)) (cutoff - ria)))
        some (pay * 12) }

def bpNotes (g : CanonGlobal) : List String :=
  if bpClaimed g && (basicPension.amount g).isNone then
    ["KR 기초연금: statutory household composition, recognized monthly income (including property/locality facts), or actual nationalPensionA required; not computed"]
  else []

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard bpAmount 0 0 == 342510
#guard bpAmount 513760 0 == 342510
#guard bpAmount 513761 600000 == 342500
#guard bpAmount 800000 600000 == 171250
#guard bpAmount 600000 300000 == 313760
#guard bpAmount 600000 300001 == 313750
#guard bpAmountFor 2026 600000 300000 == 324550

/-- 소득세법 제12조 제2호 나목 (2025 & 2026; held `law/lawgo/소득세법_20260701.txt`, sha256 `f18fb67c...`):
    "1개의 주택을 소유하는 자의 주택임대소득(제99조에 따른 기준시가가 12억원을 초과하는 주택 및 국외에 소재하는 주택의 임대소득은 제외한다)" — 비과세. -/
def isSingleExemptHomeRent (g : CanonGlobal) : Bool :=
  if g.incomes.any (fun i => i.kind == .rent && i.foreign) then false
  else if TaxKernel.K.«commercialRent@flag».bool g.raw || TaxKernel.K.«commercialRent@flag».bool g.household.raw then false
  else if TaxKernel.K.«krRentExempt».bool g.raw || TaxKernel.K.«krRentExempt».bool g.household.raw then true
  else
    let ra := TaxKernel.K.«assets».arr g.raw
    let re := g.assets.zipIdx.filter fun (a, _) => a.kind == .home || a.kind == .realEstate
    let homesOwnedOk := match g.raw.getObjVal? TaxKernel.K.«homesOwned».name with
      | .ok _ => TaxKernel.K.«homesOwned».int g.raw 1 == 1
      | .error _ => true
    match re with
    | [(a, i)] =>
      let j := ra.getD i Json.null
      let up := TaxKernel.K.«usePurpose».str j
      let ak := TaxKernel.K.«assetKind».str j
      let isDwelling := (a.kind == .home || TaxKernel.K.«residential».bool j || ak == "home" || up == "mainHome") && up != "business"
      let cty := TaxKernel.K.«country».str j
      let isForeign := TaxKernel.K.«foreign».bool j || (cty != "" && cty != "KR")
      let bench := if a.assessed > 0 then a.assessed else a.value
      homesOwnedOk && isDwelling && !isForeign && 0 < bench && bench ≤ 1200000000
    | _ => false

def copyIfMissing (src dst : Json) (k : String) : Json :=
  if has dst k then dst else match src.getObjVal? k with
    | .ok v => dst.setObjVal! k v
    | .error _ => dst

/-- 기초연금법 제3조 제1항 (법률 제21065호, lsiSeq=276657, efYd=20251001, sha256 28e52cab...; "65세 이상"):
    when `basicPension: true` (or `basicPensionAge: true`) is supplied without an explicit adult `age` field,
    use 65 rather than the 40-year-old schema default for PIT/social rules (excluding compulsory 국민연금 under
    국민연금법 제6조·제8조·제9조 [18세 이상 60세 미만; 2025 법률 제20584호 lsiSeq=267373, 2026 법률 제20903호
    lsiSeq=270511] without triggering the age-70 경로우대 추가공제 under 소득세법 제51조 제1항 제1호).
    Also propagates `krRentExempt`, `krIncomeRent`, and root-level nationality/visa context to `g.household.raw`. -/
def bpAgeFloor (g : CanonGlobal) : CanonGlobal :=
  let claimed := bpClaimed g || TaxKernel.K.«basicPensionAge».bool g.raw || TaxKernel.K.«basicPensionAge».bool g.household.raw
  let rawAdults := TaxKernel.K.«adults».arr g.household.raw
  let adults' := g.household.adults.zipIdx.map fun (a, i) =>
    let rawA := rawAdults.getD i Json.null
    let aClaimed := claimed || TaxKernel.K.«basicPension».bool rawA || TaxKernel.K.«basicPensionAge».bool rawA
    if aClaimed && !TaxKernel.K.«age».hasEntry rawA then { a with age := max 65 a.age } else a
  let incRent := (g.incomes.filter (·.kind == .rent)).foldl (fun acc x => acc + pos x.amount) 0
  let hraw0 := g.household.raw
  let hraw1 := if isSingleExemptHomeRent g then hraw0.setObjVal! TaxKernel.K.«krRentExempt».name (Json.bool true) else hraw0
  let hraw2 := if incRent > 0 then hraw1.setObjVal! TaxKernel.K.«krIncomeRent».name (toJson incRent) else hraw1
  let assetSum := g.assets.foldl (fun acc a => acc + pos (if a.assessed > 0 then a.assessed else a.value)) 0
  let hraw3 := ["national", "nationality", "visa", "visaType", "sojournStatus", "foreign", "nhiPriorYear", "nhiTwoYearsAgo", "krAssetTotal", "totalAssets", "assetsTotal", "krChildNational"].foldl (fun acc k => copyIfMissing g.raw acc k) hraw2
  let hraw4 := if assetSum > 0 && !TaxKernel.K.«krAssetTotal».hasEntry hraw3 then hraw3.setObjVal! TaxKernel.K.«krAssetTotal».name (toJson assetSum) else hraw3
  { g with household := { g.household with adults := adults', raw := hraw4 } }

def withCover (m : GlobalModel) : GlobalModel :=
  ({ m with
      route := fun g => m.route (bpAgeFloor g),
      families := m.families.map (fun (f : Family) => wrap { f with run := fun a g p => f.run a (bpAgeFloor g) p }) ++ [family],
      unsupported := fun args g => m.unsupported args g ++ cgtNotes g ++ bpNotes g }).withBenefits [basicPension]

def dated : DatedModel := { base := withCover KrGlobal.model, years := [withCover KrGlobal.Y2026.model] }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard modelledYears dated.forYear == [2025, 2026]
#guard t55 100000000 == 19560000
#guard t26 1000000000 == 240000000
#guard jbRate 300000000 false == 1500000
#guard jbRate 1300000000 true == 1500000 + 2100000 + 6000000 + 2000000
#guard bizCap 25 == 40000000000
#guard homeCgt (Json.mkObj [("homesOwned", (1 : Nat))]) { kind := .home, proceeds := 1100000000, cost := 500000000, heldMonths := 60 } == 0

end KrGlobal.Cover


-- B1 helper tests: begin (behavioural tests of the shared helpers in this file; expected values fixed outside the model)
-- provenance: property (independent expected value: 10000 bp = 100 %, so 2,000 bp of 250,000 is 50,000)
example : KrGlobal.Cover.mulBp 250000 2000 = 50000 := by decide
-- provenance: property (independent expected value: 10000 bp = 100 % leaves the amount unchanged)
example : KrGlobal.Cover.mulBp 12345 10000 = 12345 := by decide
-- provenance: property (independent expected value: 1 bp of 10,000 is 1)
example : KrGlobal.Cover.mulBp 10000 1 = 1 := by decide
-- provenance: property (independent expected value: rounding to the nearest unit, 1 x 0.4999 = 0.4999 -> 0 and 1 x 0.5001 = 0.5001 -> 1)
example : KrGlobal.Cover.mulBp 1 4999 = 0 := by decide
example : KrGlobal.Cover.mulBp 1 5001 = 1 := by decide
-- B1 helper tests: end
