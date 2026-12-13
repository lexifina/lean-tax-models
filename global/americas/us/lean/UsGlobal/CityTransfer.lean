import UsGlobal.Place
import UsGlobal.Pit
import UsGlobal.Transfers
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Real property transfer taxes on the whole consideration: Santa Monica, Berkeley, New Jersey graduated percent fee

Inputs: `purchases[]` records with `kind` "realEstate", `price` (consideration, USD), `region`, and for New Jersey
`residential` (bool) and `propertySaleRole` ("seller"/"grantor"; absent = the record is the buyer's). Region codes:
"CA-SM" (City of Santa Monica, Los Angeles County), "CA-BK" (City of Berkeley, Alameda County), "NJ" (State of New
Jersey). A record without one of these regions, or of another year than 2026, is untouched. Tax year 2026 only.

* **City of Santa Monica documentary transfer tax** (local, City of Santa Monica, California; Measure GS from
  1 March 2023), official page https://www.santamonica.gov/documentary-transfer-tax-real-property-transfer-tax,
  fetched 2026-12-01, SHA256 5a80411c789a3738a90632d64da6e350b36a7f37dafdaf354b0b32899d82becc:
  "$3.00 per $1,000 value for sales and transfers under $5 million", "$6.00 per $1,000 value for sales and transfers
  ... between $5 million and $7,999,999.99", "$56.00 per $1,000 for sales and transfers involving properties valued at
  $8 million or more"; County: "$.55 per $500 of transfer value" (Los Angeles County, R&TC § 11911 (a)).
  The rate applies to the whole value. Conditions: sale in Santa Monica (region, modelled); value (price, modelled);
  affordable-housing exemption (SMMC 6.96) not modelled.
* **City of Berkeley property transfer tax** (local, City of Berkeley, California), official page
  https://berkeleyca.gov/city-services/report-pay/property-transfer-tax, fetched 2026-12-01, SHA256
  db3b81134ffa4c071542d6074ad532d21a05edfdd0ff1b35cbc3971f17d143f4: "1.5% for properties up to $1.7M and 2.5% for
  properties over $1.7M" ("a property that sells for $1.7M will owe $25,500"; "$2M will owe $50,000"): whole price.
  Seismic / home-hardening rebates and the Alameda County tax (no official copy read) are not modelled; the Measure W
  schedule from 1 January 2027 has thresholds still to be recalculated, so 2027 is not modelled.
* **New Jersey graduated percent fee** (state, N.J.S.A. 46:15-7.2, from 10 July 2025), NJ Treasury
  https://www.nj.gov/treasury/taxation/realty.shtml, fetched 2026-12-01, SHA256
  e5839ddef31b14a615bb670b2008bee7bface5a345f377f99f7a9540436cb04f: "1% of total consideration if in excess of
  $1,000,000 but not in excess of $2,000,000; 2% ... $2,500,000; 2.5% ... $3,000,000; 3% ... $3,500,000; 3.5% of total
  consideration if in excess of $3,500,000"; "The seller is statutorily responsible". Conditions: Class 2 residential
  (`residential`, input flag; classes 3A, 4A, 4C not modelled); seller (`propertySaleRole`, input flag);
  RTF-1EE exemptions not modelled.
-/
namespace UsGlobal.CityTransfer
open TaxKernel TaxKernel.Global AmerCommon UsGlobal Lean

def facts (g : CanonGlobal) (i : Nat) : Json := (TaxKernel.K.«purchases».arr g.raw).getD i Json.null

/-- Santa Monica city tax, per $1,000 of the whole value: $3 under $5,000,000, $6 to $7,999,999.99, $56 from $8,000,000. -/
def smCity (p : Int) : Int :=
  let r : Int := if p ≥ 8000000 then 5600 else if p ≥ 5000000 then 600 else 300
  divR .down (pos p * r) 100000

/-- Berkeley: 1.5 % up to $1,700,000, 2.5 % of the whole price above (2026). -/
def bkCity (p : Int) : Int := divR .down (pos p * (if p > 1700000 then 250 else 150)) BP

/-- **San Francisco real property transfer tax** (Business and Tax Regulations Code art. 12-C s. 1102; Prop I 2020,
from 1 January 2021), for each $500 or fractional part thereof of the whole value or consideration: $2.50 above $100 up
to $250,000; $3.40 above $250,000 and under $1,000,000; $3.75 from $1,000,000 and under $5,000,000; $11.25 from
$5,000,000 and under $10,000,000; $27.50 from $10,000,000 and under $25,000,000; $30.00 from $25,000,000 (sf.gov
"Transfer tax", rates in force in 2026; the November 2026 Prop I, which would have split the two top rates into two
taxes of the same total, failed 48-52). reviewer, 2026-12-01. -/
def sfPer500Cents (p : Int) : Int :=
  if p ≥ 25000000 then 3000 else if p ≥ 10000000 then 2750 else if p ≥ 5000000 then 1125
  else if p ≥ 1000000 then 375 else if p > 250000 then 340 else if p > 100 then 250 else 0

def sfCity (p : Int) : Int := divR .down (((pos p + 499) / 500) * sfPer500Cents p) 100

/-- N.J.S.A. 46:15-7.2: graduated percent fee on the total consideration above $1,000,000. -/
def njGradBp (c : Int) : Int :=
  if c ≤ 1000000 then 0 else if c ≤ 2000000 then 100 else if c ≤ 2500000 then 200
  else if c ≤ 3000000 then 250 else if c ≤ 3500000 then 300 else 350

def njGrad (c : Int) : Int := divR .down (pos c * njGradBp c) BP

/-- Conforming general-law city documentary transfer tax (Cal. Rev. & Tax. Code § 11911(b),
    held copy `global/americas/us/law/rtc_11911.txt`, SHA256
    `84d6de85b847c274b60de11a8cd8e24df38c6f964ff972e0e35cc55cd1213992`): one-half of the
    $0.55 county rate ($0.275 per $500 or fractional part thereof when consideration exceeds $100). -/
def laConformingCityDtt (p : Int) : Int :=
  if p > 100 then divR .down (55 * ((pos p + 499) / 500)) 200 else 0

/-- LA County documentary transfer tax net of the Cal. Rev. & Tax. Code § 11911(c) conforming city
    credit: "A credit shall be allowed against the tax imposed by a county ordinance pursuant to
    subdivision (a) for the amount of any tax due to any city by reason of an ordinance adopted
    pursuant to subdivision (b). No credit shall be allowed against any county tax for a city tax
    which is not in conformity with this part." -/
def laCountyDttAfterCredit (p : Int) : Int :=
  UsGlobal.Transfers.countyDtt p - laConformingCityDtt p

/-- City of Culver City real property transfer tax (CCMC § 3.08.400(A), Measure RE, held copy
    `exchange/law/US/culver_rptt_measure_re.pdf`, SHA256
    `09e9cef875b925d91ef26a321c46b5281ccdae1336ac6f4766ebd8158821745d`).
    Charter city tax not in conformity with R&TC Part 6.7 (no § 11911(c) credit against LA County DTT).
    Marginal tiers when consideration exceeds $100: "0.45% of the amount of consideration or value
    of $1,499,999 or less; and 1.5% ... from $1,500,000 to $2,999,999; and 3.0% ... from $3,000,000
    to $9,999,999; and 4.00% ... equal to or over $10,000,000."
    Statutory base thresholds modelled for 2026; optional 5-year CPI threshold adjustment (§ 3.08.400(B))
    and affordable-housing/first-transfer exemptions (§ 3.08.400(C)) not modelled. -/
def culverCity (p : Int) : Int :=
  if p ≤ 100 then 0 else
  let t1 := min p 1499999
  let t2 := max 0 (min p 2999999 - 1499999)
  let t3 := max 0 (min p 9999999 - 2999999)
  let t4 := max 0 (p - 9999999)
  divR .down (t1 * 45 + t2 * 150 + t3 * 300 + t4 * 400) BP

/-- Household-key LA County documentary transfer tax & Cal. R&TC § 11911(b)-(c) conforming city
    credit / Culver City charter transfer tax (`caLaTransfer` object on household, 2026 only). -/
def laTransferHhCharges (g : CanonGlobal) : List Charge :=
  if g.year != 2026 then [] else
  let h := g.household.raw
  match h.getObjVal? TaxKernel.K.«caLaTransfer».name with
  | .ok obj =>
    let p := let v := pos (TaxKernel.K.«transferConsideration».int obj 0); if v > 0 then v else pos (TaxKernel.K.«price».int obj 0)
    if p ≤ 100 then [] else
    let city := (TaxKernel.K.«city».str obj "").toLower
    let conforming := TaxKernel.K.«conformingCity».bool obj
    if city == "culver city" then
      [charge .transactions "Documentary transfer tax (LA County, Culver City sale)" p id UsGlobal.Transfers.countyDtt
         (level := .local)
         (statute := "Cal. R&TC § 11911(a), (c): $0.55 per $500; no credit for non-conforming charter city tax"),
       charge .transactions "Real property transfer tax (City of Culver City)" p id culverCity
         (level := .local)
         (statute := "Culver City Municipal Code § 3.08.400(A) (Measure RE): marginal 0.45% / 1.5% / 3.0% / 4.00%")]
    else if conforming then
      [charge .transactions "Documentary transfer tax (LA County, after § 11911(c) city credit)" p id laCountyDttAfterCredit
         (level := .local)
         (statute := "Cal. R&TC § 11911(a), (c): $0.55 per $500 county rate less $0.275 per $500 conforming city credit"),
       charge .transactions "Documentary transfer tax (LA County conforming city)" p id laConformingCityDtt
         (level := .local)
         (statute := "Cal. R&TC § 11911(b): conforming city half-rate $0.275 per $500")]
    else
      [charge .transactions "Documentary transfer tax (LA County)" p id UsGlobal.Transfers.countyDtt
         (level := .local)
         (statute := "Cal. R&TC § 11911(a): $0.55 per $500 county documentary transfer tax")]
  | _ => []

def isSeller (j : Json) : Bool :=
  let r := TaxKernel.K.«propertySaleRole».str j
  r == "seller" || r == "grantor"

def cityF : Family :=
  { name := "4400 city transfer taxes (Santa Monica, Berkeley)", covers := [.transactions],
    run := fun _ g _ =>
      if g.year != 2026 then [] else
      (g.purchases.zipIdx.flatMap fun (p, i) =>
        if !p.kind.isRealEstate || p.price ≤ 0 then [] else
        if UsGlobal.UsPlace.ofText p.region == UsGlobal.UsPlace.«CA-SM» then
          [charge .transactions "Documentary transfer tax (LA County, Santa Monica sale)" p.price id UsGlobal.Transfers.countyDtt
             (event := s!"purchase {i + 1}") (level := .local)
             (statute := "Cal. R&TC § 11911 (a); City of Santa Monica page (fetched 2026-12-01): County \"$.55 per $500 of transfer value\""),
           charge .transactions "Documentary transfer tax (City of Santa Monica)" p.price id smCity
             (event := s!"purchase {i + 1}") (level := .local)
             (statute := "City of Santa Monica, Measure GS (from 2023-03-01): $3 / $6 / $56 per $1,000 of the whole value under $5 m / $5 m to $7,999,999.99 / from $8 m")]
        else if UsGlobal.UsPlace.ofText p.region == UsGlobal.UsPlace.«CA-SF» then
          [charge .transactions "Real property transfer tax (City and County of San Francisco)" p.price id sfCity
             (event := s!"purchase {i + 1}") (level := .local)
             (statute := "SF Business and Tax Regulations Code art. 12-C s. 1102 (Prop I 2020): $2.50 / $3.40 / $3.75 / $11.25 / $27.50 / $30.00 per $500 or part of the whole value; tiers above $100 / $250,000 / from $1 m / $5 m / $10 m / $25 m (sf.gov Transfer tax)")]
        else if UsGlobal.UsPlace.ofText p.region == UsGlobal.UsPlace.«CA-BK» then
          [charge .transactions "Property transfer tax (City of Berkeley)" p.price id bkCity
             (event := s!"purchase {i + 1}") (level := .local)
             (statute := "City of Berkeley property transfer tax 2026: \"1.5% for properties up to $1.7M and 2.5% for properties over $1.7M\" (whole price)")]
        else if UsGlobal.UsPlace.ofText p.region == UsGlobal.UsPlace.«CA-CC» then
          [charge .transactions "Documentary transfer tax (LA County, Culver City sale)" p.price id UsGlobal.Transfers.countyDtt
             (event := s!"purchase {i + 1}") (level := .local)
             (statute := "Cal. R&TC § 11911(a), (c): $0.55 per $500; no credit for non-conforming charter city tax"),
           charge .transactions "Real property transfer tax (City of Culver City)" p.price id culverCity
             (event := s!"purchase {i + 1}") (level := .local)
             (statute := "Culver City Municipal Code § 3.08.400(A) (Measure RE): marginal 0.45% / 1.5% / 3.0% / 4.00%")]
        else if UsGlobal.UsPlace.ofText p.region == UsGlobal.UsPlace.«CA-LA-CONF» then
          [charge .transactions "Documentary transfer tax (LA County, after § 11911(c) city credit)" p.price id laCountyDttAfterCredit
             (event := s!"purchase {i + 1}") (level := .local)
             (statute := "Cal. R&TC § 11911(a), (c): $0.55 per $500 county rate less $0.275 per $500 conforming city credit"),
           charge .transactions "Documentary transfer tax (LA County conforming city)" p.price id laConformingCityDtt
             (event := s!"purchase {i + 1}") (level := .local)
             (statute := "Cal. R&TC § 11911(b): conforming city half-rate $0.275 per $500")]
        else []) ++ laTransferHhCharges g }

def njGradF : Family :=
  { name := "4400 New Jersey graduated percent fee", covers := [.transactions],
    run := fun _ g _ =>
      if g.year != 2026 then [] else
      g.purchases.zipIdx.flatMap fun (p, i) =>
        let j := facts g i
        if !(p.kind.isRealEstate && UsGlobal.UsPlace.ofText p.region == UsGlobal.UsPlace.«NJ» && TaxKernel.K.«residential».bool j && isSeller j) || njGrad p.price == 0 then [] else
        [charge .transactions "New Jersey graduated percent fee (seller)" p.price id njGrad
           (event := s!"purchase {i + 1}") (level := .state)
           (statute := s!"N.J.S.A. 46:15-7.2 (from 2025-07-10; NJ Treasury realty page): {njGradBp p.price} bp of the total consideration, Class 2 residential, paid by the seller")] }

def families : List Family := [cityF, njGradF]

def notes (g : CanonGlobal) : List String :=
  when (g.purchases.any fun p => p.kind.isRealEstate && (UsGlobal.UsPlace.ofText p.region == UsGlobal.UsPlace.«CA-SM» || UsGlobal.UsPlace.ofText p.region == UsGlobal.UsPlace.«CA-BK» || UsGlobal.UsPlace.ofText p.region == UsGlobal.UsPlace.«CA-SF» || UsGlobal.UsPlace.ofText p.region == UsGlobal.UsPlace.«NJ») && g.year != 2026)
    "4400 grade C: Santa Monica, Berkeley, San Francisco and New Jersey graduated transfer taxes are modelled for 2026 only"
  ++ when (g.year == 2026 && g.purchases.any fun p => p.kind.isRealEstate && UsGlobal.UsPlace.ofText p.region == UsGlobal.UsPlace.«CA-BK»)
    "4400: Berkeley transfer tax without the Alameda County documentary transfer tax and the seismic / home-hardening rebates"
  ++ when (g.year == 2026 && g.purchases.any fun p => p.kind.isRealEstate && UsGlobal.UsPlace.ofText p.region == UsGlobal.UsPlace.«CA-SM»)
    "4400: Santa Monica transfer tax without the affordable-housing exemption"

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard smCity 4999999 == 14999
#guard smCity 5000000 == 30000
#guard smCity 7999999 == 47999
#guard smCity 8000000 == 448000
#guard sfCity 1000000 == 7500
#guard sfCity 9999999 == 225000
#guard sfCity 10000000 == 550000
#guard sfCity 24999999 == 1375000
#guard sfCity 25000000 == 1500000
#guard bkCity 1700000 == 25500
#guard bkCity 2000000 == 50000
#guard njGrad 1000000 == 0
#guard njGrad 1000001 == 10000
#guard njGrad 3500001 == 122500
#guard njGrad 3500000 == 105000

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard laConformingCityDtt 800000 == 440
#guard laCountyDttAfterCredit 800000 == 440
#guard culverCity 800000 == 3600
#guard UsGlobal.Transfers.countyDtt 800000 + culverCity 800000 == 4480

end UsGlobal.CityTransfer
