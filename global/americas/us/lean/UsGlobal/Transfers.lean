import UsGlobal.Place
import UsGlobal.Pit
import UsGlobal.LaAdValorem
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed
import UsGlobal.FamilyIds

/-!
# United States 2025 (Los Angeles): property tax (4100) and documentary transfer taxes incl. Measure ULA (4400)

Sources (`us/law/`):
* County of Los Angeles, Board of Supervisors, FY 2025-26 Tax Rate Resolution (auditor.lacounty.gov, OCR
  `la_fy25-26_tax_rate_resolution.ocr.txt`): "COUNTYWIDE ... Countywide General Tax Levy 1.000000" (percent of full
  value): the 1 % maximum of Cal. Const. art. XIII A § 1 (a) on the base-year value. The voter-approved debt-service
  rates are listed per district (LAUSD, LACCD, MWD, City of LA bonds) and were not summed for a tax-rate area: not
  modelled (listed). Grade A for the 1 %.
* Cal. Rev. & Tax. Code § 11911 (a) (leginfo, an archived copy 2025-04-04): the county tax "at the rate of fifty-five
  cents ($0.55) for each five hundred dollars ($500) or fractional part thereof" when the consideration "exceeds one
  hundred dollars ($100)" (LA County's ordinance imposes it). Grade A.
* City of Los Angeles, Office of Finance, "Real Property Transfer Tax and Measure ULA FAQ" (an archived copy 2025-07-23):
  "The Base Tax rate of $2.25 per $500 or part thereof"; ULA "4% for properties conveyed over $5,150,000, but under
  $10,300,000 and 2) 5.5% for properties conveyed at $10,300,000 or more"; "Effective for transactions closing after
  June 30, 2025, the new thresholds for ULA will be $5,300,000 and $10,600,000". The ULA rate applies to the whole
  consideration. Official secondary for LAMC Art. 1.9: grade B. Undated purchases use the thresholds in force at the
  end of 2025 (flagged).
-/

namespace UsGlobal.Transfers
open TaxKernel TaxKernel.Global AmerCommon UsGlobal

/-- Prop 13 general levy: 1 % of the (base-year) assessed value.
    Kept for backward-compatibility checks. -/
def prop13 : PropertyTax := { name := "Property tax, general levy 1 % (Los Angeles County)", sched := Schedule.flat 100 }

-- provenance: property (well-formedness of the parameter record)
theorem prop13_valid : TaxKernel.Global.PropertyTax.wf prop13 = true := by decide
/-- LA County ad valorem property tax (4100).
    * Assets tagged `usLaAnnualAdValorem=true`: per-TRA composite rate from the LA County
      Secured Tax Roll (Cal. Const. art. XIII A § 1 (a) 1 % general levy plus § 1 (b)
      voter-approved debt-service rates; FY 2025-26 and FY 2026-27 billing data).
    * Other CA-LA / no-region real estate: Prop 13 1 % general levy fallback
      (Cal. Const. art. XIII A § 1 (a)). -/
/- model review, 2 Dec 2026 (CALC-US-1). The Los Angeles levies are the model's default for a real-estate record that names
no place only when the household states no state or California: a household that states another state (`usState`) does
not owe a Los Angeles County or City tax on it (Cal. R&TC § 104, § 404: property is assessed in the county where it is
situated; § 11911: the deed tax is the county's where the realty is located). Before, a Mississippi or Minnesota
household's home got the Los Angeles 1 % levy and its purchase the LA County and City transfer taxes. -/
def otherState (g : CanonGlobal) : Bool :=
  let s := TaxKernel.K.«usState».str g.household.raw
  s != "" && s != "CA"

def propF : Family :=
  { name := "4100 property tax (Los Angeles)", id := some UsGlobal.FamilyIds.laProperty, covers := [.propertyRecurrent],
    run := fun _ g _ =>
      let annual := UsGlobal.LaAdValorem.laCharges g
      -- Prop 13 1 % fallback for CA-LA real estate not on the annual secured roll
      let js := match g.raw.getObjValD TaxKernel.K.«assets».name with | .arr a => a.toList | _ => []
      -- Matches UsGlobal.LaAdValorem.useLaTra: in 2026, assets specifying a TRA use per-TRA rates
      -- unless `usLaAnnualAdValorem` is explicitly false; 2025 fallback behavior is unchanged.
      let fallbackAssets := (g.assets.zip js).filterMap fun (a, j) =>
        let usesTra :=
          if TaxKernel.K.«usLaAnnualAdValorem».bool j then true
          else if g.year == 2026 then
            match j.getObjVal? TaxKernel.K.«usLaAnnualAdValorem».name with
            | .ok (.bool _) => false
            | _ => TaxKernel.K.«usLaTaxRateArea».str j "" != "" || TaxKernel.K.«tra».str j "" != ""
          else false
        if a.kind.isRealEstate && ((UsGlobal.UsPlace.ofText a.region == UsGlobal.UsPlace.unstated && !otherState g) || UsGlobal.UsPlace.ofText a.region == UsGlobal.UsPlace.«CA-LA»)
           && !usesTra
        then some a else none
      let fallback := prop13.charges fallbackAssets
        "Cal. Const. art. XIII A § 1 (a); LA County FY 2025-26 Tax Rate Resolution: Countywide General Tax Levy 1.000000 %"
        .local
      annual ++ fallback }

/-- `cents` per $500 or fractional part of the price (dollars, down). -/
def per500 (cents p : Int) : Int := divR .down (cents * ((pos p + 499) / 500)) 100

def countyDtt (p : Int) : Int := if p > 100 then per500 55 p else 0
/-- LAMC21.9.2(a), City of Los Angeles municipality, both2025/2026:
"exceeds $100.00, a tax at the rate of $2.25 for each $500.00 or fractional part thereof".
Official November2022 voter pamphlet p44,InitiativeOrdinanceSection2:
https://ens.lacity.org/clk/elections/clkelections3679171379_05042023.pdf
held exchange/law/US/la_ula_clerk_2022_vip.pdf SHA256
2cda2c1b32d02be6db3d824428982eda165853edf18231aaf94cf40c42f8df2a.
Nonindexed base threshold/rate; supplied ordinary taxable sale has no remaining liens.
WholeUSD component floors follow the existing adapter display convention. -/
def cityBase (p : Int) : Int := if p > 100 then per500 225 p else 0
/-- Measure ULA on the whole consideration, thresholds from 1 July 2025. -/
def ula (p : Int) : Int := if p ≥ 10600000 then divR .down (550 * p) BP else if p > 5300000 then divR .down (400 * p) BP else 0

def dttF : Family :=
  { name := "4400 documentary transfer taxes (LA County, City of LA, Measure ULA)", covers := [.transactions],
    run := fun _ g _ =>
      (g.purchases.zipIdx.filter fun (p, _) => p.kind.isRealEstate && ((UsGlobal.UsPlace.ofText p.region == UsGlobal.UsPlace.unstated && !otherState g) || UsGlobal.UsPlace.ofText p.region == UsGlobal.UsPlace.«CA-LA»)).flatMap fun (p, i) =>
        [charge .transactions "Documentary transfer tax (LA County)" p.price id countyDtt (event := s!"purchase {i + 1}") (level := .local)
           (statute := "Cal. R&TC § 11911 (a): $0.55 per $500 or fractional part"),
         charge .transactions "Real property transfer tax (City of LA, base)" p.price id cityBase (event := s!"purchase {i + 1}") (level := .local)
           (statute := "LAMC21.9.2(a): City of Los Angeles municipal base tax,$2.25 per $500 or fractional part only when value excluding remaining liens exceeds $100;ordinary no-remaining-lien sale scope,wholeUSD component floor display"),
         charge .transactions "Measure ULA (City of LA)" p.price id ula (event := s!"purchase {i + 1}") (level := .local)
           (statute := "LAMC Art. 1.9 Measure ULA (Office of Finance FAQ): 4 % over $5,300,000, 5.5 % from $10,600,000 (after 30 June 2025)")] }


/-- Washington state REET under RCW 82.45.060(1)(b), (2)(a)-(d). The 2023 thresholds
are published by Washington DOR and apply through 2026:
https://app.leg.wa.gov/RCW/default.aspx?cite=82.45.060
https://dor.wa.gov/taxes-rates/other-taxes/real-estate-excise-tax -/
def waREET (price : Int) : Int :=
  let amount := pos price
  let first := min amount 525000
  let second := min (pos (amount - 525000)) 1000000
  let third := min (pos (amount - 1525000)) 1500000
  let fourth := pos (amount - 3025000)
  divR .down (110 * first + 128 * second + 275 * third + 300 * fourth) BP

def waF : Family :=
  { name := "4400 Washington state real estate excise tax", covers := [.transactions],
    run := fun _ g _ =>
      if g.year >= 2027 then [] else
      (g.purchases.zipIdx.filter fun (p, _) => p.kind.isRealEstate && UsGlobal.UsPlace.ofText p.region == UsGlobal.UsPlace.«WA»).map fun (p, i) =>
        charge .transactions "Real estate excise tax (Washington State)" p.price id waREET
          (event := s!"purchase {i + 1}") (level := .state)
          (statute := "RCW 82.45.060(1)(b), (2)(a)-(d) (https://app.leg.wa.gov/RCW/default.aspx?cite=82.45.060); Washington DOR 2023 thresholds (https://dor.wa.gov/taxes-rates/other-taxes/real-estate-excise-tax)") }

def waUnsupported (g : CanonGlobal) : List String :=
  when (g.purchases.any fun p => p.kind.isRealEstate && UsGlobal.UsPlace.ofText p.region == UsGlobal.UsPlace.«WA»)
    "Washington state REET output excludes local REET and the separate agricultural/timberland rate"
  ++ when (g.purchases.any fun p => p.kind.isRealEstate && UsGlobal.UsPlace.ofText p.region == UsGlobal.UsPlace.«WA» && g.year >= 2027)
    "Washington state REET thresholds effective in 2027 and later are not modelled"

def families : List Family := [propF, dttF, waF]

def absent : List Absent :=
  []

def notes : List String := []

def nycRegion (region : String) : Bool :=
  match region.splitOn ":" with
  | ["NYC", cls, _] => ["1", "2", "3", "4"].contains cls   -- ENG9 (2026-11-26): as States.nycRegion
  | ["NYC", cls] => ["1", "2", "3", "4"].contains cls      -- usbaws2 (2026-11-30): as States.nycRegion
  | _ => false

def unsupported (_ : List String) (g : CanonGlobal) : List String := when (otherState g && (g.assets.any fun a => a.kind.isRealEstate && UsGlobal.UsPlace.ofText a.region == UsGlobal.UsPlace.unstated)) "property tax: a real-estate record without its own `region` is taken to lie in the household's state (usState); it is priced only where the 2026 property engine holds that state, otherwise no figure (never the Los Angeles levy)"
  ++ when (otherState g && (g.purchases.any fun p => p.kind.isRealEstate && UsGlobal.UsPlace.ofText p.region == UsGlobal.UsPlace.unstated)) "transfer taxes: a real-estate purchase without its own `region` is taken to lie in the household's state (usState); it is priced only where the 2026 engine holds that state's deed tax, otherwise no figure (never the Los Angeles taxes)"
  ++ when (g.assets.any fun a => a.kind.isRealEstate && ((UsGlobal.UsPlace.ofText a.region == UsGlobal.UsPlace.unstated && !otherState g) || UsGlobal.UsPlace.ofText a.region == UsGlobal.UsPlace.«CA-LA»)) "property tax: only the 1 % general levy; voter-approved debt service of the tax-rate area (LAUSD, LACCD, MWD, City bonds) and direct assessments not modelled; assessed value = the asset's assessed (Prop 13 base-year) value when given"
  ++ when (g.assets.any fun a => a.kind.isRealEstate && nycRegion a.region && (g.year == 2025 || g.year == 2026)) "NYC recurrent property tax applies the published class rate of the fiscal year (2025-26 on the 2025 key, 2026-27 on the 2026 key) to the supplied billable assessed value; assessment and parcel-level relief calculations are outside this model"
  ++ when (g.assets.any fun a => a.kind.isRealEstate && nycRegion a.region && g.year != 2025 && g.year != 2026) "NYC recurrent property tax rates for fiscal years other than 2025-26 and 2026-27 are not modelled"
  ++ when (g.purchases.any fun p => p.kind.isRealEstate && ((UsGlobal.UsPlace.ofText p.region == UsGlobal.UsPlace.unstated && !otherState g) || UsGlobal.UsPlace.ofText p.region == UsGlobal.UsPlace.«CA-LA»)) "transfer taxes: undated purchases use the ULA thresholds from 1 July 2025 ($5,150,000 / $10,300,000 before); ULA exemptions (affordable-housing and nonprofit buyers) not modelled" ++ waUnsupported g

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard prop13.amount { kind := .home, value := 900000, assessed := 600000 } == 6000
#guard countyDtt 1000000 == 1100
#guard countyDtt 1000250 == 1100
#guard cityBase 1000000 == 4500
#guard ula 5000000 == 0
#guard ula 6000000 == 240000
#guard ula 12000000 == 660000

end UsGlobal.Transfers
