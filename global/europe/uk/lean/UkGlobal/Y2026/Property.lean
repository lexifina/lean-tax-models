import UkGlobal.Property
import TaxKernel.Keys
import TaxKernel.KeyRead
import UkGlobal.FamilyIds

/-!
# United Kingdom 2026 (= 2026-27): 4100 council tax and business rates (builder 4; research reviewer H errata, A)

* **Council tax**: LGFA 1992 s. 5 (1), (2) unchanged; Westminster area Band D 2026-27 £1,049.55 (MHCLG Council Tax
  levels 2026 to 2027, Table 9; 2025-26: £1,019.00), from 1.4.2026: the whole key 2026.
* **Non-domestic rates (England)** from 1.4.2026 (BRIL 2/2026): standard multiplier 48.0p, small business 43.2p (RV up
  to £50,999, SI 2024/111 reg. 2), high-value 50.8p for RV of £500,000 or more (SI 2026/108); retail, hospitality and
  leisure (RHL) multipliers 43.0p / 38.2p (SI 2026/4) need an RHL input the model does not have: an RHL property is
  charged at the general multipliers and listed grade C.
-/

namespace UkGlobal.Y2026.Property
open TaxKernel TaxKernel.Global UkGlobal.Property

/-- Westminster area Band D 2026-27 in pence (MHCLG Table 9). -/
def westminsterBandD26 : Int := 104955
/-- Scottish authority with a published2026-27 CTAS amount. -/
def scotlandMapped26 (region : String) : Bool :=
  region.startsWith "Scotland:" && UkGlobal.CouncilTaxRates.scotlandTaxByAuthority26.any (fun row => row.1 == region)
/-- LGFA 1992 ss. 5(1)-(2),(6), 74(1)-(2),(5): 2026-27 council tax using explicit valuation-list band where shown. -/
def councilTax26ByBand (v : Int) (bandOpt : Option Nat := none) (region : String := "") : Int :=
  -- Scottish Government CTAS2026, Council Tax by Band2026-27; full annual council tax.
  if scotlandMapped26 region then UkGlobal.CouncilTaxRates.scotlandTaxByBand26 region (bandOpt.getD (scottishBand v)) else
  divR .down (UkGlobal.CouncilTaxRates.bandD26 region westminsterBandD26 * ctRatios.getD (bandOpt.getD (ctBand v)) 18) 900
def councilTax26 (v : Int) (region : String := "") : Int :=
  councilTax26ByBand v none region
/-- 2026-27 multipliers, tenths of a penny per pound: small business to £50,999, high-value from £500,000. -/
def multiplierFor26 (rv : Int) : Int := if rv ≤ 50999 then 432 else if rv ≥ 500000 then 508 else 480
def businessRates26 (rv : Int) : Int := divR .down (pos rv * multiplierFor26 rv) 1000

-- LGFA 1992 ss. 5(1A),(3), 74(1)-(2), 119(3)-(5): exclude NI, Wales, and unmapped Scottish dwellings from Westminster fallback.
def councilTaxExcluded26 (region : String) : Bool :=
  isNorthernIrelandRegion region || isWalesRegion region || (isScotlandRegion region && !scotlandMapped26 region)

/-- 2026-27 (3 Dec 2026): LGFA 1992 s. 11 (1) (a): «where on any day ... there is only one resident of the dwelling» the
amount is reduced by 25 % (one adult in the household line; `ukOtherAdultResident` true: none); s. 13A and the billing
authority's council tax reduction scheme: `ukCouncilTaxSupportPct` (the percentage the scheme takes off; schemes are local
and not read). s. 6 (2) (b): a resident tenant is the liable person: household keys `ukRentedBand` ("A".."H") and
`ukRentedRegion` (the billing authority's ONS code) charge the rented home. -/
def ctReduce26 (g : CanonGlobal) (x : Int) : Int :=
  let single := g.household.adults.length == 1 && !TaxKernel.K.«ukOtherAdultResident».bool g.household.raw
  let y := if single then x * 3 / 4 else x
  y * (100 - min 100 (pos (TaxKernel.K.«ukCouncilTaxSupportPct».int g.household.raw))) / 100

def bandIdxOf (s : String) : Option Nat :=
  match s.trimAscii.toString.toUpper with
  | "A" => some 0 | "B" => some 1 | "C" => some 2 | "D" => some 3 | "E" => some 4 | "F" => some 5 | "G" => some 6 | "H" => some 7
  | _ => none

def tenantCouncilTax26 (g : CanonGlobal) : List Charge :=
  if g.entity == .company || g.year != 2026 || g.assets.any (·.kind == .home) then [] else
  match bandIdxOf (TaxKernel.K.«ukRentedBand».str g.household.raw) with
  | none => []
  | some b =>
    let r := TaxKernel.K.«ukRentedRegion».str g.household.raw
    if councilTaxExcluded26 r then [] else
    [flatCharge .propertyRecurrent "Council tax (resident tenant)" (ctReduce26 g (councilTax26ByBand 0 (some b) r)) (level := .local)
      (statute := "LGFA 1992 ss. 5, 6 (2) (b), 11 (1) (a), 13A; MHCLG 2026-27 area Band D of the billing authority")]

def councilTaxCharges26 (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else
  tenantCouncilTax26 g ++
  (g.assets.zipIdx.filter fun (a, _) => a.kind == .home && !councilTaxExcluded26 a.region).map fun (a, i) =>
    let bandOpt := assetBandIdx g i
    let byAuthority := UkGlobal.CouncilTaxRates.bandDByONS26.any (fun row => row.1 == a.region)
    charge .propertyRecurrent (if scotlandMapped26 a.region then "Council tax (Scotland authority)" else if byAuthority then "Council tax (England authority)" else "Council tax (Westminster)")
      a.statutoryValue (fun v => v) (fun v => if g.year == 2026 then ctReduce26 g (councilTax26ByBand v bandOpt a.region) else councilTax26ByBand v bandOpt a.region)
      (event := s!"asset {i + 1}") (level := .local)
      (statute := if scotlandMapped26 a.region then "LGFA1992 s.74(1)-(2),(5); Scottish Government CTAS2026, Council Tax by Band2026-27, local-authority statutory returns; excludes water/sewerage and reductions; wholeGBP down; source https://www.gov.scot/publications/council-tax-datasets/"
        else if byAuthority then "LGFA 1992 ss. 1(2)(a), 5(1)-(2),(6), 30(1)-(2),(10)-(11), 31A, 36(1), 40; MHCLG 2026-27 CTR1 Line 17 area Band D council tax (incl. local and major precepts)"
        else "LGFA 1992 s. 5 (1), (2), (6); Westminster Band D 2026-27 £1,049.55 (MHCLG Table 9 fallback)")
def businessRateCharges26 (g : CanonGlobal) : List Charge :=
  if g.entity != .company then [] else
  (g.assets.zipIdx.filter fun (a, _) => a.kind == .realEstate && 0 ≤ a.annualValue && !isNonEnglandBusinessRateRegion a.region).map fun (a, i) =>
    charge .propertyRecurrent "Non-domestic rates (England)" a.annualValue (fun v => v) (fun v => businessRates26 v)
      (event := s!"asset {i + 1}")
      (statute := "LGFA 1988 ss. 43, 151(3), Sch. 4ZA paras. 1, 10(9), Sch. 7 Pt. A1; SI 2024/111 reg. 2; multipliers 2026-27 48.0p / 43.2p, high-value 50.8p from RV £500,000 (BRIL 2/2026, SI 2026/108)")

/-- **ATED** (Finance Act 2013 Part 3: ss. 94 (charge on a single-dwelling interest held by a company), 99 (annual
chargeable amount by taxable value band), 101-102 (valuation date: 1 April 2022 for 2023-28)): annual chargeable
amounts for 1 April 2026 to 31 March 2027 (indexation, GOV.UK "Annual Tax on Enveloped Dwellings: the basics"):
more than £500,000 up to £1 million £4,600; up to £2 million £9,450; up to £5 million £32,200; up to £10 million
£75,450; up to £20 million £151,450; more than £20 million £303,450. The whole band amount is due once the value
passes a band line (no taper). Value = the asset's statutory value (`assessed` if given, else `value`). Reliefs
(ss. 133-150, e.g. property rental business, developers, traders) are the input `company.atedRelief` (absent =
no relief). A part-year charge (s. 99 (4)-(5)) is not modelled: the full year is charged. -/
def atedBand26 (v : Int) : Int :=
  if v > 20000000 then 303450 else if v > 10000000 then 151450 else if v > 5000000 then 75450
  else if v > 2000000 then 32200 else if v > 1000000 then 9450 else if v > 500000 then 4600 else 0

def atedCharges26 (g : CanonGlobal) : List Charge :=
  if g.entity != .company || TaxKernel.K.«atedRelief».bool (g.raw.getObjValD TaxKernel.K.«company».name) then [] else
  (g.assets.zipIdx.filter fun (a, _) => a.kind == .home && atedBand26 a.statutoryValue > 0).map fun (a, i) =>
    charge .propertyRecurrent "Annual tax on enveloped dwellings (ATED)" a.statutoryValue (fun v => v) (fun v => atedBand26 v)
      (event := s!"asset {i + 1}")
      (statute := "FA 2013 ss. 94, 99, 101-102; annual chargeable amounts 1.4.2026-31.3.2027 (GOV.UK ATED: the basics): £4,600 / £9,450 / £32,200 / £75,450 / £151,450 / £303,450 above £0.5m / £1m / £2m / £5m / £10m / £20m; reliefs ss. 133-150 via company.atedRelief")

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard atedBand26 500000 == 0
#guard atedBand26 500001 == 4600
#guard atedBand26 20000000 == 151450
#guard atedBand26 20000001 == 303450

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "4100 council tax and business rates", id := some UkGlobal.FamilyIds.fam4100CouncilTaxAndBusinessRates, covers := [.propertyRecurrent],
     run := fun args g prev => councilTaxCharges26 g ++ businessRateCharges26 g ++ atedCharges26 g }]

def unsupported26 (args : List String) (g : CanonGlobal) : List String :=
  UkGlobal.Property.unsupported args g
  ++ (if g.entity == .company && g.assets.any (fun a => a.kind == .realEstate && !isNonEnglandBusinessRateRegion a.region) then
      ["4100 business rates 2026-27: retail, hospitality and leisure multipliers (43.0p / 38.2p, SI 2026/4) not applied (no RHL input): an RHL property is grade C"] else [])

-- MHCLG Table 9 2026-27, Westminster: A 699.70, D 1,049.55, H 2,099.10 (pence dropped); 2025-26 D 1,019
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard councilTax26 40000 == 699
#guard councilTax26 88000 == 1049 && councilTax 88000 == 1019
-- LGFA 1992 ss. 1(2)(a), 5(1)-(2), 30(1)-(2),(10)-(11): MHCLG 2026-27 CTR1 Line 17 area Band D (City of London £1,329.56, Westminster £1,049.55)
#guard councilTax26 88000 "E09000001" == 1329
#guard councilTax26 88000 "E09000033" == 1049
#guard councilTax26 320001 == 2099
-- multipliers: small to £50,999, standard, high-value from £500,000 (2025-26: 49.9p / 55.5p)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard businessRates26 50999 == 22031 && businessRates 50999 == 25448
#guard businessRates26 51000 == 24480 && businessRates 51000 == 28305
#guard businessRates26 499999 == 239999
#guard businessRates26 500000 == 254000
#guard businessRates26 0 == 0
-- LGFA 1988 ss. 43, 151(3), Sch. 4ZA para. 10(9)-(9A): 2026-27 English business-rate territorial scope
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (businessRateCharges26 { (default : CanonGlobal) with entity := .company, year := 2026, assets := [{ kind := .realEstate, value := 0, annualValue := 51000, region := "E09000001" }] }).map (·.due) == [24480]
#guard (businessRateCharges26 { (default : CanonGlobal) with entity := .company, year := 2026, assets := [{ kind := .realEstate, value := 0, annualValue := 51000 }] }).map (·.due) == [24480]
#guard (businessRateCharges26 { (default : CanonGlobal) with entity := .company, year := 2026, assets := [{ kind := .realEstate, value := 0, annualValue := 51000, region := "Scotland" }] }).length == 0
#guard (businessRateCharges26 { (default : CanonGlobal) with entity := .company, year := 2026, assets := [{ kind := .realEstate, value := 0, annualValue := 51000, region := "W06000015" }] }).length == 0
#guard (businessRateCharges26 { (default : CanonGlobal) with entity := .company, year := 2026, assets := [{ kind := .realEstate, value := 0, annualValue := 51000, region := "N09000003" }] }).length == 0
-- LGFA 1992 ss. 5(1A),(3),(6), 74(1)-(2),(5), 119(3)-(5): 2026 territorial scope and explicit valuation-list band
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (councilTaxCharges26 { (default : CanonGlobal) with year := 2026, assets := [{ kind := .home, value := 200000, region := "Northern Ireland" }] }).length == 0
#guard (councilTaxCharges26 { (default : CanonGlobal) with year := 2026, assets := [{ kind := .home, value := 200000, region := "N09000003" }] }).length == 0
#guard (councilTaxCharges26 { (default : CanonGlobal) with year := 2026, assets := [{ kind := .home, value := 200000, region := "Wales" }] }).length == 0
#guard (councilTaxCharges26 { (default : CanonGlobal) with year := 2026, assets := [{ kind := .home, value := 200000, region := "Scotland" }] }).length == 0
#guard (councilTaxCharges26 { (default : CanonGlobal) with year := 2026, assets := [{ kind := .home, value := 88000, region := "E09000001" }] }).length == 1
#guard (councilTaxCharges26 { (default : CanonGlobal) with year := 2026, assets := [{ kind := .home, value := 58000, region := "Scotland:City of Edinburgh" }] }).length == 1
#guard councilTax26ByBand 450000 (parseBandIdx "D") "E09000001" == 1329

end UkGlobal.Y2026.Property
