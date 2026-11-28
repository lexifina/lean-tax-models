import UkGlobal.Property

/-!
# United Kingdom 2026 (= 2026-27): 4100 council tax and business rates

* **Council tax**: LGFA 1992 s. 5 (1), (2) unchanged; Westminster area Band D 2026-27 £1,049.55 (MHCLG Council Tax
  levels 2026 to 2027, Table 9; 2025-26: £1,019.00), from 1.4.2026: the whole key 2026.
* **Non-domestic rates (England)** from 1.4.2026 (BRIL 2/2026): standard multiplier 48.0p, small business 43.2p (RV up
  to £50,999, SI 2024/111 reg. 2), high-value 50.8p for RV of £500,000 or more (SI 2026/108); retail, hospitality and
  leisure (RHL) multipliers 43.0p / 38.2p (SI 2026/4) need an RHL input the model does not have: an RHL property is
  charged at the general multipliers and listed incomplete.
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

def councilTaxCharges26 (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else
  (g.assets.zipIdx.filter fun (a, _) => a.kind == .home && !councilTaxExcluded26 a.region).map fun (a, i) =>
    let bandOpt := assetBandIdx g i
    let byAuthority := UkGlobal.CouncilTaxRates.bandDByONS26.any (fun row => row.1 == a.region)
    charge .propertyRecurrent (if scotlandMapped26 a.region then "Council tax (Scotland authority)" else if byAuthority then "Council tax (England authority)" else "Council tax (Westminster)")
      a.statutoryValue (fun v => v) (fun v => councilTax26ByBand v bandOpt a.region)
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

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "4100 council tax and business rates", covers := [.propertyRecurrent],
     run := fun args g prev => councilTaxCharges26 g ++ businessRateCharges26 g }]

def unsupported26 (args : List String) (g : CanonGlobal) : List String :=
  UkGlobal.Property.unsupported args g
  ++ (if g.entity == .company && g.assets.any (fun a => a.kind == .realEstate && !isNonEnglandBusinessRateRegion a.region) then
      ["4100 business rates 2026-27: retail, hospitality and leisure multipliers (43.0p / 38.2p, SI 2026/4) not applied (no RHL input): an RHL property is incomplete"] else [])

-- MHCLG Table 9 2026-27, Westminster: A 699.70, D 1,049.55, H 2,099.10 (pence dropped); 2025-26 D 1,019
#guard councilTax26 40000 == 699
#guard councilTax26 88000 == 1049 && councilTax 88000 == 1019
-- LGFA 1992 ss. 1(2)(a), 5(1)-(2), 30(1)-(2),(10)-(11): MHCLG 2026-27 CTR1 Line 17 area Band D (City of London £1,329.56, Westminster £1,049.55)
#guard councilTax26 88000 "E09000001" == 1329
#guard councilTax26 88000 "E09000033" == 1049
#guard councilTax26 320001 == 2099
-- multipliers: small to £50,999, standard, high-value from £500,000 (2025-26: 49.9p / 55.5p)
#guard businessRates26 50999 == 22031 && businessRates 50999 == 25448
#guard businessRates26 51000 == 24480 && businessRates 51000 == 28305
#guard businessRates26 499999 == 239999
#guard businessRates26 500000 == 254000
#guard businessRates26 0 == 0
-- LGFA 1988 ss. 43, 151(3), Sch. 4ZA para. 10(9)-(9A): 2026-27 English business-rate territorial scope
#guard (businessRateCharges26 { (default : CanonGlobal) with entity := .company, year := 2026, assets := [{ kind := .realEstate, value := 0, annualValue := 51000, region := "E09000001" }] }).map (·.due) == [24480]
#guard (businessRateCharges26 { (default : CanonGlobal) with entity := .company, year := 2026, assets := [{ kind := .realEstate, value := 0, annualValue := 51000 }] }).map (·.due) == [24480]
#guard (businessRateCharges26 { (default : CanonGlobal) with entity := .company, year := 2026, assets := [{ kind := .realEstate, value := 0, annualValue := 51000, region := "Scotland" }] }).length == 0
#guard (businessRateCharges26 { (default : CanonGlobal) with entity := .company, year := 2026, assets := [{ kind := .realEstate, value := 0, annualValue := 51000, region := "W06000015" }] }).length == 0
#guard (businessRateCharges26 { (default : CanonGlobal) with entity := .company, year := 2026, assets := [{ kind := .realEstate, value := 0, annualValue := 51000, region := "N09000003" }] }).length == 0
-- LGFA 1992 ss. 5(1A),(3),(6), 74(1)-(2),(5), 119(3)-(5): 2026 territorial scope and explicit valuation-list band
#guard (councilTaxCharges26 { (default : CanonGlobal) with year := 2026, assets := [{ kind := .home, value := 200000, region := "Northern Ireland" }] }).length == 0
#guard (councilTaxCharges26 { (default : CanonGlobal) with year := 2026, assets := [{ kind := .home, value := 200000, region := "N09000003" }] }).length == 0
#guard (councilTaxCharges26 { (default : CanonGlobal) with year := 2026, assets := [{ kind := .home, value := 200000, region := "Wales" }] }).length == 0
#guard (councilTaxCharges26 { (default : CanonGlobal) with year := 2026, assets := [{ kind := .home, value := 200000, region := "Scotland" }] }).length == 0
#guard (councilTaxCharges26 { (default : CanonGlobal) with year := 2026, assets := [{ kind := .home, value := 88000, region := "E09000001" }] }).length == 1
#guard (councilTaxCharges26 { (default : CanonGlobal) with year := 2026, assets := [{ kind := .home, value := 58000, region := "Scotland:City of Edinburgh" }] }).length == 1
#guard councilTax26ByBand 450000 (parseBandIdx "D") "E09000001" == 1329

end UkGlobal.Y2026.Property
