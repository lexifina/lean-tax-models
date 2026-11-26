import TaxKernel.Global2
import R4Common

/-! # ZA 2025: Property (P3-P7; generated from specs/pkgs/za.json)

Transfer duty on the acquisition of property (marginal bands from 1 April 2025) (Transfer Duty Act 40 of 1949 s. 2 (1) as amended by the 2025 rates; SARS 'Transfer Duty' rates page (fetched 2026-11-21)): SARS, 2026 year (from 1 April 2025): 0 % to R1 210 000; 3 % on the part from R1 210 000 to R1 663 800; R13 614 + 6 % above R1 663 800 to R2 329 300; R53 544 + 8 % above R2 329 300 to R2 994 800; R106 784 + 11 % above R2 994 800 to R13 310 000; R1 241 456 + 13 % above R13 310 000. -/

namespace ZaGlobal
open TaxKernel TaxKernel.Global

def transferDuty : Family :=
  R4.transferBandFamily "Transfer duty on the acquisition of property (marginal bands from 1 April 2025)" [.home, .realEstate, .land] [(1210000, 0), (1663800, 300), (2329300, 600), (2994800, 800), (13310000, 1100)] 1300 true 0 "Transfer Duty Act 40 of 1949 s. 2 (1) as amended by the 2025 rates; SARS 'Transfer Duty' rates page (fetched 2026-11-21)"

def transferDutyT : CanonGlobal := { id := "h", household := { id := "h" }, purchases := [{ kind := .home, price := 1500000 }, { kind := .home, price := 3000000 }, { kind := .home, price := 20000000 }] }
#guard ((transferDuty.run [] transferDutyT []).map (·.due)) == [8700, 107356, 2111156]

/-- Rates for the City of Cape Town reference municipality, for its 2025/26 fiscal year.
The City publishes rate-in-the-rand amounts on the 2022 General Valuation Roll. -/
def capeTownOrdinaryResidential : PropertyLevy :=
  { tax := "Cape Town municipal property rates (ordinary residential)"
    base := .assessedValue
    exempt := 15000
    rate := { bands := [{ rateNum := 7159 }], rateDen := 1000000 }
    conds := [.zone ["Cape Town"], .use [.residential], .above .marketValue 50000, .ownerOccupied false]
    defaultZone := some "Cape Town"
    statute := "Municipal Property Rates Act 6 of 2004 ch. 2 s. 3 (City tariff item 1.1); City of Cape Town Rates Policy 2025/26 §§ 7, 9; 2025/26 Budget Annexure 6, Finance - Valuations - Property Rates items 1.2 and 1.20; https://www.capetown.gov.za/media/fegdssel/budget2526_ann05_ratespolicy.pdf ; https://www.capetown.gov.za/media/ba4lok5r/budget2526_ann6_29-finance-valuations-property_rates.pdf (R0.007159 per rand, R15,000 residential non-rateable amount)" }

/-- A primary-residence proxy uses `ownerOccupied`; the published R435,000 reduction stacks with the R15,000 non-rateable amount. -/
def capeTownPrimaryResidential : PropertyLevy :=
  { tax := "Cape Town municipal property rates (eligible primary residence)"
    base := .assessedValue
    exempt := 450000
    rate := { bands := [{ rateNum := 7159 }], rateDen := 1000000 }
    conds := [.zone ["Cape Town"], .use [.residential], .above .marketValue 50000,
      .ownerOccupied true, .atMost .marketValue 7000000]
    defaultZone := some "Cape Town"
    statute := "Municipal Property Rates Act 6 of 2004 ch. 2 s. 3; City of Cape Town Rates Policy 2025/26 § 9; 2025/26 Budget Annexure 6, Finance - Valuations - Property Rates items 1.2 and 1.20; https://www.capetown.gov.za/media/fegdssel/budget2526_ann05_ratespolicy.pdf ; https://www.capetown.gov.za/media/ba4lok5r/budget2526_ann6_29-finance-valuations-property_rates.pdf (additional R435,000 reduction for residential primary place of residence below R7,000,001)" }

def capeTownHighValuePrimaryResidential : PropertyLevy :=
  { tax := "Cape Town municipal property rates (primary residence above reduction threshold)"
    base := .assessedValue
    exempt := 15000
    rate := { bands := [{ rateNum := 7159 }], rateDen := 1000000 }
    conds := [.zone ["Cape Town"], .use [.residential], .above .marketValue 50000,
      .ownerOccupied true, .above .marketValue 7000000]
    defaultZone := some "Cape Town"
    statute := "Municipal Property Rates Act 6 of 2004 ch. 2 s. 3; City of Cape Town Rates Policy 2025/26 § 9; 2025/26 Budget Annexure 6 item 1.20; https://www.capetown.gov.za/media/fegdssel/budget2526_ann05_ratespolicy.pdf ; https://www.capetown.gov.za/media/ba4lok5r/budget2526_ann6_29-finance-valuations-property_rates.pdf" }

def capeTownCommercialIndustrial : PropertyLevy :=
  { tax := "Cape Town municipal property rates (business, commercial and industrial)"
    base := .assessedValue
    rate := { bands := [{ rateNum := 16824 }], rateDen := 1000000 }
    conds := [.zone ["Cape Town"], .use [.commercial, .industrial], .above .marketValue 50000]
    defaultZone := some "Cape Town"
    statute := "Municipal Property Rates Act 6 of 2004 ch. 2 s. 3; City of Cape Town Rates Policy 2025/26 § 7; 2025/26 Budget Annexure 6 items 1.8 and 1.11; https://www.capetown.gov.za/media/fegdssel/budget2526_ann05_ratespolicy.pdf ; https://www.capetown.gov.za/media/ba4lok5r/budget2526_ann6_29-finance-valuations-property_rates.pdf (R0.016824 per rand)" }

def capeTownVacantLand : PropertyLevy :=
  { tax := "Cape Town municipal property rates (vacant land)"
    base := .assessedValue
    rate := { bands := [{ rateNum := 14318 }], rateDen := 1000000 }
    conds := [.zone ["Cape Town"], .use [.vacant], .above .marketValue 50000]
    defaultZone := some "Cape Town"
    statute := "Municipal Property Rates Act 6 of 2004 ch. 2 s. 3; City of Cape Town Rates Policy 2025/26 § 7; 2025/26 Budget Annexure 6 item 1.22; https://www.capetown.gov.za/media/fegdssel/budget2526_ann05_ratespolicy.pdf ; https://www.capetown.gov.za/media/ba4lok5r/budget2526_ann6_29-finance-valuations-property_rates.pdf (R0.014318 per rand)" }

def capeTownAgricultural : PropertyLevy :=
  { tax := "Cape Town municipal property rates (agricultural)"
    base := .assessedValue
    rate := { bands := [{ rateNum := 1432 }], rateDen := 1000000 }
    conds := [.zone ["Cape Town"], .use [.agricultural], .above .marketValue 50000]
    defaultZone := some "Cape Town"
    statute := "Municipal Property Rates Act 6 of 2004 ch. 2 s. 3; City of Cape Town Rates Policy 2025/26 § 7; 2025/26 Budget Annexure 6 item 1.5; https://www.capetown.gov.za/media/fegdssel/budget2526_ann05_ratespolicy.pdf ; https://www.capetown.gov.za/media/ba4lok5r/budget2526_ann6_29-finance-valuations-property_rates.pdf (R0.001432 per rand)" }

def capeTownRateLevies : List PropertyLevy :=
  [capeTownOrdinaryResidential, capeTownPrimaryResidential, capeTownHighValuePrimaryResidential,
   capeTownCommercialIndustrial, capeTownVacantLand, capeTownAgricultural]

def capeTownPropertyFamily : Family :=
  propertyLevyFamily "Cape Town municipal property rates (2025/26 reference schedule)" capeTownRateLevies

def propertyNotes (g : CanonGlobal) : List String :=
  match propObj? g.raw with
  | none => []
  | some _ =>
      let zoneNotes := match readPropZone g.raw with
        | .text zone => if zone == "Cape Town" then [] else
            ["4100 property tax: ZA municipal property rates are represented only for the City of Cape Town; zone " ++ zone ++ " is not modelled"]
        | .bad _ => ["4100 property tax: property.zone is not valid text; Cape Town municipality rates were not computed"]
        | _ => []
      let smallValueNotes := match readPropNum g.raw .marketValue with
        | .num value => if value ≤ 50000 then
            ["4100 property tax: the Rates Policy §7 small-value exemption is applied; its service-charge, special-rating-area and other exceptions are not represented"]
          else []
        | _ => []
      propertyLevyNotes capeTownRateLevies [] g ++ zoneNotes ++ smallValueNotes

end ZaGlobal
