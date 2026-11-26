import TaxKernel.Global2

/- British Columbia 2025, ordinary stated freehold transaction facts.
Property Transfer Tax Act RSBC1996 c378 ss1/2/3/3.01; general1/2/3% and
residential2% above3M. Additional taxable foreign/trustee share20% under
ss2.02/2.03 and Reg74/88 s17.02. First home ss4/5/6: eligible first500k,
835k qualifying threshold and25k taper. New housing ss12.01/12.02/12.03:
1.1M threshold and50k taper, eligible improvement/0.5ha value proportion.
Related principal residence ss14(3)(b),15: complete stated eligibility and
eligible0.5ha/improvements; valuation Reg74/88 ss16/17.
https://www.bclaws.ca/civix/document/id/complete/statreg/96378_01
https://www.bclaws.ca/civix/document/id/complete/statreg/74_88
2025 continuity: official4th-edition legislative changes,2024 thresholds;
2026 changes to classification excluded by statedClass1 facts, Reg16 PIT
pre2026 classification wording read. Eligibility/classification/valuation,
related six-month aggregations, leases, corporate exemptions and later
refund/recovery decisions are supplied or outside this interface. A stated
subdivision taxable assessment can be priced under s3(3.2); partition facts
and percentage rounding are not determined. Whole-CAD rounding is output
presentation, not a verified statutory fractional-money rule.
-/
namespace CaGlobal.BcTransfer
open Lean TaxKernel TaxKernel.Global

def enabled (g : CanonGlobal) : Bool :=
  g.year == 2025 && g.entity == .household && g.purchases.length == 1 &&
    g.assets.isEmpty && g.transfers.isEmpty &&
    boolField g.raw "bcTransferCompleteFacts" &&
    boolField g.raw "bcNoOtherTransfersWithinSixMonths" &&
    boolField g.raw "bcResidentialClass1Confirmed" &&
    boolField g.raw "bcNoOtherReliefs" &&
    g.purchases.all (fun p => p.region == "BC" && p.kind.isRealEstate && 0 <= p.price) &&
    (let p := (arrField g.raw "purchases").getD 0 Json.null
     let shares := ["bcInterestTransferredBp","bcForeignTaxableShareBp",
       "bcRelatedPrincipalEligibleShareBp","bcFirstHomeEligibleShareBp","bcNewHomeEligibleShareBp"]
     shares.all (fun k => 0 <= intField p k (-1) && intField p k (-1) <= BP) &&
       0 < intField p "bcInterestTransferredBp" 0 &&
       0 <= intField p "bcResidentialMarketValue" (-1) &&
       intField p "bcResidentialMarketValue" 0 <= (g.purchases.getD 0 { kind := .home, price := 0 }).price &&
       (intField p "bcForeignTaxableShareBp" 0 == 0 ||
         (boolField p "bcSpecifiedAreaQualified" && boolField p "bcForeignExemptionNotClaimed")) &&
       (intField p "bcRelatedPrincipalEligibleShareBp" 0 +
         intField p "bcFirstHomeEligibleShareBp" 0 + intField p "bcNewHomeEligibleShareBp" 0 == 0 ||
        (boolField p "bcExemptionConditionsConfirmed" &&
          0 < intField p "bcAreaHundredthsHectare" 0)) &&
       (intField p "bcFirstHomeEligibleShareBp" 0 == 0 || intField p "bcNewHomeEligibleShareBp" 0 == 0) &&
       (intField p "bcRelatedPrincipalEligibleShareBp" 0 == 0 ||
         (intField p "bcFirstHomeEligibleShareBp" 0 == 0 && intField p "bcNewHomeEligibleShareBp" 0 == 0)) &&
       (intField p "bcAreaHundredthsHectare" 0 <= 50 ||
         (0 <= intField p "bcResidentialImprovements" (-1) && 0 <= intField p "bcLandValue" (-1) &&
           intField p "bcResidentialImprovements" 0 + intField p "bcLandValue" 0 <= (g.purchases.getD 0 { kind := .home, price := 0 }).price)) &&
       (intField p "bcSubdivisionAssessedTaxableValue" (-1) < 0 ||
         boolField p "bcSubdivisionConditionsConfirmed"))

def generalTicks (v : Int) : Int :=
  let b := pos v
  min b 200000 * 100 + min (pos (b-200000)) 1800000 * 200 + pos (b-2000000) * 300

def taper (v threshold width relief : Int) : Int :=
  if v <= threshold then relief else divR .down (relief * pos (threshold+width-v)) width

def amount (p : Json) (full : Int) : Int :=
  let share := intField p "bcInterestTransferredBp" BP
  let assessed := intField p "bcSubdivisionAssessedTaxableValue" (-1)
  let v := if assessed >= 0 then assessed else divR .down (full * share) BP
  let residential := if full == 0 then 0 else divR .down (intField p "bcResidentialMarketValue" 0 * v) full
  let general := generalTicks v + pos (residential-3000000) * 200
  let foreign := divR .down (residential * intField p "bcForeignTaxableShareBp" 0 * 2000) BP
  let area := intField p "bcAreaHundredthsHectare" 0
  let improvements := intField p "bcResidentialImprovements" 0
  let land := intField p "bcLandValue" 0
  let eligibleValue := if area <= 50 then full else min full
    (improvements + divR .down (land * 50) area)
  let transferredEligible := divR .down (eligibleValue * share) BP
  let adjusted := pos (v-transferredEligible)
  let relatedRelief := divR .down
    ((general - generalTicks adjusted - pos (residential-transferredEligible-3000000)*200) *
      intField p "bcRelatedPrincipalEligibleShareBp" 0) BP
  let firstRelief := taper full 835000 25000
    (divR .down (generalTicks (min eligibleValue 500000) * intField p "bcFirstHomeEligibleShareBp" 0 * share) (BP*BP))
  let newRelief := taper full 1100000 50000
    (if full == 0 then 0 else divR .down
      (general * eligibleValue * intField p "bcNewHomeEligibleShareBp" 0) (full*BP))
  divR .halfUp (pos (general-relatedRelief-firstRelief-newRelief) + foreign) BP

def family : Family :=
  { name := "4400 British Columbia stated property transfer", covers := [.transactions],
    run := fun _ g _ => if enabled g then
      [charge .transactions "Property transfer tax (British Columbia)"
        (g.purchases.getD 0 { kind := .home, price := 0 }).price id
        (amount ((arrField g.raw "purchases").getD 0 Json.null))
        (event := "purchase 1") (level := .state)
        (statute := "Property Transfer Tax Act ss2/3/3.01/2.02/2.03/4-6/12.01-12.03/14-15; Reg74/88 ss16/17/17.02; complete supplied2025 facts, wholeCADpresentation")]
      else [] }

def select (dm : DatedModel) (lawDate : Option String) (line : String) : DatedModel :=
  match Json.parse line >>= parseGlobal with
  | .error _ => dm
  | .ok g =>
    let w := lineWhen lawDate g
    if w.year == 2025 && w.eventYear == 2025 && enabled { g with year := 2025 } then
      { dm with base := { dm.base with
          families := (dm.base.families.filter fun f =>
            f.name != "4400 Ontario land transfer tax" && f.name != "4400 Toronto Municipal Land Transfer Tax") ++ [family],
          unsupported := fun args entity =>
            (dm.base.unsupported args entity).filter (fun n => !("Ontario LTT:".isPrefixOf n)) ++
              ["4400 British Columbia: explicit stated2025 property/classification/eligibility facts; valuation, six-month aggregation, leases and other relief/recovery decisions outside this interface"] } }
    else dm
end CaGlobal.BcTransfer
