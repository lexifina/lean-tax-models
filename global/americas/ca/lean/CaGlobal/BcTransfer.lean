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


/-- 2026 ordinary registered freehold transaction with complete supplied facts.
PTTA2/3/3.01/2.01-2.03 and Reg74/88 17.02, official current consolidations
and 4th-edition legislative-change table read by ownca.
Source identities/conditions
This route prices only a full interest, no exemption or subdivision assessment.
Pre16April2026 classification wording and relief profiles remain unpriced.
The date boundary marks read coverage, not a statutory tax exemption. -/
def enabled26 (g : CanonGlobal) : Bool :=
  let p := (arrField g.raw "purchases").getD 0 Json.null
  enabled { g with year := 2025 } && g.year == 2026
    && intField p "bcInterestTransferredBp" 0 == BP
    && ["bcRelatedPrincipalEligibleShareBp", "bcFirstHomeEligibleShareBp", "bcNewHomeEligibleShareBp"].all
      (fun k => intField p k (-1) == 0)
    && intField p "bcSubdivisionAssessedTaxableValue" (-1) < 0
    && !boolField g.raw "bcCorrectingTransaction"
    && !boolField g.raw "bcLeaseTransaction"
    && !boolField g.raw "bcProposedStrataLot"

def family26 : Family :=
  { family with run := fun args g previous =>
      if !enabled26 g then [] else
      (family.run args { g with year := 2025 } previous).map (fun ch =>
        { ch with statute := "Property Transfer Tax Act2(1),3(1),3.01,2.01-2.03;Reg74/88 17.02;2026 ordinary full-interest freehold, no relief/subdivision; current classification from16April2026; supplied registration facts; wholeCAD presentation" }) }

def select26 (dm : DatedModel) (g : CanonGlobal) (readDate : Bool) : DatedModel :=
  let priced := readDate && enabled26 { g with year := 2026 }
  let notice := if priced then
      "4400 British Columbia: complete supplied2026 ordinary full-interest/no-relief registration facts; current classification; other valuation, relief, aggregation and recovery decisions outside this interface"
    else "4400 British Columbia: declared2026 transfer outside read ordinary full-interest/no-relief profile or pre16April classification; unpriced (incomplete)"
  { dm with years := dm.years.map (fun m =>
      if m.year != "2026" then m else
      let fs := if priced then (m.families.filter (fun f =>
          f.name != "4400 Ontario land transfer tax" && f.name != "4400 Toronto Municipal Land Transfer Tax")) ++ [family26]
        else m.families
      { m with
        families := fs
        unsupported := fun args entity => (m.unsupported args entity) ++ [notice] }) }

/-- PTTA2(1),3: registration and the statutory fair-market-value basis must be
established before a supplied BC acquisition can be priced. This predicate
identifies a household acquisition for an uncomputed diagnostic; it does not
establish liability or an exemption. Both2025/2026 selectors use it.
Held official source/date/hash: Y26D/sources/ca_bc_registration_diagnostic_read.json. -/
def declaredBcAcquisition (g : CanonGlobal) : Bool :=
  g.entity == .household &&
    g.purchases.any (fun p => p.region == "BC" && p.kind.isRealEstate)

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
    else if w.year == 2025 && w.eventYear == 2025 && declaredBcAcquisition g then
      { dm with base := { dm.base with
          unsupported := fun args entity => (dm.base.unsupported args entity) ++
            ["4400 British Columbia: declared2025 acquisition has incomplete registration, fair-market-value, ownership, classification or relief facts, or is outside the stated transaction profile; unpriced (incomplete)"] } }
    else if w.year == 2026 && w.eventYear == 2026 &&
        (boolField g.raw "bcTransferCompleteFacts" || declaredBcAcquisition g) then
      select26 dm g (decide (dateKey "2026-04-16" <= dateKey w.date))
    else dm
end CaGlobal.BcTransfer
