import VnGlobal.Model
import VnGlobal.CxxConcepts
import VnGlobal.Y2026.Model
import VnGlobal.CxeConcepts
import VnGlobal.HouseholdConcepts
import VnGlobal.MF
import VnGlobal.OwnerRent26
import VnGlobal.OwnerCit26
import VnGlobal.UiRegion
-- statutory corrections (cover/MF): VnGlobal.MF.dated wraps VnGlobal.dated; concept layers go above it
-- concept layers (MF3, 2026-11-25): each applied once, above the MF layer: (VnGlobal.HouseholdConcepts.dated (VnGlobal.CxxConcepts.wrap (VnGlobal.CxeConcepts.wrapD VnGlobal.MF.dated))); the company concepts rebuild the company record before MF's corrections apply to it, and the household concept rules re-run the model with MF's corrections; build further layers on this expression

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain VnGlobal.model args
/- Country-specific coverage notes for facts that cannot be assessed from the supplied inputs. -/
def coverageNotes (m : TaxKernel.Global.GlobalModel) : TaxKernel.Global.GlobalModel :=
  { m with unsupported := fun args g => m.unsupported args g ++
      -- Law27/2008 (08/VBHN2022) art6(1); Law66/2025 (111/VBHN2026) art6(1)(a):
      -- "giá do ... sản xuất ... nhập khẩu bán ra". The existing consumer-price
      -- estimate does not supply that statutory producer/importer price.
      (if (g.year == 2025 || g.year == 2026) && g.entity != .company &&
          ((g.raw.getObjValAs? (Array Lean.Json) "consumption").toOption.getD #[]).any
            (fun s => (s.getObjValAs? String "good").toOption.getD "" == "petrol") then
        ["5121: when petrol SCT applies, retail purchase value is a proxy for the producer/importer price net of VAT, environmental tax and SCT; actual producer/importer price and distribution margins are not supplied. Environmental protection tax is a separate quantity charge"]
       else []) ++
      -- Canonical profit/gain fields do not identify gross transaction receipts.
      -- 103/VBHN-VPQH2025 art10(2): "Doanh thu là toàn bộ tiền ... cung ứng dịch vụ";
      -- art13(1): securities use "giá chuyển nhượng từng lần". Existing 2025/2026
      -- PIT unsupported notes already leave these generic fields unpriced.
      (if (g.year == 2025 || g.year == 2026) && g.entity != .company &&
          (VnGlobal.HouseholdConcepts.arr g.household.raw "adults").any (fun a =>
            VnGlobal.HouseholdConcepts.num a "selfEmployment" != 0 &&
            (VnGlobal.HouseholdConcepts.vnSeparateRevenue a).getD 0 <= 0) then
        ["1100 incomplete: selfEmployment does not identify separate business gross receipts; confirm whether businessRevenue includes those receipts and supply actual or assessed revenue and the applicable activity and cost facts"]
       else []) ++
      (if (g.year == 2025 || g.year == 2026) && g.entity != .company &&
          g.household.capitalGains != 0 then
        ["1100 incomplete: capitalGains alone does not identify a securities or real-estate transfer price; supply a classified disposal with proceeds and identify whether the generic gain describes that same disposal"]
       else []) ++
      (if g.entity != .company && g.disposals.any (fun d => d.kind == .business) then
        ["1100 incomplete: household business disposals require business-sale income, asset classification and relief rules not computed by this model"]
       else []) ++
      (if (g.year == 2025 || g.year == 2026) && g.entity != .company &&
          !g.transfers.isEmpty && !VnGlobal.Capital.acquisitionScope25 g &&
          !VnGlobal.Capital.giftCashKnown g then
        ["1100 incomplete: inheritance or gift needs a taxable registered asset class, recipient, statutory value and exemption facts; amount not computed"]
       else []) ++
      (if g.entity == .company && g.company.payroll > 0 && g.company.employees > 0 &&
          (g.year == 2025 || g.year == 2026) then
        let region : Nat := (g.raw.getObjValAs? Nat "vnEmployerRegion").toOption.getD 0
        if region < 1 || region > 4 then
          ["2200 incomplete: employer contribution assessment requires a final workplace wage region I-IV; amount not computed"]
        else
          match (g.raw.getObjValAs? Bool "vnEmployerOrdinaryInsured").toOption with
          | some true =>
              if VnGlobal.Y2026.confirmedDisabledCohortOutsideProfile26 g then
                ["2200 incomplete: certified disabled new-hire cohort requires a valid count, worker-level wage and hire-month facts; annual employer amount not computed"]
              else []
          | some false => ["2200 incomplete: company workforce is outside the confirmed ordinary full-year insured profile; amount not computed"]
          | none =>
              if VnGlobal.Y2026.confirmedDisabledCohortOutsideProfile26 g then
                ["2200 incomplete: certified disabled new-hire cohort requires a valid count, worker-level wage and hire-month facts; annual employer amount not computed"]
              else ["2200 incomplete: employer contribution amount is conditional on ordinary full-year compulsory-insured workforce eligibility, not separately confirmed"]
       else []) ++
      (if g.year == 2026 && !(VnGlobal.Property.landTaxAssets g).isEmpty &&
          !VnGlobal.Property.flatLandProfile g then
        ["4100 incomplete: non-agricultural land assessment requires one parcel, a land-only statutory base from the named province or municipality, a confirmed flat use or quota class, and relief status; amount not computed"]
       else []) ++
      (if g.year == 2026 && VnGlobal.Y2026.metalProductActive26 g &&
          !VnGlobal.Y2026.metalProductReady26 g then
        ["5111 incomplete: metal-product basket needs one domestic nonnegative line and a valid 2026 date if supplied; amount not computed"]
       else []) ++
      (if g.year == 2025 && VnGlobal.Consumption.vnNonlifeOrdinaryActive g &&
          !VnGlobal.Consumption.vnBasketReady g then
        ["5111 incomplete: ordinary nonlife insurance basket needs declared non-exempt class, domestic supply, valid 2025 date and supported itemization; amount not computed"]
       else []) ++
      (if g.year == 2026 && VnGlobal.Y2026.nonlifeOrdinaryActive26 g &&
          !VnGlobal.Y2026.nonlifeOrdinaryReady26 g then
        ["5111 incomplete: ordinary nonlife insurance basket needs one domestic nonnegative line and a valid 2026 date if supplied; amount not computed"]
       else []) ++
      (if g.year == 2025 && VnGlobal.Consumption.vnTextbookActive g &&
          !VnGlobal.Consumption.vnBasketReady g then
        ["5111 incomplete: declared textbook basket needs domestic publishing or distribution, valid 2025 date and supported itemization; amount not computed"]
       else []) ++
      (if g.year == 2026 && VnGlobal.Y2026.textbookActive26 g &&
          !VnGlobal.Y2026.textbookReady26 g then
        ["5111 incomplete: declared textbook basket needs one domestic nonnegative line and a valid 2026 date if supplied; amount not computed"]
       else []) ++
      (if g.year == 2025 && VnGlobal.Consumption.vnBottledWaterActive g &&
          !VnGlobal.Consumption.vnBasketReady g then
        ["5111 incomplete: declared bottled-water basket needs one eligible domestic nonnegative line, a valid 2025 date and supported itemization; amount not computed"]
       else []) ++
      (if g.year == 2026 && VnGlobal.Y2026.bottledWaterActive26 g &&
          !VnGlobal.Y2026.bottledWaterReady26 g then
        ["5111 incomplete: declared bottled-water basket needs one eligible domestic nonnegative line and a valid 2026 date if supplied; amount not computed"]
       else []) ++
      (if g.year == 2025 && VnGlobal.Y2026.publicTransitActive26 g &&
          !VnGlobal.Consumption.vnBasketReady g then
        ["5111 incomplete: 2025 public-passenger-service basket needs mode of transport and supported itemization; the first-half law names bus and tram but not inland waterway; amount not computed"]
       else []) ++
      (if g.year == 2026 && VnGlobal.Y2026.publicTransitActive26 g &&
          !VnGlobal.Y2026.publicTransitReady26 g then
        ["5111 incomplete: declared public-passenger-service basket needs one domestic nonnegative line and a valid 2026 date if supplied; amount not computed"]
       else []) ++
      (if g.year == 2025 && VnGlobal.Consumption.vnFarmerOwnProductionActive g &&
          !VnGlobal.Consumption.vnBasketReady g then
        ["5111 incomplete: declared own-produced unprocessed product basket needs one domestic nonnegative line, a valid 2025 date and supported itemization; amount not computed"]
       else []) ++
      (if g.year == 2026 && VnGlobal.Y2026.farmerOwnProductionActive26 g &&
          !VnGlobal.Y2026.farmerOwnProductionReady26 g then
        ["5111 incomplete: declared own-produced unprocessed product basket needs one domestic nonnegative line and a valid 2026 date if supplied; amount not computed"]
       else []) ++
      (if g.year == 2025 && VnGlobal.Consumption.vnNewspaperActive g &&
          !VnGlobal.Consumption.vnBasketReady g then
        ["5111 incomplete: declared newspaper basket needs one domestic nonnegative line, a valid 2025 date and supported itemization; amount not computed"]
       else []) ++
      (if g.year == 2026 && VnGlobal.Y2026.newspaperActive26 g &&
          !VnGlobal.Y2026.newspaperReady26 g then
        ["5111 incomplete: declared newspaper basket needs one domestic nonnegative line and a valid 2026 date if supplied; amount not computed"]
       else []) }

def datedCoverageNotes (d : TaxKernel.Global.DatedModel) : TaxKernel.Global.DatedModel :=
  { d with base := coverageNotes d.base, years := d.years.map coverageNotes }

def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain (VnGlobal.UiRegion.dated (datedCoverageNotes (VnGlobal.HouseholdConcepts.dated (VnGlobal.CxxConcepts.wrap (VnGlobal.CxeConcepts.wrapD VnGlobal.OwnerCit26.dated))))) args
