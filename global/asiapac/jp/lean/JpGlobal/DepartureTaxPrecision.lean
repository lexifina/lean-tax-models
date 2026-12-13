import JpGlobal.CxxConcepts
import TaxKernel.Keys
import JpGlobal.FamilyIds
import JpGlobal.ChargeIds

/-!
National departure-tax rate precision, 2025 and 2026.
Official provisions and original hashes: cover/SG1/JP_PRECISION_EVIDENCE.json.
租税特別措置法37-10(1),37-11(1): 「百分の十五」; 復興財源確保法13:
「基準所得税額に百分の二・一の税率を乗じて」. Keep15% ×1.021 exact.
The generated CXX eligibility and supplied gain are retained. This is a line
amount before return-level netting, credits and final assessment rounding.
-/
namespace JpGlobal.DepartureTaxPrecision
open TaxKernel TaxKernel.Global

def correct (c : Charge) : Charge :=
  -- L057 (reviewer D16): the departure-tax charge by its typed id; its one maker gives it the event "departure <date>", so
  -- the former test of the event prefix is implied (#guards in Main.lean)
  if c.isId JpGlobal.ChargeIds.DepartureTax then
    let amount := divR .down (pos c.base * 15315) 100000
    { c with
      gross := amount
      due := amount - c.credit
      statute := c.statute ++ "; 租税特別措置法37-10(1),37-11(1); 復興財源確保法13: 15% ×1.021 =15.315%; line amount before return-level operations" }
  else c

def wrapFamily (f : Family) : Family :=
  if f.id == some JpGlobal.FamilyIds.crossBorderAndTimeConceptsCxx then
    { f with run := fun a g p => (f.run a g p).map correct }
  else f

def wrap (m : GlobalModel) : GlobalModel :=
  { m with
    families := m.families.map wrapFamily
    unsupported := fun a g => m.unsupported a g ++
      (if !g.companyOnly && (CxxConcepts.adultsJ g).any (fun j =>
          ((CxxConcepts.optStr j [TaxKernel.K.«departureDate».name]).getD "").length == 10) then
        ["Departure taxation: prescribed residence history under Income Tax Act60-2(5), valuation timing, excluded asset rights, loss baskets, deductions, deferral and final return rounding are not fully modelled; yearsResident counts tax years since arrival."]
       else []) }

def dated (d : DatedModel) : DatedModel :=
  { d with base := wrap d.base, years := d.years.map wrap }
end JpGlobal.DepartureTaxPrecision
