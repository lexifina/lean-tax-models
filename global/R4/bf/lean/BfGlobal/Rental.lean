import BfGlobal.Capital
import BfTax.Basic

/-! # Burkina Faso: IRF exemption on cumulative gross rent, 2025 and 2026

CGI art. 122 4): "Les loyers dont le cumul par bailleur n'excède pas vingt mille (20.000)
francs CFA par mois." Read in DGI CGI 2024 and CGI 2026, unchanged by LF/LFR 2025.
URLs, version dates, hashes and scope: global/owners/BF/RENTAL_REVIEW.md.

The existing global rent input represents twelve equal monthly rents for one landlord.
Sum the gross household rent and additional domestic rent items before the exemption, then retain the existing
per-lease art. 125-126 calculation above the limit. The household calculation tests each
allocated monthly amount. Corporate rent is already outside the IRF family (art. 122 1)).
This country wrapper leaves the generated Capital module and shared generator unchanged.
-/

namespace BfGlobal
open TaxKernel TaxKernel.Global

/-- Ordinary monthly IRF before the gross-rent exemption; same monthly allocation as BfTax. -/
def ordinaryHouseholdRent (rent : Int) : Int :=
  sumInts (BfTax.months.map fun m =>
    let r := BfTax.monthOf (pos rent) m
    divR .down (BfTax.irfMonthly.ticks (r - r * BfTax.rentAbat / BP)) BP)

def exemptRentalFamily (f : Family) : Family :=
  { f with run := fun args g prev =>
      let extraGross := sumInts ((g.incomes.filter (fun x => x.kind == .rent && !x.foreign)).map
        (fun x => pos x.amount))
      let annualGross := pos g.household.rentalIncome + extraGross
      let charges := f.run args g prev
      if annualGross ≤ 12 * BfTax.rentMonthlyExemption then
        charges.map fun c =>
          { c with relieved := 0, gross := 0, credit := 0, due := 0,
                   statute := c.statute ++ "; CGI art. 122 4): cumulative gross rent at most 20,000 CFA per month exempt (2025/2026); owners/BF/RENTAL_REVIEW.md" }
      else
        let correction := ordinaryHouseholdRent g.household.rentalIncome - BfTax.irfYear g.household.rentalIncome
        if g.entity == .company || decide (extraGross ≤ 0) || decide (correction ≤ 0) then charges else
        charges ++ [flatCharge .pit "Impôt sur les revenus fonciers" correction
          (eventTag := some .householdRent) (base := pos g.household.rentalIncome)
          (statute := "CGI arts. 122(4), 125-126: cumulative gross rent per landlord exceeds 20,000 CFA/month; ordinary IRF on household rent (2025/2026); owners/BF/RENTAL_REVIEW.md")] }

def withRentalExemption (m : GlobalModel) : GlobalModel :=
  { m with families := m.families.map fun f =>
      if f.isFamily irf then exemptRentalFamily f else f }

end BfGlobal
