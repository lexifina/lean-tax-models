import NaGlobal.CompanyPeriod
import NaGlobal.DividendSource
import NaGlobal.RoyaltySource
import NaGlobal.ServiceFees
import NaGlobal.InterestCapacity
import NaGlobal.FamilyIds

namespace NaGlobal.AssessedLoss
open TaxKernel TaxKernel.Global

def maximumOffset (income : Int) : Int :=
  max 1000000 (80 * pos income / 100)

def family (original : Family) : Family :=
  if (original.id != some NaGlobal.FamilyIds.fam1200NormalTaxOnCompanies) then original else
  { original with run := fun args input previous => Id.run do
      let unchanged := fun _ : Unit => original.run args input previous
      if input.entity != .company || input.company.lossesForward ≤ 0 then return unchanged ()
      if (NaGlobal.citSec.outsideOf input).isSome then return unchanged ()
      let some (rule, _) := NaGlobal.citSec.pick input | return unchanged ()
      let income := rule.regime.beforeLosses input.company
      let limit := maximumOffset income
      if min income input.company.lossesForward ≤ limit then return unchanged ()
      let adjusted := { input with company := { input.company with lossesForward := limit } }
      return (original.run args adjusted previous).map fun line =>
        if line.oecd == .cit && line.tax == rule.regime.name && line.bearer == .entity then
          { line with statute := line.statute ++ "; Income Tax Act 24 of 1981 s. 21(1)(a), as amended by Act 4 of 2024 s. 3: assessed loss set off up to the greater of N$1 million or 80% of taxable income before ss. 21 and 36" }
        else line }

def model (original : GlobalModel) : GlobalModel :=
  { original with families := original.families.map fun item => InterestCapacity.family (ServiceFees.family (RoyaltySource.family (DividendSource.family (CompanyPeriod.family (family item)))))
                  unsupported := fun args input => original.unsupported args input ++ CompanyPeriod.notes input ++ DividendSource.notes input ++ RoyaltySource.notes input ++ ServiceFees.notes input ++ InterestCapacity.notes input }

def dated (models : DatedModel) : DatedModel :=
  { base := model models.base, years := models.years.map fun entry =>
      if (toString entry.year) == "2026" then model entry else entry }

end NaGlobal.AssessedLoss
