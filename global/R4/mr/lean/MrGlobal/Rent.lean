import MrGlobal.Capital
import TaxKernel.Global2

namespace MrGlobal.Rent
open TaxKernel TaxKernel.Global

def taxName : String := "Impôt sur les revenus fonciers (10 % of rents due)"

def domesticRents (g : CanonGlobal) : Int :=
  pos g.household.rentalIncome + sumInts (g.incomes.filterMap fun income =>
    if income.kind == .rent && !income.foreign then some (pos income.amount) else none)

def singleLandlord (g : CanonGlobal) : Bool :=
  g.entity == .household && g.household.adults.length == 1 &&
    !g.incomes.any (fun income => income.kind == .rent && income.amount != 0 && (income.foreign || income.person != 0))

def hasOtherIncome (g : CanonGlobal) : Bool :=
  let household := g.household
  household.adults.any (fun adult => adult.wages != 0 || adult.selfEmployment != 0 || adult.pension != 0) ||
    household.interest != 0 || household.dividends != 0 || household.capitalGains != 0 ||
    g.incomes.any (fun income => income.kind != .rent && income.amount != 0) ||
    g.disposals.any (fun disposal => decide (0 < disposal.gain))

def annualRent : Family :=
  { name := "1100 Impôt sur les revenus fonciers, total des loyers échus", covers := [],
    run := fun _ g _ =>
      let base := domesticRents g
      if !singleLandlord g || base ≤ 0 then [] else
        let relieved := if base ≤ 6000 && !hasOtherIncome g then 0 else toMultiple .down 10 base
        [charge .pit taxName base (fun _ => relieved) (fun amount => amount / 10) (event := "annual rents")
          (statute := "CGI arts. 99, 101, 102: « montant total des loyers échus », « exclusifs de tout autre revenu […] inférieurs ou égaux à six mille (6.000) Ouguiya », « dizaine d’Ouguiya inférieure »; art. 105: « fixé à 10 % »")] }

def withRent (m : GlobalModel) : GlobalModel :=
  let existing := m.families.map fun family =>
    if family.name == MrGlobal.irf.name || family.name == "statutory corrections (household heads)" then
      { family with run := fun args g prior =>
          let charges := family.run args g prior
          if singleLandlord g then charges.filter (·.tax != taxName) else charges }
    else family
  { m with families := existing ++ [annualRent], unsupported := fun args g =>
      m.unsupported args g ++
        (if g.entity == .household && !singleLandlord g && 0 < domesticRents g then
          ["CGI art. 102: annual rent relief requires the beneficiary's full income and attributable rents; joint or foreign rental inputs are not resolved."]
        else []) }

def withDatedRent (m : DatedModel) : DatedModel :=
  { m with base := withRent m.base, years := m.years.map withRent }

end MrGlobal.Rent
