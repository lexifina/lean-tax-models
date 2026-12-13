import MrGlobal.Capital
import TaxKernel.Global2
import MrGlobal.FamilyIds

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

/-- 2026-11-30: CGI 2023 arts. 119, 121, 126: IRCM 10 % on interest of claims and deposits; the typed `incomes` record
is charged by `MrGlobal.ircmInt`, the household `interest` scalar was charged nothing. The same 10 % on the scalar (domestic
ordinary deposit interest; art. 122 exemptions such as savings-bank passbooks are not inputs here). -/
def scalarInterest : Family :=
  { name := "1100 IRCM, interest on claims and deposits (household amount)", covers := [],
    run := fun _ g _ =>
      if g.entity != .household || g.year != 2026 || g.household.interest ≤ 0 then [] else
      [charge .pit MrGlobal.ircmInt.name (pos g.household.interest) id (fun amount => amount / 10) (event := "household interest")
        (statute := "CGI 2023 arts. 119, 121, 126: IRCM 10 % on interest of claims and deposits (household amount)")] }

def withRent (m : GlobalModel) : GlobalModel :=
  let existing := m.families.map fun family =>
    if family.isFamily MrGlobal.irf || family.id == some MrGlobal.FamilyIds.statutoryCorrectionsHouseholdHeads then
      { family with run := fun args g prior =>
          let charges := family.run args g prior
          if singleLandlord g then charges.filter (·.tax != taxName) else charges }
    else family
  { m with families := existing ++ [annualRent, scalarInterest], unsupported := fun args g =>
      m.unsupported args g ++
        (if g.entity == .household && !singleLandlord g && 0 < domesticRents g then
          ["CGI art. 102: annual rent relief requires the beneficiary's full income and attributable rents; joint or foreign rental inputs are not resolved."]
        else []) }

def withDatedRent (m : DatedModel) : DatedModel :=
  { m with base := withRent m.base, years := m.years.map withRent }

end MrGlobal.Rent
