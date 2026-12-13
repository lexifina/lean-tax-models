import SzGlobal.MF
import SzGlobal.LossScope
import TaxKernel.Keys

namespace SzGlobal.RentalSource
open Lean TaxKernel TaxKernel.Global

def outsideDomesticRent (income : Income) : Bool :=
  income.kind == .rent && income.foreign && income.amount != 0

def hasOutsideDomesticRent (entity : CanonGlobal) : Bool :=
  entity.entity == .household && entity.incomes.any outsideDomesticRent

def forDomesticRoute (entity : CanonGlobal) : CanonGlobal :=
  if hasOutsideDomesticRent entity then
    { entity with incomes := entity.incomes.filter fun income => !outsideDomesticRent income }
  else entity

def notes (entity : CanonGlobal) : List String :=
  if hasOutsideDomesticRent entity then
    ["1100 Eswatini foreign-source rental records outside the domestic rent route; source-deeming and business apportionment not modelled"]
  else []

def scope (year : GlobalModel) : GlobalModel :=
  { year with
    route := fun entity => year.route (forDomesticRoute entity)
    unsupported := fun args entity => year.unsupported args entity ++ notes entity }

def dated (model : DatedModel) : DatedModel :=
  { model with base := scope model.base, years := model.years.map scope }

private def domesticRentRecord (income : Income) : Bool :=
  income.kind == .rent && !income.foreign && income.amount != 0

private def withRecipients (model : GlobalModel) (entity : CanonGlobal) : HouseholdLine :=
  if entity.entity != .household || !(entity.incomes.any domesticRentRecord) then model.route entity
  else
    let shared := model.route { entity with incomes := entity.incomes.filter fun income => !domesticRentRecord income }
    let ordinary := SzGlobal.LossScope.currentTaxBase {
      shared with rentalIncome := 0, raw := shared.raw.setObjVal! TaxKernel.K.«rentalIncome».name (toJson (0 : Int)) }
    shared.adults.zipIdx.foldl (fun household (_, index) =>
      let legacy := if shared.adults.length == 1 then shared.rentalIncome
                    else if index == 0 then half1 shared.rentalIncome else half2 shared.rentalIncome
      let records := entity.incomes.filter fun income => domesticRentRecord income && income.person == index
      let net := pos (legacy + isum (records.map (·.amount)))
      if net == 0 then household else SzGlobal.MF.addSE household index net) ordinary

private def unmatchedNotes (entity : CanonGlobal) : List String :=
  if entity.entity == .household && entity.incomes.any (fun income =>
      domesticRentRecord income && entity.household.adults.length <= income.person) then
    ["1100 Separate rental records with no matching household adult are not modelled (grade C)"]
  else []

private def withRecipientRouting (year : GlobalModel) : GlobalModel :=
  { year with
    route := withRecipients year
    unsupported := fun args entity => year.unsupported args entity ++ unmatchedNotes entity }

def recipientDated (model : DatedModel) : DatedModel :=
  { model with base := withRecipientRouting model.base, years := model.years.map withRecipientRouting }

end SzGlobal.RentalSource
