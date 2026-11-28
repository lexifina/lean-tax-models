import AtGlobal.Pit
import AtGlobal.Consumption
import AtGlobal.Corporate
import AtGlobal.Capital
import AtGlobal.Social
import AtGlobal.Property
import AtGlobal.Wealth
import AtGlobal.Other
import AtGlobal.Cover

/-! # Austria: kernel-2.0 model (generated from the family files present:
Consumption, Corporate, Capital, Social, Property, Wealth, Other) -/

namespace AtGlobal
open TaxKernel TaxKernel.Global

/-- AlVG Art. I § 1 Abs. 2 lit. e: do not apply the dated birthday fact to
conflicting global and household years. A 1.x household keeps its route. -/
def avBirthdayRoute (g : CanonGlobal) : Canon :=
  if g.raw.compress == g.household.raw.compress then g.household else
  if Social.avAge63YearOk g then
    if g.entity == .household && HouseholdConcepts.pensionSplitYearOk g then g.household else
    let household := g.household
    let adults := arrField household.raw "adults"
    let hasFund := fun adult => boolField adult "atCombinedSocialCeilingConfirmed" &&
      boolField adult "atPensionAdditionalDomesticFundConfirmed"
    if !adults.any hasFund then household else
      { household with raw := household.raw.setObjVal! "adults" (Lean.Json.arr (adults.map fun adult =>
        if hasFund adult then adult.setObjVal! "atPensionAdditionalDomesticFundConfirmed" (Lean.Json.bool false) else adult)) }
  else
  let h := g.household
  let adults := (arrField h.raw "adults").map fun a =>
    let a := if boolField a "atAvAge63BirthdayConfirmed" then a.setObjVal! "atAvAge63BirthdayConfirmed" (Lean.Json.bool false) else a
    if boolField a "atCombinedSocialCeilingConfirmed" then a.setObjVal! "atCombinedSocialCeilingConfirmed" (Lean.Json.bool false) else a
  { h with raw := h.raw.setObjVal! "adults" (Lean.Json.arr adults) }

def pensionDeferralRoute (g : CanonGlobal) : Canon :=
  let household := avBirthdayRoute g
  if g.raw.compress == g.household.raw.compress || Social.pensionDeferralYearOk g then household else
  -- ASVG § 51 Abs. 7: apply the same qualifying-period check to the employee's share and PIT.
  let adults := arrField household.raw "adults"
  if !adults.any (fun adult => boolField adult "atPensionDeferralFullYear") then household else
    { household with raw := household.raw.setObjVal! "adults" (Lean.Json.arr (adults.map fun adult =>
      if boolField adult "atPensionDeferralFullYear" then adult.setObjVal! "atPensionDeferralFullYear" (Lean.Json.bool false) else adult)) }

def rentalLossRoute (g : CanonGlobal) : Canon :=
  let household := pensionDeferralRoute g
  if g.raw.compress == g.household.raw.compress || !boolField household.raw "atRentalCurrentLossOffsetConfirmed" ||
      HouseholdConcepts.rentalLossRouteOk g then household else
    { household with raw := household.raw.setObjVal! "atRentalCurrentLossOffsetConfirmed" (Lean.Json.bool false) }

def model0 : GlobalModel :=
  { base with
    route := rentalLossRoute,
    families := base.families ++ Consumption.families ++ Corporate.families ++ Capital.families ++ Social.families ++ Property.families ++ Wealth.families ++ Other.families,
    absent := base.absent ++ Consumption.absent ++ Corporate.absent ++ Capital.absent ++ Social.absent ++ Property.absent ++ Wealth.absent ++ Other.absent,
    notes := base.notes ++ Consumption.notes ++ Corporate.notes ++ Capital.notes ++ Social.notes ++ Property.notes ++ Wealth.notes ++ Other.notes,
    unsupported := fun args g => base.unsupported args g ++ Consumption.unsupported args g ++ Corporate.unsupported args g ++ Capital.unsupported args g ++ Social.unsupported args g ++ Property.unsupported args g ++ Wealth.unsupported args g ++ Other.unsupported args g }

/-- The released 2025 model with the optional inputs of `AtGlobal.Cover` (absent: unchanged). -/
def model : GlobalModel := Cover.wrapModel 2025 model0

/-- Every 1.x output unchanged (kernel theorem `conservative_pit`). -/
theorem model_pit (args : List String) (c : Canon) :
    (model0.computeGlobal args (CanonGlobal.ofCanon c)).pit = (AtTax.country.computeWith args c).toJson :=
  conservative_pit model0 AtTax.country (fun _ _ => rfl)
    (fun c => by simp [model0, rentalLossRoute, pensionDeferralRoute, avBirthdayRoute, CanonGlobal.ofCanon]) args c

end AtGlobal
