import MhGlobal.Pit
import MhGlobal.Corporate
import MhGlobal.Capital
import MhGlobal.Social
import MhGlobal.Consumption
import MhGlobal.Other
import MhGlobal.G2Vat2
import MhGlobal.G2Company5
import MhGlobal.G2Excise3
import MhGlobal.LandLease
import MhGlobal.HealthFund
import MhGlobal.SoleTrade
import MhGlobal.ServiceFees
import MhGlobal.PersonalTrade

/-! # Marshall Islands: kernel-2.0 model (generated from the family files present:
Corporate, Capital, Social, Consumption, Other) -/

namespace MhGlobal
open TaxKernel TaxKernel.Global

def model : GlobalModel :=
  { base with
    families := ServiceFees.families25 ++ Capital.families ++ Social.families ++ Consumption.families ++ Other.families ++ [MhGlobal.G2Vat2.family25] ++ [MhGlobal.G2Company5.family25] ++ [MhGlobal.G2Excise3.family25] ++ [MhGlobal.LandLease.family25] ++ [MhGlobal.HealthFund.family25] ++ [MhGlobal.SoleTrade.family25] ++ [MhGlobal.PersonalTrade.family25],
    absent := Corporate.absent ++ Capital.absent ++ Social.absent ++ Consumption.absent ++ Other.absent,
    notes := Corporate.notes ++ Capital.notes ++ Social.notes ++ Consumption.notes ++ Other.notes,
    unsupported := fun args g => Corporate.unsupported args g ++ Capital.unsupported args g ++ Social.unsupported args g ++ Consumption.unsupported args g ++ Other.unsupported args g ++ MhGlobal.G2Vat2.notes25 g ++ MhGlobal.G2Company5.notes25 g ++ MhGlobal.G2Excise3.notes25 g ++ MhGlobal.LandLease.notes25 g ++ MhGlobal.SoleTrade.wageHealthNotes g ++ MhGlobal.SoleTrade.notes25 g ++ ServiceFees.notes false g ++ MhGlobal.PersonalTrade.notes25 g }

/-- Every 1.x output unchanged (kernel theorem `conservative_pit`). -/
theorem model_pit (args : List String) (c : Canon) :
    (model.computeGlobal args (CanonGlobal.ofCanon c)).pit = (MhTax.country.computeWith args c).toJson :=
  conservative_pit model MhTax.country (fun _ _ => rfl) (fun _ => rfl) args c

end MhGlobal
