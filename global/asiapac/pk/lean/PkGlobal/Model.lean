import PkGlobal.Pit
import PkGlobal.GiftReceipts
import PkGlobal.Corporate
import PkGlobal.Capital
import PkGlobal.Social
import PkGlobal.Property
import PkGlobal.Transfers
import PkGlobal.Consumption
import PkGlobal.Other
import PkGlobal.K4Attr1

/-! # Pakistan: kernel-2.0 model (generated from the family files present:
Corporate, Capital, Social, Property, Transfers, Consumption, Other) -/

namespace PkGlobal
open TaxKernel TaxKernel.Global

def model : GlobalModel :=
  { base with
    route := GiftReceipts.route,  -- ITO s.39(1)(la), both TY2026/TY2027; Global.Transfer receipt contract.
    families := Corporate.families ++ Capital.families ++ Social.families ++ Property.families ++ Transfers.families ++ Consumption.families ++ Other.families ++ [PkGlobal.K4Attr1.family25],
    absent := Corporate.absent ++ Capital.absent ++ Social.absent ++ Property.absent ++ Transfers.absent ++ Consumption.absent ++ Other.absent,
    notes := Corporate.notes ++ Capital.notes ++ Social.notes ++ Property.notes ++ Transfers.notes ++ Consumption.notes ++ Other.notes,
    unsupported := fun args g => GiftReceipts.notes g ++ Corporate.unsupported args g ++ Capital.unsupported args g ++ Social.unsupported args g ++ Property.unsupported args g ++ Transfers.unsupported args g ++ Consumption.unsupported args g ++ Other.unsupported args g ++ PkGlobal.K4Attr1.notes25 g }

/-- ITO39(1)(la): flat households without raw receipt records retain the ordinary PIT result.
Valid received-gift records follow the declared receipt route, so are outside this identity. -/
theorem model_pit (args : List String) (c : Canon)
    (noTransfers : (TaxKernel.arrField c.raw "transfers").isEmpty = true) :
    (model.computeGlobal args (CanonGlobal.ofCanon c)).pit = (PkTax.country.computeWith args c).toJson := by
  change (PkTax.country.computeWith args (GiftReceipts.route (CanonGlobal.ofCanon c))).toJson = _
  simp [GiftReceipts.route, CanonGlobal.ofCanon, noTransfers]

end PkGlobal
