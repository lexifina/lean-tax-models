import VnGlobal.Place
import VnGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# Viet Nam 2025: non-agricultural land use tax and the registration fee (4100, 4400)
(B.) Luật thuế SDĐPNN 48/2010 art. 7: 0.03 % of the land value within the quota (0.07 %, 0.15 % above); Nghị định 10/2022/ND-CP
art. 8: registration fee on houses and land 0.5 % of the value.
-/

namespace VnGlobal.Property
open TaxKernel TaxKernel.Global

/-- Official consolidated Law 05/VBHN-VPQH (16 September 2024), arts. 2, 4,
6(1),(3), 7(1),(3)-(5), 9-11: taxable land, not building market value.
https://congbaocdn.chinhphu.vn/CongBaoCP/VanBan/2024/9/42914/52138-1-20241145-114605-vbhn-vpqh.pdf
A positive single-parcel flat profile declares the land-only base as area times
that province or municipality's official per-square-metre land price, the
applicable within-quota or flat use class, the taxpayer and no relief. -/
def landTaxAssets (g : CanonGlobal) : List Asset :=
  g.assets.filter (fun a => [.land, .home, .realEstate].contains a.kind)

def flatLandProfile (g : CanonGlobal) : Bool :=
  match landTaxAssets g with
  | [a] => (g.year == 2025 || g.year == 2026) && a.assessed > 0 &&
      VnGlobal.VnPlace.ofText a.region != VnGlobal.VnPlace.unstated && TaxKernel.K.«vnLandTaxFlatProfileConfirmed».bool g.raw
  | _ => false

def prop0 : PropertyTax :=
  { name := "Thuế sử dụng đất phi nông nghiệp (0.03 %)", sched := Schedule.flat 3,
    ratioNum := 1, ratioDen := 1, exempt := 0,
    kinds := [.land, .home, .realEstate] }

-- provenance: property (well-formedness of the parameter record)
theorem prop0_valid : TaxKernel.Global.PropertyTax.wf prop0 = true := by decide

def fam0 : Family :=
  { name := "4100 recurrent taxes on immovable property", covers := [.propertyRecurrent],
    run := fun _ g _ =>
      if flatLandProfile g then
        prop0.charges (landTaxAssets g) "05/VBHN-VPQH (2024) arts. 2, 4, 6, 7, 9-11: confirmed single-parcel land base and flat class" (level := .local)
      else [] }

def duty0 : TransferDuty :=
  { name := "Lệ phí trước bạ (0.5 %)", sched := Schedule.flat 50, higherOfAssessed := true, kinds := [.home, .realEstate, .land] }

-- provenance: property (well-formedness of the parameter record)
theorem duty0_valid : TaxKernel.Global.TransferDuty.wf duty0 = true := by decide

def fam1 : Family :=
  { name := "4400 transfer duties on property", covers := [.transactions],
    run := fun _ g _ => 
      duty0.charges g.purchases "Nghị định 10/2022/ND-CP art. 8" (level := .central) }

def families : List Family := [fam0, fam1]

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  if (g.year == 2025 || g.year == 2026) && !(landTaxAssets g).isEmpty &&
      !flatLandProfile g then
    ["4100 grade C: non-agricultural land assessment requires one parcel, a land-only statutory base from the named province or municipality, a confirmed flat use or quota class, and relief status; amount not computed"]
  else []

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard duty0.amount { kind := .home, price := 1000000000 } == 5000000

end VnGlobal.Property
