import MkGlobal.Wealth
import TaxKernel.Global2

/-!
# MK 2025 and 2026: unpriced recurrent property and real-estate transfer taxes

Property Taxes Act arts. 3–9 and 19–25; City of Skopje Act arts. 24, 26–28. Neither a national range nor an
undifferentiated Skopje label supplies the required City/municipality rate or establishes liability.
-/

namespace MkGlobal.Property
open TaxKernel TaxKernel.Global

def families : List Family := []

def absent : List Absent :=
  []

def notes : List String := []

private def hasTypedTransfer (g : CanonGlobal) : Bool :=
  match readTransfers g.raw with
  | .list records => !records.isEmpty
  | .bad _ => true
  | .absent => false

private def hasTypedHolding (g : CanonGlobal) : Bool :=
  readPropOwner g.raw != .absent || (!hasTypedTransfer g &&
    (readPropUse g.raw != .absent || PropNum.all.any (fun field => readPropNum g.raw field != .absent)))

def unsupported (_args : List String) (g : CanonGlobal) : List String :=
  (if hasTypedTransfer g || g.purchases.any (·.kind.isRealEstate) || g.disposals.any (·.kind.isRealEstate) then
    ["4400 Real-estate transfer tax: not computed (Property Taxes Act arts. 19–25; applicable local rate, liability and exemptions not established)"] else [])
  ++ (if hasTypedHolding g || g.assets.any (·.kind.isRealEstate) then
    ["4100 Recurrent property tax: not computed (Property Taxes Act arts. 3–9; applicable local rate and assessed ownership/use not established)"] else [])

def dated (model : DatedModel) : DatedModel :=
  { model with years := model.years.map fun yearModel =>
    { yearModel with unsupported := fun args g =>
      yearModel.unsupported args g ++ unsupported args g ++ Wealth.unsupported args g } }

end MkGlobal.Property
