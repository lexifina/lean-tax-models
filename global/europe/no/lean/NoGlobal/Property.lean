import NoGlobal.Pit

/-!
# NO property taxes

* 4400 Dokumentavgift: ordinary taxable registration of title to real estate in 2025 and 2026.
* 4100 Recurrent municipal property tax: not modelled.
-/

namespace NoGlobal.Property
open TaxKernel TaxKernel.Global

def dokRoundedBase (price : Int) : Int :=
  if price > 0 then price / 1000 * 1000 else price

def dokDuty (price roundedBase : Int) : Int :=
  if price > 0 then max 250 (roundedBase * 250 / 10000 / 10 * 10) else 0

def dokCharges (purchases : List Purchase) : List Charge :=
  (purchases.zipIdx.filter fun (purchase, _) =>
    ([.home, .realEstate, .land] : List AssetKind).contains purchase.kind).map fun (purchase, index) =>
      charge .transactions "Dokumentavgift" purchase.price dokRoundedBase (dokDuty purchase.price)
        (event := s!"purchase {index + 1}")
        (statute := "Stortingets vedtak om dokumentavgift 2025 nr. 146 § 1: «2,5 pst. av avgiftsgrunnlaget, men minst kr 250»; FOR-1975-12-16-1 § 2-3: «Avgiftsgrunnlag avrundes nedover til nærmeste kr. 1.000»; «Avgiftsbeløp avrundes nedover til nærmeste kr. 10».")

def families : List Family :=
  [{ name := "4400 Dokumentavgift", covers := [.transactions],
     run := fun _ g _ => dokCharges g.purchases }]

def absent : List Absent :=
  []

def notes : List String := ["NO 4400 Dokumentavgift: annual Storting decisions § 1, dokumentavgiftsloven § 7 and FOR-1975-12-16-1 § 2-3 (ordinary taxable title registration)."]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if !g.purchases.isEmpty || g.assets.any (·.kind.isRealEstate) then ["4100 Recurrent property tax: not modelled (incomplete: not read)"] else [])
  ++ (if !g.purchases.isEmpty then ["4400: price represents the verified positive taxable market value of the rights acquired on an ordinary taxable title registration; exemptions and special cases are not separated."] else [])

#guard dokDuty 200000 (dokRoundedBase 200000) == 5000
#guard dokDuty 2000000 (dokRoundedBase 2000000) == 50000
#guard (dokCharges [{ kind := .vehicle, price := 100000 }]).isEmpty

end NoGlobal.Property
