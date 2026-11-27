import NoGlobal.Pit

/-!
# NO property taxes

* 4400 Dokumentavgift: ordinary taxable registration of title to real estate in 2025 and 2026.
* 4100 Oslo municipal property tax: verified single nonbusiness dwelling assessments in 2025 and 2026.
-/

namespace NoGlobal.Property
open TaxKernel TaxKernel.Global
open Lean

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

private def osloPropertyInputs (g : CanonGlobal) : List (Asset × Json) :=
  g.assets.zip (arrField g.raw "assets").toList

private def osloPropertyBase (asset : Asset) (raw : Json) : Option Int := do
  let assessment := raw.getObjValD "noOsloPropertyTax"
  if asset.kind != .home || asset.region != "Oslo" ||
      !boolField assessment "verifiedWholeNonBusinessDwelling" then none else
  let basis ← (assessment.getObjValAs? Int "baseAfterReduction").toOption
  if basis < 0 then none else some basis

private def osloPropertyDue (rate : Int) (relieved : Int) : Int :=
  let rounded := relieved * rate / 100000
  if rounded < 300 then 0 else rounded

private def osloPropertyFamily (allowance rate : Int) (statute : String) : Family :=
  { name := "4100 Eiendomsskatt (Oslo)", covers := [.propertyRecurrent],
    run := fun _ g _ =>
      if g.entity != .household then [] else
      (osloPropertyInputs g).zipIdx.filterMap fun ((asset, raw), index) => do
        let basis ← osloPropertyBase asset raw
        pure (charge .propertyRecurrent "Eiendomsskatt (Oslo)" basis (fun value => pos (value - allowance))
          (osloPropertyDue rate) (event := s!"asset {index + 1}") (level := .local) (statute := statute)) }

private def osloPropertyFloor : String :=
  " Eigedomsskattelova § 14: «rundast av nedover til næraste heile krone»; «mindre enn kr. 300, skal det ikkje skrivast ut skatt»."

def osloResidential25 : Family := osloPropertyFamily 4700000 235
  ("Oslo bystyre 11.12.2024, sak 119 punkt 2, forskrift for eiendomsskatt 2025 §§ 1–4: «2,35 promille»; «et bunnfradrag på inntil kr 4 700 000»." ++ osloPropertyFloor)

def osloResidential26 : Family := osloPropertyFamily 4900000 170
  ("Oslo kommune FOR-2025-12-11-2903 §§ 1–4: «1,7 promille»; «et bunnfradrag på inntil kr 4 900 000»." ++ osloPropertyFloor)

def families : List Family :=
  [{ name := "4400 Dokumentavgift", covers := [.transactions],
     run := fun _ g _ => dokCharges g.purchases }, osloResidential25]

def absent : List Absent :=
  []

def notes : List String := ["NO 4400 Dokumentavgift: annual Storting decisions § 1, dokumentavgiftsloven § 7 and FOR-1975-12-16-1 § 2-3 (ordinary taxable title registration)."]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if (osloPropertyInputs g).any (fun (asset, raw) => asset.kind.isRealEstate &&
      (g.entity != .household || (osloPropertyBase asset raw).isNone)) then
      ["4100: no verified supported municipal assessment for one or more real estate inputs."] else [])
  ++ (if !g.purchases.isEmpty then ["4400: price represents the verified positive taxable market value of the rights acquired on an ordinary taxable title registration; exemptions and special cases are not separated."] else [])

#guard dokDuty 200000 (dokRoundedBase 200000) == 5000
#guard dokDuty 2000000 (dokRoundedBase 2000000) == 50000
#guard (dokCharges [{ kind := .vehicle, price := 100000 }]).isEmpty

end NoGlobal.Property
