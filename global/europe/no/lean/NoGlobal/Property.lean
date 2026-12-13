import NoGlobal.Place
import NoGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# NO property taxes

* 4400 Dokumentavgift: ordinary title registration and verified statutory inherited shares in 2025 and 2026.
* 4100 Oslo municipal property tax: verified single nonbusiness dwellings and ordinary nonresidential assessments in 2025 and 2026.
-/

namespace NoGlobal.Property
open TaxKernel TaxKernel.Global
open Lean

def dokRoundedBase (price : Int) : Int :=
  if price > 0 then price / 1000 * 1000 else price

def dokDuty (price roundedBase : Int) : Int :=
  if price > 0 then max 250 (roundedBase * 250 / 10000 / 10 * 10) else 0

private def dokTitleKind (kind : AssetKind) : Bool :=
  ([.home, .realEstate, .land] : List AssetKind).contains kind

private def dokInheritedShareValue (g : CanonGlobal) (purchase : Purchase) (index : Nat) : Int :=
  let rawPurchase := (TaxKernel.K.«purchases».arr g.raw)[index]?.getD .null
  let inheritance := rawPurchase.getObjValD TaxKernel.K.«noInheritedTitleRegistration».name
  let exempt := TaxKernel.K.«verifiedExemptShareValue».int inheritance
  if g.entity == .household && dokTitleKind purchase.kind &&
      TaxKernel.K.«verifiedStatutoryShareOnEstateDistribution».bool inheritance &&
      exempt > 0 && exempt <= purchase.price then exempt else 0

def dokCharges (g : CanonGlobal) : List Charge :=
  (g.purchases.zipIdx.filter fun (purchase, _) => dokTitleKind purchase.kind).map fun (purchase, index) =>
      let exempt := dokInheritedShareValue g purchase index
      let taxable := purchase.price - exempt
      let inheritedStatute := if exempt > 0 then
        "; Stortingets vedtak om dokumentavgift 2025 nr. 146 og 2026 nr. 242 § 2 f: «ideell arveandel etter loven i den enkelte eiendom ved overtagelse av fast eiendom på skifte eller fra uskiftet bo»."
        else ""
      charge .transactions "Dokumentavgift" purchase.price (fun base => dokRoundedBase (base - exempt)) (dokDuty taxable)
        (event := s!"purchase {index + 1}")
        (statute := "Stortingets vedtak om dokumentavgift 2025 nr. 146 § 1: «2,5 pst. av avgiftsgrunnlaget, men minst kr 250»; FOR-1975-12-16-1 § 2-3: «Avgiftsgrunnlag avrundes nedover til nærmeste kr. 1.000»; «Avgiftsbeløp avrundes nedover til nærmeste kr. 10»." ++ inheritedStatute)

private def osloPropertyInputs (g : CanonGlobal) : List (Asset × Json) :=
  g.assets.zip (TaxKernel.K.«assets».arr g.raw).toList

private inductive OsloPropertyClass where
  | residential | multiResidential (dwellingBases : List Int) | ordinaryNonResidential

private def osloPropertyAssessment (entity : EntityKind) (asset : Asset) (raw : Json) :
    Option (Int × OsloPropertyClass) := do
  let assessment := raw.getObjValD TaxKernel.K.«noOsloPropertyTax».name
  let residential := TaxKernel.K.«verifiedWholeNonBusinessDwelling».bool assessment
  let multipleDwellings := TaxKernel.K.«verifiedWholeNonBusinessMultiDwelling».bool assessment
  let nonResidential := TaxKernel.K.«verifiedWholeOrdinaryNonResidentialProperty».bool assessment
  let basis ← (assessment.getObjValAs? Int "baseAfterReduction").toOption
  if NoGlobal.NoPlace.ofText asset.region != NoGlobal.NoPlace.oslo || basis < 0 then none
  else if multipleDwellings then
    if residential || nonResidential || entity != .household || asset.kind != .home then none else
    let dwellingBases ← (assessment.getObjValAs? (List Int) "dwellingBasesAfterReduction").toOption
    if dwellingBases.length >= 2 && dwellingBases.all (fun unitBasis => decide (unitBasis > 0)) &&
        isum dwellingBases == basis then some (basis, .multiResidential dwellingBases) else none
  else if residential && !nonResidential && entity == .household && asset.kind == .home then
    some (basis, .residential)
  else if nonResidential && !residential && (asset.kind == .realEstate || asset.kind == .land) then
    some (basis, .ordinaryNonResidential)
  else none

private def osloPropertyDue (rate : Int) (relieved : Int) : Int :=
  let rounded := relieved * rate / 100000
  if rounded < 300 then 0 else rounded

private def osloOrdinaryPropertyRate : Int := 370

def osloUnexpensedBusinessPropertyTax (g : CanonGlobal) : Int :=
  if g.entity != .company || !(g.year == 2025 || g.year == 2026) then 0 else
  isum ((osloPropertyInputs g).filterMap fun (asset, raw) => do
    let (basis, .ordinaryNonResidential) ← osloPropertyAssessment g.entity asset raw | none
    let assessment := raw.getObjValD TaxKernel.K.«noOsloPropertyTax».name
    let amount ← (assessment.getObjValAs? Int "unexpensedBusinessTax").toOption
    if TaxKernel.K.«verifiedUnexpensedBusinessTax».bool assessment && amount > 0 &&
        amount == osloPropertyDue osloOrdinaryPropertyRate basis then some amount else none)

private def osloPropertyFamily (allowance rate : Int) (residentialStatute generalStatute : String) : Family :=
  { name := "4100 Eiendomsskatt (Oslo)", covers := [.propertyRecurrent],
    run := fun _ g _ =>
      (osloPropertyInputs g).zipIdx.filterMap fun ((asset, raw), index) => do
        let (basis, propertyClass) ← osloPropertyAssessment g.entity asset raw
        let (deduction, propertyRate, statute) := match propertyClass with
          | .residential => (allowance, rate, residentialStatute)
          | .multiResidential dwellingBases =>
            (isum (dwellingBases.map (min allowance)), rate,
              residentialStatute ++ " § 4: utnyttet bunnfradrag begrenses til eiendomsskattegrunnlaget for hver boenhet.")
          | .ordinaryNonResidential => (0, osloOrdinaryPropertyRate, generalStatute)
        pure (charge .propertyRecurrent "Eiendomsskatt (Oslo)" basis (fun value => pos (value - deduction))
          (osloPropertyDue propertyRate) (event := s!"asset {index + 1}") (level := .local) (statute := statute)) }

private def osloPropertyFloor : String :=
  " Eigedomsskattelova § 14: «rundast av nedover til næraste heile krone»; «mindre enn kr. 300, skal det ikkje skrivast ut skatt»."

private def osloGeneralStatute (authority : String) : String :=
  authority ++ " §§ 1–4: «Alminnelig skattesats settes til 3,7 promille»; bunnfradrag for «selvstendige boenheter … som ikke benyttes i næringsvirksomhet»." ++ osloPropertyFloor

def osloProperty25 : Family := osloPropertyFamily 4700000 235
  ("Oslo bystyre 11.12.2024, sak 119 punkt 2, forskrift for eiendomsskatt 2025 §§ 1–4: «2,35 promille»; «et bunnfradrag på inntil kr 4 700 000»." ++ osloPropertyFloor)
  (osloGeneralStatute "Oslo bystyre 11.12.2024, sak 119 punkt 2, forskrift for eiendomsskatt 2025")

def osloProperty26 : Family := osloPropertyFamily 4900000 170
  ("Oslo kommune FOR-2025-12-11-2903 §§ 1–4: «1,7 promille»; «et bunnfradrag på inntil kr 4 900 000»." ++ osloPropertyFloor)
  (osloGeneralStatute "Oslo kommune FOR-2025-12-11-2903")

def families : List Family :=
  [{ name := "4400 Dokumentavgift", covers := [.transactions],
     run := fun _ g _ => dokCharges g }, osloProperty25]

def absent : List Absent :=
  []

def notes : List String := ["NO 4400 Dokumentavgift: annual Storting decisions § 1, dokumentavgiftsloven § 7 and FOR-1975-12-16-1 § 2-3 (ordinary taxable title registration)."]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if (osloPropertyInputs g).any (fun (asset, raw) => asset.kind.isRealEstate &&
      (osloPropertyAssessment g.entity asset raw).isNone) then
      ["4100: no verified supported municipal assessment for one or more real estate inputs."] else [])
  ++ (if g.purchases.zipIdx.any (fun (purchase, index) => dokInheritedShareValue g purchase index > 0) then
      ["4400: price represents the verified market value of the acquired rights, including any declared statutory inherited share; other special cases are not separated."]
      else if !g.purchases.isEmpty then ["4400: price represents the verified positive taxable market value of the rights acquired on an ordinary taxable title registration; exemptions and special cases are not separated."] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard dokDuty 200000 (dokRoundedBase 200000) == 5000
#guard dokDuty 2000000 (dokRoundedBase 2000000) == 50000
#guard (dokCharges { (default : CanonGlobal) with purchases := [{ kind := .vehicle, price := 100000 }] }).isEmpty

end NoGlobal.Property
