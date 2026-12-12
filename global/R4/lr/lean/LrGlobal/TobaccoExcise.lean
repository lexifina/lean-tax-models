import LrGlobal.Consumption
import TaxKernel.Keys
import TaxKernel.KeyRead

namespace LrGlobal.TobaccoExcise
open Lean TaxKernel TaxKernel.Global

inductive Kind where
  | unmanufactured | otherRolled | otherManufactured | inhalationOrNicotine
  deriving BEq

def Kind.supported : List Kind :=
  [.unmanufactured, .otherRolled, .otherManufactured, .inhalationOrNicotine]

def Kind.heading : Kind → String
  | .unmanufactured => "2401"
  | .otherRolled => "2402.90"
  | .otherManufactured => "2403"
  | .inhalationOrNicotine => "2404"

def Kind.label : Kind → String
  | .unmanufactured => "Unmanufactured tobacco"
  | .otherRolled => "Other products of HS 2402"
  | .otherManufactured => "Other manufactured tobacco"
  | .inhalationOrNicotine => "Products for inhalation or nicotine intake"

def Kind.ofHeading (hs : String) : Option Kind :=
  Kind.supported.find? fun kind => hsCovers kind.heading hs

structure Assessment where
  quantity : Int
  centsPerUnit : Int
  statute : String

def dateField (line : Json) (fallback : String) : String :=
  match line.getObjVal? TaxKernel.K.«date».name with
  | .error _ | .ok .null => fallback
  | .ok (.str value) => if value.isEmpty then fallback else value
  | .ok _ => ""

def currentRates (year : Nat) (facts : CanonGlobal) (line : Json) (heading : String) : Except String Bool := do
  let date := dateField line (dateField facts.raw (eventDate facts))
  let some (dateYear, month, _) := isoYmd? date | throw s!"HS {heading} event date is unreadable"
  if dateYear != year then throw s!"HS {heading} event date is outside the {year} key"
  if year == 2026 && month == 4 then
    throw s!"HS {heading} April 2026 commencement: statutory liability and LRA implementation dates differ"
  return year == 2026 && decide (month ≥ 5)

def assess (year : Nat) (facts : CanonGlobal) (line : Json) (kind : Kind) : Except String (Option Assessment) := do
  if TaxKernel.K.«exciseExempt».bool line then return none
  let good := TaxKernel.K.«good».str line
  let product := TaxKernel.K.«exciseGood».str line
  if !["", "other", "tobaccoOther"].contains good ||
      (!["", "tobaccoOther"].contains product && !(kind == .unmanufactured && product == "unmanufacturedTobacco")) then
    throw s!"HS {kind.heading} and excise category conflict"
  if TaxKernel.K.«exciseTravellerPersonalUse».bool line then
    throw "traveller treatment requires a whole-import assessment"
  let byStick := kind == .otherRolled
  let quantity := intField line (if byStick then "quantity" else "massG") (-1)
  if kind == .unmanufactured then
    if quantity < 0 then throw "HS 2401 mass missing or unreadable (massG)"
    if quantity == 0 then return none
  let current ← currentRates year facts line kind.heading
  if !current then
    if kind == .unmanufactured then
      return some ⟨quantity, 40, "Liberia Revenue Code Schedule 1: HS 2401, US$0.40/kilogram"⟩
    if kind == .inhalationOrNicotine then
      throw "HS 2404: excise treatment under the preceding schedule is not established"
    throw s!"HS {kind.heading}: the 80% ad valorem duty requires the full assessment base under section 1110(b) or (c)"
  if quantity < 0 then
    let measure := if byStick then "stick count missing or unreadable (quantity)" else "mass missing or unreadable (massG)"
    throw s!"HS {kind.heading} {measure}"
  if quantity == 0 then return none
  let (cents, rate) := match kind with
    | .otherRolled => (25, "US$0.25/stick")
    | .inhalationOrNicotine => (1500, "US$15.00/kg")
    | _ => (2500, "US$25.00/kg")
  let statute := s!"Tax Amendment Act of December 2025, Schedule 1 and Part 3: HS {kind.heading}, {rate} (May 2026 onwards; April unresolved)"
  return some ⟨quantity, cents, statute⟩

def assessments (year : Nat) (facts : CanonGlobal) : List (Kind × Except String (Option Assessment)) :=
  (TaxKernel.K.«consumption».arr facts.raw).toList.filterMap fun line => do
    let hs := (hsNormalize (CustomsX.ofJson line).hsRaw).getD ""
    let kind ← Kind.ofHeading hs
    return (kind, assess year facts line kind)

def charges (year : Nat) (facts : CanonGlobal) : List Charge :=
  match fxFor facts "USD" none with
  | none => []
  | some rate => (assessments year facts).filterMap fun (kind, result) => match result with
      | .ok (some item) =>
        let product := if kind == .otherRolled then "other products of HS 2402" else kind.label.toLower
        some (charge .excise s!"Excise tax ({product})" item.quantity id
          (fun quantity => quantity * item.centsPerUnit * rate.num / (100000 * rate.den))
          (event := product) (bearer := .consumer)
          (statute := item.statute ++ "; ss. 1105, 1106(b), 1107, 1108(a), 1109, 1110(a); " ++ rate.note))
      | _ => none

def notes (year : Nat) (facts : CanonGlobal) : List String :=
  let results := assessments year facts
  let missingFx := if (fxFor facts "USD" none).isSome then [] else
    Kind.supported.filterMap fun kind =>
      if results.any (fun (candidate, result) => candidate == kind &&
          match result with | .ok (some _) => true | _ => false) then
        some (fxUnknownLine "5121" (kind.label ++ " excise") "USD") else none
  missingFx ++ results.filterMap fun (kind, result) => match result with
      | .error reason => some (s!"5121 {kind.label} excise: not computed: " ++ reason)
      | _ => none

def wrap (model : GlobalModel) : GlobalModel :=
  let year := model.year.toNat?.getD 0
  if year != 2025 && year != 2026 then model else
  { model with
    families := model.families.map fun family =>
      if family.name == exciseUsd.name then
        { family with run := fun args facts prev => family.run args facts prev ++ charges year facts }
      else family
    unsupported := fun args facts => model.unsupported args facts ++ notes year facts }

def dated (model : DatedModel) : DatedModel :=
  { base := wrap model.base, years := model.years.map wrap }

end LrGlobal.TobaccoExcise
