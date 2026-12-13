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
  -- A26 LAW_FIX: the Act takes effect on publication to handbill (Part 3; printed 1 April 2026), not on the LRA
  -- implementation date (1 May 2026)
  return year == 2026 && decide (month ≥ 4)

/-- Schedule 1 per-unit rates in US cents (O3: lifted from `assess`, values unchanged). -/
def centsUnmanufactured25 : Int := 40
def centsOtherRolled26 : Int := 25
def centsNicotine26 : Int := 1500
def centsPerKg26 : Int := 2500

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
      return some ⟨quantity, centsUnmanufactured25, "Liberia Revenue Code Schedule 1: HS 2401, US$0.40/kilogram"⟩
    if kind == .inhalationOrNicotine then
      throw "HS 2404: excise treatment under the preceding schedule is not established"
    throw s!"HS {kind.heading}: the 80% ad valorem duty requires the full assessment base under section 1110(b) or (c)"
  if quantity < 0 then
    let measure := if byStick then "stick count missing or unreadable (quantity)" else "mass missing or unreadable (massG)"
    throw s!"HS {kind.heading} {measure}"
  if quantity == 0 then return none
  let (cents, rate) := match kind with
    | .otherRolled => (centsOtherRolled26, "US$0.25/stick")
    | .inhalationOrNicotine => (centsNicotine26, "US$15.00/kg")
    | _ => (centsPerKg26, "US$25.00/kg")
  let statute := s!"Tax Amendment Act of December 2025, Schedule 1 and Part 3: HS {kind.heading}, {rate} (in force on publication to handbill, printed 1 April 2026)"
  return some ⟨quantity, cents, statute⟩

def assessments (year : Nat) (facts : CanonGlobal) : List (Kind × Except String (Option Assessment)) :=
  (TaxKernel.K.«consumption».arr facts.raw).toList.filterMap fun line => do
    let hs := ((CustomsX.ofJson line).hsRaw.code?).getD ""
    let kind ← Kind.ofHeading hs
    return (kind, assess year facts line kind)

def charges (year : Nat) (facts : CanonGlobal) : List Charge :=
  match fxFor facts TaxKernel.Global.Iso4217.USD none with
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
  let missingFx := if (fxFor facts TaxKernel.Global.Iso4217.USD none).isSome then [] else
    Kind.supported.filterMap fun kind =>
      if results.any (fun (candidate, result) => candidate == kind &&
          match result with | .ok (some _) => true | _ => false) then
        some (fxUnknownLine "5121" (kind.label ++ " excise") "USD") else none
  missingFx ++ results.filterMap fun (kind, result) => match result with
      | .error reason => some (s!"5121 {kind.label} excise: not computed: " ++ reason)
      | _ => none

def wrap (model : GlobalModel) : GlobalModel :=
  let year := (some model.year).getD 0
  if year != 2025 && year != 2026 then model else
  { model with
    families := model.families.map fun family =>
      if family.isFamily exciseUsd then
        { family with run := fun args facts prev => family.run args facts prev ++ charges year facts }
      else family
    unsupported := fun args facts => model.unsupported args facts ++ notes year facts }

def dated (model : DatedModel) : DatedModel :=
  { base := wrap model.base, years := model.years.map wrap }

-- provenance: statute (law/lr_tax_amendment_act_dec2025_s806_s1000_s1021_gl_20261212.md, Schedule 1 "Proposed" column,
-- in force 1 April 2026 (Part 3): other products of HS 2402 "$0.25 / stick")
-- 123 456.789 sticks (quantity in thousandths) at L$187.34: 123456789*25*18734/(100000*100) = 5782098.71 -> 5782098
#guard (charges 2026 (LrGlobal.pinFacts "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40}]},\"fxRates\":{\"USD\":187.34},\"consumption\":[{\"hs\":\"240290\",\"amount\":10000,\"quantity\":123456789,\"date\":\"2026-05-01\"}]}")).map (·.due) == [5782098]

end LrGlobal.TobaccoExcise
