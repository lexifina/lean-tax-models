import SrGlobal.Pit
import SrGlobal.F1Property9
import TaxKernel.Keys
import SrGlobal.FamilyIds

/-!
# SR: rental-value assessments and net wealth

The 2025 and 2026 rental-value adjustments narrow the contractual-rent branch of the F1 family. Net wealth is levied but the assessment parameters are not established.
-/

namespace SrGlobal.Property
open TaxKernel TaxKernel.Global AmerCommon SrGlobal

inductive RentBasis where
  | other | contract | unpriced (reason : String)

def clearFlag (obj : Lean.Json) (key : String) : Bool :=
  match readKey obj key readBoolVal with | .absent | .flag false => true | _ => false

def rentBasis (g : CanonGlobal) : RentBasis := Id.run do
  if readPropOwner g.raw != .flag false || ![PropRead.text "residential", .text "commercial"].contains (readPropUse g.raw) then
    return .other
  let prop := (propObj? g.raw).getD (Lean.Json.mkObj [])
  if [prop, g.raw].any (fun obj => !clearFlag obj "foreign" ||
    (["situs", "propertyCountry", "situsCountry"].any fun key => match readKey obj key readStrVal with
      | .absent | .text "SR" | .text "Suriname" | .text "domestic" => false | _ => true)) then
    return .unpriced "foreign or unresolved situs"
  if !clearFlag prop "propertyTaxExempt" || !clearFlag prop "exempt" then return .unpriced "exemption facts require assessment"
  if (TaxKernel.K.«assessedAnnualRentalValue».propVal prop).isSome then return .unpriced "a separate inspector valuation requires verification for the tax year"
  match TaxKernel.K.«rentalValueKind».readText prop with
  | .absent | .text "contractRent" => pure () | _ => return .unpriced "amount is not identified as annual contractual rent"
  let .num rent := readPropNum g.raw .rentalValue | return .other
  match readPropNum g.raw .marketValue with
  | .num market =>
    if market == 0 then return .unpriced "zero market value requires valuation review"
    if 100 * rent < market then return .unpriced "annual rent below one percent of market value; current assessed annual rental value required"
    return .contract
  | _ => return .unpriced "free market value absent or unreadable; contractual-rent condition cannot be checked"

def checkedFamily (family : Family) : Family :=
  if (family.id != some SrGlobal.FamilyIds.fam4100HuurwaardebelastingAgentF1) then family else
  { family with run := fun args g prior =>
    let basis := rentBasis g
    (family.run args g prior).filterMap fun line =>
      if !line.isId SrGlobal.ChargeIds.HuurwaardebelastingVerhuurd then some line else
      match basis with
      | .other => some line
      | .unpriced _ => none
      | .contract =>
        let condition := "(art. 6 lid 2: voor zover deze huuropbrengst niet minder dan 1 (één) percent van de vrije verkoopwaarde bedraagt)"
        some { line with statute := line.statute.replace "(the 1 % floor not applied)" condition } }

def checkedRent (model : GlobalModel) : GlobalModel :=
  { model with
    families := model.families.map checkedFamily
    unsupported := fun args g => model.unsupported args g ++ (match rentBasis g with
      | .unpriced why => ["4100 Huurwaardebelasting art. 6(2): " ++ why ++ "; amount not computed."] | _ => []) }

def checkedProperty (model : GlobalModel) : GlobalModel :=
  let reviewed := checkedRent model
  -- L057 (reviewer D6 2026-12-12): selected by the typed heading, no longer by the reason's text: the only 4300 entry in
  -- `absent` (SrGlobal.Model, SrGlobal.Y2026.Model) is the dataset note "not levied" (OECD DSD_REV_COMP_GLOBAL), which a
  -- nil revenue share does not establish; it is dropped and a transfer is reported below.
  let retained := reviewed.absent.filter fun item => !(item.oecd == .estate)
  { reviewed with
    absent := retained
    unsupported := fun args input => reviewed.unsupported args input ++
      if input.transfers.any (fun item => item.value > 0) &&
          !(retained.any (·.oecd == .estate) || reviewed.families.any (fun family => family.covers.contains .estate)) then
        ["4300 estate, inheritance or gift: current charging or repealing provisions not established; no amount computed."]
      else [] }

def dated (model : DatedModel) : DatedModel :=
  { model with base := checkedProperty model.base, years := model.years.map checkedProperty }

def families : List Family := []

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (_ : CanonGlobal) : List String := []

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard absent.isEmpty

end SrGlobal.Property
