import TdGlobal.Capital
import TdGlobal.EventYear
import TdTax.Basic
import TaxKernel.Keys
import TaxKernel.KeyRead

namespace TdGlobal.PrivatePropertySale
open Lean TaxKernel TaxKernel.Global

private def addressed (row : Json) : Bool :=
  let kind := TaxKernel.K.«kind».str row
  (kind == "land" && ["agricultural", "forestry", "mixed"].contains (TaxKernel.K.«landUse».str row)) ||
    (["home", "realEstate"].contains kind && (row.getObjVal? TaxKernel.K.«mainHome».name).toOption.any (· != .bool false))

private def exemption (year : Nat) (g : CanonGlobal) (row : Json) : Except String String := do
  let field := fun key => (row.getObjVal? key).toOption
  let agrees := fun key value => (field key).all (· == value)
  let optionalNat := fun key => (field key).bind (·.getNat?.toOption)
  unless EventYear.ofRow year row == some year && agrees "year" (toJson year) do throw "date outside the stated assessment year"
  unless (optionalNat "proceeds").isSome && (optionalNat "cost").isSome &&
    (field "costs").all (·.getNat?.isOk) do throw "disposal or acquisition amounts not established"
  let some person := (match field "person" with | none => some 0 | some value => value.getNat?.toOption) | throw "seller not identified"
  let some adult := (TaxKernel.K.«adults».arr g.household.raw)[person]? | throw "seller outside household"
  unless TdTax.ordinaryResident g.raw && TdTax.ordinaryResident g.household.raw && TdTax.ordinaryResident adult do
    throw "nonresident or unestablished seller; the distinct nonresident residence rule is not assessed"
  let places := ["country", "propertyCountry"].filterMap field
  unless !places.isEmpty && places.all (fun value => value.getStr?.toOption.any (·.toUpper == "TD")) &&
    agrees "foreign" (.bool false) do throw "Chadian property situs not established"
  unless ["businessAsset", "onBalanceSheet", "exclusivelyBusinessUse", "mixedUse"].all (fun key => agrees key (.bool false)) &&
    agrees "ownershipShareBp" (toJson 10000) && agrees "transactionKind" (.str "sale") &&
    (field "holdingRight").all (fun value => value.getStr?.toOption.any (["owner", "fullOwnership"].contains ·)) &&
    agrees "usufructuary" (.str "none") do throw "private sale of the whole identified property not established"
  if TaxKernel.K.«kind».str row == "land" then
    if ["agricultural", "forestry"].contains (TaxKernel.K.«landUse».str row) then
      return "CGI art. 86 I et 87, 3° b) : gains nets résultant de la vente ou cession de terrains à usage agricole ou forestier."
    throw "agricultural or forest use not established for the entire plot"
  unless field "mainHome" == some (.bool true) && agrees "ownerOccupied" (.bool true) && agrees "use" (.str "residential") do
    throw "owner's habitual residence not established"
  let months := optionalNat "habitualResidenceMonths"
  let held := optionalNat "heldMonths"
  unless (field "habitualResidenceMonths").isSome == months.isSome && (field "heldMonths").isSome == held.isSome &&
    months.all (fun duration => held.all (fun ownership => duration ≤ ownership &&
      (field "habitualSinceAcquisition" != some (.bool true) || duration == ownership))) &&
    ["habitualSinceAcquisition", "habitualSinceCompletion"].all (fun key => (field key).all (·.getBool?.isOk)) do
    throw "habitual occupancy and holding periods are inconsistent or unestablished"
  unless months.any (· ≥ 60) || ["habitualSinceAcquisition", "habitualSinceCompletion"].any (fun key => field key == some (.bool true)) ||
    ["familyImperative", "changeOfResidence"].contains (TaxKernel.K.«reasonForSale».str row) do
    throw "qualifying habitual occupancy or statutory reason for sale not established; ownership duration alone is insufficient"
  return "CGI art. 86 I et 87, 1° et II, 1° : cession de la résidence principale du propriétaire ; durée d’occupation habituelle ou motif de la cession."

private def decisions (year : Nat) (g : CanonGlobal) : List (String × Except String String) :=
  if g.entity != .household then [] else
    (TaxKernel.K.«disposals».arr g.raw).toList.zipIdx.filterMap fun (row, index) =>
      if addressed row then some (s!"disposal {index + 1}", exemption year g row) else none

private def family (year : Nat) (original : Family) : Family :=
  { original with run := fun args g previous =>
      let old := original.run args g previous
      let items := decisions year g
      if items.isEmpty then old else old.filterMap fun line =>
        match items.lookup line.event with
        | none => some line
        | some (.error _) => none
        | some (.ok cite) => some { line with relieved := 0, gross := 0, credit := 0, due := 0, statute := cite } }

def attach (year : Nat) (model : GlobalModel) : GlobalModel :=
  { model with
    families := model.families.map fun existing => if existing.name == TdGlobal.pv.name then family year existing else existing
    unsupported := fun args g =>
      let items := decisions year g
      let original := model.unsupported args g
      if items.isEmpty then original else
        let notes := original.map fun note => if note.startsWith "CGI art. 90 (LF 2025): 18 % on the net gain" then
          "CGI arts. 86–91: art. 87 treatment is specific to identified private property sales; other disposals, annual loss reconciliation and actual collection are not verified by this assessment." else note
        notes ++ (items.filterMap fun (event, decision) => match decision with
          | .ok _ => none | .error reason => some s!"CGI art. 87: {event} not assessed: {reason}. Omission is not an exemption.") }

end TdGlobal.PrivatePropertySale
