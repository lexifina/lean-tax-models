import TdGlobal.Property
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

namespace TdGlobal.Housing
open Lean TaxKernel TaxKernel.Global

private def place (text : String) :=
  text.toLower |>.replace "’" "" |>.replace "'" "" |>.replace "-" "" |>.replace " " "" |>.replace "é" "e" |>.replace "è" "e"

private def domestic (row : Json) :=
  match row.getObjVal? TaxKernel.K.«country».name with
  | .error _ => true
  | .ok value => (value.getStr?.toOption.map String.toUpper) == some "TD"

private def capitalHolding (g : CanonGlobal) (asset : Asset) (index : Nat) :=
  let row := (TaxKernel.K.«assets».arr g.raw)[index]?.getD .null
  let region := place asset.region
  let zone := place (TaxKernel.K.«zone».str row)
  let valid := fun (key : String) => match row.getObjVal? key with
    | .error _ => true | .ok val => val.getStr?.isOk
  domestic row && valid "region" && valid "zone" && (region == "ndjamena" || zone == "ndjamena") &&
    (region == "" || region == "ndjamena") && (zone == "" || zone == "ndjamena")

private def pricedHolding (asset : Asset) := [AssetKind.home, .realEstate].contains asset.kind && decide (asset.annualValue ≥ 0)

private inductive OwnerTreatment where
  | ordinary | exemptHouse | outside | unresolved (reason : String)
  deriving Inhabited

private def ownerTreatment (year : Nat) (g : CanonGlobal) (asset : Asset) (index : Nat) : OwnerTreatment := Id.run do
  let row := (TaxKernel.K.«assets».arr g.raw)[index]?.getD .null
  let field := fun key => (row.getObjVal? key).toOption
  let text := strField row
  let agrees := fun key value => (field key).all (· == value)
  let role := text "holdingRight"
  let traditional := text "construction" == "traditionalMaterials" || field "traditionalMaterials" == some (.bool true)
  let localMaterial := text "construction" == "localMaterials"
  let rights := ["holdingRight", "ownerAtJan1", "usufructuary", "emphyteuticLessee"].any (fun key => (field key).isSome)
  let otherFacts := ["valuationDate", "date", "year", "propertyCountry", "ownershipShareBp", "mixedUse", "onBalanceSheet", "exclusivelyBusinessUse"].any (fun key => (field key).isSome)
  if !rights && !otherFacts && !traditional && !localMaterial && (field "traditionalMaterials").isNone && (g.raw.getObjVal? TaxKernel.K.«valuationDate».name).toOption.isNone then return .ordinary
  unless ["date", "valuationDate"].all (fun key => agrees key (.str s!"{year}-01-01")) && agrees "year" (toJson year) &&
      (g.raw.getObjVal? TaxKernel.K.«valuationDate».name).toOption.all (· == .str s!"{year}-01-01") do
    return .unresolved "holding facts do not establish the position on 1 January of the assessment year"
  unless (field "propertyCountry").all (fun value => value.getStr?.toOption.any (·.toUpper == "TD")) &&
      agrees "mixedUse" (.bool false) && agrees "ownershipShareBp" (toJson 10000) do
    return .unresolved "whole property, use or domestic situs not established"
  if let some value := field "person" then
    let some person := value.getNat?.toOption | return .unresolved "invalid holder index"
    if (g.entity == .household && (TaxKernel.K.«adults».arr g.household.raw)[person]?.isNone) || (g.entity != .household && person != 0) then
      return .unresolved "holder is not identified within the assessed entity"
  if !(field "ownerAtJan1").all (·.getBool?.isOk) || !(field "holdingRight").all (·.getStr?.isOk) then
    return .unresolved "invalid January ownership information"
  let holder := fun key => ["entity", "holder"].contains (text key)
  let absent := fun key => (field key).isNone || text key == "none"
  unless ["usufructuary", "emphyteuticLessee"].all (fun key => absent key || holder key || text key == "outsideEntity") do
    return .unresolved "identity of the usufructuary or emphyteutic lessee relative to this entity is unclear"
  if !absent "usufructuary" && !absent "emphyteuticLessee" then return .unresolved "competing rights at the valuation date"
  let external := text "usufructuary" == "outsideEntity" || text "emphyteuticLessee" == "outsideEntity"
  let entityRight := holder "usufructuary" || holder "emphyteuticLessee"
  let deniesHolder := fun key => (field key).isSome && !holder key
  if (field "holdingRight").isSome && !["owner", "fullOwnership", "bareOwnership", "usufruct", "emphyteuticLease", "tenant"].contains role then
    return .unresolved "type of holding right not established"
  if (role == "fullOwnership" && (external || entityRight)) ||
      (role == "usufruct" && (!absent "emphyteuticLessee" || deniesHolder "usufructuary")) ||
      (role == "emphyteuticLease" && (!absent "usufructuary" || deniesHolder "emphyteuticLessee")) ||
      (["bareOwnership", "tenant"].contains role && entityRight) ||
      (["owner", "fullOwnership", "bareOwnership"].contains role && !agrees "ownerAtJan1" (.bool true)) ||
      (role == "tenant" && (field "ownerAtJan1" == some (.bool true) || field "ownerOccupied" == some (.bool true))) then
    return .unresolved "contradictory January title and holder information"
  if external then return .outside
  if role == "tenant" then return .unresolved "ordinary tenancy is not the statutory right; identity of the January debtor is unconfirmed"
  if role == "bareOwnership" then return .unresolved "bare title does not establish whether this entity also includes the statutory debtor"
  if field "ownerAtJan1" == some (.bool false) && !entityRight && !["usufruct", "emphyteuticLease"].contains role then
    return .unresolved "not the January owner; a qualifying usufruct or emphyteutic right has not been determined"
  if !(field "traditionalMaterials").all (·.getBool?.isOk) ||
      (traditional && (field "traditionalMaterials" == some (.bool false) ||
        ((field "construction").isSome && !["traditionalMaterials", "localMaterials"].contains (text "construction")))) then
    return .unresolved "construction material facts conflict or are not established"
  if localMaterial && (field "traditionalMaterials").isNone then return .unresolved "local materials do not alone establish traditional construction"
  let businessFacts := ["onBalanceSheet", "exclusivelyBusinessUse"].map field
  let taxableTreatment : OwnerTreatment := if businessFacts.any Option.isSome && !businessFacts.contains (some (.bool false)) then
    .unresolved "possible balance-sheet property devoted exclusively to operations: special valuation not established" else .ordinary
  unless traditional do return taxableTreatment
  unless (asset.kind == .home || text "buildingKind" == "house") && agrees "buildingKind" (.str "house") do
    return .unresolved "not established that the building is a house"
  unless ["ownerOccupied", "mainHome"].all (fun key => (field key).all (·.getBool?.isOk)) do return .unresolved "invalid occupation facts"
  let letHouse := ["civil", "commercial"].contains (text "leaseKind")
  if letHouse then
    if entityRight || ["usufruct", "emphyteuticLease"].contains role then return .unresolved "qualifying letting of the house not distinguished from the holder's own right"
    if field "ownerOccupied" == some (.bool true) || field "mainHome" == some (.bool true) then
      return .unresolved "letting conflicts with use as the owner's home"
    return .exemptHouse
  if (field "leaseKind").isSome && text "leaseKind" != "none" then return .unresolved "basis of letting not established"
  if field "ownerOccupied" == some (.bool true) && field "mainHome" == some (.bool true) && !agrees "exclusivelyBusinessUse" (.bool false) then
    return .unresolved "owner's principal residence conflicts with the declared exclusive business-use status"
  if field "mainHome" == some (.bool true) && field "ownerOccupied" == some (.bool true) && g.entity == .household &&
      !entityRight && !["usufruct", "emphyteuticLease"].contains role && agrees "use" (.str "residential") then return .exemptHouse
  if field "mainHome" == some (.bool false) && field "ownerOccupied" == some (.bool true) && g.entity == .household then return taxableTreatment
  return .unresolved "traditional house: owner principal residence or a civil or commercial lease not established"

private def owners (year : Nat) (original : Family) : Family :=
  { original with
    run := fun args g previous =>
      let assets := g.assets.zipIdx.map fun (asset, index) =>
        if pricedHolding asset && !capitalHolding g asset index then { asset with annualValue := -1 } else asset
      let booked := original.run args { g with assets } previous
      let changes : List (String × OwnerTreatment) := assets.zipIdx.filterMap fun (asset, index) =>
        if !pricedHolding asset then none else match ownerTreatment year g asset index with
          | .ordinary => none
          | other => some (s!"asset {index + 1}", other)
      if changes.isEmpty then booked else booked.filterMap fun line => match changes.lookup line.event with
        | some .exemptHouse => some { line with relieved := 0, gross := 0, credit := 0, due := 0, statute := "CGI art. 762, 7° : maison construite en matériaux traditionnels, habitation principale du propriétaire ou bail civil ou commercial." }
        | some .outside | some (.unresolved _) => none
        | _ => some line }

private def ownerNotes (year : Nat) (g : CanonGlobal) := g.assets.zipIdx.filterMap fun (asset, index) =>
  if pricedHolding asset && !capitalHolding g asset index then
    some s!"CGI art. 771: asset {index + 1}: N’Djaména owner tariff not applied; own situs missing, conflicting or outside that commune. Current applicable owner tariff not established (grade C)."
  else if pricedHolding asset then match ownerTreatment year g asset index with
    | .outside => some s!"CGI art. 770: asset {index + 1}: recurrent owner assessment belongs to another taxpayer; that taxpayer's liability is not computed here."
    | .unresolved reason => some s!"CGI arts. 762/770: asset {index + 1}: recurrent owner assessment not determined: {reason}. Omission is not an exemption."
    | _ => none
  else none

private def occupancy (year : Nat) (g : CanonGlobal) : List Charge × List String := Id.run do
  let some row := propObj? g.raw | return ([], [])
  if TaxKernel.K.«landTenure».str row != "concession" then return ([], [])
  let note := fun (reason : String) => ([], [s!"CGI art. 772: {reason} (grade C)."])
  if g.entity != .household then return note "individual occupant not established from a business property record"
  if !domestic row then return note "Chadian situs not established"
  let january := lineDate? g == some s!"{year}-01-01"
  let role := match row.getObjVal? TaxKernel.K.«occupantAtJan1».name with
    | .error _ => if january && TaxKernel.K.«ownerOccupied».optBool row == some true then "owner" else ""
    | .ok val => val.getStr?.toOption.getD ""
  if january then
    if let some occupied := TaxKernel.K.«ownerOccupied».optBool row then
      if role != "" && (role == "owner") != occupied then return note "January 1 occupancy facts conflict"
  if role == "none" then return ([], [])
  if !["owner", "tenant"].contains role then return note "occupant of the inhabited concession on January 1 not established"
  if !["", "residential"].contains (TaxKernel.K.«use».str row) then return note "residential occupation conflicts with stated use"
  let zone := place (TaxKernel.K.«zone».str row)
  if year == 2026 then return note s!"2026 scope, base, tariff and collection set by the commune; applicable municipal act not read for {if zone == "" then "unspecified place" else zone}"
  if year != 2025 then return note "occupation year outside verified text"
  let capital := zone == "ndjamena"
  if !capital && !["moundou", "bongor", "doba", "abeche", "sarh", "otherchadiancommune"].contains zone then
    return note "capital or identified other Chadian commune not established"
  let material := TaxKernel.K.«construction@text».str row
  let amount : Int ← match material with
    | "localMaterials" => pure (if capital then 10000 else 5000)
    | "solid" | "semiSolid" =>
      if ((row.getObjVal? TaxKernel.K.«upperStoreys».name).toOption.bind (·.getNat?.toOption)) == some 0 then pure (if capital then 25000 else 15000)
      else return note "ground-level classification or R+ level count/convention not established"
    | _ => return note "construction material not established for the 2025 schedule"
  return ([charge .propertyRecurrent "Taxe d’habitation sur concession habitée" 1 id (· * amount)
    (event := "occupation au 1er janvier") (level := .local) (statute := "CGI art. 772 ancien, LF 2026 art. 55; occupant au 1er janvier, tarif communal 2025.")], [])

def attach (year : Nat) (model : GlobalModel) : GlobalModel :=
  let tenantTax : Family := { name := "4100 Taxe d’habitation sur concession habitée", covers := [.propertyRecurrent], run := fun _ g _ => (occupancy year g).1 }
  { model with
    families := (model.families.map fun existing => if existing.name == TdGlobal.cfpb.name then owners year existing else existing) ++ [tenantTax]
    unsupported := fun args g => model.unsupported args g ++ ownerNotes year g ++ (occupancy year g).2 }

end TdGlobal.Housing
