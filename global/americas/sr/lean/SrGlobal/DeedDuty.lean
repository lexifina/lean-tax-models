import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

namespace SrGlobal.DeedDuty
open TaxKernel TaxKernel.Global Lean

inductive Finding where
  | assessed (line : Charge)
  | incomplete (reason : String)
  | outside

def supplied (value : Json) : Bool :=
  match value with
  | .null => false | .bool flag => flag | .num amount => amount.mantissa != 0
  | .str text => !text.isEmpty | .arr items => !items.isEmpty | .obj fields => !fields.isEmpty

def extra (obj : Json) (keys : List String) : Bool :=
  match obj with
  | .obj fields => fields.toList.any fun (key, value) => !keys.contains key && supplied value
  | _ => true

def oneOf (obj : Json) (key : String) (values : List String) : Bool :=
  match readKey obj key readStrVal with
  | .absent => true | .text text => values.contains text | _ => false

def domestic (obj : Json) : Bool :=
  ["situs", "propertyCountry", "situsCountry"].all (fun key => oneOf obj key ["SR", "Suriname", "domestic"]) &&
    (match TaxKernel.K.«foreign».readFlag obj with | .absent | .flag false => true | _ => false)

def rule : TransferLevy := { tax := "Zegelrecht op overdracht" }

def rateBp (item : Json) : Option Int := do
  if (TaxKernel.K.«kinshipType».propVal item).isSome || (TaxKernel.K.«kinshipDegree».propVal item).isSome then
    if (TaxKernel.K.«relation».propVal item).isSome then none else
    let .text kind := TaxKernel.K.«kinshipType».readText item | none
    if !["blood", "affinity"].contains kind then none else
    let value ← TaxKernel.K.«kinshipDegree».propVal item
    let degree ← value.getNat?.toOption
    if degree == 0 then none else some (if degree <= 2 then 50 else 400)
  else match TaxKernel.K.«relation».readText item with
    | .absent | .text "unrelated" => some 400
    | .text "parent" | .text "child" | .text "grandchild" | .text "grandparent" | .text "sibling" => some 50
    | _ => none

def deed (g : CanonGlobal) (item : Json) (property : Json) (index : Nat) : Finding := Id.run do
  let unknown := fun (reason : String) => Finding.incomplete s!"deed {index}: {reason}"
  let keys := ["id", "kind", "price", "assessed", "role", "date", "relation", "buyerType", "costBearer", "completed",
    "deedType", "firstHome", "additionalHome", "nonResident", "newBuild", "region", "situs", "propertyCountry",
    "situsCountry", "country", "foreign", "assumedObligations", "kinshipType", "kinshipDegree"]
  if !oneOf item "costBearer" ["buyer"] then return unknown "nonstandard or unreadable cost allocation"
  match rule.roleRes item index with
  | .fails => return .outside | .unknown why => return unknown why | .holds => pure ()
  match rule.dateRes g item index with
  | .fails => return .outside | .unknown why => return unknown why | .holds => pure ()
  if !domestic item || !domestic property || !domestic g.raw || !oneOf item "region" ["", "SR"] ||
      !oneOf item "country" ["SR", "Suriname"] then
    return unknown "foreign or unidentified situs; only domestic immovables are priced"
  if !oneOf item "deedType" ["sale", "privateSale"] || !oneOf item "buyerType" ["individual", "company", "nonResident"] ||
      !oneOf item "kind" ["home", "land", "realEstate", "sale", "privateSale"] || extra item keys ||
      extra property ["marketValue", "assessedValue", "cadastralValue", "rentalValue", "landArea", "builtArea", "rooms", "use",
        "zone", "ownerOccupied", "transfers", "situs", "propertyCountry", "situsCountry", "foreign"] then
    return unknown "special transaction, exemption or additional deed facts not assessed"
  match TaxKernel.K.«completed».readFlag item with
  | .flag false => return .outside | .bad _ => return unknown "unreadable completion status" | _ => pure ()
  let .num price := TaxKernel.K.«price».readNum item | return unknown "missing or unreadable deed price"
  if price <= 0 then return unknown "no positive deed price; declared value or appraisal needed"
  if let some assessed := TaxKernel.K.«assessed».propVal item then
    if assessed.getInt?.toOption != some (-1) && readNumVal assessed != .num price then
      return unknown "separate deed valuation needs assessment"
  let burdens ← match TaxKernel.K.«assumedObligations».readNum item with
    | .absent => pure 0 | .num amount => pure amount | _ => return unknown "unreadable buyer obligations"
  let some rate := rateBp item | return unknown "relationship and degree not resolved"
  return .assessed (charge .transactions "Zegelrecht op overdracht" (price + burdens) id
    (fun base => divR .down (rate * base) 10000) (event := s!"deed {index}")
    (statute := "Zegelwet art. 32 (S.B. 2022 no. 119): vier procent (4%); bloed- of aanverwante tot en met de tweede graad: één tweede procent (1/2%); art. 33: de in de akte uitgedrukte prijs, verhoogd met het equivalent van alle bezwarende bepalingen en voorwaarden ten laste van de koper"))

def findings (g : CanonGlobal) : List Finding :=
  let purchases := (TaxKernel.K.«purchases».arr g.raw).toList.filter fun item => (AssetKind.ofString (TaxKernel.K.«kind».str item)).isRealEstate
  let property := (propObj? g.raw).getD (Json.mkObj [])
  match readTransfers g.raw with
  | .bad _ => [.incomplete "unreadable property.transfers; no deed priced"]
  -- A line that gives both lists describes the same deeds twice: the property.transfers records, the fuller of the
  -- two, are priced and the purchases[] entries are not added, so no deed is counted twice (2 Dec 2026).
  | .list (item :: rest) => (item :: rest).zipIdx.map fun (entry, index) => deed g entry property (index + 1)
  | _ => purchases.zipIdx.map fun (entry, index) => deed g entry property (index + 1)

def family : Family :=
  { name := rule.tax, covers := [.transactions], run := fun _ g _ =>
      (findings g).filterMap (fun result => match result with | .assessed line => some line | _ => none) }

def addDuty (model : GlobalModel) : GlobalModel :=
  { model with
    families := model.families ++ [family]
    unsupported := fun args g => model.unsupported args g ++ ((findings g).filterMap fun result => match result with
      | .incomplete reason => some ("4400 Zegelrecht not computed: " ++ reason) | _ => none) }

def dated (model : DatedModel) : DatedModel :=
  { model with base := addDuty model.base, years := model.years.map addDuty }

end SrGlobal.DeedDuty
