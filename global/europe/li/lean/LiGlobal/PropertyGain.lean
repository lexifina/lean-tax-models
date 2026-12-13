import LiGlobal.F2Gains0
import TaxKernel.Keys
import TaxKernel.KeyRead
import LiGlobal.FamilyIds

namespace LiGlobal.PropertyGain
open TaxKernel TaxKernel.Global Lean

private inductive Reading where
  | priced (disposal : Disposal)
  | omit (reason : String)

private def immovable (disposal : Disposal) : Bool := [.home, .realEstate, .land].contains disposal.kind

private def domesticCandidate (entity : CanonGlobal) (disposal : Disposal) (index : Nat) : Bool :=
  let raw := ((TaxKernel.K.«disposals».arr entity.raw)[index]?).getD .null
  immovable disposal && ((raw.getObjValD TaxKernel.K.«foreign».name != .bool true) || (TaxKernel.K.«situs».str raw).trimAscii.toString.toUpper == "LI")

private def amount (raw : Json) (key : String) (fallback : Option Nat) : Option Nat :=
  match raw.getObjVal? key with
  | .error _ => fallback
  | .ok value => value.getNat?.toOption

private def readSale (entity : CanonGlobal) (disposal : Disposal) (index : Nat) : Reading := Id.run do
  if !immovable disposal then return .priced disposal
  let raw := ((TaxKernel.K.«disposals».arr entity.raw)[index]?).getD .null
  let situs := (TaxKernel.K.«situs».str raw).trimAscii.toString.toUpper
  let foreign := raw.getObjValD TaxKernel.K.«foreign».name
  if foreign != .null && !foreign.getBool?.isOk then return .omit "situs indicator not established (SteG Art. 35)"
  if situs == "LI" && foreign == .bool true then return .omit "contradictory property situs (SteG Art. 35)"
  if foreign == .bool true then return .omit "foreign property outside the LI property-gain charge; foreign liability not computed (SteG Art. 35)"
  if situs != "LI" then return .omit "no Liechtenstein property situs established (SteG Art. 35)"
  if disposal.person >= entity.household.adults.length then return .omit "individual seller is not identified (SteG Art. 35)"
  let role := raw.getObjValD TaxKernel.K.«role».name
  if role != .null && role != .str "seller" then return .omit "seller liability not established (SteG Art. 35)"
  let claim := raw.getObjValD TaxKernel.K.«propertyDeferralRequested».name
  if claim != .null && claim != .bool false then return .omit "deferral application: qualifying transfer, reinvestment, dates and carried basis to be determined (SteG Art. 36)"
  let transaction := raw.getObjValD TaxKernel.K.«propertyTransferType».name
  if transaction != .null && transaction != .str "sale" then return .omit "special transfer, consideration or basis not priced (SteG Art. 35-39)"
  if raw.getObjValD TaxKernel.K.«nonArmsLength».name != .null && raw.getObjValD TaxKernel.K.«nonArmsLength».name != .bool false then
    return .omit "relationship and ordinary market value needed for a non-market sale (SteG Art. 39)"
  if raw.getObjValD TaxKernel.K.«relatedParcelWithinFiveYears».name != .null && raw.getObjValD TaxKernel.K.«relatedParcelWithinFiveYears».name != .bool false then
    return .omit "basic allowance on related parcels over five years not determined (SteG Art. 42)"
  let sellerParcels := entity.disposals.zipIdx.filter fun (other, position) => domesticCandidate entity other position && other.person == disposal.person
  let disclosedSeparate := sellerParcels.all fun (_, position) =>
    let parcel := ((TaxKernel.K.«disposals».arr entity.raw)[position]?).getD .null
    parcel.getObjValD TaxKernel.K.«relatedParcelWithinFiveYears».name == .bool false
  if sellerParcels.length > 1 && !disclosedSeparate then
    return .omit "relationship between this seller's property disposals not established (SteG Art. 42)"
  let some acquisition := amount raw "cost" none | return .omit "acquisition price not established (SteG Art. 38)"
  let some proceeds := amount raw "proceeds" none | return .omit "total sale consideration not established (SteG Art. 39)"
  let some improvements := amount raw "valueAddingImprovements" (some 0) | return .omit "qualifying improvement cost not established (SteG Art. 38)"
  let some losses := amount raw "priorUninsuredLossOnProperty" (some 0) | return .omit "uninsured past losses on this property not established (SteG Art. 40)"
  if amount raw "costs" (some 0) != some 0 then return .omit "incidental costs not classified as statutory investment costs or uninsured losses (SteG Art. 38-40)"
  let some assessed := amount raw "officialAssessedValueAtDisposal" none | return .omit "official assessed value at disposal not established (SteG Art. 38)"
  let basis := max acquisition assessed + improvements + losses
  return .priced { disposal with proceeds := proceeds, cost := basis, costs := 0, mainHome := false }

private def issues (entity : CanonGlobal) : List String :=
  entity.disposals.zipIdx.filterMap fun (disposal, index) =>
    match readSale entity disposal index with
    | .priced _ => none
    | .omit reason => some s!"1100 Grundstücksgewinnsteuer: disposal {index + 1}: {reason}"

private def adapt (family : Family) : Family :=
  if (family.id != some LiGlobal.FamilyIds.fam1100GrundstucksgewinnsteuerAgentF2) then family else
    { family with run := fun args entity previous =>
        if entity.entity == .company || !(entity.disposals.any immovable) then family.run args entity previous else Id.run do
          let other := { entity with disposals := entity.disposals.filter fun item => !immovable item }
          let mut charges := family.run args other previous
          for (disposal, index) in entity.disposals.zipIdx do
            if immovable disposal then
              if let .priced sale := readSale entity disposal index then
                let raw := ((TaxKernel.K.«disposals».arr entity.raw)[index]?).getD .null
                let loss := TaxKernel.K.«priorUninsuredLossOnProperty».int raw
                let items := family.run args { entity with disposals := [sale] } previous
                charges := charges ++ items.map fun item => { item with base := item.base + loss, statute := "SteG Art. 35-41; " ++ item.statute }
          return charges }

def wrap (model : GlobalModel) : GlobalModel :=
  { model with
    families := model.families.map adapt
    unsupported := fun args entity =>
      let old := model.unsupported args entity
      if entity.entity == .company || !(entity.disposals.any immovable) then old else
        old.filter (fun line => !line.startsWith "1100 Grundstücksgewinnsteuer: not computed: a self-used home whose proceeds") ++ issues entity }

end LiGlobal.PropertyGain
