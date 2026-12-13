import NaGlobal.Property
import NaGlobal.Other
import TaxKernel.Global2.MultiYear
import TaxKernel.Keys
import TaxKernel.KeyRead
import NaGlobal.FamilyIds

namespace NaGlobal.PropertyDuties
open Lean TaxKernel TaxKernel.Global

def field? (record : Json) (key : String) : Option Bool :=
  (record.getObjVal? key).toOption.bind fun value => value.getBool?.toOption

def rawPurchase (input : CanonGlobal) (index : Nat) : Json :=
  (TaxKernel.K.«purchases».arr input.raw)[index]?.getD Json.null

def ordinaryDuty (value : Int) : Int :=
  if value ≤ 1100000 then 0
  else if value ≤ 1580000 then (value - 1100000) / 100
  else if value ≤ 3150000 then 4800 + (value - 1580000) * 5 / 100
  else if value ≤ 12100000 then 83300 + (value - 3150000) * 8 / 100
  else 799300 + (value - 12100000) * 11 / 100

/-- Transfer Duty Act 14/1993 s. 2(1)(c): "12 per cent of the said value" for a person other than a natural person. -/
def otherPersonRatePct : Int := 12

def agriculturalDuty (value : Int) : Int :=
  if value ≤ 1500000 then 0
  else if value ≤ 2500000 then (value - 1500000) / 100
  else 10000 + (value - 2500000) * 3 / 100

def deedDuty (natural : Bool) (value : Int) : Int :=
  let excess := pos (value - (if natural then 1100000 else 0))
  ((excess + 999) / 1000) * (if natural then 10 else 12)

inductive Treatment where
  | outside
  | unresolved (reason : String)
  | liable (base : Int) (amount : Int) (statute : String)
  deriving Inhabited

def classification (deed natural : Bool) (purchase : Purchase) (record : Json) : Treatment := Id.run do
  let immovable := purchase.kind.isRealEstate
  let share := purchase.kind.isShares
  if !immovable then
    if deed || !share then return .outside
    match field? record "issuerOwnsQualifyingNamibianResidentialProperty" with
    | some true => pure ()
    | some false => return .outside
    | none => return .unresolved "issuer ownership of residential property as defined in s. 1 is not given"
  let mode := TaxKernel.K.«acquisitionMode».str record "purchase"
  let value := pos (max purchase.price purchase.assessed)
  let name := TaxKernel.K.«acquirerClass».str record
  let authority := ["namibianState", "namibianStatutoryRegionalCouncil", "namibianLocalAuthorityCouncil"].contains name
  if name != "" && name != "ordinary" && !authority then return .unresolved "acquirer class not classified"
  if mode == "inheritedAsHeirOrLegatee" then
    if deed then return .outside
    return .liable value 0 "Transfer Duty Act 14/1993 s. 9(1)(f): testamentary or intestate succession by an heir or legatee"
  if mode == "noChangeOfLegalRights" then
    if deed then return .liable value 0 "Stamp Duties Act 15/1993 Schedule 1 item 16 exemption (b): no alteration in legal rights"
    return .outside
  if mode != "purchase" && mode != "partition" then return .unresolved "acquisition or instrument is not an ordinary purchase or classified partition"
  if authority then
    if !deed then return .liable value 0 "Transfer Duty Act 14/1993 s. 9(1)(a)-(c): acquisition by the State, regional council or local authority council"
    match field? record "publicBodyLegallyBearsStampDuty" with
    | some true => return .liable value 0 "Stamp Duties Act 15/1993 s. 4(1)(a)-(b): instrument duty legally payable and borne by the government or council"
    | some false => pure ()
    | none => return .unresolved "public body's legal liability and bearing of instrument duty not stated"
  let basis := if mode == "partition" then TaxKernel.K.«partitionConsideration».int record (-1) else value
  if basis < 0 then return .unresolved "consideration payable to another party upon partition not given"
  if deed then
    return .liable basis (deedDuty natural basis) "Stamp Duties Act 15/1993 Schedule 1 item 16, including partition exemption (a); Act 7/2024 s. 4; GN 279/2024: N$10 per N$1,000 or part above N$1,100,000 (natural person), N$12 per N$1,000 or part (other purchaser)"
  let part := if mode == "partition" then "; s. 9(1)(h), consideration payable on partition" else ""
  let interest := if share then "; s. 1 as amended by Act 6/2024 s. 2, company owning residential property" else ""
  if !natural then return .liable basis (basis * otherPersonRatePct / 100) ("Transfer Duty Act 14/1993 ss. 2(1)(c), 2(2), 5; Act 6/2013 s. 1: 12 per cent for other persons" ++ part ++ interest)
  if immovable && TaxKernel.K.«use».str record == "agricultural" then
    match field? record "agribankSection5cAcquisitionAdvance" with
    | some true => return .liable basis (agriculturalDuty basis) ("Transfer Duty Act 14/1993 s. 2(1)(b); Act 6/2013 s. 1: agricultural land with qualifying Agribank acquisition advance" ++ part)
    | some false => pure ()
    | none => return .unresolved "Agribank acquisition advance under Agricultural Bank Act 5/2003 s. 5(c) not stated for agricultural land"
  return .liable basis (ordinaryDuty basis) ("Transfer Duty Act 14/1993 ss. 2(1)(a), 5; Act 6/2024 s. 3; GN 280/2024: natural-person value bands" ++ part ++ interest)

def isNatural (input : CanonGlobal) (record : Json) : Bool :=
  input.entity == .household && TaxKernel.K.«acquirerCapacity».str record != "trusteeForTrust" &&
    ["", "ordinary"].contains (TaxKernel.K.«acquirerClass».str record)

def title (deed natural : Bool) : String :=
  (if deed then "Stamp duty on transfer deeds" else "Transfer duty on acquisitions") ++
  (if natural then " by natural persons" else " by persons other than natural persons")

def family (deed natural : Bool) : Family :=
  let label := title deed natural
  { name := "4400 " ++ label, covers := [.transactions], run := fun _ input _ =>
      input.purchases.zipIdx.filterMap fun (purchase, index) => Id.run do
        let record := rawPurchase input index
        if natural != isNatural input record then return none
        let .liable base amount statute := classification deed natural purchase record | return none
        return some (charge .transactions label base id (fun _ => amount) (event := s!"purchase {index + 1}") (statute := statute)) }

def replace (original : Family) : Family :=
  if (original.id == some NaGlobal.FamilyIds.fam4400TransferDutyOnAcquisitionsByNatur) then family false true
  else if (original.id == some NaGlobal.FamilyIds.fam4400TransferDutyOnAcquisitionsByPerso) then family false false
  else if (original.id == some NaGlobal.FamilyIds.fam4400StampDutyOnTransferDeedsOfImmovab) then family true true
  else if (original.id == some NaGlobal.FamilyIds.fam4400StampDutyOnTransferDeedsOfImmovab2) then family true false else original

def notes (input : CanonGlobal) : List String :=
  input.purchases.zipIdx.flatMap fun (purchase, index) =>
    let record := rawPurchase input index
    let natural := isNatural input record
    [false,true].filterMap fun deed =>
      match classification deed natural purchase record with
      | .unresolved reason => some s!"4400 {title deed natural}: purchase {index + 1}: {reason}; not computed"
      | _ => none

def model (original : GlobalModel) : GlobalModel :=
  { original with families := original.families.map replace, unsupported := fun args input => original.unsupported args input ++ notes input }

def dated (models : DatedModel) : DatedModel :=
  { base := model models.base, years := models.years.map fun entry => if (toString entry.year) == "2026" then model entry else entry }

end NaGlobal.PropertyDuties
