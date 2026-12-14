import TdGlobal.Capital
import TdGlobal.EventYear
import TdTax.Basic
import TaxKernel.Keys
import TaxKernel.KeyRead

namespace TdGlobal.PublicInterest
open Lean TaxKernel TaxKernel.Global

private def identified (row : Json) :=
  ["treasuryBill", "treasuryBond"].contains (TaxKernel.K.«interestInstrument».str row) ||
    TaxKernel.K.«issuerKind».str row == "nationalTreasury"

private def classify (year : Nat) (g : CanonGlobal) (row : Json) : Except String Unit := do
  let field := fun key => (row.getObjVal? key).toOption
  let country := fun key => (strField row key).toUpper
  let agrees := fun key value => (field key).all (· == value)
  unless EventYear.ofRow year row == some year && agrees "year" (toJson year) do
    throw "receipt date or assessment year not established"
  unless ((field "amount").bind (·.getNat?.toOption)).isSome do throw "gross interest amount not established"
  let some person := (match field "person" with | none => some 0 | some value => value.getNat?.toOption)
    | throw "recipient index not established"
  let some adult := (TaxKernel.K.«adults».arr g.household.raw)[person]? | throw "recipient outside household"
  unless TdTax.ordinaryResident g.raw && TdTax.ordinaryResident g.household.raw && TdTax.ordinaryResident adult &&
      agrees "beneficialOwner" (.bool true) && agrees "businessAsset" (.bool false) && agrees "includedInBusinessReceipts" (.bool false) do
    throw "ordinary resident holder of a personal receipt not established"
  unless agrees "foreign" (.bool false) && country "paymentCountry" == "TD" &&
      ((field "sourceCountry").isNone || country "sourceCountry" == "TD") do throw "domestic payment or source not established"
  unless TaxKernel.K.«issuerKind».str row == "nationalTreasury" && country "issuerCountry" == "TD" do
    throw "Chadian State issuer not established"
  let instrument := TaxKernel.K.«interestInstrument».str row
  let receipt := TaxKernel.K.«receiptKind».str row
  if instrument == "treasuryBond" && ["interestCoupon", "interestPayment"].contains receipt then return ()
  if instrument == "treasuryBill" then
    if receipt == "interestPayment" then return ()
    if receipt == "issuanceDiscount" && agrees "acquisitionKind" (.str "subscription") then
      let term := (field "originalTermWeeks").bind (·.getNat?.toOption)
      if (field "originalTermWeeks").isNone && TaxKernel.K.«issueType».str row == "BTA" then return ()
      if term.any ([13, 26, 52].contains ·) && agrees "issueType" (.str "BTA") then return ()
  throw "instrument or nature of the interest not established; sale proceeds and redemption premiums are not ordinary issue interest"

private structure Receipt where
  index : Nat
  event : String
  decision : Except String Unit
  reported : Bool

private def receipts (year : Nat) (g : CanonGlobal) : List Receipt :=
  if g.entity != .household then [] else
    (TaxKernel.K.«incomes».arr g.raw).toList.zipIdx.filterMap fun (row, index) =>
      if (parseIncome row).kind != .interest || (parseIncome row).foreign || !identified row then none else
        some {
          index := index
          event := s!"income {index + 1} (interest)"
          decision := classify year g row
          reported := (row.getObjVal? TaxKernel.K.«withheld».name).toOption.any (fun value => value.getNat?.toOption != some 0) }

private def family (year : Nat) (original : Family) : Family :=
  { original with run := fun args g previous =>
      let old := original.run args g previous
      let items := receipts year g
      if items.isEmpty then old else old.filterMap fun line =>
        match items.find? (fun item => line.record == some item.index) with
        | none => some line
        | some item => match item.decision with
          | .error _ => none
          | .ok _ => some { line with
              relieved := 0, gross := 0, credit := 0, due := 0
              statute := "CGI arts. 81, 3°, 83 et 118 I : intérêts des titres d’emprunt émis par l’État, exonérés de l’IRPP. Règlement 03/08/CEMAC/UMAC/CM, arts. 4–5 pour les BTA." } }

def attach (year : Nat) (model : GlobalModel) : GlobalModel :=
  { model with
    families := model.families.map fun existing => if existing.isFamily TdGlobal.intWht then family year existing else existing
    unsupported := fun args g => model.unsupported args g ++ ((receipts year g).flatMap fun item =>
      (match item.decision with | .ok _ => [] | .error reason => [s!"CGI arts. 81/83: {item.event} not assessed: {reason}."]) ++
      (if item.reported then [s!"{item.event}: source withholding reported separately; actual collection, credit and refund not assessed."] else [])) }

end TdGlobal.PublicInterest
