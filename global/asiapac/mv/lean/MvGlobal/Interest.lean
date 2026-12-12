import MvGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead

namespace MvGlobal.Interest
open TaxKernel TaxKernel.Global Lean

private def ordinaryAmount (facts : Json) (amount : Int) : Except String Int :=
  match (facts.getObjVal? TaxKernel.K.«interestClass».name).toOption with
  | none | some (.str "ordinary") => .ok amount
  | some (.str "mvListedIssuerSecurity") | some (.str "mvLicensedExchangeDebt") |
      some (.str "businessIncluded") => .ok 0
  | some (.str "business") => .error "supply business interest within net business income, not as a gross interest item"
  | some (.str "operatingLease") => .error "an operating-lease payment is not an interest item (Regulation s. 129)"
  | _ => .error "unrecognised interest classification"

private structure Receipt where
  person : Nat
  ordinary : Int
  foreignWithholding : Bool

private def receipt (g : CanonGlobal) (record : Json) : Except String (Option Receipt) := do
  let .ok amount := (record.getObjVal? TaxKernel.K.«amount».name).bind Json.getInt? |
    throw "the interest must be a whole MVR amount"
  if amount == 0 then return none
  if amount < 0 then throw "the interest amount must not be negative"
  let person ← annualReceiptOwner g record
  checkAnnualReceiptDate g.year record
  let ordinary ← ordinaryAmount record amount
  let withheld ← match (record.getObjVal? TaxKernel.K.«withheld».name).toOption with
    | none => pure 0
    | some declared => declared.getInt?
  if withheld < 0 then throw "withholding must not be negative"
  let foreign := TaxKernel.K.«foreign».bool record || (record.getObjVal? TaxKernel.K.«payerResident».name).toOption == some (.bool false)
  return some { person, ordinary, foreignWithholding := foreign && withheld > 0 && ordinary > 0 }

private def scopeNote (reason : String) : String :=
  "MV interest (Income Tax Act ss. 3, 12, 79): " ++ reason

def calculate (g : CanonGlobal) : Option (List Int) × List String :=
  if g.entity != .household then (none, []) else
  let payer := ((g.raw.getObjVal? TaxKernel.K.«incomePayers».name).bind (·.getObjVal? TaxKernel.K.«interest».name)).toOption.getD Json.null
  let classifiedAggregate := g.household.interest != 0 && (payer.getObjVal? TaxKernel.K.«interestClass».name).isOk
  let aggregate := ordinaryAmount payer (pos g.household.interest)
  let records := ((TaxKernel.K.«incomes».arr g.raw).toList.filter (fun item => TaxKernel.K.«kind».str item == "interest")).map (receipt g)
  let supported := records.filterMap fun record => record.toOption.join
  let adultCount := g.household.adults.length
  let amounts := if !classifiedAggregate && supported.isEmpty then none else some <|
    (List.range adultCount).map fun person =>
      let total := aggregate.toOption.getD 0
      let legacyShare := if adultCount == 1 then total else if person == 0 then half1 total else half2 total
      legacyShare + sumInts ((supported.filter (·.person == person)).map (·.ordinary))
  let aggregateNotes :=
    if !classifiedAggregate then [] else match aggregate with
    | .error reason => [scopeNote reason]
    | .ok _ => []
  let notes := records.filterMap fun record => match record with
    | .error reason => some (scopeNote reason)
    | .ok (some entry) => if entry.foreignWithholding then
        some "MV interest: PIT before foreign tax credit; credit under s. 72 is not computed by the country model"
      else none
    | .ok none => none
  (amounts, (aggregateNotes ++ notes).eraseDups)

end MvGlobal.Interest
