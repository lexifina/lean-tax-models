import MkGlobal.Residence
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

namespace MkGlobal.PracticeReceipts
open Lean TaxKernel TaxKernel.Global

private structure Receipt where
  amount : Nat
  month : Nat
  period : String
  /-- the payer's reference (input identifier: all receipts of a month must share it; L057 D5: was a String) -/
  payer : TaxKernel.Global.RecordId
  paymentClass : String

private def recipient (record : Json) (person : Nat) : Bool :=
  (TaxKernel.K.«person».propVal record).all (fun value => value.getNat?.toOption == some person)

private def readReceipt (g : CanonGlobal) (person : Nat) (record : Json) : Except String Receipt := do
  let amount ← (record.getObjVal? TaxKernel.K.«amount».name >>= Json.getNat?).mapError
    (fun _ => "payment must be stated in nonnegative whole denars")
  if !recipient record person then throw "recipient index must be a nonnegative integer"
  let some adult := (TaxKernel.K.«adults».arr g.household.raw)[person]? | throw "individual recipient is missing"
  if TaxKernel.K.«resident».readFlag adult != .flag true then throw "individual residence is not established"
  let paymentClass := TaxKernel.K.«paymentClass».str record
  let payerClass := TaxKernel.K.«payer».str record
  if !((paymentClass == "pupilTraining" && payerClass == "employer") ||
      (paymentClass == "studentInstruction" && payerClass == "institution")) then
    throw "a documented academic placement and payer class are not established"
  if TaxKernel.K.«amountBasis».str record != "gross" ||
      TaxKernel.K.«includedInPayroll».readFlag record != .flag false then
    throw "gross compensation separate from payroll is not established"
  let payer := TaxKernel.K.«payerRef».str record
  if payer.trimAscii.isEmpty || TaxKernel.K.«payerResident».readFlag record != .flag true then
    throw "an identified domestic payer is not established"
  match TaxKernel.K.«foreign».readFlag record with
  | .absent | .flag false => pure ()
  | _ => throw "foreign practice receipts and credits are not computed"
  if (TaxKernel.K.«withheld».propVal record).any (fun value => value.getNat?.toOption != some 0) then
    throw "prior withholding and credits are not computed"
  let (year, month, _) ← MkGlobal.Residence.dateParts record "date"
  let period := TaxKernel.K.«trainingMonth».str record
  let date := TaxKernel.K.«date».str record
  if year != g.year || period.splitOn "-" != (date.splitOn "-").take 2 then
    throw "training and payment must be in the same month of the rule year"
  return { amount, month, period, payer := ⟨payer⟩, paymentClass }

private def monthCharge (person : Nat) (receipts : List Receipt) : Except String (Option Charge) := do
  let some first := receipts.head? | return none
  if !receipts.all (fun row => row.payer == first.payer && row.paymentClass == first.paymentClass) then
    throw s!"{first.period}: mixed placements or payers are not computed"
  if first.paymentClass == "pupilTraining" && first.period == "2025-01" then
    throw "the January 2025 vocational placement transition is not computed"
  let gross := (receipts.map (·.amount)).sum
  let excess := gross - 8000
  if excess == 0 then return none
  if excess % 10 != 0 || (receipts.length > 1 && !receipts.all (fun row => row.amount % 10 == 0)) then
    throw s!"{first.period}: fractional denar advance is not computed"
  return some (charge .pit "Personal income tax advance on academic practice compensation" (Int.ofNat gross)
    (fun basis => max 0 (basis - 8000)) (fun basis => basis / 10)
    (event := s!"academic practice {first.period} recipient {person + 1}")
    (statute := "PIT Act arts. 11(1), 12 point 14, 15(1) point 8, 16(1) point 11, 80(1) point 1, 84, 92"))

private def resolve (g : CanonGlobal) : List Charge × List String := Id.run do
  let records := (TaxKernel.K.«incomes».arr g.raw).toList
  if g.entity != .household || !([2025, 2026].contains g.year) || records.length != g.incomes.length then
    return ([], [])
  let active := (g.incomes.zip records).filter fun (_, record) =>
    TaxKernel.K.«kind».str record == "practiceCompensation" &&
    (record.getObjVal? TaxKernel.K.«amount».name >>= Json.getNat?).toOption != some 0
  let (internships, academic) := active.partition fun (_, record) => TaxKernel.K.«paymentClass».str record == "statutoryInternship"
  let mut notes := internships.map fun (income, _) =>
    s!"MK practice recipient {income.person + 1}: statutory internship contributions and advance are not computed"
  let mut charges := []
  if !academic.all (fun (income, record) => recipient record income.person) then
    return ([], notes ++ ["MK practice: a recipient index is invalid; academic practice advance not computed"])
  for person in (academic.map (fun (income, _) => income.person)).eraseDups do
    let facts := (academic.filter (fun (income, _) => income.person == person)).map Prod.snd
    match facts.mapM (readReceipt g person) with
    | .error why =>
      notes := notes ++ [s!"MK practice recipient {person + 1}: {why}; academic practice advance not computed"]
    | .ok receipts =>
      for month in (receipts.map (·.month)).eraseDups do
        match monthCharge person (receipts.filter (fun row => row.month == month)) with
        | .ok none => pure ()
        | .ok (some result) => charges := charges ++ [result]
        | .error why =>
          notes := notes ++ [s!"MK practice recipient {person + 1}: {why}; academic practice advance not computed"]
  return (charges, notes)

private def family : Family :=
  { name := "MK academic practice compensation advance", covers := [], run := fun _ g _ => (resolve g).1 }

private def wrap (model : GlobalModel) : GlobalModel :=
  { model with families := model.families ++ [family], unsupported := fun args g =>
    model.unsupported args g ++ (resolve g).2 }

def dated (model : DatedModel) : DatedModel :=
  { model with base := wrap model.base, years := model.years.map wrap }

end MkGlobal.PracticeReceipts
