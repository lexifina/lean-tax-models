import NaGlobal.Corporate
import TaxKernel.Keys
import TaxKernel.KeyRead
import NaGlobal.FamilyIds

namespace NaGlobal.InterestCapacity
open Lean TaxKernel TaxKernel.Global

inductive Exemption where
  | state
  | interbank

def treatment (record : Json) : Except String (Option Exemption) := do
  match TaxKernel.K.«interestPayerCapacity».str record with
  | "namibianState" => return some .state
  | "other" => return none
  | "bankInNamibia" =>
    match TaxKernel.K.«interestRecipientCapacity».str record with
    | "foreignBank" => return some .interbank
    | "other" => return none
    | _ => throw "the foreign-bank status of the recipient of interest from the Namibian bank is not established"
  | _ => throw "the legal capacity of the interest payer at the statutory payment date is not established"

def decisions (input : CanonGlobal) : List (String × Except String (Option Exemption)) :=
  if input.entity != .company then [] else
  let rows := (TaxKernel.K.«paymentsAbroad».arr (input.raw.getObjValD TaxKernel.K.«company».name)).toList
  (input.company.paymentsAbroad.zip rows).zipIdx.filterMap fun ((payment, record), index) =>
    if payment.kind == .interest && payment.amount > 0 &&
        ((record.getObjVal? TaxKernel.K.«interestPayerCapacity».name).isOk || (record.getObjVal? TaxKernel.K.«interestRecipientCapacity».name).isOk) then
      some (WhtRead.event index payment, treatment record)
    else none

def family (original : Family) : Family :=
  if (original.id != some NaGlobal.FamilyIds.fam1200NormalTaxOnCompanies) then original else
  { original with run := fun args input previous => Id.run do
      let lines := original.run args input previous
      let checks := decisions input
      if checks.isEmpty then return lines
      return lines.filterMap fun line => Id.run do
        if line.bearer != .withheld || line.tax != NaGlobal.whtR.name then return some line
        let some (_, result) := checks.find? (fun pair => pair.1 == line.event) | return some line
        match result with
        | .error _ => return none
        | .ok none => return some line
        | .ok (some basis) =>
          let provision := match basis with
            | .state => "(a): the State to any person"
            | .interbank => "(b): a bank in Namibia to a foreign bank"
          let citation := "Income Tax Act 24 of 1981 s. 35B(7)" ++ provision ++ "; exempt from withholding under s. 35B"
          return some { line with relieved := 0, gross := 0, credit := 0, due := 0, statute := citation } }

def notes (input : CanonGlobal) : List String :=
  (decisions input).filterMap fun (event, result) => match result with
    | .error reason => some (event ++ ": " ++ reason ++ "; interest withholding not computed (ITA s. 35B(7))")
    | .ok (some .interbank) => some (event ++ ": separate bank-source tax under ITA ss. 34A-34E is not determined by the two banks' identities; the s. 35B exemption is not a determination under s. 34A")
    | .ok _ => none

end NaGlobal.InterestCapacity
