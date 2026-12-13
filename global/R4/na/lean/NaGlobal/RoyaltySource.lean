import NaGlobal.Corporate
import TaxKernel.Keys
import TaxKernel.KeyRead
import NaGlobal.FamilyIds

namespace NaGlobal.RoyaltySource
open Lean TaxKernel TaxKernel.Global

def printedUse (payment : Payment) (use : Json) : Except String Bool := do
  let text := fun (key : String) => (use.getObjValD key).getStr?.toOption
  if text "placeOfUse" != some "NA" then throw "the identified use of the right in Namibia is not established"
  match text "consideration" with
  | some "patentOnly" | some "equipmentOnly" => return false
  | some "copyrightOnly" => pure ()
  | _ => throw "the consideration solely attributable to the copyright or other right is not established"
  match text "medium" with
  | some "nonPrinted" => return false
  | some "printedPublication" => pure ()
  | _ => throw "use in a printed publication is not established"
  if text "recipient" != some (if payment.toCompany then "externalCompany" else "nonresidentIndividual") then
    throw "the external company or non-ordinarily-resident individual recipient is not established for this payment"
  let fact := fun (key : String) => (use.getObjValD key).getBool?.toOption
  match fact "motionPictureAdvertising", fact "televisionConnection" with
  | some false, some false => return true
  | some true, some true => return false
  | _, _ => throw "the scope of the printed use relative to motion-picture advertising and television is not resolved"

def decisions (input : CanonGlobal) : List (String × Except String Bool) :=
  if input.entity != .company then [] else
  let raw := (TaxKernel.K.«paymentsAbroad».arr (input.raw.getObjValD TaxKernel.K.«company».name)).toList
  (input.company.paymentsAbroad.zip raw).zipIdx.filterMap fun ((payment, record), index) => do
    if payment.kind != .royalty || payment.amount ≤ 0 then none else
      let use ← (record.getObjVal? TaxKernel.K.«copyrightUse».name).toOption
      return (WhtRead.event index payment, printedUse payment use)

def family (original : Family) : Family :=
  if (original.id != some NaGlobal.FamilyIds.fam1200NormalTaxOnCompanies) then original else
  { original with run := fun args input previous => Id.run do
      let lines := original.run args input previous
      let checks := decisions input
      if checks.isEmpty then return lines
      return lines.filterMap fun line => Id.run do
        if line.bearer != .withheld || line.tax != NaGlobal.whtR.name then return some line
        let some (_, result) := checks.find? (fun item => item.1 == line.event) | return some line
        match result with
        | .error _ => return none
        | .ok false => return some line
        | .ok true =>
          let citation := "Income Tax Act 24 of 1981 ss. 15(1)(b) proviso and 35(1)-(2): copyright used in a printed publication, unrelated to motion-picture advertising and television; no royalty withholding on this payment"
          return some { line with relieved := 0, gross := 0, credit := 0, due := 0, statute := citation } }

def notes (input : CanonGlobal) : List String :=
  (decisions input).filterMap fun (event, result) => match result with
    | .error reason => some (event ++ ": " ++ reason ++ "; royalty withholding not computed (ITA ss. 15(1)(b)-(c), 35)")
    | .ok _ => none

end NaGlobal.RoyaltySource
