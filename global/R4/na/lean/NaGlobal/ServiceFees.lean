import NaGlobal.Corporate
import TaxKernel.Keys
import TaxKernel.KeyRead
import NaGlobal.FamilyIds

namespace NaGlobal.ServiceFees
open Lean TaxKernel TaxKernel.Global

def rate (kind : String) : Option Int :=
  match kind with
  | "directorFee" | "entertainmentFee" | "sportsAppearance" | "relatedEntertainmentPayment" => some 2500
  | "managementFee" | "consultancyFee" | "administrativeService" | "technicalService" => some 1000
  | _ => none

def decisions (input : CanonGlobal) : List (String × Option Int) :=
  if input.entity != .company then [] else
  let raw := (TaxKernel.K.«paymentsAbroad».arr (input.raw.getObjValD TaxKernel.K.«company».name)).toList
  (input.company.paymentsAbroad.zip raw).zipIdx.filterMap fun ((payment, record), index) => Id.run do
    let direct := rate (TaxKernel.K.«kind».str record)
    if direct.isNone && payment.kind != .services then return none
    let event := WhtRead.event index payment
    match record.getObjVal? TaxKernel.K.«serviceFeeKind».name with
    | .error _ => return direct.map fun value => (event, some value)
    | .ok detail =>
      let specific := detail.getStr?.toOption.bind rate
      if direct.isSome && direct != specific then return some (event, none)
      return some (event, specific)

def family (original : Family) : Family :=
  if (original.id != some NaGlobal.FamilyIds.fam1200NormalTaxOnCompanies) then original else
  { original with run := fun args input previous => Id.run do
      let lines := original.run args input previous
      let checks := decisions input
      if checks.isEmpty then return lines
      return lines.filterMap fun line => Id.run do
        if line.bearer != .withheld || line.tax != NaGlobal.whtR.name then return some line
        let some (_, selected) := checks.find? (fun item => item.1 == line.event) | return some line
        let some bp := selected | return none
        let gross := NaGlobal.whtR.round.ofTicks (bp * pos line.base)
        let citation := if bp == 2500 then "ITA s. 35A(1)-(3)(b): director or entertainment fee, 25 per cent (Act 4 of 2016 s. 1)" else "ITA s. 35A(1)-(3)(a): management or consultancy fee, 10 per cent (Act 4 of 2016 s. 1)"
        return some { line with gross := gross, due := pos (gross - line.credit), statute := citation } }

def notes (input : CanonGlobal) : List String :=
  (decisions input).filterMap fun (event, selected) => if selected.isSome then none else
    some (event ++ ": nature or allocation of the fee not established; service withholding not computed (ITA s. 35A(1)-(3))")

end NaGlobal.ServiceFees
