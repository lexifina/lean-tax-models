import NaGlobal.Corporate
import TaxKernel.Keys
import TaxKernel.KeyRead
import NaGlobal.FamilyIds

namespace NaGlobal.DividendSource
open Lean TaxKernel TaxKernel.Global

def profitShare (input : CanonGlobal) : Except String (Option (Int × Int × String)) := do
  if input.entity != .company || !(input.company.paymentsAbroad.any fun payment => payment.kind == .dividend && payment.amount > 0) then return none
  let .ok data := (input.raw.getObjValD TaxKernel.K.«company».name).getObjVal? TaxKernel.K.«nrstSourceProfits».name | return none
  let noPrevious ← match data.getObjVal? TaxKernel.K.«noPreviousDetermination».name with
    | .error _ => pure false
    | .ok value => match value.getBool? with
      | .ok answer => pure answer
      | .error _ => throw "whether a previous determination exists is not established"
  let (record, basis) ← match data.getObjVal? TaxKernel.K.«lastMinisterDetermination».name with
    | .ok last => do
      if noPrevious then throw "a stated determination conflicts with the claim that none exists"
      pure (last, "last determined by the Minister")
    | .error _ => do
      if !noPrevious then throw "last Minister-determined source profits not supplied"
      let .ok estimate := data.getObjVal? TaxKernel.K.«ministerEstimate».name | throw "the Minister's estimate is needed when no previous determination exists"
      pure (estimate, "estimated by the Minister in the absence of a previous determination")
  let read := fun (key : String) => ((record.getObjVal? key).toOption.bind (·.getInt?.toOption))
  let some domestic := read "namibianNetProfits" | throw "Namibian net profits on the statutory basis not supplied as whole NAD"
  let some worldwide := read "worldNetProfits" | throw "worldwide net profits on the statutory basis not supplied as whole NAD"
  if worldwide ≤ 0 || domestic < 0 || domestic > worldwide then throw "a positive worldwide total and a source share between zero and one are needed for this computation"
  return some (domestic, worldwide, basis)

def unresolvedOwners (input : CanonGlobal) : List String :=
  if input.entity != .company then [] else
  let raw := (TaxKernel.K.«paymentsAbroad».arr (input.raw.getObjValD TaxKernel.K.«company».name)).toList
  (input.company.paymentsAbroad.zip raw).zipIdx.filterMap fun ((payment, record), index) => do
    if payment.kind != .dividend || payment.amount ≤ 0 then none else
    let status ← (record.getObjVal? TaxKernel.K.«beneficialOwner».name).toOption
    if status.getBool?.toOption == some true then none else some (WhtRead.event index payment) -- Income Tax Act s. 45(a)–(b)

def family (original : Family) : Family :=
  if (original.id != some NaGlobal.FamilyIds.fam1200NormalTaxOnCompanies) then original else
  { original with run := fun args input previous => Id.run do
      let unresolved := unresolvedOwners input
      let originalLines := original.run args input previous
      let lines := if unresolved.isEmpty then originalLines else originalLines.filter fun line =>
        !(line.bearer == .withheld && line.tax == NaGlobal.whtR.name && unresolved.contains line.event)
      let share := profitShare input
      if let .ok none := share then return lines
      return lines.filterMap fun line => Id.run do
        if line.bearer != .withheld || line.tax != NaGlobal.whtR.name || line.base ≤ 0 then return some line
        let some rule := NaGlobal.whtR.rules.find? (fun rule => rule.kind == .dividend && rule.chargeId.isSome && line.chargeId == rule.chargeId) | return some line
        match share with
        | .error _ => return none
        | .ok none => return some line
        | .ok (some (domestic, worldwide, basis)) =>
          let scaled := pos line.base * domestic
          let gross := scaled * rule.rateBp / (worldwide * BP)
          let citation := line.statute ++ s!"; ITA s. 46(1)-(2): Namibian/worldwide net profits {domestic}/{worldwide} as {basis}"
          return some { line with relieved := scaled / worldwide, gross := gross, due := pos (gross - line.credit), statute := citation } }

def notes (input : CanonGlobal) : List String :=
  let missing := (unresolvedOwners input).map fun event => event ++ ": beneficial owner and its capital holding not identified; dividend withholding not computed (Income Tax Act ss. 42, 45)"
  missing ++ match profitShare input with
  | .error reason => ["Non-resident shareholders' tax: " ++ reason ++ "; dividend withholding not computed for the mixed-source payer (Income Tax Act ss. 42, 45, 46)"]
  | .ok _ => []

end NaGlobal.DividendSource
