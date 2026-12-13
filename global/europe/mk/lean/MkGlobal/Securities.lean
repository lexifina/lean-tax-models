import MkGlobal.Residence
import TaxKernel.Keys
import TaxKernel.KeyRead
import MkGlobal.FamilyIds

namespace MkGlobal.Securities
open Lean TaxKernel TaxKernel.Global

private def checkSale (year : Nat) (record : Json) : Except String (Nat × Nat × Nat) := do
  let sold ← Residence.dateParts record "date"
  if sold.1 != year then throw "sale date must fall inside the rule year"
  return sold

private def key (parts : Nat × Nat × Nat) : Nat :=
  parts.1 * 10000 + parts.2.1 * 100 + parts.2.2

private def classify (year : Nat) (disposal : Disposal) (record : Json) : Except String Bool := do
  if !([.listedShares, .unlistedShares, .bonds].contains disposal.kind) then return true
  let method := TaxKernel.K.«acquisitionMethod».readText record
  let issuer := TaxKernel.K.«issuerClass».readText record
  if disposal.gain > 0 && (match method, issuer with
      | .text "initialPublicOffering", _ => true
      | _, .text "MKStateLongTermDebtSecurity" => disposal.kind == .bonds
      | _, _ => false) then
    if (TaxKernel.K.«date».propVal record).isSome then
      let sold ← checkSale year record
      if (TaxKernel.K.«acquired».propVal record).isSome then
        let acquired ← Residence.dateParts record "acquired"
        if key acquired > key sold then throw "sale date precedes acquisition"
    return false
  match method with
  | .text "firstOrderInheritance" | .text "firstOrderGift" | .text "inheritance" | .text "gift" =>
    let predecessor ← Residence.dateParts record "predecessorAcquired"
    let acquired ← Residence.dateParts record "acquired"
    let sold ← checkSale year record
    if key predecessor > key acquired || key acquired > key sold then
      throw "predecessor, acquisition and sale dates are out of order"
    return decide (predecessor.1 ≥ 2023)
  | _ => return true

private def read (g : CanonGlobal) : List (Except String Bool × Disposal) :=
  let records := (TaxKernel.K.«disposals».arr g.raw).toList
  if g.entity != .household || !([2025, 2026].contains g.year) || g.disposals.length != records.length then [] else
    (g.disposals.zip records).map fun (disposal, record) => (classify g.year disposal record, disposal)

private def keep (result : Except String Bool) : Bool := result.toOption == some true

private def wrap (model : GlobalModel) : GlobalModel :=
  { model with
    families := model.families.map fun family =>
      if (family.id != some MkGlobal.FamilyIds.fam1100AgentF2) then family else
      { family with run := fun args g previous =>
          let parsed := read g
          let kept := if parsed.isEmpty then g.disposals else
            parsed.filterMap fun (result, disposal) => if keep result then some disposal else none
          if kept.length == g.disposals.length then family.run args g previous else
            let records := (TaxKernel.K.«disposals».arr g.raw).toList
            let filtered := (parsed.zip records).filterMap fun ((result, _), record) =>
              if keep result then some record else none
            let raw := g.raw.setObjVal! TaxKernel.K.«disposals».name (Json.arr filtered.toArray)
            family.run args { g with disposals := kept, raw } previous },
    unsupported := fun args g => model.unsupported args g ++
      ((read g).zipIdx.filterMap fun ((result, _), index) =>
        match result with
        | .ok _ => none
        | .error why => some s!"MK securities disposal {index + 1}: {why}; tax not computed for this disposal") }

def dated (model : DatedModel) : DatedModel :=
  { model with base := wrap model.base, years := model.years.map wrap }

end MkGlobal.Securities
