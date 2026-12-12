import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

namespace RwGlobal.CapitalPeriod
open Lean TaxKernel TaxKernel.Global

private def calendar (year : Nat) (value : Json) : Option Bool :=
  match value with
  | .null => some true
  | .str text => if validDate text then some (dateYear? text == some year) else none
  | _ => none

private def period (g : CanonGlobal) (record : Json) : Option Bool :=
  let explicit := (record.getObjVal? TaxKernel.K.«date».name).toOption.getD Json.null
  let fallback := (g.raw.getObjVal? TaxKernel.K.«date».name).toOption.getD Json.null
  calendar g.year (if explicit == Json.null then fallback else explicit)

private def decisions (g : CanonGlobal) (kind : IncomeKind) : List (String × Option Bool × Int) :=
  if g.entity == .company then [] else
  let records := TaxKernel.K.«incomes».arr g.raw
  g.incomes.zipIdx.filterMap fun (item, index) => do
    guard (item.kind == kind && !item.foreign)
    let record ← records[index]?
    return (s!"income {index + 1} ({kind.name})", period g record, item.amount)

def restrict (kind : IncomeKind) (original : Family) : Family :=
  { original with run := fun args g prior =>
      let excluded := (decisions g kind).filterMap fun (event, result, _) =>
        if result == some true then none else some event
      (original.run args g prior).filter fun entry => !excluded.contains entry.event }

def notes (g : CanonGlobal) : List String :=
  ([IncomeKind.dividend, .interest].flatMap (decisions g)).filterMap fun (event, result, amount) =>
    if result.isNone && amount > 0 then
      some s!"{event}: payment date is not a calendar date; withholding not computed (Law 027/2022 arts. 8, 60)"
    else none

end RwGlobal.CapitalPeriod
