import WsGlobal.Model
import TaxKernel.Global2.ExciseRule

/-! # Statutory excise classification

The optional per-line facts select the product class determined by the excise schedule or state that a statutory
use/destination exemption has already been established. Absent classification and false/absent exemption are neutral.
Only `.excise` charges are taken from the adjusted run; VAT and every other charge remain from the original run.
-/
namespace WsGlobal.ExciseConcepts
open TaxKernel TaxKernel.Global Lean

def consumptionJs (g : CanonGlobal) : List Json := (arrField g.raw "consumption").toList

def adjustedSpend (s : Spend) (j : Json) : Spend :=
  if boolField j "exciseExempt" then { s with amount := 0, quantity := 0 }
  else match j.getObjVal? "exciseGood" with
    | .ok (.str good) => { s with good := Good.ofString good }
    | _ => s

def adjustedJson (j : Json) : Json :=
  let j := if boolField j "exciseExempt" then j.setObjVal! "massG" (toJson (0 : Int)) else j
  match j.getObjVal? "exciseGood" with
  | .ok (.str good) =>
      if Good.ofString good == .other && good != "other" then j.setObjVal! "sub" (.str good) else j
  | _ => j

def align : List Spend → List Json → List Spend
  | s :: ss, j :: js => adjustedSpend s j :: align ss js
  | ss, _ => ss

def active (g : CanonGlobal) : Bool :=
  (consumptionJs g).any fun j => boolField j "exciseExempt" || (strField j "exciseGood" != "")

def adjusted (g : CanonGlobal) : CanonGlobal :=
  let js := consumptionJs g
  { g with consumption := align g.consumption js,
           raw := g.raw.setObjVal! "consumption" (Json.arr (js.map adjustedJson).toArray) }

def wrapFamily (f : Family) : Family :=
  if f.covers.contains .excise then
    { f with run := fun args g previous =>
        if active g then
          let original := f.run args g previous
          let changed := f.run args (adjusted g) previous
          original.filter (fun c => c.oecd != .excise) ++ changed.filter (fun c => c.oecd == .excise)
        else f.run args g previous }
  else f

def wrap (m : GlobalModel) : GlobalModel := { m with families := m.families.map wrapFamily }
def dated (d : DatedModel) : DatedModel := { base := wrap d.base, years := d.years.map wrap }

end WsGlobal.ExciseConcepts
