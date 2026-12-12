import KhGlobal.PrivateReceipts
import TaxKernel.Keys
import TaxKernel.KeyRead

/-! Preserve the country salary-scope diagnostics after both dated plans.
The calculation and statutory conditions live in KhTax.Basic; this module only
transports its diagnostic strings to the global output. -/
namespace KhGlobal.SalaryScope
open TaxKernel TaxKernel.Global Lean

def messages (j : Json) : List String :=
  (TaxKernel.K.«unsupported».arr j).toList.filterMap fun x =>
    match x.getStr? with
    | .ok s => if s.startsWith "nonresident salary " then some s else none
    | .error _ => none

def wrapModel (m : GlobalModel) : GlobalModel :=
  { m with unsupported := fun args g =>
      let prior := m.unsupported args g
      prior ++ (messages (m.pit args g.household)).filter (fun s => !prior.contains s) }
def wrap (d : DatedModel) : DatedModel :=
  { d with base := wrapModel d.base, years := d.years.map wrapModel }
end KhGlobal.SalaryScope
