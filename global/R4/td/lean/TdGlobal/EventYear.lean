import TaxKernel.Global.LineGuard

namespace TdGlobal.EventYear
open Lean TaxKernel.Global

def ofRow (fallback : Nat) (row : Json) : Option Nat := do
  let year ← match row.getObjVal? "date" with
    | .error _ => some fallback
    | .ok value => do
      let text ← value.getStr?.toOption
      if validDate text then dateYear? text else none
  if year == 2025 || year == 2026 then some year else none

end TdGlobal.EventYear
