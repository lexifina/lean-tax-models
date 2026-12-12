import TaxKernel.Global2
import TdGlobal.OutboundDividend
import TaxKernel.Keys
import TaxKernel.KeyRead

namespace TdGlobal.InvoiceScope
open Lean TaxKernel TaxKernel.Global

def carriage (fallback : Nat) (row : Json) (importDefault := false) : Option Good := do
  let year ← EventYear.ofRow fallback row
  let imported ← match row.getObjVal? TaxKernel.K.«imported».name with
    | .error _ => some importDefault
    | .ok value => value.getBool?.toOption
  if imported then none else
    let service ← match row.getObjVal? TaxKernel.K.«transportService».name with
      | .error _ => some "carriage"
      | .ok value => value.getStr?.toOption
    let mode := TaxKernel.K.«transportMode».str row
    let route ← (TaxKernel.K.«routeCountries».arr row).toList.mapM (fun item => item.getStr?.toOption.map String.toUpper)
    if service != "carriage" || !["air", "road", "rail", "water"].contains mode || route.length < 2 ||
        route.head? != some "TD" || !route.all (fun state => state == "TD" || OutboundDividend.foreignState state) then none else
      if route.all (· == "TD") then return if year == 2026 && mode == "air" then .transport else .other
      if route.getLast? == some "TD" || (TaxKernel.K.«carrierCountry».str row).toUpper != "TD" then none else
        if year == 2025 || mode == "air" then some .transport else none

end TdGlobal.InvoiceScope
