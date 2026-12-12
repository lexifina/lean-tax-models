import TaxKernel.Global2.Records
import TaxKernel.Global2.MultiYear
import TaxKernel.Keys
import TaxKernel.KeyRead

namespace SsGlobal.ExciseEvent
open Lean TaxKernel TaxKernel.Global

private def amount (line : Json) (field : String) : Except String Int :=
  match readKey line field readNumVal with
  | .num value => .ok value
  | _ => .error s!"nonnegative {field} required"

def assessedValue (line : Json) : Except String Int := do
  let day := TaxKernel.K.«date».str line
  if (dateKey? day).isNone || (isoYmd? day).isNone then throw "valid release or import completion date required"
  if day ≥ "2025-07-01" then throw "no enacted successor read from 1 July 2025"
  if day < "2025-01-01" then throw "event before the verified model window"
  match TaxKernel.K.«event».str line with
  | "productionRelease" => do
    if TaxKernel.K.«originCountry».str line != "SS" then throw "release of goods produced in South Sudan required"
    let price ← amount line "manufacturerSellingPrice"
    let market ← amount line "fairMarketValue"
    pure (max price market)
  | "importCompleted" => do
    if TaxKernel.K.«destinationCountry».str line != "SS" then throw "completion of import into South Sudan required"
    if TaxKernel.K.«importUse».str line != "finishedGoods" then throw "finished goods not imported for further production required"
    amount line "customsValue"
  | _ => throw "production release or completed import required"

end SsGlobal.ExciseEvent
