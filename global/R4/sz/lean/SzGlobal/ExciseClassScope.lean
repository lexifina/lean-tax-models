import SzGlobal.Consumption
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

namespace SzGlobal.ExciseClassScope
open TaxKernel TaxKernel.Global

def coveredHs : Good → String
  | .beer => "22030090"
  | .wine => "22042141"
  | .spirits => "22083010"
  | .cigarettes => "24022090"
  | _ => ""

def outsideClass (line : Spend) (raw : Lean.Json) : Bool :=
  let covered := coveredHs line.good
  match hsNormalize (TaxKernel.K.«hs».str raw) with
  | some hs => covered != "" && hs.length ≥ 8 && !hs.startsWith covered && (line.quantity > 0 || line.amount > 0)
  | none => false

def basket (entity : CanonGlobal) : List (Spend × Bool) :=
  let raw := TaxKernel.K.«consumption».arr entity.raw
  entity.consumption.zipIdx.map fun (line, index) =>
    (line, outsideClass line (raw[index]?.getD Lean.Json.null))

def family (old : Family) : Family :=
  if old.name != SzGlobal.excise.name then old else
    { old with run := fun args entity previous =>
        let spending := (basket entity).map fun (line, outside) => if outside then { line with good := .other } else line
        old.run args { entity with consumption := spending } previous }

def notes (entity : CanonGlobal) : List String :=
  if (basket entity).any Prod.snd then
    ["5121 Eswatini excise: exact tariff classification outside the modelled product class; amount not modelled"]
  else []

def scope (year : GlobalModel) : GlobalModel :=
  { year with families := year.families.map family,
              unsupported := fun args entity => year.unsupported args entity ++ notes entity }

def dated (model : DatedModel) : DatedModel :=
  { model with base := scope model.base, years := model.years.map scope }

end SzGlobal.ExciseClassScope
