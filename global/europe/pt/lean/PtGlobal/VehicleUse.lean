import TaxKernel.Canon
import TaxKernel.Keys
import TaxKernel.KeyRead

namespace PtGlobal.VehicleUse
open TaxKernel Lean

def ageFactor (age : Nat) : Int :=
  ([10000, 8000, 6500, 5500, 4500, 3500, 3000, 2500, 2000, 1500] : List Int).getD age 1000  -- Portaria n.º 383/2003, tabela anexa.

def incomeCents? (adult : Json) : Option Int := do
  guard (TaxKernel.K.«companyCarWrittenPrivateUse».bool adult)
  let cost ← (adult.getObjValAs? Int "companyCarAcquisitionCost").toOption.orElse fun _ =>
    (adult.getObjValAs? Int "companyCarListPrice").toOption
  let marketScaled ← match (adult.getObjValAs? Nat "companyCarAgeOnJanuary1").toOption with
    | some age => some (max 0 cost * ageFactor age)
    | none => (adult.getObjValAs? Int "companyCarMarketValueOnJanuary1").toOption.map fun value => max 0 value * 10000
  let months := min 12 (max 0 ((adult.getObjValAs? Int "companyCarMonthsUsed").toOption.getD 12))
  return (marketScaled * 75 * months + 500000) / 1000000  -- CIRS art. 24.º(5),(7): «0,75 % do seu valor de mercado ... pelo número de meses».

end PtGlobal.VehicleUse
