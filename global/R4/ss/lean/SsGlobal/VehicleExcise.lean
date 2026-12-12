import SsGlobal.ExciseEvent
import TaxKernel.Global2.Customs
import TaxKernel.Keys
import TaxKernel.KeyRead

namespace SsGlobal.VehicleExcise
open Lean TaxKernel TaxKernel.Global

private def tariff? (line : Json) : Option (String × Int) := do
  let code ← hsNormalize (TaxKernel.K.«hs».str line)
  let tariffs : List (String × Int) := [("87.02", 10), ("87.03", 25), ("87.04", 10), ("87.07", 5), ("87.11", 25)]
  hsBest tariffs code

private def assessment (line : Json) (index : Nat) (heading : String) (rate : Int) : Except String Charge := do
  if TaxKernel.K.«good».str line "other" != "other" then throw "HS heading does not match basket category"
  let value ← ExciseEvent.assessedValue line
  let exempt ← match TaxKernel.K.«agreementExempt».propVal line with
    | none => pure false
    | some (.bool qualifies) => pure qualifies
    | some _ => throw "agreementExempt must be a boolean"
  return charge .excise "Excise duty on classified vehicles and bodies" value
    (fun base => if exempt then 0 else base) (fun base => base * rate / 100)
    (event := s!"consumption item {index}") (bearer := .consumer)
    (statute := s!"Financial Act 2024/25 ss. 16–18 and Schedule 1 replacement item 7, HS {heading}, {rate}% in January–June 2025; Taxation Act 2009 s. 102(a)–(b)")

private def assessments (modelInput : CanonGlobal) : List (Nat × Except String Charge) :=
  let lines := (TaxKernel.K.«consumption».arr modelInput.raw).toList
  (lines.take modelInput.consumption.length).zipIdx.filterMap fun (line, index) =>
    (tariff? line).map fun (heading, rate) => (index + 1, assessment line (index + 1) heading rate)

private def family : Family :=
  { name := "Excise duty on classified vehicles and bodies", covers := [], run := fun _ modelInput _ =>
    (assessments modelInput).filterMap fun (_, result) => result.toOption }

private def withVehicleExcise (model : GlobalModel) : GlobalModel :=
  { model with
    families := model.families ++ [family],
    unsupported := fun args modelInput => model.unsupported args modelInput ++ (assessments modelInput).filterMap fun (index, result) =>
      match result with
      | .ok _ => none
      | .error reason => some s!"5121 Vehicle excise: consumption item {index}: {reason} (grade C)" }

def dated (model : DatedModel) : DatedModel :=
  { model with base := withVehicleExcise model.base, years := model.years.map withVehicleExcise }

end SsGlobal.VehicleExcise
