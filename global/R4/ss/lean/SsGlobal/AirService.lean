import TaxKernel.Global2.Records
import TaxKernel.Global2.MultiYear
import TaxKernel.Keys
import TaxKernel.KeyRead

namespace SsGlobal.AirService
open Lean TaxKernel TaxKernel.Global

private def serviceRate? (line : Json) : Option Int :=
  if TaxKernel.K.«good».str line != "transport" then none else
  match TaxKernel.K.«sub».str line with
  | "scheduledAir" => some 15
  | "charterAir" => some 20
  | _ => none

private def amount (line : Json) (field : String) : Except String Int :=
  match readKey line field readNumVal with
  | .num value => .ok value
  | _ => .error s!"nonnegative {field} required"

private def assessment (line : Json) (index : Nat) (rate : Int) : Except String Charge := do
  let day := TaxKernel.K.«date».str line
  if (dateKey? day).isNone || (isoYmd? day).isNone then throw "valid boarding or loading date required"
  if day ≥ "2025-07-01" then throw "no enacted successor read from 1 July 2025"
  if day < "2025-01-01" then throw "event before the verified model window"
  if !["passengerBoarding", "cargoLoading"].contains (TaxKernel.K.«event».str line) then
    throw "passenger boarding or loading of cargo required"
  let origin := TaxKernel.K.«originCountry».str line
  if origin.isEmpty then throw "originCountry required"
  if origin != "SS" then throw "origin outside modelled scope"
  let paid ← amount line "serviceConsideration"
  let market ← amount line "fairMarketValue"
  let exempt ← match TaxKernel.K.«agreementExempt».propVal line with
    | none => pure false
    | some (.bool applies) => pure applies
    | some _ => throw "agreementExempt must be a boolean"
  return charge .excise "Air service excise" (max paid market) (fun base => if exempt then 0 else base)
    (fun base => base * rate / 100) (event := s!"air service {index}") (bearer := .consumer)
    (statute := "Financial Act 2024/25 ss. 16–18 and Schedule 1 replacement item 7: scheduled air transportation 15%, air charter 20%, on the higher of consideration and market value for services provided in South Sudan (January–June 2025)")

private def assessments (g : CanonGlobal) : List (Nat × Except String Charge) :=
  ((TaxKernel.K.«consumption».arr g.raw).toList.zipIdx).filterMap fun (line, index) =>
    (serviceRate? line).map fun rate => (index + 1, assessment line (index + 1) rate)

private def family : Family :=
  { name := "Air service excise", covers := [], run := fun _ g _ =>
    (assessments g).filterMap fun (_, result) => result.toOption }

private def withAirService (model : GlobalModel) : GlobalModel :=
  { model with
    families := model.families ++ [family],
    unsupported := fun args g => model.unsupported args g ++ (assessments g).filterMap fun (index, result) =>
      match result with
      | .ok _ => none
      | .error reason => some s!"5121 Air service excise: consumption item {index}: {reason} (grade C)" }

def dated (model : DatedModel) : DatedModel :=
  { model with base := withAirService model.base, years := model.years.map withAirService }

private def tjS (s : String) : CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => (match TaxKernel.Global.parseGlobal j with | .ok g => g | .error _ => default)
  | .error _ => default

/- Financial Act 2024/25 Sch. 1(A) item 7 (law/fa2425_ocr1-45_20261213.txt): "Air, scheduled ... 15% 15%", "Air charter ... 20% 20%".
   Consideration 1,234,567 (market value 1,000,000, so the higher is 1,234,567): 15 % = 185,185.05 -> 185,185; 20 % = 246,913.4 -> 246,913. -/
-- provenance: statute (Financial Act 2024/25 Schedule 1(A) item 7, air transport rows)
#guard ((family.run [] (tjS "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"transport\",\"sub\":\"scheduledAir\",\"date\":\"2025-03-15\",\"event\":\"passengerBoarding\",\"originCountry\":\"SS\",\"serviceConsideration\":1234567,\"fairMarketValue\":1000000}]}") []).map (·.due)) == [185185]
#guard ((family.run [] (tjS "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"transport\",\"sub\":\"charterAir\",\"date\":\"2025-03-15\",\"event\":\"passengerBoarding\",\"originCountry\":\"SS\",\"serviceConsideration\":1234567,\"fairMarketValue\":1000000}]}") []).map (·.due)) == [246913]

end SsGlobal.AirService
