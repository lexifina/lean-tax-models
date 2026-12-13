import TaxKernel.Global2.Records
import TaxKernel.Global2.MultiYear
import TaxKernel.Keys
import TaxKernel.KeyRead

namespace SsGlobal.Insurance
open Lean TaxKernel TaxKernel.Global

private def amount (line : Json) (field : String) : Except String Int :=
  match readKey line field readNumVal with
  | .num value => .ok value
  | _ => .error s!"nonnegative {field} required"

private def assessment (line : Json) (index : Nat) : Except String Charge := do
  let day := TaxKernel.K.«date».str line
  if (dateKey? day).isNone || (isoYmd? day).isNone then throw "valid insurance service date required"
  if day ≥ "2025-07-01" then throw "no enacted successor read from 1 July 2025"
  if day < "2025-01-01" then throw "event before the verified model window"
  let country := TaxKernel.K.«serviceCountry».str line
  if country.isEmpty then throw "serviceCountry required"
  if country != "SS" then throw "service outside modelled scope"
  let premium ← amount line "serviceConsideration"
  let market ← amount line "fairMarketValue"
  let exempt ← match TaxKernel.K.«agreementExempt».propVal line with
    | none => pure false
    | some (.bool applies) => pure applies
    | some _ => throw "agreementExempt must be a boolean"
  return charge .excise "Insurance premium excise" (max premium market)
    (fun base => if exempt then 0 else base) (fun base => base * 10 / 100)
    (event := s!"insurance service {index}") (bearer := .consumer)
    (statute := "Financial Act 2024/25 ss. 16–18 and Schedule 1 replacement item 7: insurance premiums 10%, on the higher of consideration and market value for services provided in South Sudan (January–June 2025)")

private def hasPremium (line : Json) : Bool :=
  match TaxKernel.K.«amount».propVal line with
  | some (.num value) => numToInt value != 0
  | _ => false

private def assessments (g : CanonGlobal) : List (Nat × Except String Charge) :=
  ((TaxKernel.K.«consumption».arr g.raw).toList.zipIdx).filterMap fun (line, index) =>
    if TaxKernel.K.«good».str line == "insurance" &&
      (hasPremium line || ["serviceCountry", "serviceConsideration", "fairMarketValue"].any
        (fun field => (propVal line field).isSome)) then
      some (index + 1, assessment line (index + 1))
    else none

private def family : Family :=
  { name := "Insurance premium excise", covers := [], run := fun _ g _ =>
    (assessments g).filterMap fun (_, result) => result.toOption }

private def withInsurance (model : GlobalModel) : GlobalModel :=
  { model with
    families := model.families ++ [family],
    unsupported := fun args g => model.unsupported args g ++ (assessments g).filterMap fun (index, result) =>
      match result with
      | .ok _ => none
      | .error reason => some s!"5121 Insurance premium excise: consumption item {index}: {reason} (grade C)" }

def dated (model : DatedModel) : DatedModel :=
  { model with base := withInsurance model.base, years := model.years.map withInsurance }

private def tjS (s : String) : CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => (match TaxKernel.Global.parseGlobal j with | .ok g => g | .error _ => default)
  | .error _ => default

/- Financial Act 2024/25 Sch. 1(A) item 7: "Insurance premiums ... 10% 10%". Premium 1,234,567 > market 1,000,000: 10 % = 123,456.7 -> 123,456. -/
-- provenance: statute (Financial Act 2024/25 Schedule 1(A) item 7, insurance premiums row)
#guard ((family.run [] (tjS "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"insurance\",\"amount\":1234567,\"date\":\"2025-03-15\",\"serviceCountry\":\"SS\",\"serviceConsideration\":1234567,\"fairMarketValue\":1000000}]}") []).map (·.due)) == [123456]

end SsGlobal.Insurance
