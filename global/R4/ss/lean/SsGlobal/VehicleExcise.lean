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


/- Financial Act 2024/25 Sch. 1(A) item 7, FY2024/25 column: 87.02 "10% 10%", 87.03 "20% 25%", 87.04 "10% . 10%", 87.07 "5%",
   87.11 25 % (the FA 2024/25 OCR line reads "20% 5%"; the "CURRENT" (FY2024/25) column of the MoFP Draft Finance Bill 2025/26,
   law/draft_finance_bill_2025-26_mofp_20261213.txt, prints "87.11 ... 25% 25%", so 25 % is read). Customs value 1,234,567:
   10 % = 123,456.7 -> 123,456; 25 % = 308,641.75 -> 308,641; 5 % = 61,728.35 -> 61,728. -/
-- provenance: statute (Financial Act 2024/25 Schedule 1(A) item 7, chapter 87)
#guard (match Lean.Json.parse "{\"good\":\"other\",\"hs\":\"8702.10.00\",\"date\":\"2025-03-15\",\"event\":\"importCompleted\",\"destinationCountry\":\"SS\",\"importUse\":\"finishedGoods\",\"customsValue\":1234567}" with
  | .ok l => (match tariff? l with | some (h, r) => (assessment l 1 h r).toOption.map (·.due) | none => none) | .error _ => none) == some 123456
#guard (match Lean.Json.parse "{\"good\":\"other\",\"hs\":\"8703.10.00\",\"date\":\"2025-03-15\",\"event\":\"importCompleted\",\"destinationCountry\":\"SS\",\"importUse\":\"finishedGoods\",\"customsValue\":1234567}" with
  | .ok l => (match tariff? l with | some (h, r) => (assessment l 1 h r).toOption.map (·.due) | none => none) | .error _ => none) == some 308641
#guard (match Lean.Json.parse "{\"good\":\"other\",\"hs\":\"8704.10.00\",\"date\":\"2025-03-15\",\"event\":\"importCompleted\",\"destinationCountry\":\"SS\",\"importUse\":\"finishedGoods\",\"customsValue\":1234567}" with
  | .ok l => (match tariff? l with | some (h, r) => (assessment l 1 h r).toOption.map (·.due) | none => none) | .error _ => none) == some 123456
#guard (match Lean.Json.parse "{\"good\":\"other\",\"hs\":\"8707.10.00\",\"date\":\"2025-03-15\",\"event\":\"importCompleted\",\"destinationCountry\":\"SS\",\"importUse\":\"finishedGoods\",\"customsValue\":1234567}" with
  | .ok l => (match tariff? l with | some (h, r) => (assessment l 1 h r).toOption.map (·.due) | none => none) | .error _ => none) == some 61728
#guard (match Lean.Json.parse "{\"good\":\"other\",\"hs\":\"8711.10.00\",\"date\":\"2025-03-15\",\"event\":\"importCompleted\",\"destinationCountry\":\"SS\",\"importUse\":\"finishedGoods\",\"customsValue\":1234567}" with
  | .ok l => (match tariff? l with | some (h, r) => (assessment l 1 h r).toOption.map (·.due) | none => none) | .error _ => none) == some 308641

end SsGlobal.VehicleExcise
