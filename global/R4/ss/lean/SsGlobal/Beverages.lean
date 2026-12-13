import SsGlobal.Consumption
import SsGlobal.ExciseEvent
import TaxKernel.Global2.Customs
import TaxKernel.Global2.Records
import TaxKernel.Global2.MultiYear
import TaxKernel.Keys
import TaxKernel.KeyRead
import SsGlobal.FamilyIds

namespace SsGlobal.Beverages
open Lean TaxKernel TaxKernel.Global

private def tariff? (line : Json) : Option (String × Int) := do
  let code ← hsNormalize (TaxKernel.K.«hs».str line)
  let tariffs : List (String × Int) :=
    [("20.09", 5), ("22.01", 15), ("22.02", 5), ("22.03", 50), ("22.04", 50),
     ("22.05", 50), ("22.06", 50), ("22.07", 100), ("22.08", 100), ("27.10", 5)]
  tariffs.find? fun (heading, _) => hsCovers heading code

private def alcoholicHeading (heading : String) : Bool :=
  ["22.03", "22.04", "22.05", "22.06", "22.07", "22.08"].contains heading

private def agreementExcluded (line : Json) (heading : String) : Bool :=
  ["22.03", "22.04", "22.05", "22.06", "22.08"].contains heading ||
    (heading == "22.07" && ((hsNormalize (TaxKernel.K.«hs».str line)).any (hsCovers "22.07.10.30" ·)))

private def assessment (line : Json) (index : Nat) (heading : String) (rate : Int) : Except String Charge := do
  let good := TaxKernel.K.«good».str line "other"
  let petroleum := heading == "27.10"
  let compatible := if petroleum then good == "petrol" || good == "diesel"
    else if alcoholicHeading heading then
      match heading with
      | "22.03" => good == "beer"
      | "22.07" | "22.08" => good == "spirits"
      | _ => good == "wine"
    else good == "nonAlcoholic" || (good == "water" && heading != "20.09")
  if good != "other" && !compatible then throw "HS heading does not match basket category"
  let value ← ExciseEvent.assessedValue line
  let exempt ← match TaxKernel.K.«agreementExempt».propVal line with
  | none | some (.bool false) => pure false
  | some (.bool true) =>
    if petroleum then pure true
    else if agreementExcluded line heading then pure false
    else throw "agreement relief scope for this heading not verified"
  | some _ => throw "agreementExempt must be a boolean"
  let name := if petroleum then "Excise duty on classified petroleum oils"
    else if heading == "22.07" then "Excise duty on classified ethyl alcohol"
    else if alcoholicHeading heading then "Excise duty on classified alcoholic beverages"
    else "Excise duty on classified non-alcoholic beverages"
  let agreementCitation := if agreementExcluded line heading then "; Taxation Act 2009 s. 97" else ""
  return charge .excise name value (fun base => if exempt then 0 else base) (fun base => base * rate / 100)
    (event := s!"consumption item {index}") (bearer := .consumer)
    (statute := s!"Financial Act 2024/25 ss. 16–18 and Schedule 1 replacement item 7, HS {heading}, {rate}% in January–June 2025; Taxation Act 2009 s. 102(a)–(b){agreementCitation}")

private def assessments (g : CanonGlobal) : List (Nat × String × Except String Charge) :=
  let lines := (TaxKernel.K.«consumption».arr g.raw).toList
  (lines.take g.consumption.length).zipIdx.filterMap fun (line, index) =>
    (tariff? line).map fun (heading, rate) => (index + 1, heading, assessment line (index + 1) heading rate)

private def legacyBasket (g : CanonGlobal) : CanonGlobal :=
  let lines := TaxKernel.K.«consumption».arr g.raw
  { g with consumption := g.consumption.zipIdx.map fun (item, index) =>
      if (tariff? (lines.getD index Json.null)).isSome then { item with good := .other } else item }

private def withBeverages (model : GlobalModel) : GlobalModel :=
  { model with
    families := model.families.map fun family =>
      if (family.id != some SsGlobal.FamilyIds.fam5121ExciseDuty) then family else
        { family with run := fun args g prev => family.run args (legacyBasket g) prev ++
            (assessments g).filterMap fun (_, _, result) => result.toOption },
    unsupported := fun args g => model.unsupported args g ++ (assessments g).filterMap fun (index, heading, result) =>
      match result with
      | .ok _ => none
      | .error reason =>
        let kind := if heading == "27.10" then "Petroleum" else "Beverage"
        some s!"5121 {kind} excise: consumption item {index}: {reason} (grade C)" }

def dated (model : DatedModel) : DatedModel :=
  { model with base := withBeverages model.base, years := model.years.map withBeverages }


/- Financial Act 2024/25 Sch. 1(A) item 7 (law/fa2425_ocr1-45_20261213.txt; FY2024/25 column, confirmed by the "CURRENT" column of
   the MoFP Draft Finance Bill 2025/26): 20.09 "5% 5%", 22.01 "10%, 15%", 22.02 "5% 5%", 22.03 "50% 50%", 22.04 50 %, 22.05 "50% 50%",
   22.06 "50% 50%", 22.07 "100% 100%", 22.08 "100% 100%", 27.10 "5% 5%". Customs value 1,234,567:
   5 % = 61,728.35 -> 61,728; 15 % = 185,185.05 -> 185,185; 50 % = 617,283.5 -> 617,283; 100 % = 1,234,567. -/
-- provenance: statute (Financial Act 2024/25 Schedule 1(A) item 7, chapters 20, 22 and 27)
#guard (match Lean.Json.parse "{\"good\":\"other\",\"hs\":\"2009.00.00\",\"date\":\"2025-03-15\",\"event\":\"importCompleted\",\"destinationCountry\":\"SS\",\"importUse\":\"finishedGoods\",\"customsValue\":1234567}" with
  | .ok l => (match tariff? l with | some (h, r) => (assessment l 1 h r).toOption.map (·.due) | none => none) | .error _ => none) == some 61728
#guard (match Lean.Json.parse "{\"good\":\"other\",\"hs\":\"2201.00.00\",\"date\":\"2025-03-15\",\"event\":\"importCompleted\",\"destinationCountry\":\"SS\",\"importUse\":\"finishedGoods\",\"customsValue\":1234567}" with
  | .ok l => (match tariff? l with | some (h, r) => (assessment l 1 h r).toOption.map (·.due) | none => none) | .error _ => none) == some 185185
#guard (match Lean.Json.parse "{\"good\":\"other\",\"hs\":\"2202.00.00\",\"date\":\"2025-03-15\",\"event\":\"importCompleted\",\"destinationCountry\":\"SS\",\"importUse\":\"finishedGoods\",\"customsValue\":1234567}" with
  | .ok l => (match tariff? l with | some (h, r) => (assessment l 1 h r).toOption.map (·.due) | none => none) | .error _ => none) == some 61728
#guard (match Lean.Json.parse "{\"good\":\"other\",\"hs\":\"2203.00.00\",\"date\":\"2025-03-15\",\"event\":\"importCompleted\",\"destinationCountry\":\"SS\",\"importUse\":\"finishedGoods\",\"customsValue\":1234567}" with
  | .ok l => (match tariff? l with | some (h, r) => (assessment l 1 h r).toOption.map (·.due) | none => none) | .error _ => none) == some 617283
#guard (match Lean.Json.parse "{\"good\":\"other\",\"hs\":\"2204.00.00\",\"date\":\"2025-03-15\",\"event\":\"importCompleted\",\"destinationCountry\":\"SS\",\"importUse\":\"finishedGoods\",\"customsValue\":1234567}" with
  | .ok l => (match tariff? l with | some (h, r) => (assessment l 1 h r).toOption.map (·.due) | none => none) | .error _ => none) == some 617283
#guard (match Lean.Json.parse "{\"good\":\"other\",\"hs\":\"2205.00.00\",\"date\":\"2025-03-15\",\"event\":\"importCompleted\",\"destinationCountry\":\"SS\",\"importUse\":\"finishedGoods\",\"customsValue\":1234567}" with
  | .ok l => (match tariff? l with | some (h, r) => (assessment l 1 h r).toOption.map (·.due) | none => none) | .error _ => none) == some 617283
#guard (match Lean.Json.parse "{\"good\":\"other\",\"hs\":\"2206.00.00\",\"date\":\"2025-03-15\",\"event\":\"importCompleted\",\"destinationCountry\":\"SS\",\"importUse\":\"finishedGoods\",\"customsValue\":1234567}" with
  | .ok l => (match tariff? l with | some (h, r) => (assessment l 1 h r).toOption.map (·.due) | none => none) | .error _ => none) == some 617283
#guard (match Lean.Json.parse "{\"good\":\"other\",\"hs\":\"2207.00.00\",\"date\":\"2025-03-15\",\"event\":\"importCompleted\",\"destinationCountry\":\"SS\",\"importUse\":\"finishedGoods\",\"customsValue\":1234567}" with
  | .ok l => (match tariff? l with | some (h, r) => (assessment l 1 h r).toOption.map (·.due) | none => none) | .error _ => none) == some 1234567
#guard (match Lean.Json.parse "{\"good\":\"other\",\"hs\":\"2208.00.00\",\"date\":\"2025-03-15\",\"event\":\"importCompleted\",\"destinationCountry\":\"SS\",\"importUse\":\"finishedGoods\",\"customsValue\":1234567}" with
  | .ok l => (match tariff? l with | some (h, r) => (assessment l 1 h r).toOption.map (·.due) | none => none) | .error _ => none) == some 1234567
#guard (match Lean.Json.parse "{\"good\":\"other\",\"hs\":\"2710.00.00\",\"date\":\"2025-03-15\",\"event\":\"importCompleted\",\"destinationCountry\":\"SS\",\"importUse\":\"finishedGoods\",\"customsValue\":1234567}" with
  | .ok l => (match tariff? l with | some (h, r) => (assessment l 1 h r).toOption.map (·.due) | none => none) | .error _ => none) == some 61728

end SsGlobal.Beverages
