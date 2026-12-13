import TaxKernel.Global2.Customs
import TaxKernel.Global2.Records
import TaxKernel.Global2.MultiYear
import TaxKernel.Keys
import TaxKernel.KeyRead

namespace SsGlobal.CareGoods
open Lean TaxKernel TaxKernel.Global

private def heading? (line : Json) : Option String := do
  let code ← hsNormalize (TaxKernel.K.«hs».str line)
  ["33.03", "33.04", "33.05", "33.07"].find? (hsCovers · code)

private def amount (line : Json) (field : String) : Except String Int :=
  match readKey line field readNumVal with
  | .num value => .ok value
  | _ => .error s!"nonnegative {field} required"

private def assessment (line : Json) (index : Nat) (heading : String) : Except String Charge := do
  if TaxKernel.K.«good».str line "other" != "other" then throw "HS heading does not match basket category"
  let day := TaxKernel.K.«date».str line
  if (dateKey? day).isNone || (isoYmd? day).isNone then throw "valid release or import completion date required"
  if day ≥ "2025-07-01" then throw "no enacted successor read from 1 July 2025"
  if day < "2025-01-01" then throw "event before the verified model window"
  let value ← match TaxKernel.K.«event».str line with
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
  let exempt ← match TaxKernel.K.«agreementExempt».propVal line with
    | none => pure false
    | some (.bool applies) => pure applies
    | some _ => throw "agreementExempt must be a boolean"
  return charge .excise "Excise duty on perfumery and related preparations" value
    (fun base => if exempt then 0 else base) (fun base => base * 25 / 100)
    (event := s!"consumption item {index}") (bearer := .consumer)
    (statute := s!"Financial Act 2024/25 ss. 16–18 and Schedule 1 replacement item 7, HS {heading}, 25% in January–June 2025; Taxation Act 2009 s. 102(a)–(b)")

private def assessments (g : CanonGlobal) : List (Nat × Except String Charge) :=
  ((TaxKernel.K.«consumption».arr g.raw).toList.zipIdx).filterMap fun (line, index) =>
    (heading? line).map fun heading => (index + 1, assessment line (index + 1) heading)

private def family : Family :=
  { name := "Excise duty on perfumery and related preparations", covers := [], run := fun _ g _ =>
    (assessments g).filterMap fun (_, result) => result.toOption }

private def withCareGoods (model : GlobalModel) : GlobalModel :=
  { model with
    families := model.families ++ [family],
    unsupported := fun args g => model.unsupported args g ++ (assessments g).filterMap fun (index, result) =>
      match result with
      | .ok _ => none
      | .error reason => some s!"5121 Perfumery excise: consumption item {index}: {reason} (grade C)" }

def dated (model : DatedModel) : DatedModel :=
  { model with base := withCareGoods model.base, years := model.years.map withCareGoods }


/- Financial Act 2024/25 Sch. 1(A) item 7: 33.03 "Perfumes and toilet waters. 0% 25%", 33.04 "0% 25%" (FY2024/25 column 25 %).
   Customs value 1,234,567: 25 % = 308,641.75 -> 308,641. -/
-- provenance: statute (Financial Act 2024/25 Schedule 1(A) item 7, headings 33.03-33.04)
#guard (match Lean.Json.parse "{\"good\":\"other\",\"hs\":\"3303.00.00\",\"date\":\"2025-03-15\",\"event\":\"importCompleted\",\"destinationCountry\":\"SS\",\"importUse\":\"finishedGoods\",\"customsValue\":1234567}" with | .ok l => (assessment l 1 "33.03").toOption.map (·.due) | .error _ => none) == some 308641

end SsGlobal.CareGoods
