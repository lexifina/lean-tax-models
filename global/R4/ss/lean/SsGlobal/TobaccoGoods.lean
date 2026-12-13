import SsGlobal.Consumption
import TaxKernel.Global2.Customs
import TaxKernel.Global2.Records
import TaxKernel.Global2.MultiYear
import TaxKernel.Keys
import TaxKernel.KeyRead
import SsGlobal.FamilyIds

namespace SsGlobal.TobaccoGoods
open Lean TaxKernel TaxKernel.Global

private def heading? (line : Json) : Option String := do
  let code ← hsNormalize (TaxKernel.K.«hs».str line)
  ["24.02", "24.03", "24.04"].find? (hsCovers · code)

private def amount (line : Json) (field : String) : Except String Int :=
  match readKey line field readNumVal with
  | .num value => .ok value
  | _ => .error s!"nonnegative {field} required"

private def assessment (line : Json) (index : Nat) (heading : String) : Except String Charge := do
  let good := TaxKernel.K.«good».str line "other"
  if good != "other" && good != "tobaccoOther" && !(heading == "24.02" && good == "cigarettes") then
    throw "HS heading does not match basket category"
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
  match TaxKernel.K.«agreementExempt».propVal line with
  | none => pure ()
  | some (.bool applies) =>
    if applies && heading == "24.04" then throw "agreement relief scope for HS 24.04 not verified"
  | some _ => throw "agreementExempt must be a boolean"
  let name := if heading == "24.02" then "Excise duty on classified cigars and cigarettes"
    else "Excise duty on other tobacco and nicotine products"
  return charge .excise name value id id
    (event := s!"consumption item {index}") (bearer := .consumer)
    (statute := s!"Financial Act 2024/25 ss. 16–18 and Schedule 1 replacement item 7, HS {heading}, 100% in January–June 2025; Taxation Act 2009 ss. 97 and 102(a)–(b)")

private def assessments (g : CanonGlobal) : List (Nat × Except String Charge) :=
  ((TaxKernel.K.«consumption».arr g.raw).toList.zipIdx).filterMap fun (line, index) =>
    (heading? line).bind fun heading =>
      if heading == "24.02" && index ≥ g.consumption.length then none
      else some (index + 1, assessment line (index + 1) heading)

private def legacyBasket (g : CanonGlobal) : CanonGlobal :=
  let lines := TaxKernel.K.«consumption».arr g.raw
  { g with consumption := g.consumption.zipIdx.map fun (item, index) =>
      if heading? (lines.getD index Json.null) == some "24.02" then { item with good := .other } else item }
private def family : Family :=
  { name := "Excise duty on other tobacco and nicotine products", covers := [], run := fun _ g _ =>
    (assessments g).filterMap fun (_, result) => result.toOption }

private def withTobaccoGoods (model : GlobalModel) : GlobalModel :=
  { model with
    families := (model.families.map fun prior =>
      if (prior.id != some SsGlobal.FamilyIds.fam5121ExciseDuty) then prior else
        { prior with run := fun args g prev => prior.run args (legacyBasket g) prev }) ++ [family],
    unsupported := fun args g => model.unsupported args g ++ (assessments g).filterMap fun (index, result) =>
      match result with
      | .ok _ => none
      | .error reason => some s!"5121 Tobacco and nicotine excise: consumption item {index}: {reason} (grade C)" }

def dated (model : DatedModel) : DatedModel :=
  { model with base := withTobaccoGoods model.base, years := model.years.map withTobaccoGoods }

end SsGlobal.TobaccoGoods
