import TdGlobal.OutboundDividend
import TdGlobal.ProduceEntry
import TaxKernel.Keys
import TaxKernel.KeyRead

namespace TdGlobal.MilkDuty
open Lean TaxKernel TaxKernel.Global

private def cite := "Loi n°008/AN/SENAT/2025, art. 64 : à l’importation du lait des positions 04 02 10 00 et 04 02 21 00, taux porté de 10 % à 20 % au 1er janvier 2026. Droit ordinaire seul, hors régimes particuliers."

private def assess (year : Nat) (row : Json) (event : String) (bearer : Bearer) : List Charge × List String := Id.run do
  let code := (hsNormalize (TaxKernel.K.«hs».str row)).getD ""
  let headings := ["04021000", "04022100"]
  let supplied := fun key => (row.getObjVal? key).isOk
  let origin := (TaxKernel.K.«origin».str row).toUpper
  let procedure := TaxKernel.K.«customsProcedure».str row
  let imported := (row.getObjVal? TaxKernel.K.«imported».name).toOption
  if procedure == "" && !supplied "customsValue" && imported != some (.bool true) then return ([], [])
  let note := fun (why : String) => ([], [s!"5123 {event}: {why} (grade C)."])
  if !headings.any (fun hs => code.startsWith hs || (code.length ≥ 4 && hs.startsWith code)) then
    if TaxKernel.K.«sub».str row == "milk" || TaxKernel.K.«good».str row == "milk" then return note "milk tariff heading missing, invalid or outside the two verified subheadings"
    return ([], [])
  if !["externalReleaseForConsumption", "mfnReleaseForConsumption"].contains procedure then return note "ordinary external release for domestic consumption not established; no duty inferred from a retail price"
  if (imported.isSome && imported != some (.bool true)) || (supplied "export" && (row.getObjVal? TaxKernel.K.«export».name).toOption != some (.bool false)) then return note "direction of entry is inconsistent"
  if supplied "destinationCountry" && (TaxKernel.K.«destinationCountry».str row).toUpper != "TD" then return note "Chadian entry not established"
  if !OutboundDividend.foreignState origin || ["CM", "CF", "CG", "GA", "GQ"].contains origin then return note "origin missing, invalid, domestic or regional; external ordinary tariff not established"
  if (supplied "customsTreatment" && TaxKernel.K.«customsTreatment».str row != "mfn") || (supplied "customsExempt" && (row.getObjVal? TaxKernel.K.«customsExempt».name).toOption != some (.bool false)) || supplied "customsPreference" then return note "preferential, exempt or unresolved customs treatment; ordinary duty not assessed"
  if procedure != "mfnReleaseForConsumption" && TaxKernel.K.«customsTreatment».str row != "mfn" then return note "ordinary non-preferential treatment not established by the external entry alone"
  if !headings.any (fun hs => code.startsWith hs) then return note "more specific milk tariff line required"
  let good := TaxKernel.K.«good».str row
  let product := TaxKernel.K.«sub».str row
  if (supplied "good" && (row.getObjVal? TaxKernel.K.«good».name).toOption.bind (·.getStr?.toOption) == none) || !["", "milk", "food", "nonAlcoholic", "other"].contains good || !(product == "milk" || (good == "milk" && !supplied "sub")) then return note "milk not established; cream or a conflicting product classification is not priced"
  let some annual := EventYear.ofRow year row | return note "entry outside the two verified years or malformed entry date"
  let some value := (row.getObjVal? TaxKernel.K.«customsValue».name).toOption.bind (·.getNat?.toOption) | return note "nonnegative declared customs value in XAF required; the invoice total is not the value at entry"
  let denominator := if annual == 2026 then 5 else 10
  if value % 1000 != 0 then return note "customs rounding at entry not established for this value"
  return ([charge .goodsOther "Droit de douane à l’importation du lait" value id (fun base => base / (denominator : Int)) (event := event) (bearer := bearer) (statute := cite)], [])

private def results (g : CanonGlobal) (includeScope := false) := Id.run do
  let year := ((lineDate? g).bind dateYear?).getD g.year
  let entries := fun (rows : Array Json) (label : String) (bearer : Bearer) => rows.toList.zipIdx.map fun (row, index) =>
    let event := s!"{label} {index + 1}"
    let result := assess year row event bearer
    if includeScope then (result.1, result.2 ++ (ProduceEntry.note year row event).toList) else result
  if g.entity == .company then
    return entries (arrField ((g.raw.getObjVal? TaxKernel.K.«company».name).toOption.getD .null) "inputs") "company input" .entity
  return entries (TaxKernel.K.«consumption».arr g.raw) "consumption" .consumer

def attach (model : GlobalModel) : GlobalModel :=
  let family : Family := { name := "5123 Droit de douane — lait", covers := [.goodsOther], run := fun _ g _ => (results g).flatMap Prod.fst }
  { model with families := model.families ++ [family], unsupported := fun args g => model.unsupported args g ++ (results g true).flatMap Prod.snd }

end TdGlobal.MilkDuty
