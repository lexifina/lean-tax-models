import TdGlobal.OutboundDividend
import TaxKernel.Keys
import TaxKernel.KeyRead

namespace TdGlobal.AlcoholEntry
open Lean TaxKernel TaxKernel.Global

private def tariff (row : Json) :=
  let value := (row.getObjVal? TaxKernel.K.«hs».name).toOption
  (hsNormalize ((value.bind (·.getStr?.toOption)).getD ((value.bind (·.getNat?.toOption)).map toString |>.getD ""))).getD ""

private def identified (code : String) (row : Json) : Bool := Id.run do
  let heading := (code.take 4).toString
  let good := TaxKernel.K.«good».str row
  let product := TaxKernel.K.«sub».str row
  if ["good", "sub"].any (fun key => (row.getObjVal? key).toOption.any (fun value => !value.getStr?.isOk)) then return false
  if (row.getObjVal? TaxKernel.K.«abvBp».name).toOption.any (fun value => !(value.getNat?.toOption.any (fun strength => strength > 50 && strength ≤ 10000))) then return false
  if heading == "2203" then return (code == heading || code.startsWith "220300") && ["", "other", "beer"].contains good && ["", "beer", "maltBeer"].contains product
  if heading == "2204" then return ["", "other", "wine"].contains good && ["", "wine", "grapeWine", "sparklingWine", "fortifiedWine"].contains product &&
    (code == heading || ["220410", "220421", "220422", "220429"].any (fun stem => code.startsWith stem)) &&
    (good == "wine" || product != "" || code.startsWith "220410") && !(product == "sparklingWine" && code != heading && !code.startsWith "220410")
  if heading == "2205" then return (code == heading || code.startsWith "220510" || code.startsWith "220590") && ["", "other", "wine"].contains good && ["", "vermouth", "aromatisedWine"].contains product
  return (code == "2208" || code.startsWith "220870") && ["", "other", "spirits"].contains good && ["", "liqueur"].contains product && (code.startsWith "220870" || product == "liqueur")

private def entry (year : Nat) (row : Json) (event : String) (bearer : Bearer) : List Charge × List String := Id.run do
  let code := tariff row
  let heading := (code.take 4).toString
  if !["2203", "2204", "2205", "2208"].contains heading then return ([], [])
  let note := fun msg => s!"5121 {event}, HS {code}: {msg} (LF 2026 art. 44, ancien/nouveau)."
  let skip := fun msg => ([], [note msg])
  if !identified code row then return skip "tariff and product facts do not identify the listed beer, wine or liqueur"
  if (EventYear.ofRow year row).isNone then return skip "entry date outside the verified rule years"
  let fields := fun key => (row.getObjVal? key).toOption
  let procedure := TaxKernel.K.«customsProcedure».str row
  let regional := procedure == "cemacIntroduction"
  if (!regional && !["externalReleaseForConsumption", "mfnReleaseForConsumption"].contains procedure) || (fields "imported").any (· != .bool true) || (fields "export").any (· != .bool false) || (fields "destinationCountry").any (fun value => (value.getStr?.toOption.getD "").toUpper != "TD") then return skip "ordinary taxable introduction into Chad not established; retail price is not the entry base"
  if ["customsExempt", "exciseExempt", "customsSuspended", "exciseSuspended"].any (fun key => (fields key).any (· != .bool false)) || ["exciseRelief", "customsPreference"].any (fun key => (fields key).isSome) || (fields "customsTreatment").any (fun value => !["ordinary", "mfn"].contains (value.getStr?.toOption.getD "")) then return skip "special or unresolved treatment; ordinary excise not assessed"
  let region := ["CM", "CF", "CG", "GA", "GQ"]
  if (fields "dispatchCountry").any (fun value => let state := (value.getStr?.toOption.getD "").toUpper; !OutboundDividend.foreignState state || region.contains state != regional) then return skip "dispatch conflicts with declared procedure"
  if (fields "origin").any (fun value => let state := (value.getStr?.toOption.getD "").toUpper; !OutboundDividend.foreignState state || region.contains state != regional) then return skip "origin or re-export treatment not determined"
  let amount := fun key => (fields key).bind (·.getNat?.toOption)
  if regional && (fields "exFactoryIncludesApproachCosts").any (· != .bool false) then return skip "ex-factory base must exclude approach costs"
  let base := if regional then amount "exFactoryValue" else do return (← amount "customsValue") + (← amount "customsDutyPaid")
  let some value := base | return skip (if regional then "ex-factory amount excluding approach costs required" else "customs value and actual customs duty required")
  if value % 1000 != 0 then return skip "assessable-base rounding not verified for this value"
  let cite := s!"LF 2026 art. 44, art. 36 LF 2021 modifié (ancien/nouveau), {heading}: droit d’accises de 25 %; principal seul, hors taxe spécifique et centimes."
  let limitation := if heading == "2208" then "principal only; separate specific tax, provincial and communal centimes and their bases not assessed" else "principal only; the separate specific tax and its base are not assessed"
  return ([charge .excise s!"Droit d’accises — {heading} (principal)" value id (fun assessed => assessed / 4) (event := event) (bearer := bearer) (statute := cite)], [note limitation])

private def results (g : CanonGlobal) : List (List Charge × List String) := Id.run do
  let year := ((lineDate? g).bind dateYear?).getD g.year
  let rows := if g.entity == .company then TaxKernel.K.«inputs».arr (R4.companyJson g) else TaxKernel.K.«consumption».arr g.raw
  let label := if g.entity == .company then "company input" else "consumption"
  let bearer : Bearer := if g.entity == EntityKind.company then .entity else .consumer
  return rows.toList.zipIdx.map fun (row, index) => entry year row s!"{label} {index + 1}" bearer

def attach (model : GlobalModel) : GlobalModel :=
  let family : Family := { name := "5121 Droit d’accises — bières, vins et liqueurs (principal)", covers := [.excise], run := fun _ g _ => (results g).flatMap Prod.fst }
  { model with families := model.families ++ [family], unsupported := fun args g =>
      let notes := model.unsupported args g
      let specific := (results g).flatMap Prod.snd
      if specific.isEmpty then notes else (notes.map fun text => if text.startsWith "LF 2026 art. 44: only identified" then "LF 2026 art. 44: only the identified charges shown are computed; reliefs and other taxable events are not assessed." else text) ++ specific }

end TdGlobal.AlcoholEntry
