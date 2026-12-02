import HtGlobal.Model
import TaxKernel.Global2
import HtGlobal.Y2026.Pit
import HtGlobal.Y2027.Model

/-!
# Haiti: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026 + 2027)



| 2025 family | 2026 |
|---|---|
| PIT | unchanged: FY 2025-26 under the décret du 29.9.2005 art. 149 A barème (MEF CPF report July 2026), Y2026/Pit.lean `country26` | |
| others | unknown | |
-/

namespace HtGlobal.Y2026
open TaxKernel TaxKernel.Global

set_option linter.unusedVariables false in
/-- Charges the 2025 code of a filtered family books for taxes not read for 2026: listed incomplete. -/
def droppedNotes (args : List String) (g : CanonGlobal) : List String :=
  (((HtGlobal.model.families.filter fun f => [].contains f.name).flatMap fun f => f.run args g []).filter
    fun ch => ["Impôt sur les sociétés", "Retenues à la source (dividendes, intérêts)"].any fun t => ch.tax.startsWith t).map (fun ch => ch.tax) |>.eraseDups.map
    fun t => s!"{t}: 2026 not modelled (incomplete)"

set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "5111 TCA" => .same "Code fiscal, décret du 19 décembre 2022, arts. 186 (dix pour cent, 10%) et 653 (1er octobre 2024): même taux national pour la clé fiscale 2025-26; consommation ordinaire au taux normal"
  | "1200 Impôt sur les sociétés" => .same "carried forward, 2026 unverified (Y26, 2026-11-26): the 2025 rule is applied on the 2026 key; no 2026 source was read"
  | "1100 capital income and gains stacked on the 1.x model" => .same "carried forward, 2026 unverified (Y26, 2026-11-26): the 2025 rule is applied on the 2026 key; no 2026 source was read"
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun args c => (country26.computeWith args c).toJson) pitEvidence,
    families := familyYear,
    absent := [{ oecd := .wealth, why := "Not levied: FY 2025-26 as in the 2025 model (no law read levies a tax on net wealth); the Code fiscal 2026 (Le Moniteur Special 48-A, 30.9.2026; Livre I, the complete code of State and communal taxes; art. 543 repeals all contrary texts) has none" }],
    notes := ["Haiti 2026: kernel 2.10.0 dated model; family statuses in HtGlobal/Y2026/Model.lean"],
    keepUnsupported := false,
    unsupported := fun args g => ["2026property/transfer/inheritance comparison beforeCodeFiscal1October2026: earlierpricedstatuteabsentfrom2025model; zeroiscoveragegap, notverifiedexemption. No2025ruleavailabletocarry. Late2026eventsroutefiscal2027; currentCodearts227/228/229/231/236ratesread, highermarket/referencevalueassumedatdeclaredprice; inheritance/vehiclesnotcomputed."] ++ droppedNotes args g }

def modelPreHome : GlobalModel := HtGlobal.model.forYear plan

/-- The standard home as property facts (2 Dec 2026). The property levies of this model read the line's "property"
object. A household line without that object that holds a home (`assets[]` kind home) or buys one (`purchases[]`
kind home) is read as the same facts: the home's assessed value where given, else its market value, as the
property's market, assessed and cadastral value; use residential, owner-occupied; its region as the zone; a purchase
as a transfer of an existing dwelling with the household as buyer (`firstHome` carried). The yearly levies are
computed on the home owned, the transfer levies on the home bought. A line with a "property" object is left as it
is. -/
def homeFacts (value assessed : Int) (zone : String) (transfer : Option Purchase) : Lean.Json :=
  let v := if assessed < 0 then value else assessed
  Lean.Json.mkObj ([("marketValue", Lean.toJson value), ("assessedValue", Lean.toJson v), ("cadastralValue", Lean.toJson v),
      ("use", Lean.Json.str "residential"), ("ownerOccupied", Lean.Json.bool true)]
    ++ (if zone == "" then [] else [("zone", Lean.Json.str zone)])
    ++ (match transfer with
        | some p => [("transfers", Lean.Json.arr #[Lean.Json.mkObj [("price", Lean.toJson p.price), ("firstHome", Lean.Json.bool p.firstHome),
            ("newBuild", Lean.Json.bool false), ("role", Lean.Json.str "buyer"), ("buyerType", Lean.Json.str (if p.nonResident then "nonResident" else "individual"))]])]
        | none => []))

def withProperty (g : CanonGlobal) (o : Lean.Json) : CanonGlobal :=
  { g with raw := match g.raw with
      | .obj _ => g.raw.setObjVal! "property" o
      | _ => Lean.Json.mkObj [("property", o)] }

/-- (the line as the home owned, the line as the home bought); `none` when the line is not bridged. -/
def homeLines (g : CanonGlobal) : Option (Option CanonGlobal × Option CanonGlobal) :=
  if g.entity == .company || (propObj? g.raw).isSome then none else
  let own := (g.assets.find? (·.kind == .home)).map fun a => withProperty g (homeFacts a.value a.assessed a.region none)
  let buy := (g.purchases.find? (·.kind == .home)).map fun p => withProperty g (homeFacts p.price p.assessed p.region (some p))
  if own.isNone && buy.isNone then none else some (own, buy)

def homeFamilies : List String := ["4100/4400 CFPB and transfer duties (Code fiscal 2026)"]

def model : GlobalModel :=
  { modelPreHome with
    families := modelPreHome.families.map fun f =>
      if homeFamilies.contains f.name then
        { f with run := fun a g p =>
            match homeLines g with
            | none => f.run a g p
            | some (own, buy) =>
              (match own with | some x => (f.run a x p).filter (fun ch => !ch.event.startsWith "property transfer") | none => [])
              ++ (match buy with | some x => (f.run a x p).filter (fun ch => ch.event.startsWith "property transfer") | none => []) }
      else f,
    unsupported := fun args g =>
      match homeLines g with
      | none => modelPreHome.unsupported args g
      | some (own, buy) => modelPreHome.unsupported args ((buy.orElse fun _ => own).getD g) }

#guard (HtGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == "2026"

end HtGlobal.Y2026

namespace HtGlobal
open TaxKernel TaxKernel.Global

/-- Haiti with its tax years: 2025 (the released model, unchanged) and 2026. -/
def dated : DatedModel := { base := model, years := [Y2026.model, Y2027.model] }

theorem dated_base : dated.base = model := rfl

/-- For every 2025 line the dated exe prints the 2025 model's line, byte for byte. -/
theorem dated_line_2025 (args : List String) (line : String) (h : Line2025 line) :
    yearsLine dated.base dated.forYear args none line = globalLineV29 model args line :=
  DatedModel.line_2025 dated args line h

#guard modelledYears dated.forYear == [2025, 2026, 2027]

end HtGlobal
