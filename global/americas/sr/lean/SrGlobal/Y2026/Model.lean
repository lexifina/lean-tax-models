import TaxKernel.Global2
import SrGlobal.Model
import SrGlobal.Y2026.Social

/-!
# SR: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)



| 2025 family | 2026 |
|---|---|
| Belasting over de Toegevoegde Waarde (BTW) | same: BTW 10 % / 5 % (bijlage 4) / 25 % (bijlage 3), exempt bijlage 2, threshold SRD 1,000,000 as modelled: the 2026 budget to |
-/

namespace SrGlobal.Y2026
open TaxKernel TaxKernel.Global

set_option linter.unusedVariables false in
/-- Charges the 2025 code of a filtered family books for taxes not read for 2026: listed incomplete. -/
def droppedNotes (args : List String) (g : CanonGlobal) : List String :=
  (((SrGlobal.model.families.filter fun f => ["Belasting over de Toegevoegde Waarde (BTW)"].contains f.name).flatMap fun f => f.run args g []).filter
    fun ch => ["Inkomstenbelasting van lichamen", "Withholding tax (non-residents)", "Algemeen Pensioen premie (werkgeversaandeel)"].any fun t => ch.tax.startsWith t).map (fun ch => ch.tax) |>.eraseDups.map
    fun t => s!"{t}: 2026 not modelled (incomplete)"

set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "Belasting over de Toegevoegde Waarde (BTW)" => .replace ((SrGlobal.model.families.filter (·.name == "Belasting over de Toegevoegde Waarde (BTW)")).map fun f =>
      { f with run := fun a g p => ((f.run a g p).filter fun ch => !(["Inkomstenbelasting van lichamen", "Withholding tax (non-residents)", "Algemeen Pensioen premie (werkgeversaandeel)"].any fun t => ch.tax.startsWith t)).map fun ch => { ch with statute := ch.statute ++ "; 2026: BTW 10 % / 5 % (bijlage 4) / 25 % (bijlage 3), exempt bijlage 2, threshold SRD 1,000,000 as modelled: the 2026 budget toelichting describes the BTW line (SRD 10.54 bn) by compliance and refunds only; no BTW act or bijlage change in the SRIS 2025-26 uploads; no BTW bill at DNA." } })
  | "2200 Algemeen Pensioen (werkgever)" =>
    .replace SrGlobal.Y2026.Social.families
  | "1100 household capital receipts" =>
    .replace [SrGlobal.Capital.capF]
  | "4100 Huurwaardebelasting (F1)" => .same "the same law in 2026: the 2026 budget keeps the base (revaluation of districts continues); no amending act (B)"
  | "1200 Inkomstenbelasting van lichamen" =>
    .replace [SrGlobal.Corporate.sourced true]
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .same "IB 1922 art. 34 (nil to SRD 108,000; 8/18/28/38 %), the art. 18 lid 3 costs deduction (4 %, max SRD 4,800) and the Wet AOV premium 4 % unchanged for 2026: the 2026 budget revenue chapter states no rate measure, the IB 1922 amendment bill is still pending at DNA (Nov 2026), the decree of 3.6.2026 cites the Wet Loonbelasting as last amended by S.B. 2025 no. 129. S.B. 2026 no. 47 (from 10.6.2026: employer-paid child allowance exempt to SRD 250 a child a month, max 1,000; was 125 / 500) is not modelled: no child-allowance input (pit, B)",
    families := familyYear,
    absent := [{ oecd := .salesTax, why := "Not levied: the omzetbelasting ended with the BTW from 1.1.2023; the 2026 budget books only residual assessments." }] ++ [{ oecd := .estate, why := "4300: not levied in 2025 and 2026: OECD Global Revenue Statistics (dataflow DSD_REV_COMP_GLOBAL@DF_RSGLOBAL, SUR, general government S13, heading 4300, % of GDP): 2022 0.000, 2023 0.000, 2024 0.000; nil (under 0.001 % of GDP) in every year published, so no tax is booked under this heading around the 2025-26 model years.  (dataset, no tax guide reviewed in 2026 contradicts)." }],
    notes := ["SR 2026: kernel 2.10.0 dated model; family statuses in SrGlobal/Y2026/Model.lean"],
    keepUnsupported := false,
    unsupported := fun args g => SrGlobal.Consumption.craftNotes g ++ SrGlobal.F1Property9.notes26 g ++ [] ++ SrGlobal.Corporate.casinoNotes g ++ droppedNotes args g ++ (SrGlobal.Y2026.Social.notes26 g ++ (if g.household.adults.any (·.wages > 0) then ["1100 S.B. 2026 no. 47: employer-paid child allowance exempt to SRD 250 a child a month (max 1,000) from 10.6.2026: no child-allowance input, wages taken net of it"] else [])) }

def modelPreHome : GlobalModel := SrGlobal.model.forYear plan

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

def homeFamilies : List String := ["4100 Huurwaardebelasting (F1)"]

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

#guard (SrGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == "2026"

#guard ((SrGlobal.model.families.filter (·.name == "1100 household capital receipts")).map (·.name)) == [SrGlobal.Capital.capF.name]

end SrGlobal.Y2026

namespace SrGlobal
open TaxKernel TaxKernel.Global

/-- SR with its tax years: 2025 (the released model, unchanged) and 2026. -/
def dated : DatedModel := { base := model, years := [Y2026.model] }

theorem dated_base : dated.base = model := rfl

/-- For every 2025 line the dated exe prints the 2025 model's line, byte for byte. -/
theorem dated_line_2025 (args : List String) (line : String) (h : Line2025 line) :
    yearsLine dated.base dated.forYear args none line = globalLineV29 model args line :=
  DatedModel.line_2025 dated args line h

#guard modelledYears dated.forYear == [2025, 2026]

end SrGlobal
