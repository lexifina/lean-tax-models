import TtGlobal.Model
import TaxKernel.Global2
import TtGlobal.Y2026.PitLine
import TtGlobal.Y2026.Social
import TtGlobal.Y2026.Capital

/-!
# Trinidad and Tobago: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: .

| 2025 family | 2026 |
|---|---|
| PIT | changed (NIS 16.2 %, A; tax bands not re-read) | NIB 2026 |
| NIS employer | changed (16.2 %) | NIB 2026 |
| others | unknown | |
-/

namespace TtGlobal.Y2026
open TaxKernel TaxKernel.Global


set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "2200 NIS employer (Table A9)" => .replace TtGlobal.Y2026.Social.families
  | "Value added tax" =>
    .same "Finance Act 2025 (No. 14) and 2026 (No. 16) (ttparliament.org PDFs) do not amend the VAT Act Chap. 75:06 (s. 7 12.5 %, Schedules); Acts 7-9 of 2025 and 18 of 2026 not seen"
  | "1200 Corporation tax" =>
    .same "Finance Act 2025 (No. 14) and 2026 (No. 16) (ttparliament.org PDFs) do not amend CTA s. 3 (30 %), ITA s. 50 (1) (a) or the Third Schedule Part II (15 %; distributions 8 %, 3 % to a parent); Acts 7-9 of 2025 and 18 of 2026 not seen"
  | "1100 capital income and gains stacked on the 1.x model" => .replace [TtGlobal.Y2026.capF26]
  | "4100 Property tax (residential) (F2)" => .replace [TtGlobal.F2Property8.family26]
  | "5121 Excise duties (alcohol, tobacco, petroleum) (F2)" => .replace [{ TtGlobal.F2Excise2.family26 with
      run := fun a g prev => (TtGlobal.F2Excise2.family26.run a g prev).map fun ch =>
        { ch with statute := ch.statute ++ "; carried forward, 2026 unverified: late2025 model amounts retained; Budget Statement13Oct2025 proposes doubled duties, but enacted Provisional Collection or tariff instrument not read. Finance Acts14/2025 and16/2026 examined, no matching duty-rate amendment identified." } }]
  | "5120 Insurance premium tax (K3)" => .same "PwC WWTS Trinidad and Tobago (pages last reviewed 2.6.2026; significant developments: commercial asset levy and landlord business surcharge from 1.1.2026, animal-shelter deductions). Insurance premium tax 6 % on general insurance premiums (life, ship/aircraft, goods in transit, risks outside T&T and reinsurance excluded); hotel accommodation tax 10 % of the accommodation value; transaction tax 15 % on certain VAT-exempt financial services. 2025 incomplete; parameters for both years. Gambling taxes (Gambling (Gaming and Betting) Control Act 2021) not read. Buildable only where the line has insurance-premium or hotel spending."
  | "5120 Insurance premium tax and hotel accommodation tax (Y2)" => .replace [TtGlobal.Y2Vat11.family26]
  | "6000 Asset levy on commercial banks and insurance companies (K4)" => .replace [TtGlobal.K4Attr13.family26]
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun args c => pitLine26 args c.raw) "NIB schedule from 5.1.2026 (16.2 %, research/src/tt/NISContributions_20260105.pdf, official): employee NIS classes I-XVI 14.60 .. 169.50 a week; 2026-only copy TtGlobal/Y2026/Pit, copy check diff=0 before patching, 4 guards; ITA s. 18 allowance 90 000, 25 / 30 % bands and the health surcharge not re-read for 2026 (kept, C, flagged)",
    families := familyYear,
    absent := [{ oecd := .estate, why := "PwC WWTS Trinidad and Tobago (pages last reviewed 2.6.2026; significant developments: commercial asset levy and landlord business surcharge from 1.1.2026, animal-shelter deductions)." }, { oecd := .wealth, why := "PwC WWTS Trinidad and Tobago (pages last reviewed 2.6.2026; significant developments: commercial asset levy and landlord business surcharge from 1.1.2026, animal-shelter deductions)." }, { oecd := .propertyRecurrent, why := "Property Tax Act Chap. 76:04 repealed by the Finance Act, 2025 (Act No. 14 of 2025, assented 23.12.2025) s. 17, in force 1.1.2026 (s. 23 (1)); its Part XVII landlord business surcharge (2.5 / 3.5 % of gross quarterly rents) is a new tax, not modelled" }],
    notes := ["Trinidad and Tobago 2026: kernel 2.10.0 dated model; family statuses in TtGlobal/Y2026/Model.lean"],
    keepUnsupported := false,
    unsupported := fun args g => ["5121 carried forward, 2026 unverified: late2025 model amounts retained; Budget Statement13Oct2025 proposes doubled duties, but enacted Provisional Collection or tariff instrument not read. Finance Acts14/2025 and16/2026 examined, no matching duty-rate amendment identified. The annual2025 window-weighted amount compared with full2026 closingrate is not proof of a2026 enacted increase."] ++ TtGlobal.K4Attr13.notes26 g ++ TtGlobal.Y2Vat11.notes26 g ++ TtGlobal.K3Records11.notes26 g ++ TtGlobal.F2Excise2.notes26 g ++ TtGlobal.F2Property8.notes26 g ++ TtGlobal.Social.unsupported args g ++ capNotes26 g }

def modelPreHome : GlobalModel := TtGlobal.model.forYear plan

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

def homeFamilies : List String := ["4100 Property tax (residential) (F2)"]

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

#guard (TtGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == "2026"

end TtGlobal.Y2026

namespace TtGlobal
open TaxKernel TaxKernel.Global

/-- Trinidad and Tobago with its tax years: 2025 (the released model, unchanged) and 2026. -/
def dated : DatedModel := { base := model, years := [Y2026.model] }

theorem dated_base : dated.base = model := rfl

/-- For every 2025 line the dated exe prints the 2025 model's line, byte for byte. -/
theorem dated_line_2025 (args : List String) (line : String) (h : Line2025 line) :
    yearsLine dated.base dated.forYear args none line = globalLineV29 model args line :=
  DatedModel.line_2025 dated args line h

#guard modelledYears dated.forYear == [2025, 2026]

end TtGlobal
