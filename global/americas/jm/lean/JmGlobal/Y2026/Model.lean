import JmGlobal.Model
import TaxKernel.Global2
import JmGlobal.Y2026.PitLine

/-!
# Jamaica: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)



| 2025 family | 2026 |
|---|---|
| PIT | changed (threshold) | Y2026/PitLine.lean, Y2026/Pit/ |
| GCT | unchanged | |
| SCT, customs, others | unknown | |
-/

namespace JmGlobal.Y2026
open TaxKernel TaxKernel.Global


open AmerCommon in
/-- JM 0: the 2025 withStack family rebuilt on the 2026 PIT (PATTERN 2): charge = the 2026 income tax with the stacked income less without it. -/
def capF26 : Family :=
  stackFamily (fun args c => jsonIncomeTax ((JmTax26.country.computeWith args c).toJson))
    "1.x model income tax on household interest, dividends, rentalIncome, capitalGains (stackedTax); 2026: Income Tax Act: threshold J$1,902,360 from 1.4.2026 (JIS, official): the stacked tax follows the 2026 PIT"

set_option linter.unusedVariables false in
def y26StaticRaw (j : Lean.Json) : Lean.Json :=
  match Lean.Json.parse ((j.compress.replace "\"year\":2026" "\"year\":2025").replace "\"date\":\"2026-" "\"date\":\"2025-") with
  | .ok r => r
  | .error _ => j

def y26StaticInput (g : CanonGlobal) : CanonGlobal :=
  { g with year := 2025, raw := y26StaticRaw g.raw, household := { g.household with year := 2025, raw := y26StaticRaw g.household.raw } }

def familyYear (n : String) : FamilyYear :=
  match n with
  | "General Consumption Tax" =>
    .same "GCT 15 % and tourism 10 % unchanged in 2026 (15 % tourism only from April 2027)"
  | "3000 Education Tax and HEART" =>
    .same "Education Tax and HEART contribution rates not touched."
  | "1200 Income tax (companies)" =>
    .same "Complete list of measures: Ministry Paper 17/2026 (FY2026/27, 12.2.2026) and its amendment (28.4.2026) list every revenue measure: GCT on imported digital services (Q4 FY2026/27, i.e. (hand tie)"
  | "2200 NIS and NHT (employer)" =>
    .same "Education Tax 3.5 % and HEART 3 % (3000) also unchanged."
  | "5121 Special consumption tax (alcohol and cigarettes) (F1)" => .replace [JmGlobal.F1Excise2.family26]
  | "4400 Transfer tax on land and buildings (F2)" => .same "PwC WWTS Jamaica individual other taxes reviewed 2025 (archived copy) and 29.9.2026 and Deloitte Highlights 2025 and 2026: transfer tax 2 % of the consideration (or market value) borne by the transferor, with a refund where it exceeds 37.5 % of the gain; stamp duty JMD 100 per document below JMD 500,000 and JMD 5,000 per document at or above it. Same in both years."
  | "1200 Withholding on dividends to non-residents (G2)" => .replace [JmGlobal.G2Company6.family26]
  | "2300 Self-employed NIS, NHT and education tax (G2)" => .replace [JmGlobal.G2Wages7.family26]
  | "1100 capital income and gains stacked on the 1.x model" => .replace [capF26]
  | "5123 customs import duties (JCA integrated tariff)" => .replace ((JmGlobal.model.families.filter (·.name == "5123 customs import duties (JCA integrated tariff)")).map fun f =>
      { f with run := fun a g p => (f.run a (y26StaticInput g) p).map fun ch =>
          { ch with statute := ch.statute ++ "; carried forward, 2026 unverified; excluded2025 family retained with2025 calendar input" } })
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun args c => pitLine26 args c.raw) "JIS (official): threshold 1,902,360 from 1. 4. 2026 (1,799,376 before): YA 2026 effective threshold 1,876,614 (A); 25 % / 30 % above 6,000,000, NIS, NHT, Education Tax at 2025 values (not re-read); 1.x copy JmGlobal/Y2026/Pit",
    families := familyYear,
    absent := [],
    notes := ["Jamaica 2026: kernel 2.10.0 dated model; family statuses in JmGlobal/Y2026/Model.lean"],
    keepUnsupported := false,
    unsupported := fun args g => JmGlobal.G2Wages7.notes26 g ++ JmGlobal.G2Company6.notes26 g ++ JmGlobal.F2Property17.notes26 g ++ JmGlobal.F1Excise2.notes26 g ++ [] }

def modelPreHome : GlobalModel := JmGlobal.model.forYear plan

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

def homeFamilies : List String := ["4400 Transfer tax on land and buildings (F2)"]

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

#guard (JmGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard ((JmGlobal.model.families.filter (·.name == "1100 capital income and gains stacked on the 1.x model")).map (·.name)) == [capF26.name]
#guard model.year == "2026"

end JmGlobal.Y2026

namespace JmGlobal
open TaxKernel TaxKernel.Global

/-- Jamaica with its tax years: 2025 (the released model, unchanged) and 2026. -/
def dated : DatedModel := { base := model, years := [Y2026.model] }

theorem dated_base : dated.base = model := rfl

/-- For every 2025 line the dated exe prints the 2025 model's line, byte for byte. -/
theorem dated_line_2025 (args : List String) (line : String) (h : Line2025 line) :
    yearsLine dated.base dated.forYear args none line = globalLineV29 model args line :=
  DatedModel.line_2025 dated args line h

#guard modelledYears dated.forYear == [2025, 2026]

end JmGlobal
