import TaxKernel.Global2
import LcGlobal.Model
import TaxKernel.Keys

/-!
# LC: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: `y2026/research/lc.json` (rows of build/bB13/gap_snapshot.json) by builder B13. Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/lc_cfg.json`.

| 2025 family | 2026 |
|---|---|
| Value Added Tax | same (B): PwC WWTS Saint Lucia (all pages last reviewed 12.10.2026; significant developments: only the tax amnesty extended to 31. |
| 1200 Income tax (companies) | same (B): PwC WWTS Saint Lucia (all pages last reviewed 12.10.2026; significant developments: only the tax amnesty extended to 31. |
| 2200 National Insurance employer | same (B): PwC WWTS Saint Lucia (all pages last reviewed 12.10.2026; significant developments: only the tax amnesty extended to 31. |
-/

namespace LcGlobal.Y2026
open TaxKernel TaxKernel.Global


set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "Value Added Tax" =>
    .same "PwC WWTS Saint Lucia (all pages last reviewed 12.10.2026; significant developments: only the tax amnesty extended to 31.12.2027; individuals none). Grade B. VAT standard rate 12.5 %, hotel sector 10 % (tourism accommodation 7 %), zero rate on fuel, water, electricity and exports, as modelled. (builder B13, B)"
  | "1200 Income tax (companies)" =>
    .same "PwC WWTS Saint Lucia (all pages last reviewed 12.10.2026; significant developments: only the tax amnesty extended to 31.12.2027; individuals none). Grade B.; PwC WWTS Saint Lucia (all pages last reviewed 12.10.2026; significant developments: only the tax amnesty extended to 31.12.2027; individuals none). Grade B. (builder B13, B)"
  | "2200 National Insurance employer" =>
    .same "PwC WWTS Saint Lucia (all pages last reviewed 12.10.2026; significant developments: only the tax amnesty extended to 31.12.2027; individuals none). Grade B. NIC employer share matches the employee 5 % of gross salary up to XCD 5,000 a month (max XCD 250), as modelled. (builder B13, B)"
  | "1100 capital income and gains stacked on the 1.x model" =>
    .replace ([LcGlobal.Capital.capF].map fun f => { f with run := fun a g p => (f.run a g p).map fun ch => { ch with statute := ch.statute ++ "; 2026: PwC WWTS Saint Lucia (all pages last reviewed 12.10.2026; significant developments: only the tax amnesty extended to 31.12.2027; individuals none). Grade B. Stacked tax follows the PIT, unchanged (bands and allowance as above); dividends from Saint Lucia corporations and bank interest exempt for individuals. (research B; builder B13: withStack family rebuilt on the 2026 PIT, which is .same)" } })
  | "4100/4400 property tax and stamp duty on conveyances (Land and House Tax Act, Stamp Duty Act)" => .same "PwC WWTS Saint Lucia (reviewed 12.10.2026, developments: the tax amnesty only): property tax 0,25 % / 0,4 % and the conveyance stamp duties unchanged (reviewer R12, B) (kernel maintainer K2b)"
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .same "PwC WWTS Saint Lucia (all pages last reviewed 12.10.2026; significant developments: only the tax amnesty extended to 31.12.2027; individuals none). Grade B. PIT as in the 1.x model: chargeable income after the personal allowance XCD 25,000 (spouse 1,500) taxed 15 % to XCD 15,000, 20 % to 30,000, 30 % above (Sched. 5); NIC employee 5 % of salary up to XCD 5,000 a month (max 250). (research B; builder B13)",
    families := familyYear,
    absent := [{ oecd := .estate, why := "PwC WWTS Saint Lucia (all pages last reviewed 12.10.2026; significant developments: only the tax amnesty extended to 31.12.2027; individuals none). Grade B. (builder B13)" },
               { oecd := .wealth, why := "PwC WWTS Saint Lucia (all pages last reviewed 12.10.2026; significant developments: only the tax amnesty extended to 31.12.2027; individuals none). Grade B. (builder B13)" }],
    notes := ["LC 2026: kernel 2.10.0 dated model; family statuses in LcGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => LcGlobal.RealProperty.notes g ++ [] }

def modelPreHome : GlobalModel := LcGlobal.model.forYear plan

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
      | .obj _ => g.raw.setObjVal! TaxKernel.K.«property».name o
      | _ => Lean.Json.mkObj [("property", o)] }

/-- (the line as the home owned, the line as the home bought); `none` when the line is not bridged. -/
def homeLines (g : CanonGlobal) : Option (Option CanonGlobal × Option CanonGlobal) :=
  if g.entity == .company || (propObj? g.raw).isSome then none else
  let own := (g.assets.find? (·.kind == .home)).map fun a => withProperty g (homeFacts a.value a.assessed a.region none)
  let buy := (g.purchases.find? (·.kind == .home)).map fun p => withProperty g (homeFacts p.price p.assessed p.region (some p))
  if own.isNone && buy.isNone then none else some (own, buy)

def homeFamilies : List String := ["4100/4400 property tax and stamp duty on conveyances (Land and House Tax Act, Stamp Duty Act)"]

/-- The standard-home reading applied to a 2026 model: the property family reads a home owned or bought on a
household line as the same facts as the line's "property" object. The executable applies it to the 2026 model it
builds (2 Dec 2026: it had been left off there, so a plain home line booked nothing). -/
def withHome (m : GlobalModel) : GlobalModel :=
  { m with
    families := m.families.map fun f =>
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
      | none => m.unsupported args g
      | some (own, buy) => m.unsupported args ((buy.orElse fun _ => own).getD g) }

def model : GlobalModel := withHome modelPreHome

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (LcGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == "2026"

-- withStack family (PATTERN 2): rebuilt on this key's PIT (.same: the 1.x pitOf), never reused by .same
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((LcGlobal.model.families.filter (·.name == "1100 capital income and gains stacked on the 1.x model")).map (·.name)) == [LcGlobal.Capital.capF.name]

end LcGlobal.Y2026

namespace LcGlobal
open TaxKernel TaxKernel.Global

/-- LC with its tax years: 2025 (the released model, unchanged) and 2026. -/
def dated : DatedModel := { base := model, years := [Y2026.model] }
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)

theorem dated_base : dated.base = model := rfl

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- For every 2025 line the dated exe prints the 2025 model's line, byte for byte. -/
theorem dated_line_2025 (args : List String) (line : String) (h : Line2025 line) :
    yearsLine dated.base dated.forYear args none line = globalLineV29 model args line :=
  DatedModel.line_2025 dated args line h

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard modelledYears dated.forYear == [2025, 2026]

end LcGlobal
