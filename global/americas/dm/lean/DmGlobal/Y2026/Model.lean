import DmGlobal.Model
import DmGlobal.Y2026.Social
import DmGlobal.Y2026.Req31CbcPenalty
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# DM: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: y2026/research/dm.json. Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/dm_cfg.json`.

| 2025 family | 2026 |
|---|---|
| VAT | unknown (C, builder_query: relief order to 31.7.2026) | |
| PIT, others | unknown (flat 10 % PIT proposed from 2027) | |
-/

namespace DmGlobal.Y2026
open TaxKernel TaxKernel.Global


set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "1200 Income tax (companies)" => .same "F3 (2026-11-25): Income Tax Act Chap. 67:01 as amended; IRD 'Current income tax rates' (company chargeable income at 25 % from 1.1.2016); the complete lists of budget measures covering 2026 (Budget Addresses FY2025/26, July 2025, and FY2026/27, 4.8.2026, pressroomopm.gov.dm; research y2026/research/dm.json, reviewer R9) leave the company rate and the s. 57 withholding (15 % final) unchanged; the employment tax rebate from 1.10.2026 (2 % of qualifying new employees' salaries, at most EC$10,000) is not modelled; enacting Acts not read (grade B)"
  | "4400 Stamp duty on the transfer of immovable property (reviewer F2)" => .same "Reviewer R21 (NEEDS25): Deloitte Highlights 2026 (updated January 2026; the 2025 edition is not published for this country) gives the law at the start of 2026; reviewer R9's screen of the budget statements (2026, and FY2025/26 where listed) found no measure on it, so the 2025 value is read as the same: stamp duty on the transfer of immovable property 2.5 % paid by the seller and 2 % by the buyer; an assurance fund fee of 1 % and a judicial fee of 1 % of the value may apply. Grade B. (reviewer F2)"
  | "1100 capital income and gains stacked on the 1.x model" =>
    .replace ([DmGlobal.Capital.capF].map fun f => { f with run := fun a g p => (f.run a g p).map fun ch => { ch with statute := ch.statute ++ "; 2026: Stacked tax on interest, dividends, rent and listed-share gains follows the PIT scale, unchanged for 2026 (15 / 25 / 35 % over 30,000; the flat 10 % and source-only taxation start 1.1.2027): the complete lists of budget measures (FY2025/26 and FY2026/27 addresses) name no measure on this tax (research dm 0, reviewer R9, B; builder Z3: withStack family rebuilt on the 2026 PIT, which is .same)" } })
  | "2200 Social Security employer" => .replace [DmGlobal.Y2026.Social.sscF26]
  | "2300 Social Security self-employed" => .replace [DmGlobal.Y2026.Social.selfF26]
  | "Value Added Tax" => .same "carried forward, 2026 unverified (Y26, 2026-11-26): the 2025 rule is applied on the 2026 key; no 2026 source was read"
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .same "IRD Dominica rates page (an archived copy 26.8.2025) and Deloitte Highlights 2026 (January 2026): 15 / 25 / 35 % over the allowance of 30,000, in force since 1.1.2018, the same in 2026 (the flat 10 % starts 1.1.2027); DSS: employee Social Security 6.75 % of earnings up to 7,000 a month in 2025 and 2026 (reviewer R20, B; builder B17: the 2025 model corrected by DM 2025-FIX-B17)",
    families := familyYear,
    absent := [{ oecd := .salesTax, why := "Complete lists of budget measures covering 2026 (reviewer R9): Budget Address FY2025/26 (July 2025): Highway Maintenance Levy reinstated from 1.10.2025 ($100 private vehicles, $50 motorcycles, $150-$ ... (builder B14)" }, { oecd := .wealth, why := "Complete lists of budget measures covering 2026 (reviewer R9): Budget Address FY2025/26 (July 2025): Highway Maintenance Levy reinstated from 1.10.2025 ($100 private vehicles, $50 motorcycles, $150-$ ... (builder B14)" }] ++ [{ oecd := .estate, why := "4300: not levied in 2025 and 2026: Reviewer R21 (NEEDS25): not levied in 2025 and 2026: Deloitte Highlights 2026 (updated January 2026; the 2025 edition is not published for this country) gives the law at the start of 2026; reviewer R9's screen of the budget statements (2026, and FY2025/26 where listed) found no measure on it, so the 2025 value is read as the same: \"There is no inheritance tax or estate tax, but gifts may be subject to transfer tax\" (gifts of property pay the stamp duty of entry 16). Grade B. (reviewer F1)" }],
    notes := ["DM 2026: kernel 2.10.0 dated model; family statuses in DmGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => DmGlobal.F2Property16.notes26 g ++ [] }

def modelPreHome : GlobalModel := DmGlobal.model.forYear plan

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

def homeFamilies : List String := ["4400 Stamp duty on the transfer of immovable property (reviewer F2)"]

def dmPurchaseJson (g : CanonGlobal) (i : Nat) : Lean.Json :=
  (TaxKernel.K.«purchases».arr g.raw).toList.getD i Lean.Json.null

-- Aliens Land Holding Regulation Act 1995 (Act No. 17 of 1995) ss. 4(2), 16 (Gazetted 25 May 1995; in force 2026):
-- an alien acquiring land pays a fee equivalent to 10 % of the market value of the land.
def dmAlienLandFee (marketValue : Int) : Int :=
  divR .down (10 * max 0 marketValue) 100

def alienLandFee26 : Family :=
  { name := "4400 Alien landholding fee", covers := [.transactions],
    run := fun _ g _ =>
      if g.entity == .company then [] else
      g.purchases.zipIdx.filterMap fun (p, i) =>
        if !p.kind.isRealEstate then none else
        if !TaxKernel.K.«dmAlienPurchaser».bool (dmPurchaseJson g i) then none else
        let mv := if p.assessed > p.price then p.assessed else p.price
        let due := dmAlienLandFee mv
        if due ≤ 0 then none else
        some (flatCharge .transactions "Alien landholding fee" due
          (event := s!"purchase {i + 1}") (base := mv)
          (statute := "Aliens Land Holding Regulation Act 1995 (Act No. 17 of 1995) ss. 4(2), 16: alien acquiring land pays 10 % of market value")) }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard dmAlienLandFee 500000 == 50000
#guard dmAlienLandFee 600000 == 60000

def model : GlobalModel :=
  { modelPreHome with
    families := (modelPreHome.families.map fun f =>
      if homeFamilies.contains f.name then
        { f with run := fun a g p =>
            match homeLines g with
            | none => f.run a g p
            | some (own, buy) =>
              (match own with | some x => (f.run a x p).filter (fun ch => !ch.event.startsWith "property transfer") | none => [])
              ++ (match buy with | some x => (f.run a x p).filter (fun ch => ch.event.startsWith "property transfer") | none => []) }
      else f) ++ [alienLandFee26, DmGlobal.Y2026.Req31CbcPenalty.cbcPenalty26],
    unsupported := fun args g =>
      (match homeLines g with
      | none => modelPreHome.unsupported args g
      | some (own, buy) => modelPreHome.unsupported args ((buy.orElse fun _ => own).getD g))
      ++ DmGlobal.Y2026.Req31CbcPenalty.notes26 g }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (DmGlobal.model.families.filter plan.isUnknown).map (·.name) == []
-- withStack family (PATTERN 2): rebuilt on this key's PIT (.same: the 1.x pitOf), never reused by .same
#guard ((DmGlobal.model.families.filter (·.name == "1100 capital income and gains stacked on the 1.x model")).map (·.name)) == [DmGlobal.Capital.capF.name]
#guard model.year == "2026"

end DmGlobal.Y2026

namespace DmGlobal
open TaxKernel TaxKernel.Global

/-- DM with its tax years: 2025 (the released model, unchanged) and 2026. -/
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

end DmGlobal
