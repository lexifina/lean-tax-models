import GtGlobal.Model
import TaxKernel.Global2
import TaxKernel.Keys

/-!
# Guatemala: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: `y2026/research/gt.json`. Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/gt_cfg.json`.

| 2025 family | 2026 |
|---|---|
| VAT | unchanged (B, CIAT) | same |
| CIT | unchanged (B, CIAT) | same |
| PIT | unchanged (B, CIAT) | same |
| others | unknown | |

L057 (reviewer D12 2026-12-12): converted in place by `the build tools`: an arm that rewrites its own 2025 family is `.rework` (the kernel hands it the family), not a second look-up by name. This file carries hand edits made after `y2026/build/b1/mkmodel.py` wrote it, and that generator reads `results/`: it is maintained by hand from now (mkmodel.py writes the same `.rework` form).

L057 (reviewer D12 2026-12-12): 1 arm(s) whose every tax-prefix drop was vacuous are `.same` again: each dropped tax is made at one site, in a def the arm's 2025 family does not reach (agentD12/vac3.py R1-R6), so the filter kept every charge and `Family.reuse` cites the evidence exactly as the arm did.

L057 (reviewer D12 2026-12-12): in 1 reworked arm(s) the tax-prefix drop was vacuous and is gone: each dropped tax is made only in defs the arm's 2025 family does not reach (agentD12/vac3.py R1-R7), so the filter kept every charge.
-/

namespace GtGlobal.Y2026
open TaxKernel TaxKernel.Global

set_option linter.unusedVariables false in
/-- Charges the 2025 code of a filtered family books for taxes not read for 2026: listed grade C. -/
def droppedNotes (args : List String) (g : CanonGlobal) : List String :=
  (((GtGlobal.model.families.filter fun f => ["Impuesto al Valor Agregado", "1200 Impuesto sobre la renta (régimen sobre las utilidades)"].contains f.name).flatMap fun f => f.run args g []).filter
    fun ch => ["Impuesto sobre ganancias de capital (10 %)", "INTECAP tasa patronal", "IRTRA (1 %)", "Impuesto a la distribución de bebidas alcohólicas destiladas", "Impuesto a la distribución de cervezas", "Impuesto a la distribución de combustibles (diésel)", "Impuesto a la distribución de combustibles (gasolina regular)", "Impuesto a la distribución de vinos"].any fun t => ch.tax.startsWith t).map (fun ch => ch.tax) |>.eraseDups.map
    fun t => s!"{t}: 2026 not modelled (grade C)"

set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "Impuesto al Valor Agregado" => .same "Impuesto al Valor Agregado: rate unchanged for 2026 (research gt.json, CIAT tax-rate database, no 2025-26 measure on the rate: secondary, B)"
  | "1200 Impuesto sobre la renta (régimen sobre las utilidades)" => .rework (fun f =>
      { f with run := fun a g p => (f.run a g p).map fun ch => { ch with statute := ch.statute ++ (if ch.tax.startsWith "Withholding tax (non-residents)" then "; 2026: PwC WWTS Guatemala (all pages last reviewed 9.6.2026; corporate and individual significant developments: none during the past year). Grade B. WHT on non-residents: dividends 5 %, interest 10 %, royalties and services 15 %, other 25 %, as modelled (Decreto 10-2012 art. 104). (research B; builder B12)" else "; 2026: Decreto 10-2012 arts. 14, 36, 43-45, 50 unchanged in SAT consolidated text captured 2026-04-17 (americas/gt/law/sat_decreto_10-2012_lat_wb20260417.pdf, SHA-256 e2de77e5e36d616bc8a856e4fc931df952734c04ea0783479026020c8f2768d8: Grade A)") } })
  | "2200 IGSS employer contributions" =>
    .same "the IGSS list of Junta Directiva acuerdos (read 23.11.2026) gives for 2025-2026 only acuerdos 1554 and 1558 (2025 budget), 1556 (waiver of surcharges on late contributions), 1560, 1561 (inventory, neonatology), 1564 (2026 budget), 1571 (Q1,000 pension bonus) and 1572 (27.10.2026: suppresses art. ... (Reviewer R6; builder B8, B)"
  | "5121 excises" =>
    .same "PwC WWTS Guatemala (all pages last reviewed 9.6.2026; corporate and individual significant developments: none during the past year).; PwC WWTS Guatemala (all pages last reviewed 9.6.2026; corporate and individual significant developments: none during the past year).; PwC WWTS Guatemala (all pages last reviewed 9.6.2026; corporate and individual significant developments: none during the past year). (builder B12, B)"
  | "1100 ganancias de capital (Decreto 10-2012 arts. 87-92)" =>
    .same "PwC WWTS Guatemala (all pages last reviewed 9.6.2026; corporate and individual significant developments: none during the past year). Grade B. Guatemalan-source capital gains 10 % flat; losses only against gains. (builder B12, B)"
  | "3000 INTECAP and IRTRA" =>
    .same "PwC WWTS Guatemala (all pages last reviewed 9.6.2026; corporate and individual significant developments: none during the past year).; PwC WWTS Guatemala (all pages last reviewed 9.6.2026; corporate and individual significant developments: none during the past year). (builder B12, B)"
  | "1100 capital income and gains stacked on the 1.x model" =>
    .replace ([GtGlobal.Capital.capF].map fun f => { f with run := fun a g p => (f.run a g p).map fun ch => { ch with statute := ch.statute ++ "; 2026: PwC WWTS Guatemala (all pages last reviewed 9.6.2026; corporate and individual significant developments: none during the past year). Grade B. Stacked tax on additional interest, dividends, rent and gains follows the 1.x PIT, which research holds unchanged (CIAT); PwC 2026: interest withheld at 10 %, dividends 5 %, capital gains 10 %, as modelled. (research B; builder B12: withStack family rebuilt on the 2026 PIT, which is .same)" } })
  | "4100/4400 IUSI y timbres en traspasos (Decretos 15-98, 37-92)" => .same "PwC WWTS Guatemala (reviewed 9.6.2026, no significant developments): IUSI 2 / 6 / 9 per mil and the 3 % stamp tax unchanged (reviewer R12, B) (kernel maintainer K2b)"
  | "6000 Impuesto de Solidaridad (ISO, Decreto 73-2008) (reviewer G2)" => .replace [GtGlobal.G2Company15.family26]
  | "5200 Impuesto sobre circulación de vehículos" => .same "carried forward, 2026 unverified (Y26, 2026-11-26): the 2025 rule is applied on the 2026 key; no 2026 source was read"
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .same "Decreto 10-2012 Libro I (arts. 10, 14, 36, 43-45, 50, 70, 72-73, 88, 92-93) unchanged for 2026 in SAT consolidated text captured 2026-04-17 (americas/gt/law/sat_decreto_10-2012_lat_wb20260417.pdf: Grade A)",
    families := familyYear,
    absent := [{ oecd := .salesTax, why := "PwC WWTS Guatemala (all pages last reviewed 9.6.2026; corporate and individual significant developments: none during the past year). (builder B12)" }],
    notes := ["Guatemala 2026: kernel 2.10.0 dated model; family statuses in GtGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => GtGlobal.Corporate.unsupported args g ++ GtGlobal.G2Company15.notes26 g ++ GtGlobal.RealProperty.notes g ++ [] ++ droppedNotes args g }

def modelPreHome : GlobalModel := GtGlobal.model.forYear plan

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

def homeFamilies : List String := ["4100/4400 IUSI y timbres en traspasos (Decretos 15-98, 37-92)"]

def model : GlobalModel :=
  { modelPreHome with
    families := modelPreHome.families.map fun f =>
      if homeFamilies.contains f.name then
        { f with run := fun a g p =>
            match homeLines g with
            | none => f.run a g p
            | some (own, buy) =>
              (match own with | some x => (f.run a x p).filter (fun ch => ch.transfer.isNone) | none => [])
              ++ (match buy with | some x => (f.run a x p).filter (fun ch => ch.transfer.isSome) | none => []) }
      else f,
    unsupported := fun args g =>
      match homeLines g with
      | none => modelPreHome.unsupported args g
      | some (own, buy) => modelPreHome.unsupported args ((buy.orElse fun _ => own).getD g) }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (GtGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == 2026

-- withStack family (PATTERN 2): rebuilt on this key's PIT (.same: the 1.x pitOf), never reused by .same
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((GtGlobal.model.families.filter (·.name == "1100 capital income and gains stacked on the 1.x model")).map (·.name)) == [GtGlobal.Capital.capF.name]

-- provenance: property (each reworked arm is keyed to exactly one 2025 family: `.rework` = the generated by-name `.replace`, FamilyYear.rework_eq_replace)
#guard ["1200 Impuesto sobre la renta (régimen sobre las utilidades)"].all fun n => (GtGlobal.model.families.filter (·.name == n)).length == 1
end GtGlobal.Y2026

namespace GtGlobal
open TaxKernel TaxKernel.Global

/-- Guatemala with its tax years: 2025 (the released model, unchanged) and 2026. -/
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

end GtGlobal
