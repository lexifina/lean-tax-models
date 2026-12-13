import SvGlobal.Model
import TaxKernel.Global2
import TaxKernel.Keys
import SvGlobal.FamilyIds

/-!
# El Salvador: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: y2026/research/sv.json. Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/sv_cfg.json`.

| 2025 family | 2026 |
|---|---|
| VAT | unchanged (B, CIAT) | same |
| CIT | unchanged (B, CIAT) | same |
| PIT | unchanged (B, CIAT) | |
| others | unknown | |

L057 (reviewer D12 2026-12-12): converted in place by `the build tools`: an arm that rewrites its own 2025 family is `.rework` (the kernel hands it the family), not a second look-up by name. This file carries hand edits made after `y2026/build/b1/mkmodel.py` wrote it, and that generator reads `results/`: it is maintained by hand from now (mkmodel.py writes the same `.rework` form).
-/

namespace SvGlobal.Y2026
open TaxKernel TaxKernel.Global


set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "Impuesto a la Transferencia de Bienes Muebles y a la Prestación de Servicios (IVA)" =>
    .same "Impuesto a la Transferencia de Bienes Muebles y a la Prestación de Servicios (IVA): rate unchanged for 2026 (research sv.json, CIAT tax-rate database, no 2025-26 measure on the rate: secondary, B)"
  | "1200 Impuesto sobre la renta (personas jurídicas)" =>
    .rework (fun f =>
      { f with run := fun a g p => (f.run a g p).map fun ch => { ch with statute := ch.statute ++ (if ch.tax.startsWith "Withholding tax (non-residents)" then "; 2026: PwC WWTS El Salvador (all pages last reviewed 27.9.2026; significant developments list only D.L. 544/2026 art. 158 CT, D.L. 568/2026 art. 28 LISR interpretation and the Quincena 25 law): modelled withholding unchanged: 20 % on non-residents (25 % tax havens, not modelled), dividends 5 %; D.L. 544/2026 (April 2026) art. 158 CT: non-resident income from securities traded on the Salvadoran stock exchange 0 % instead of 3 %, not modelled in either year (no listed-security flag on payments abroad) (research sv 9, B; builder B16)" else "; 2026: 1200 Impuesto sobre la renta (personas jurídicas): rate unchanged for 2026 (research sv.json, CIAT tax-rate database, no 2025-26 measure on the rate: secondary, B)") } })
  | "5200 Impuesto especial a la primera matrícula" =>
    .same "D.L. 234/2009 arts. 7-8: lexifina/el-salvador-law decreto/2009/0234 holds one version (from 2025-09-02, Asamblea consolidated text), no 2025-26 amendment (research c2025/sv.json entry 14, B)"
  | "1100 ganancia de capital (LISR arts. 14, 14-A, 42)" =>
    .same "PwC WWTS El Salvador (all pages last reviewed 27.9.2026; significant developments list only D.L. 544/2026 art. 158 CT, D.L. 568/2026 art. 28 LISR interpretation and the Quincena 25 law). Grade B. (builder B12, B)"
  | "2200 pension contribution (employer)" =>
    .same "PwC WWTS El Salvador (all pages last reviewed 27.9.2026; significant developments list only D.L. 544/2026 art. 158 CT, D.L. 568/2026 art. 28 LISR interpretation and the Quincena 25 law). Grade B. (builder B12, B)"
  | "3000 INSAFORP" =>
    .same "PwC WWTS El Salvador (all pages last reviewed 27.9.2026; significant developments list only D.L. 544/2026 art. 158 CT, D.L. 568/2026 art. 28 LISR interpretation and the Quincena 25 law). Grade B. INSAFORP 1 % for employers with more than ten employees, as modelled; (builder B12, B)"
  | "1100 capital income and gains stacked on the 1.x model" =>
    .replace ([SvGlobal.Capital.capF].map fun f => { f with run := fun a g p => (f.run a g p).map fun ch => { ch with statute := ch.statute ++ "; 2026: PwC WWTS El Salvador (all pages last reviewed 27.9.2026; significant developments list only D.L. 544/2026 art. 158 CT, D.L. 568/2026 art. 28 LISR interpretation and the Quincena 25 law). Grade B. Stacked tax on interest, dividends, rent and long-held listed-share gains follows the 1.x PIT, which research holds unchanged for 2026 (LISR art. (research B; builder B12: withStack family rebuilt on the 2026 PIT, which is .same)" } })
  | "4400 impuesto sobre transferencia de bienes raíces" => .same "PwC WWTS El Salvador (reviewed 27.9.2026; D.L. 544/2026 and 568/2026 do not touch it): 3 % above USD 28 571,43 unchanged (reviewer R12, B) (kernel maintainer K2b)"
  | "5121 excises" =>
    .rework (fun f =>
      { f with run := fun a g p => (f.run a g p).map fun ch => { ch with statute := ch.statute ++ (if ch.tax.startsWith "Contribución de Conservación Vial (FOVIAL)" then "; carried forward, 2026 unverified" else if ch.tax.startsWith "Impuesto sobre bebidas gaseosas" then "; 2026: PwC WWTS El Salvador (all pages last reviewed 27.9.2026; significant developments list only D.L. 544/2026 art. 158 CT, D.L. 568/2026 art. 28 LISR interpretation and the Quincena 25 law): soft drinks 10 % ad valorem on the suggested retail price excl. VAT, as modelled (D.L. 237/2009 art. 4) (research sv 6, B; builder B16: kept; FOVIAL, entry 3, listed grade C)" else "; 2026: PwC WWTS El Salvador (all pages last reviewed 27.9.2026; significant developments list only D.L. 544/2026 art. 158 CT, D.L. 568/2026 art. 28 LISR interpretation and the Quincena 25 law): alcohol USD 0.09 to 0.16 per 1 % vol per litre plus 8 % ad valorem on the suggested retail price excl. VAT, as modelled (D.L. 640/1996 art. 43) (research sv 5, B; builder B16: kept; FOVIAL, entry 3, listed grade C)") } })
  | "2200 ISSS (patrono, 7,5 %) (reviewer X4)" => .replace [SvGlobal.X4Wages20.family26]
  | "5121 tabaco" => .same "carried forward, 2026 unverified (Y26, 2026-11-26): the 2025 rule is applied on the 2026 key; no 2026 source was read"
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .same "ISR personas naturales (LISR art. 37 tabla, USD 6 600 threshold already in the 2025 model) unchanged for 2026 (research sv.json pit, CIAT-led: secondary, B)",
    families := familyYear,
    absent := [{ oecd := .estate, why := "Not levied in 2026: Deloitte El Salvador Highlights 2026 (updated January 2026, a 2026-reviewed guide): \"There is no inheritance tax or estate tax.\" and \"There is no net wealth tax or net worth ta ... (builder B15)" }, { oecd := .salesTax, why := "PwC WWTS El Salvador (all pages last reviewed 27.9.2026; significant developments list only D.L. 544/2026 art. 158 CT, D.L. 568/2026 art. 28 LISR interpretation and the Quincena 25 law). Grade B. (builder B12)" }, { oecd := .wealth, why := "PwC WWTS El Salvador (all pages last reviewed 27.9.2026; significant developments list only D.L. 544/2026 art. 158 CT, D.L. 568/2026 art. 28 LISR interpretation and the Quincena 25 law). Grade B. (builder B12)" }] ++ [{ oecd := .propertyRecurrent, why := "4100: no recurrent tax on immovable property in 2026: Deloitte El Salvador Highlights 2026: 'There is no real property tax.' (reviewer R12, B) (reviewer G1)" }],
    notes := ["El Salvador 2026: kernel 2.10.0 dated model; family statuses in SvGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => SvGlobal.X4Wages20.notes26 g ++ SvGlobal.RealProperty.notes g ++ [] ++ ((((SvGlobal.model.families.filter ((·.id == some SvGlobal.FamilyIds.fam5121Excises))).flatMap fun f => f.run args g []).filter fun ch => ch.tax.startsWith "Contribución de Conservación Vial (FOVIAL)").map (fun ch => ch.tax) |>.eraseDups.map fun t => s!"{t}: 2026 not modelled (grade C)") ++ (if g.entity == .company && g.company.paymentsAbroad.any (fun p => p.kind == .interest || p.kind == .dividend) then ["1200 withholding: non-resident income from securities traded on the Salvadoran stock exchange 0 % from April 2026 (D.L. 544/2026, Código Tributario art. 158; 3 % before): not modelled (no listed-security flag), as in 2025"] else []) }

def modelPreHome : GlobalModel := SvGlobal.model.forYear plan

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

def homeFamilies : List String := ["4400 impuesto sobre transferencia de bienes raíces"]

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
#guard (SvGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == 2026

-- withStack family (PATTERN 2): rebuilt on this key's PIT (.same: the 1.x pitOf), never reused by .same
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((SvGlobal.model.families.filter (·.name == "1100 capital income and gains stacked on the 1.x model")).map (·.name)) == [SvGlobal.Capital.capF.name]

-- provenance: property (each reworked arm is keyed to exactly one 2025 family: `.rework` = the generated by-name `.replace`, FamilyYear.rework_eq_replace)
#guard ["1200 Impuesto sobre la renta (personas jurídicas)", "5121 excises"].all fun n => (SvGlobal.model.families.filter (·.name == n)).length == 1
-- provenance: property (L057 reviewer D13: on the base and year models, picking a family by its typed id selects exactly the families its printed name did)
#guard SvGlobal.model.families.all fun f => (f.name == "5121 excises") == (f.id == some SvGlobal.FamilyIds.fam5121Excises)
#guard model.families.all fun f => (f.name == "5121 excises") == (f.id == some SvGlobal.FamilyIds.fam5121Excises)
end SvGlobal.Y2026

namespace SvGlobal
open TaxKernel TaxKernel.Global

/-- El Salvador with its tax years: 2025 (the released model, unchanged) and 2026. -/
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

end SvGlobal
