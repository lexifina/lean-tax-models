import NiGlobal.Model
import TaxKernel.Global2
import TaxKernel.Keys
import NiGlobal.FamilyIds

/-!
# Nicaragua: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: y2026/research/ni.json. Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/ni_cfg.json`.

| 2025 family | 2026 |
|---|---|
| VAT | unchanged (B, CIAT) | same |
| CIT | unchanged (B, CIAT) | same |
| PIT | unchanged (B, CIAT) | |
| others | unknown | |

L057 (reviewer D12 2026-12-12): converted in place by `the build tools`: an arm that rewrites its own 2025 family is `.rework` (the kernel hands it the family), not a second look-up by name. This file carries hand edits made after `y2026/build/b1/mkmodel.py` wrote it, and that generator reads `results/`: it is maintained by hand from now (mkmodel.py writes the same `.rework` form).

L057 (reviewer D12 2026-12-12): 1 arm(s) whose every tax-prefix drop was vacuous are `.same` again: each dropped tax is made at one site, in a def the arm's 2025 family does not reach (agentD12/vac3.py R1-R6), so the filter kept every charge and `Family.reuse` cites the evidence exactly as the arm did.

L057 (reviewer D12 2026-12-12): in 1 reworked arm(s) the tax-prefix drop was vacuous and is gone: each dropped tax is made only in defs the arm's 2025 family does not reach (agentD12/vac3.py R1-R7), so the filter kept every charge.
-/

namespace NiGlobal.Y2026
open TaxKernel TaxKernel.Global

set_option linter.unusedVariables false in
/-- Charges the 2025 code of a filtered family books for taxes not read for 2026: listed grade C. -/
def droppedNotes (args : List String) (g : CanonGlobal) : List String :=
  (((NiGlobal.model.families.filter fun f => ["Impuesto al Valor Agregado", "1200 Impuesto sobre la Renta (actividades económicas)"].contains f.name).flatMap fun f => f.run args g []).filter
    fun ch => ["IR de rentas de capital y ganancias de capital: ganancias (15 %)", "INSS Régimen Integral (empleador)", "INATEC aporte mensual (2 %)"].any fun t => ch.tax.startsWith t).map (fun ch => ch.tax) |>.eraseDups.map
    fun t => s!"{t}: 2026 not modelled (grade C)"

set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "Impuesto al Valor Agregado" => .same "Impuesto al Valor Agregado: rate unchanged for 2026 (research ni.json, CIAT tax-rate database, no 2025-26 measure on the rate: secondary, B)"
  | "1200 Impuesto sobre la Renta (actividades económicas)" => .rework (fun f =>
      { f with run := fun a g p => (f.run a g p).map fun ch => { ch with statute := ch.statute ++ (if ch.tax.startsWith "Withholding tax (non-residents)" then "; 2026: PwC WWTS Nicaragua (all pages last reviewed 4.8.2026; significant developments: none during the past year; the other-taxes page reports the April 2026 ISC reform). Grade B. WHT on non-residents: dividends, interest and royalties 15 %, services 20 % (tax havens 30 %, not modelled), as modelled (Ley 822 art. 87). (research B; builder B14: charges no longer dropped)" else "; 2026: 1200 Impuesto sobre la Renta (actividades económicas): rate unchanged for 2026 (research ni.json, CIAT tax-rate database, no 2025-26 measure on the rate: secondary, B)") } })
  | "2200 INSS employer (Régimen Integral)" =>
    .same "PwC WWTS Nicaragua (all pages last reviewed 4.8.2026; significant developments: none during the past year; the other-taxes page reports the April 2026 ISC reform). (builder B12, B)"
  | "3000 INATEC 2 %" =>
    .same "The 2026 key uses the same existing 2 % on contributable salaries (Ley 582 arts. 34–36, consolidated in La Gaceta 72, 21 April 2022). Employer headcount is not the wage base. No separate 2026 rate enactment certified."
  | "1100 capital income and gains stacked on the 1.x model" =>
    .replace ([NiGlobal.Capital.capF].map fun f => { f with run := fun a g p => (f.run a g p).map fun ch => { ch with statute := ch.statute ++ "; 2026: PwC WWTS Nicaragua (all pages last reviewed 4.8.2026; significant developments: none during the past year; the other-taxes page reports the April 2026 ISC reform). Grade B. Stacked tax on additional interest, dividends and rent follows the 1.x PIT, which research holds unchanged (CIAT); PwC 2026: dividends, interest and royalties to residents 15 % WHT (definitive), as modelled. (research B; builder B12: withStack family rebuilt on the 2026 PIT, which is .same)" } })
  | "4100 impuesto sobre bienes inmuebles (IBI, Decreto 3-95)" => .same "PwC WWTS Nicaragua (reviewed 4.8.2026, no significant developments): IBI 1 % of 80 % of the cadastral value unchanged; nicaragua-law: no 2025-26 commit on Decreto 3-95 (reviewer R12, B) (kernel maintainer K2b)"
  | "1100 ganancias de capital (Ley 822 arts. 82-87, Ley 987)" =>
    .same "Deloitte Nicaragua Highlights 2026 (updated January 2026): capital gains 15 % for residents and nonresidents; dividends and interest as capital income 15 % (30 % to tax-haven residents); as modelled (Ley 822 art. 87 num. 2 as amended by Ley 987: 15 %). (builder B15, B)"
  | "5121 Impuesto Selectivo al Consumo (reviewer F2)" => .replace [NiGlobal.ExcisePeriod.family26]
  | "4300 Inheritance, gift and wealth taxes (reviewer X3)" => .same "reviewer RF 2026-11-23: EY Worldwide Personal Tax and Immigration Guide, Nicaragua chapter, the 2024 edition and the 2025-26 edition (March 2026) carry the same sentence: gifts or inheritances from Nicaraguan sources are treated as capital gains and taxed at a flat 15 %. So no separate inheritance or wealth tax: 15 % flat on the value received, both years. OECD heading 4300 revenue is nil for 2022-2024 (separate heading; the 15 % is booked in income tax). Grade B. (reviewer X3)"
  | "5112 Municipal sales and services tax (IMI) (reviewer X3)" => .replace [NiGlobal.MunicipalIncome.family26]
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .same "IR rentas del trabajo (Ley 822 art. 23 tarifa) unchanged for 2026 (research ni.json pit, CIAT-led, no 2025-26 measure: secondary, B)",
    families := familyYear,
    absent := [{ oecd := .wealth, why := "PwC WWTS Nicaragua (all pages last reviewed 4.8.2026; significant developments: none during the past year; the other-taxes page reports the April 2026 ISC reform). (builder B12)" }] ++ [{ oecd := .propertyOther, why := "4500: not levied in 2025 and 2026: reviewer RF 2026-11-23: OECD Global Revenue Statistics (dataflow DSD_REV_COMP_GLOBAL@DF_RSGLOBAL, NIC, general government S13, heading 4500, % of GDP): 2022 0.000, 2023 0.000, 2024 0.000; nil (under 0.001 % of GDP) in every year published, so no tax is booked under this heading around the 2025-26 model years. The municipal special contributions yield no recorded revenue. Grade B (dataset, no tax guide reviewed in 2026 contradicts). (reviewer X3)" }],
    notes := ["Nicaragua 2026: kernel 2.10.0 dated model; family statuses in NiGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => NiGlobal.MunicipalIncome.scope g ++ NiGlobal.X3Company4.notes26 g ++ NiGlobal.X3Gifts13.notes26 g ++ NiGlobal.ExcisePeriod.notes26 args g ++ NiGlobal.RealProperty.notes g ++ NiGlobal.Property.unsupported [] g ++ NiGlobal.Social.trainingNotes g ++ NiGlobal.Social.sizeNotes g ++ NiGlobal.Capital.prizeNotes g ++ NiGlobal.Capital.basisNotes g ++ NiGlobal.Corporate.coverageNotes g ++ droppedNotes args g }

def modelPreHome : GlobalModel := NiGlobal.model.forYear plan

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

def homeFamilies : List String := ["4100 impuesto sobre bienes inmuebles (IBI, Decreto 3-95)"]

def modelBase26 : GlobalModel :=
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

/-- Tasa registral on registering a purchase of real estate (3 Dec 2026). Ley N°. 920, Ley de Tasas de los Registros
Públicos del Sistema Nacional de Registro (La Gaceta N°. 241 of 18 December 2015; legislacion.asamblea.gob.ni, read
3 Dec 2026), art. 2: for immovables the fee is reckoned on «el avalúo fiscal o el valor declarado por las partes si
este fuere de mayor valor»; art. 3 I: «se pagarán diez córdobas (C$10.00) por cada mil córdobas (C$ 1,000.00) o
fracción, sin que el importe de los mismos pueda ser menor de ciento cincuenta córdobas (C$150.00) ni mayor de
treinta mil córdobas (C$30,000.00)», for «cada inscripción definitiva del dominio de la propiedad inmueble». Booked
on the purchaser, who registers the title. The adjustment of the two limits under art. 18 for 2026 was not found
and they are taken as enacted. The 1 % to 7 % retención definitiva of the Ley de Concertación Tributaria art. 87
num. 4 on a transfer is income tax of the seller and is not booked on a purchase; the fixed stamps of art. 240
(C$70) are not booked. -/
def niTasaRegistral (v : Int) : Int :=
  if v ≤ 0 then 0 else min 30000 (max 150 (10 * divR .up v 1000))

def tasaRegistral26 : Family :=
  { name := "4400 Tasa registral (inscripción del dominio de un inmueble)", covers := [.transactions],
    run := fun _ g _ =>
      g.purchases.zipIdx.filterMap fun (p, i) =>
        if !p.kind.isRealEstate then none else
        let v := max p.price p.assessed
        let due := niTasaRegistral v
        if due ≤ 0 then none else
        some (flatCharge .transactions "Tasa registral, inscripción del dominio" due (event := s!"purchase {i + 1}") (base := v)
          (statute := "Ley N°. 920 arts. 2, 3 I 1): C$10 per C$1,000 or fraction of the fiscal appraisal or the declared value, whichever is higher; at least C$150 and at most C$30,000")) }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard niTasaRegistral 2500500 == 25010
#guard niTasaRegistral 5000000 == 30000
#guard niTasaRegistral 10000 == 150

def model : GlobalModel :=
  { modelBase26 with
    families := modelBase26.families ++ [tasaRegistral26] }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (NiGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == 2026

-- withStack family (PATTERN 2): rebuilt on this key's PIT (.same: the 1.x pitOf), never reused by .same
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((NiGlobal.model.families.filter (·.name == "1100 capital income and gains stacked on the 1.x model")).map (·.name)) == [NiGlobal.Capital.capF.name]

-- provenance: property (each reworked arm is keyed to exactly one 2025 family: `.rework` = the generated by-name `.replace`, FamilyYear.rework_eq_replace)
#guard ["1200 Impuesto sobre la Renta (actividades económicas)"].all fun n => (NiGlobal.model.families.filter (·.name == n)).length == 1
-- provenance: property (L057 reviewer D13: on the base and year models, picking a family by its typed id selects exactly the families its printed name did)
#guard NiGlobal.model.families.all fun f => (f.name == "5121 Impuesto Selectivo al Consumo (reviewer F2)") == (f.id == some NiGlobal.FamilyIds.fam5121ImpuestoSelectivoAlConsumoAgentF2)
#guard model.families.all fun f => (f.name == "5121 Impuesto Selectivo al Consumo (reviewer F2)") == (f.id == some NiGlobal.FamilyIds.fam5121ImpuestoSelectivoAlConsumoAgentF2)
end NiGlobal.Y2026

namespace NiGlobal
open TaxKernel TaxKernel.Global

/-- Nicaragua with its tax years: 2025 (the released model, unchanged) and 2026. -/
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

end NiGlobal
