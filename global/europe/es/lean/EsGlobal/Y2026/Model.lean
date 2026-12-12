import EsGlobal.Model
import EsGlobal.Y2026.Corporate
import EsGlobal.Y2026.Social
import EsGlobal.Y2026.Property
import EsGlobal.Y2026.PitLine
import EsGlobal.Y2026.Retenciones
import EsGlobal.Y2026.Hogar
import EsGlobal.Y2026.Req51ErdIntangible
import EsGlobal.Y2026.Req62GaliciaAjd
import EsGlobal.Y2026.Req85ValenciaHousingWealth

/-!
# Spain: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: `y2026/research/es.json` (spain-law repodiff, amending commits 2025-06-01..2026-11-22). Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/es_cfg.json`.

| 2025 family | 2026 |
|---|---|
| PIT (1.x) | changed (B) | Orden PJC/297/2026 employee SS; LIRPF DA 61.ª amended for 2026 by RDL 5/2026 art. 28; art. 20 operative text checked unchanged, art. 19.2 b)-e) expense inputs absent; art. 7 letters ñ/u/x categories not separately represented; art. 68.6 rent deduction needs tenant and household housing facts |
| 5111 IVA, 5121 IIEE | unchanged for modelled goods | RDL 29/2026 (furnished short rentals 10 % from 1.12.2026) not a modelled good |
| 1200 Impuesto sobre Sociedades | unknown (grade C) | DT 44.ª 2026 step not transcribed (builder query) |
| 4100 IBI, 2200/3000, 4300 ISD | unknown (grade C) | not read |
| others | unchanged | spain-law repodiff |
| 1200 Impuesto sobre Sociedades | changed (Y2026/Corporate.lean) | LIS DT 44.ª 2: 19/21 % micro, 23 % ERD |
| 2200/3000 employer | changed (Y2026/Social.lean): tope 5 101,20, MEI 0,75 % | Orden PJC/297/2026 |
| 4100 IBI Madrid | changed (Y2026/Property.lean): 0,414 % | Ordenanza 9/2025 |
-/

namespace EsGlobal.Y2026
open TaxKernel TaxKernel.Global

private def savingsModel26 : GlobalModel :=
  { EsGlobal.base with year := "2026", pit := fun args household => pitLine26 args household.raw }

private def listedShareRules26 : List StackRule :=
  EsGlobal.F3Stack0.rules26.map fun rule =>
    { rule with
      gainKinds := [.listedShares]
      statute := "LIRPF arts. 37.1(a), 46(b), 49, 56, 66 and 76 (2026): listed-share gains calculated from statutory disposal values, stacked on the savings base" }

private def listedShareScope26 (args : List String) (global : CanonGlobal) : Bool :=
  let adults := EsGlobal.Cover.adultsOf global
  let joint := !args.contains "--separate" && (args.contains "--joint" ||
    (global.household.raw.getObjValAs? String "filing").toOption == some "joint")
  let spouses := global.household.married && global.household.children.isEmpty && adults.length == 2 &&
    adults.all (fun adult => (adult.getObjValAs? Bool "taxResident").toOption == some true)
  (global.household.adults.length == 1 || (spouses && joint)) && -- LIRPF arts. 82.1, 83.1, 84.2: spouses elect one joint return; aggregate both spouses' income.
    !(EsGlobal.Cover.adultsOf global).any EsGlobal.Cover.declaredNonresident &&
    (global.disposals.filter (·.kind == .listedShares)).all
      (fun disposal => disposal.proceeds ≥ disposal.cost + disposal.costs)

private def propertyRules26 : List StackRule :=
  [{ name := "IRPF: ganancia por transmisión de inmueble",
     statute := "LIRPF arts. 35.1–2 and 46(b): ordinary taxable non-home sale, statutory acquisition costs and normal market value",
     gainKinds := [.realEstate], into := .capitalGains }]

private def unlistedRules26 : List StackRule :=
  [{ name := "IRPF: ganancia por transmisión de valores no cotizados",
     statute := "LIRPF arts. 37.1(b) and 46(b): ordinary equity not admitted to a regulated market; statutory transfer value",
     gainKinds := [.unlistedShares], into := .capitalGains }]

private def valuedRules26? (global : CanonGlobal) : Option (CanonGlobal × List StackRule) :=
  ((EsGlobal.F3Stack0.ordinaryProperty? global).map (fun valued => (valued, propertyRules26))) <|>
    ((EsGlobal.F3Stack0.unlistedShares? global).map (fun valued => (valued, unlistedRules26))) <|>
    ((EsGlobal.F3Stack0.ordinaryDebt? global).map (fun valued => (valued, EsGlobal.F3Stack0.ordinaryDebtRules)))

private def listedShareFamily26 : Family :=
  let family := EsGlobal.Cover.wrapFam 2026 (EsGlobal.F3Stack0.famOf savingsModel26 listedShareRules26)
  { family with run := fun args global previous =>
      if let some entry := EsGlobal.F3Stack0.debtWithinMinimum? global ESTax26.otrosGastos (min ESTax26.minContribuyente ESTax26.yp2026.minContribuyenteMad) then [entry] else
      let global := (EsGlobal.F3Stack0.quotedShares? global).getD global -- LIRPF art. 37.1(a): value the lot before the gain/loss scope check.
      match valuedRules26? global with
      | some (valued, rules) => (EsGlobal.F3Stack0.famOf savingsModel26 rules).run args valued previous -- LIRPF art. 46(a),(b): capital income and gains enter distinct savings categories.
      | none => if listedShareScope26 args global then family.run args global previous else [] }

private def listedShareNotes26 (args : List String) (global : CanonGlobal) : List String :=
  if (EsGlobal.F3Stack0.debtWithinMinimum? global ESTax26.otrosGastos (min ESTax26.minContribuyente ESTax26.yp2026.minContribuyenteMad)).isSome then [] else
  let global := (EsGlobal.F3Stack0.quotedShares? global).getD global
  if let some (valued, rules) := valuedRules26? global then
    stackUnknown savingsModel26.pit savingsModel26.route rules args valued
  else
  EsGlobal.F3Stack0.kindNotes listedShareRules26 global ++
    if global.entity == .company || !(global.disposals.any (·.kind == .listedShares)) then []
    else if listedShareScope26 args global then
      stackUnknown savingsModel26.pit savingsModel26.route listedShareRules26 args global
    else ["1100 LIRPF arts. 37.1(a), 46(b) and 82–84: structured listed shares require a single resident adult or an expressly elected joint return of two declared resident spouses without dependants, and no listed-share loss (grade C)"]

set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "5111 IVA, 5121 IIEE" =>
    .same "LIVA arts. 90, 91 for the modelled goods and LIIEE (hidrocarburos, labores del tabaco, alcohol, cerveza) not touched 2025-26 (A); RDL 29/2026 taxes furnished rentals of 30 nights or less at 10 % from 1.12.2026 (art. 20.Uno.23, 91.Uno.2.2.º), not a modelled good; spain-law repodiff over the 694 amending commits 2025-06-01..2026-11-22 (y2026/research/es.json)"
  | "1200 IRNR retención (servicios) (pass 8)" =>
    .same "TRLIRNR art. 25 not touched 2025-26 (A); spain-law repodiff over the 694 amending commits 2025-06-01..2026-11-22 (y2026/research/es.json)"
  | "5200 Impuesto especial sobre determinados medios de transporte (pass 10)" =>
    .same "LIIEE art. 70 (IEDMT) not touched 2025-26 (A); spain-law repodiff over the 694 amending commits 2025-06-01..2026-11-22 (y2026/research/es.json)"
  | "5200 Impuesto sobre vehículos de tracción mecánica (pass 10)" =>
    .same "TRLRHL art. 95 (IVTM) not touched 2025-26 (A); spain-law repodiff over the 694 amending commits 2025-06-01..2026-11-22 (y2026/research/es.json)"
  | "4400 transfer duties" =>
    .same "TRLITPAJD / Madrid ITP rate not touched 2025-26 (A); spain-law repodiff over the 694 amending commits 2025-06-01..2026-11-22 (y2026/research/es.json)"
  | "4200 Patrimonio (Madrid) + ITSGF" =>
    .same "LIP (Madrid bonificación, B) and Ley 38/2022 art. 3 ITSGF (A) not touched 2025-26; spain-law repodiff over the 694 amending commits 2025-06-01..2026-11-22 (y2026/research/es.json)"
  | "4300 Sucesiones y Donaciones (Madrid)" =>
    .same "DLeg 1/2010 (BOE consolidated block versions, research C): grupo III bonificación 50 % and 100 % on gifts <= 1 000 EUR from 1.7.2025 (Ley 2/2025), grupos I-II 99 % and the parental reductions unchanged in 2026 (A); the 2025 family applies them by event date (isdDueOn, fix2025)"
  | "1200 Impuesto sobre Sociedades" => .replace EsGlobal.Y2026.Corporate.families
  | "2200/3000 employer contributions" => .replace EsGlobal.Y2026.Social.families
  | "4100 IBI (Madrid)" => .replace EsGlobal.Y2026.Property.families
  | name => if name == EsGlobal.F3Stack0.name then
      .replace [listedShareFamily26] -- LIRPF arts. 37.1(a) and 46(b): «transmisiones de elementos patrimoniales».
    else .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun args c => pitLine26 args c.raw) "Orden PJC/297/2026 (RESEARCH_ERRATA es pit SS, A): tope 5 101,20, MEI 0,15 % worker, solidaridad 0,19 / 0,21 / 0,24 %; LIRPF arts. 63, 66 untouched 2025-26 (spain-law, A); 1.x copy EsGlobal/Y2026/Pit (yp2026); Madrid escala autonómica unchanged (TR 1/2010 art. 1, spain-madrid-law HEAD 2026-11-06, last amended Ley 13/2023: A, research E); Madrid mínimos and deductions (Ley 6/2025 study-cost deduction art. 12 ter not modelled); LIRPF DA 61.ª updated for 2026 by RDL 5/2026 art. 28 (BOE-A-2026-3810, effective 1 January 2026; https://www.boe.es/buscar/act.php?id=BOE-A-2026-3810; BOE page version 2026-09-30, held `europe/es/law/rdl5_2026_boe_20261126.html`, SHA-256 1f9ab61c5d0e4618a8188197feb2ec096d05be637b634d33cd12c7b458106209); LIRPF art. 20 operative text was checked against held official 2025 and current 2026 versions and is identical; the 2025 parameters remain applicable, with art. 19.2 b)-e) expense inputs absent. LIRPF art. 7 letters ñ, u and x have 2026 amendments whose income categories are not separately represented. The new art. 68.6 rent deduction is not calculated because tenant rent, household dwelling rights, distance, period and blocked-use facts are absent. The 2025 withholding procedure remains unread, so B",
    families := familyYear,
    extra := [EsGlobal.Y2026.Retenciones.family, EsGlobal.Y2026.Hogar.family, EsGlobal.Y2026.Req51ErdIntangible.family, EsGlobal.Y2026.Req62GaliciaAjd.family, EsGlobal.Y2026.Req85ValenciaHousingWealth.family],
    absent := [],
    notes := ["Spain 2026: kernel 2.10.0 dated model; family statuses in EsGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => EsGlobal.Y2026.Retenciones.unsupported g ++ EsGlobal.Y2026.Hogar.unsupported g ++ EsGlobal.Y2026.Req51ErdIntangible.unsupported g ++ EsGlobal.Y2026.Req62GaliciaAjd.unsupported g ++ EsGlobal.Y2026.Req85ValenciaHousingWealth.unsupported args g ++ EsGlobal.Consumption.unsupported args g ++ EsGlobal.Other.unsupported args g ++ EsGlobal.Property.unsupported args g ++ EsGlobal.Wealth.unsupported args g ++ EsGlobal.Corporate.unsupported args g ++ EsGlobal.Cover.unsupported 2026 args g ++ listedShareNotes26 args g }

def model : GlobalModel := EsGlobal.model.forYear plan

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (EsGlobal.model.families.filter plan.isUnknown).map (·.name) == ["1100/1200 optional inputs (impatriates, collective investment)"]
#guard model.year == "2026"

end EsGlobal.Y2026

namespace EsGlobal
open TaxKernel TaxKernel.Global

/-- Spain with its tax years: 2025 (the released model, unchanged) and 2026. -/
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

end EsGlobal
