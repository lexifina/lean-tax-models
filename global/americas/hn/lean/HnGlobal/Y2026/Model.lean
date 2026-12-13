import HnGlobal.Model
import TaxKernel.Global2
import HnGlobal.Y2026.Pit
import TaxKernel.Keys
import HnGlobal.FamilyIds

/-!
# Honduras: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: `y2026/research/hn.json`. Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/hn_cfg.json`.

| 2025 family | 2026 |
|---|---|
| VAT | unchanged (B, CIAT) | same |
| CIT | unchanged (B, CIAT) | same |
| PIT | changed (A scale, B deductions; Y2026/Pit.lean, builder 5) | line |
| 1100 stacked family | rebuilt on the 2026 PIT (`capF26`, builder X4) | replace |
| others | unknown | |

L057 (reviewer D12 2026-12-12): converted in place by `the build tools`: an arm that rewrites its own 2025 family is `.rework` (the kernel hands it the family), not a second look-up by name. This file carries hand edits made after `y2026/build/b1/mkmodel.py` wrote it, and that generator reads `results/`: it is maintained by hand from now (mkmodel.py writes the same `.rework` form).

L057 (reviewer D12 2026-12-12): 1 arm(s) whose every tax-prefix drop was vacuous are `.same` again: each dropped tax is made at one site, in a def the arm's 2025 family does not reach (agentD12/vac3.py R1-R6), so the filter kept every charge and `Family.reuse` cites the evidence exactly as the arm did.

L057 (reviewer D12 2026-12-12): in 1 reworked arm(s) the tax-prefix drop was vacuous and is gone: each dropped tax is made only in defs the arm's 2025 family does not reach (agentD12/vac3.py R1-R7), so the filter kept every charge.
-/

namespace HnGlobal.Y2026
open TaxKernel TaxKernel.Global

set_option linter.unusedVariables false in
/-- Charges the 2025 code of a filtered family books for taxes not read for 2026: listed grade C. -/
def droppedNotes (args : List String) (g : CanonGlobal) : List String :=
  (((HnGlobal.model.families.filter fun f => ["Impuesto Sobre Ventas", "1200 Impuesto sobre la renta (personas jurídicas)"].contains f.name).flatMap fun f => f.run args g []).filter
    fun ch => ["Impuesto único sobre ganancias de capital (10 %)", "IHSS Enfermedad y Maternidad (patrono)", "IHSS Invalidez, Vejez y Muerte (patrono)", "INFOP (patrono, 1 %)"].any fun t => ch.tax.startsWith t).map (fun ch => ch.tax) |>.eraseDups.map
    fun t => s!"{t}: 2026 not modelled (grade C)"

open AmerCommon in
/-- The 1.x income tax on the 2026 scale (Acuerdo SAR-01-2026, `k26`): the base the 2026 stacked family stacks on. -/
def pitOf26 (args : List String) (c : HouseholdLine) : Int := jsonIncomeTax ((k26.computeWith args c).toJson)

open AmerCommon in
/-- HN 0 (builder X4): the 2025 withStack family rebuilt on the 2026 PIT (PATTERN 2: a family stacked on the PIT is never `.same` when the PIT changed):
charge = the 2026-scale income tax with the additional interest, dividends, rent and listed-share gains less without them. -/
def capF26 : Family := stackFamily pitOf26 "1.x model income tax on household interest, dividends, rentalIncome, capitalGains (stackedTax) on the 2026 scale (Acuerdo SAR-01-2026, La Gaceta 37,051 of 23.1.2026); dividends 10 % WHT and capital gains 10 % unchanged (PwC WWTS Honduras, reviewed 10.8.2026, B)"

set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "Impuesto Sobre Ventas" => .same "Impuesto Sobre Ventas: rate unchanged for 2026 (research hn.json, CIAT tax-rate database, no 2025-26 measure on the rate: secondary, B)"
  | "1200 Impuesto sobre la renta (personas jurídicas)" => .rework (fun f =>
      { f with run := fun a g p => (f.run a g p).map fun ch => { ch with statute := ch.statute ++ (if ch.tax.startsWith "Withholding tax (non-residents)" then "; 2026: PwC WWTS Honduras (all pages last reviewed 10.8.2026; significant developments: no significant changes during the past year). Grade B. WHT on non-residents: dividends 10 %, interest 10 %, royalties 25 %, services 25 % (other income 10 %), as modelled (LISR art. 5). (research B; builder B12)" else "; 2026: 1200 Impuesto sobre la renta (personas jurídicas): rate unchanged for 2026 (research hn.json, CIAT tax-rate database, no 2025-26 measure on the rate: secondary, B)") } })
  | "1100 ganancias de capital (LISR art. 10)" =>
    .same "PwC WWTS Honduras (all pages last reviewed 10.8.2026; significant developments: no significant changes during the past year). Grade B. Capital gains 10 % on the net gain whatever the residence (ZOLITUR 4 %); non-resident seller: buyer withholds 4 % of the value as an advance, as modelled. (builder B12, B)"
  | "3000 INFOP" =>
    .same "PwC WWTS Honduras (all pages last reviewed 10.8.2026; significant developments: no significant changes during the past year). Grade B. INFOP employer 1 % on total accrued payroll, as modelled. (builder B12, B)"
  | "4400 impuesto de tradición de inmuebles" => .same "Deloitte Honduras Highlights 2026 (the same text as 2025): transfer of immovable property for consideration 1,5 % of the transfer value, no stamp duty (reviewer R12, B; reviewer G1)"
  | "1100 capital income and gains stacked on the 1.x model" => .replace [capF26]
  | "5121 Impuesto selectivo al consumo / producción y consumo (reviewer F2)" => .replace [HnGlobal.F2Excise3.family26]
  | "2200 IHSS employer contributions" =>
    .same "IHSS ceilings under Decreto 48-2024 arts. 1-2 (La Gaceta 36,545, 28 May 2024) and Reglamento art. 28: employer rates 5 % (EM) and 3.5 % (IVM) up to L 11,903.13/month; official RAP Comunicado de Techos 2026 (12 May 2026, https://www.rap.hn/wp-content/uploads/2026/05/Comunicado-de-Techos-2026.pdf, an archived copy 20261010033935, SHA256 53d44690b28e1119f23fb68aa4b111378b719865315ed395c83fa633a7e28f48) confirms that from January 2026 the IHSS IVM ceiling remains L 11,903.13/month (Grade A)"
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun args c => (k26.computeWith args c).toJson) pitEvidence,
    families := familyYear,
    absent := [{ oecd := .wealth, why := "Not levied in 2026: Deloitte Honduras Highlights 2026 (updated January 2026, a 2026-reviewed guide): \"A tax applies to the total net assets of legal entities domiciled in Honduras at a rate of 1% ... (builder B15)" }] ++ [{ oecd := .estate, why := "4300: no inheritance, estate or gift tax in 2026: Deloitte Honduras Highlights 2026 (updated January 2026): \"There is no inheritance tax or estate tax\"; no gift tax in its complete list (reviewer R21, B) (reviewer F1)" }],
    notes := ["Honduras 2026: kernel 2.10.0 dated model; family statuses in HnGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => HnGlobal.F2Excise3.notes26 g ++ HnGlobal.RealProperty.notes g ++ HnGlobal.Corporate.ownerLoanNotes g ++ droppedNotes args g } -- LISR art. 12(e): retain only the owner-interest input conditions in 2026.

def modelPreHome : GlobalModel := HnGlobal.model.forYear plan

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

def homeFamilies : List String := ["4400 impuesto de tradición de inmuebles"]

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

/-- Impuesto sobre Bienes Inmuebles, the municipal yearly tax (2 Dec 2026). Ley de Municipalidades (Decreto 134-90)
art. 76 as amended by Decreto 124-95 (held official copy): «el Impuesto sobre Bienes Inmuebles se pagará anualmente,
aplicando una tarifa de hasta L.3.50 por millar, tratándose de bienes inmuebles urbanos y hasta de L.2.50 por
millar, en caso de inmuebles rurales. La tarifa aplicable la fijará la Corporación Municipal»; exempt: «a) Los
inmuebles destinados para habitación de su propietario, así: 1. En cuanto a los primeros CIEN MIL LEMPIRAS
(L.100,000.00) de su valor catastral registrado o declarado en los municipios de 300.001 habitantes en adelante»
(60,000 and 20,000 lempiras in smaller municipalities). The rate is the municipality's: `localRates.propertyTax`
(per mille of the cadastral value; on the line, in the household or on the asset), applied to the asset's assessed
value, else its market value. Without it the capital's rate is used: Alcaldía Municipal del Distrito Central, Plan
de Arbitrios art. 11 (the plan the municipality's page gives as in force, amdc.hn, read 2 Dec 2026): «tres Lempiras
con cincuenta centavos (L.3.50) por millar, tratándose de Bienes Inmuebles urbanos». A `home` asset is the owner's
dwelling and has the first 100,000 lempiras exempt (the capital's class). Rural property (2.50 per mille) and the
smaller exemptions are not distinguished. The tax on a transfer (1.5 %, Decreto 17-2010 art. 46) falls on the
seller, so a buyer bears none. -/
def bienesInmuebles : LocalTax :=
  { key := "propertyTax", name := "Impuesto sobre Bienes Inmuebles", base := .assets [.home, .realEstate, .land],
    unit := .permille, homeExempt := 100000, maxNum := 35, maxDen := 10,
    default := some { municipality := "Distrito Central", num := 35, den := 10, source := "Alcaldía Municipal del Distrito Central, Plan de Arbitrios art. 11: L.3.50 por millar (urbanos)", date := "2026-12-02" },
    statute := "Ley de Municipalidades (Decreto 134-90) art. 76 (Decreto 124-95): up to 3.50 per mille of the cadastral value; first 100,000 lempiras of the owner's dwelling exempt" }

def bienesInmuebles26 : Family := bienesInmuebles.family

def model : GlobalModel :=
  { modelBase26 with
    families := modelBase26.families ++ [bienesInmuebles26, HnGlobal.Social.rapF26],
    unsupported := fun args g => modelBase26.unsupported args g ++ bienesInmuebles.unknown g }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (HnGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard ((HnGlobal.model.families.filter (·.name == "1100 capital income and gains stacked on the 1.x model")).map (·.name)) == [capF26.name]
#guard model.year == 2026

-- provenance: property (each reworked arm is keyed to exactly one 2025 family: `.rework` = the generated by-name `.replace`, FamilyYear.rework_eq_replace)
#guard ["1200 Impuesto sobre la renta (personas jurídicas)"].all fun n => (HnGlobal.model.families.filter (·.name == n)).length == 1
-- provenance: property (L057 reviewer D13: on the base and year models, picking a family by its typed id selects exactly the families its printed name did)
#guard HnGlobal.model.families.all fun f => (f.name == "Impuesto Sobre Ventas") == (f.id == some HnGlobal.FamilyIds.ImpuestoSobreVentas)
#guard model.families.all fun f => (f.name == "Impuesto Sobre Ventas") == (f.id == some HnGlobal.FamilyIds.ImpuestoSobreVentas)
-- provenance: property (L057 reviewer D13: on the base and year models, picking the capital stacking family by its typed id (AmerCommon.capitalStackId) selects exactly the families its printed name did)
#guard HnGlobal.model.families.all fun f => (f.name == "1100 capital income and gains stacked on the 1.x model") == (f.id == some AmerCommon.capitalStackId)
#guard model.families.all fun f => (f.name == "1100 capital income and gains stacked on the 1.x model") == (f.id == some AmerCommon.capitalStackId)
end HnGlobal.Y2026

namespace HnGlobal
open TaxKernel TaxKernel.Global

/-- Honduras with its tax years: 2025 (the released model, unchanged) and 2026. -/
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

end HnGlobal
