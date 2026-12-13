import UyGlobal.Model
import UyGlobal.Y2026.PitLine
import UyGlobal.Y2026.Capital
import TaxKernel.Global2
import TaxKernel.Keys

/-!
# Uruguay: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: `y2026/research/uy.json` (a reviewer rows 1, 2, 4, 5; RESEARCH_ERRATA uy) by builder 5. Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b5/uy_cfg.json (+ import TaxKernel.Global2)`.

| 2025 family | 2026 |
|---|---|
| IVA | same (A): T10 arts. 16, 18, 19 (reviewer L) |
| IRAE, IRNR | same (A): T4 art. 15, T8 art. 18 (reviewer L) |
| IRPF incrementos patrimoniales | same computation (B): 12 % kept; Ley 20.446 additions noted (reviewer L) |
| PIT (1.x copy), stacked capital income | changed (B): BPC 6.864 (builder B3, Y2026/PitLine.lean, Y2026/Capital.lean) |
| patrimonio | unknown (grade C) |
-/

namespace UyGlobal.Y2026
open TaxKernel TaxKernel.Global


set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "Impuesto al Valor Agregado" =>
    .same "T.O. DGI 2023 Título 10 arts. 16, 18, 19 (IMPO updated text with article notes): no 2025-26 amendment (errata reviewer L uy 2, A)"
  | "1200 Impuesto a las Rentas de las Actividades Económicas (IRAE)" =>
    .same "T.O. DGI 2023 Título 4 art. 15 (25 %) and Título 8 art. 18 (IRNR) (IMPO updated text with article notes): no 2025-26 amendment (errata reviewer L uy 4, 5, A)"
  | "1100 IRPF incrementos patrimoniales (T.O. DGI Título 7 arts. 26-37)" =>
    .same "T.O. DGI 2023 Título 7 art. 37 lit. B: restantes rentas 12 % kept; Ley 20.446 (16.12.2025) adds a 7 % rate for art. 6 num. 2 (foreign-source) income of art. 24 lit. b) subjects and incisos 14-16 to art. 29, 4-7 to art. 32, not read in full (errata reviewer L uy 1, B)"
  | "5121 Impuesto Específico Interno (IMESI)" =>
    .same "Decreto 96/990 art. 31 (10 %, original redaction) in the IMPO updated text of 2026-11-22: the newest amendment, Decreto 147/026, touches art. 35 only; Ley 20.446 IMESI arts. 468 and 633 do not touch it (research c2025/uy.json entry 3; rate A, base B)"
  | "2200 BPS employer contributions" =>
    .same "BPS guide edicion 2026 (27.5.2026): employer jubilatorio 7,5 %, Fonasa 5 %, FRL 0,10 %, FGCL 0,025 % as in 2025; IMPO Ley 18.211 art. 61 last amended by Ley 18.731 (2011) in the text current to Ley 20.446; uruguay-law: Ley 16.713 no version after 1.12.2023, Ley 19.690 none after 2018 (reviewer R2 uy 16, A; builder B2)"
  | "2200 Fondo de Garantía de Créditos Laborales" =>
    .same "BPS guide edicion 2026 (27.5.2026): employer jubilatorio 7,5 %, Fonasa 5 %, FRL 0,10 %, FGCL 0,025 % as in 2025; IMPO Ley 18.211 art. 61 last amended by Ley 18.731 (2011) in the text current to Ley 20.446; uruguay-law: Ley 16.713 no version after 1.12.2023, Ley 19.690 none after 2018 (reviewer R2 uy 16, A; builder B2)"
  | "2200 BPS first-category nondependent employer pension" =>
    .same "Ley 16.713 arts. 155, 173 and 181: first category 11 BFC monthly for a nondependent worker without staff; Ley 18.083 art. 87: employer rate 7.5% since 2007; DGI BFC Enero/2025 $ 1.744,40 and Enero/2026 $ 1.847,96, each from its year-specific official page. Only the BFC amount changes in 2026."
  | "1100 capital income and gains stacked on the 1.x model" => .replace [UyGlobal.Y2026.Capital.capF26]
  | "4400 impuesto a las trasmisiones patrimoniales (ITP)" => .same "PwC WWTS Uruguay (reviewed 2.9.2026; Budget Law 20.446 does not touch the ITP): 2 % for each party unchanged (reviewer R12, B) (kernel maintainer K2b)"
  | "4300 Impuesto a las Transmisiones Patrimoniales (transmisiones gratuitas) (reviewer F1)" => .same "ITP on gratuitous transfers of real estate 4 % / 3 % (direct heirs and legatees), unchanged in 2026 (PwC Uruguay 2.9.2026; reviewer R12, B) (reviewer F1)"
  | "4200 impuesto al patrimonio (personas físicas)" => .same "carried forward, 2026 unverified (Y26, 2026-11-26): the 2025 rule is applied on the 2026 key; no 2026 source was read"
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun args c => pitLine26 args c.raw) "BPC 2026 $ 6.864 from 1.1.2026 (Decreto Nº 11/026 de 20.01.026, DGI BPC table dgi_bpc.html & BPS valores table, A); BPS personal jubilatorio cap Febrero/2026 $ 288.836/month ($ 3.466.032/year, Ley 16.713 art. 7 C / Ley 20.130 art. 22); FONASA +2 % dependent-spouse surcharge (Ley 18.211 art. 66): every IRPF Cat. II bracket of T.O. Titulo 7 art. 37 A, the 20 BPC child deduction (art. 38 D), the 180 BPC deduction-rate limit and the FONASA 2,5 BPC limit move with it; 1.x copy UyGlobal/Y2026/Pit (build/bB3/uy_patch26.py); scale rates, montepio 15 %, FONASA 3 / 4,5 / 6 % and FRL 0,10 % carried from 2025, not re-read for 2026 (B); Ley 20.446: dividends 7 % and restantes rentas 12 % unchanged, the art. 37 B 7 % line for art. 24 b) new residents not applied (reviewer R3 uy 0)",
    families := familyYear,
    absent := [] ++ [{ oecd := .propertyOther, why := "4500: not levied in 2025 and 2026: reviewer RF 2026-11-23: OECD Global Revenue Statistics (dataflow DSD_REV_COMP_GLOBAL@DF_RSGLOBAL, URY, general government S13, heading 4500, % of GDP): 2022 0.000, 2023 0.000, 2024 0.000; nil (under 0.001 % of GDP) in every year published, so no tax is booked under this heading around the 2025-26 model years. The contribucion por mejoras yields no recorded revenue. Grade B (dataset, no tax guide reviewed in 2026 contradicts). (reviewer X3)" }],
    notes := ["Uruguay 2026: kernel 2.10.0 dated model; family statuses in UyGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => UyGlobal.F1Gifts15.notes26 g ++ UyGlobal.RealProperty.notes g ++ UyGlobal.Capital.unsupported args g ++ (if g.entity != .company && (g.household.interest != 0 || g.household.dividends != 0 || g.household.rentalIncome != 0) then ["1100 IRPF Cat. I 2026: income from non-resident entities (T.O. Titulo 7 art. 6 num. 2 as widened by Ley 20.446) and the art. 37 lit. B 7 % for art. 24 lit. b) new residents not separated (source and residence not inputs)"] else []) ++ (if g.disposals.isEmpty then [] else ["1100 IRPF Cat. I 2026: Ley 20.446 incisos 14-16 of T7 art. 29 and 4-7 of art. 32 not read in full; the 7 % rate of art. 37 lit. B for foreign-source income of art. 24 lit. b) subjects not applied"]) ++ (if g.household.adults.any (·.wages > 0) || g.entity == .company then ["BPS employer 7.5 % + 5 % + 0.1 % + 0.025 % without the jubilatorio cap (Ley 16.713 art. 14 A, art. 12; 2026 tope not applied: upper bound above it); aguinaldo exoneration from Fonasa and the complemento de cuota mutual not applied; FGCL 0.025 % charged at 0.02 % (basis-point resolution)"] else []) }

def modelPreHome : GlobalModel := UyGlobal.Cover.wrapModel 2026 (UyGlobal.model0.forYear plan)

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

def homeFamilies : List String := ["4400 impuesto a las trasmisiones patrimoniales (ITP)"]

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

/-- Impuesto anual de Enseñanza Primaria (3 Dec 2026). Texto Ordenado 2023, Título 13 (impo.com.uy, read
3 Dec 2026) art. 1º: «un impuesto anual de Enseñanza Primaria (IEP), que gravará a las propiedades inmuebles
urbanas, suburbanas y rurales»; art. 2º: «Serán contribuyentes de este impuesto los propietarios de los inmuebles,
los poseedores, los promitentes compradores ... y los usufructuarios»; art. 3º: the base is the valor real fixed by
the Dirección Nacional de Catastro. Dirección General Impositiva, amounts and rates for 2026 (gub.uy, read
3 Dec 2026): exempt below $ 282.612; «282.612 a 494.568: 0.15%; 494.569 a 2.119.563: 0.2%; 2.119.564 a 4.945.638:
0.25%; 4.945.639 en adelante: 0.3%», the rate of the band on the whole valor real. The base is the asset's
`assessed` value (the valor real of the cadastre), else its market value. Not built: the departmental
contribución inmobiliaria (the Montevideo decree for 2026 was not readable); the exemptions of art. 5º. -/
def uyPrimaria (v : Int) : Int :=
  let bp : Int := if v < 282612 then 0 else if v ≤ 494568 then 15 else if v ≤ 2119563 then 20 else if v ≤ 4945638 then 25 else 30
  divR .down (bp * v) 10000

def impuestoPrimaria26 : Family :=
  { name := "4100 Impuesto anual de Enseñanza Primaria", covers := [.propertyRecurrent],
    run := fun _ g _ =>
      g.assets.zipIdx.filterMap fun (a, i) =>
        if !a.kind.isRealEstate then none else
        let due := uyPrimaria a.statutoryValue
        if due ≤ 0 then none else
        some (flatCharge .propertyRecurrent "Impuesto anual de Enseñanza Primaria" due (event := s!"asset {i + 1}") (base := a.statutoryValue)
          (statute := "Texto Ordenado 2023 Título 13 arts. 1º-4º; DGI 2026: exempt below $ 282.612 of valor real, then 0,15 % / 0,20 % / 0,25 % / 0,30 % by band on the whole value")) }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard uyPrimaria 3000000 == 7500
#guard uyPrimaria 282611 == 0

def model : GlobalModel :=
  { modelBase26 with
    families := modelBase26.families ++ [impuestoPrimaria26] }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (UyGlobal.model0.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == 2026

-- O6C pins (13 Dec 2026): band edges of the DGI 2026 table quoted above, due = floor(rate * value).
-- provenance: statute (DGI 2026 «282.612 a 494.568: 0.15%»: 282612 * 0.0015 = 423.9 -> 423; 494568 -> 741.85 -> 741)
#guard uyPrimaria 282612 == 423
#guard uyPrimaria 494568 == 741
-- provenance: statute (DGI 2026 «494.569 a 2.119.563: 0.2%»: 494569 -> 989.1 -> 989; 2119563 -> 4239.1 -> 4239)
#guard uyPrimaria 494569 == 989
#guard uyPrimaria 2119563 == 4239
-- provenance: statute (DGI 2026 «2.119.564 a 4.945.638: 0.25%»: 2119564 -> 5298.9 -> 5298; 4945638 -> 12364.1 -> 12364)
#guard uyPrimaria 2119564 == 5298
#guard uyPrimaria 4945638 == 12364
-- provenance: statute (DGI 2026 «4.945.639 en adelante: 0.3%»: 4945639 -> 14836.9 -> 14836)
#guard uyPrimaria 4945639 == 14836

end UyGlobal.Y2026

namespace UyGlobal
open TaxKernel TaxKernel.Global

/-- Uruguay with its tax years: 2025 (the released model, unchanged) and 2026. -/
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

end UyGlobal
