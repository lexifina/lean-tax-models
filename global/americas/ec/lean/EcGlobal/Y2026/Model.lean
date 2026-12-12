import EcGlobal.Model
import TaxKernel.Global2
import EcGlobal.Y2026.Consumption
import EcGlobal.Y2026.PitLine
import EcGlobal.Y2026.Capital
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Ecuador: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: `y2026/research/ec.json`. Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/ec_cfg.json`.

| 2025 family | 2026 |
|---|---|
| PIT | changed (B) | copy |
-/

namespace EcGlobal.Y2026
open TaxKernel TaxKernel.Global


set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "5121 ICE (tarifas especificas: cigarrillos, alcohol, cerveza)" => .replace EcGlobal.Y2026.Consumption.families
  | "Impuesto al Valor Agregado" =>
    .same "art. 65 text unchanged (13 %, President may set 13-15 %; quoted in D.E. 465 recitals, R.O. 5S 341 of 5.8.2026). (Reviewer R3; builder B3, A)"
  | "1200 Impuesto a la renta (sociedades)" =>
    .same "SRI codification (última reforma 24.10.2025) text read; 2026 amendments screened: laws 19-44 of the Asamblea 2025-2029 (R.O. 11.2.2026-11.11.2026; none between 24.10.2025, the ...; 2026 amendments screened: laws 19-44 of the Asamblea 2025-2029 (R.O. 11.2.2026-11.11.2026; none between 24.10.2025, the SRI codification date, and 11.2.2026; no decree-laws) re ... (Reviewer R3; builder B3, A)"
  | "1100 impuesto a la renta único: utilidad en la enajenación de acciones (LRTI)" =>
    .same "SRI codification (última reforma 24.10.2025) text read; 2026 amendments screened: laws 19-44 of the Asamblea 2025-2029 (R.O. 11.2.2026-11.11.2026; none between 24.10.2025, the SRI codification date, and 11.2.2026; no decree-laws) read in the R.O. (Reviewer R3; builder B3, A)"
  | "2200 IESS employer contribution" =>
    .same "Laws 19-44 of 2026: no amendment of the Ley de Seguridad Social rates (law 25 amends the ISSPOL/ISSFA laws only). (Reviewer R3; builder B3, B)"
  | "1100 capital income and gains stacked on the 1.x model" => .replace [EcGlobal.Y2026.Capital.capF26]
  | "4300 Impuesto a la renta sobre herencias, legados y donaciones (reviewer F2)" => .replace [EcGlobal.F2Gifts15.family26]
  | "2300 Aporte al IESS de afiliados voluntarios y autónomos (reviewer F3)" => .replace [EcGlobal.F3Wages7.family26]
  | "5200 Impuesto a la propiedad de vehiculos motorizados (reviewer X4)" => .same "unchanged in 2026: the same SRI table for the 2026 fiscal year; the legal base was last reformed on 14.7.2025, before it (reviewer RC2, A) (reviewer X4)"
  | "5200 Impuesto a la compra de vehiculos usados (1 %) (reviewer K3)" => .same "unchanged in 2026: the same SRI page and law (reviewer RC2, A) (reviewer K3)"
  | "1100 utilidad en la enajenación de bonos (LRTI art. 8 num. 3, tarifa del art. 36)" => .replace [EcGlobal.Capital.bondFOf EcGlobal.Y2026.Capital.pitOf26]
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun args c => pitLine26 args c.raw) "LRTI art. 36 a) Tabla 2026 (Res. NAC-DGERCGC25-00000043, R.O. 2.º Supl. 194, 30.12.2025; research ec.json pit, A), fracción básica column derived (B); 2026-only copy EcGlobal/Y2026/Pit (build/b2/ec_patch26.py), 4 guards + 3 copied",
    families := familyYear,
    absent := [{ oecd := .salesTax, why := "bulk-touches: repo ecuador-law constitucion: the only version in the window (2025-11-16, commit 9c8a33a3cdb6, 'CRE: 4 provisions, wording unchanged', referéndum) changes no file, so art. 301 reads ... (builder B3)" }],
    notes := ["Ecuador 2026: kernel 2.10.0 dated model; family statuses in EcGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    -- LRTI arts. 9 num. 24 and 51.1-51.4 stay applicable in 2026: SRI official consolidation (PDF metadata 2025-10-31; SHA-256 850ced1bc295596c2519dfdae69363f91a19c9e728b7d663e7ca631a064b4a32; https://www.sri.gob.ec/o/sri-portlet-biblioteca-alfresco-internet/descargar/67a341b5-cb7d-4de3-bd9b-b1f0a25b603d/Ley%20de%20R%c3%a9gimen%20Tributario%20Interno.pdf); no amendment in the 2026 screen above. Corporate carries the statutory conditions and rule-presence records.
    unsupported := fun args g => EcGlobal.Corporate.unsupported args g ++ EcGlobal.K3UsedVehicles13.notes26 g ++ EcGlobal.X4Vehicles13.notes26 g ++ EcGlobal.F3Wages7.notes26 g ++ EcGlobal.F2Gifts15.notes26 g ++ EcGlobal.Consumption.iceNotes g ++ EcGlobal.Y2026.Capital.unsupported26 args g }

/-- Impuesto de alcabala on a purchase of immovable property (2 Dec 2026). Código Orgánico de Organización
Territorial, Autonomía y Descentralización (COOTAD; consolidated copy of December 2015 on defensa.gob.ec, read
2 Dec 2026; later reforms of these articles were not searched): art. 527 a) «Los títulos traslaticios de dominio
onerosos de bienes raíces»; art. 531 «Son sujetos pasivos de la obligación tributaria, los contratantes que reciban
beneficio en el respectivo contrato ... Salvo estipulación específica, se presumirá que el beneficio es mutuo y
proporcional a la respectiva cuantía»; art. 532 «La base del impuesto será el valor contractual, si éste fuere
inferior al avalúo de la propiedad que conste en el catastro, regirá este último»; art. 535 «Sobre la base imponible
se aplicará el uno por ciento (1%)». Without a stipulation the benefit is mutual, so the buyer is booked half of the
1 %. Not applied: the additional taxes of art. 536 and the exemptions of art. 534. -/
def alcabala26 : Family :=
  { name := "4400 Impuesto de alcabala (mitad del comprador)", covers := [.transactions],
    run := fun _ g _ =>
      g.purchases.zipIdx.filterMap fun (p, i) =>
        if !p.kind.isRealEstate then none else
        let v := max p.price p.assessed
        let due := divR .down v 200
        if due ≤ 0 then none else
        some (flatCharge .transactions "Impuesto de alcabala (1 %, mitad del comprador)" due (event := s!"purchase {i + 1}") (level := .local) (base := v)
          (statute := "COOTAD arts. 527 a), 531, 532, 535: 1 % of the contract value or the cadastral value if higher; borne by both contracting parties, presumed mutual: half booked on the buyer")) }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((alcabala26.run [] { id := "h", household := { id := "h" }, purchases := [{ kind := .home, price := 100000 }] } []).map (·.due)) == [500]

/-- Impuesto predial urbano (2 Dec 2026; texts read again 3 Dec 2026). COOTAD (consolidated text with last
modification of 31 December 2019 on cpccs.gob.ec; the later reform laws on asambleanacional.gob.ec to February 2026
were looked through and none found to change these articles): art. 501 «Son sujetos pasivos de este impuesto los
propietarios de predios ubicados dentro de los límites de las zonas urbanas, quienes pagarán un impuesto anual»;
art. 504 «Al valor de la propiedad urbana se aplicará un porcentaje que oscilará entre un mínimo de cero punto
veinticinco por mil (0,25 ‰) y un máximo del cinco por mil (5 ‰) que será fijado mediante ordenanza por cada concejo
municipal». The rate is the municipality's: it is read from `localRates.propertyTax` (per mille of the cadastral
value; on the line, in the household or on the asset) and applied to the asset's assessed value, else its market
value. Without a rate the tariff of the capital applies (`quitoPredial26` below).
Not applied: the mortgage deduction of art. 503, the exemptions of arts. 509-510 and the levies billed with the tax. -/
def predialUrbano : LocalTax :=
  { key := "propertyTax", name := "Impuesto predial urbano", base := .assets [.home, .realEstate, .land],
    unit := .permille, minNum := 25, minDen := 100, maxNum := 5, maxDen := 1,
    statute := "COOTAD arts. 501, 504 (0,25 to 5 per mille of the value, fixed by municipal ordinance)" }

def predialUrbano26 : Family := predialUrbano.family

/-- The capital's tariff where no rate is given (3 Dec 2026). Código Municipal para el Distrito Metropolitano de
Quito art. 1486, «Cuantía o Tarifa Impuesto Predial Urbano», biennium 2026-2027 (Ordenanza Metropolitana
No. 113-2025; the municipality's published code, codigomunicipal.quito.gob.ec, read 3 Dec 2026): nineteen ranges of
the cadastral value, each with a «Tarifa Básica por mil» and a «Tarifa Excedente por mil»: 0 to 40.000: 0 / 0,25;
to 70.000: 0,25 / 0,27; to 100.000: 0,27 / 0,29; to 200.000: 0,29 / 0,32; to 300.000: 0,32 / 0,36; to 400.000:
0,36 / 0,66; to 500.000: 0,66 / 0,96; to 750.000: 0,96 / 1,26; to 1.000.000: 1,26 / 1,56; to 1.250.000: 1,56 / 1,86;
to 1.500.000: 1,86 / 2,6; to 1.750.000: 2,6 / 2,9; to 2.000.000: 2,9 / 3,2; to 2.500.000: 3,2 / 3,5; to 3.000.000:
3,5 / 3,8; to 3.500.000: 3,8 / 4,1; to 4.000.000: 4,1 / 4,5; to 5.000.000: 4,5 / 5; above: 5 / 5; «En ningún caso,
el Impuesto Predial Urbano podrá superar el cinco por mil de la base catastral imponible». The article gives no
formula: the basic rate is read as bearing on the lower limit of the range and the excess rate on the value above
it (475.000: 400.000 at 0,66 ‰ and 75.000 at 0,96 ‰ = 336). -/
def quitoBands : List (Int × Int × Int) :=
  [(0, 0, 25), (40000, 25, 27), (70000, 27, 29), (100000, 29, 32), (200000, 32, 36), (300000, 36, 66), (400000, 66, 96),
   (500000, 96, 126), (750000, 126, 156), (1000000, 156, 186), (1250000, 186, 260), (1500000, 260, 290),
   (1750000, 290, 320), (2000000, 320, 350), (2500000, 350, 380), (3000000, 380, 410), (3500000, 410, 450),
   (4000000, 450, 500), (5000000, 500, 500)]

def quitoPredial (v : Int) : Int :=
  if v ≤ 0 then 0 else
  let (lo, basic, excess) := quitoBands.foldl (fun acc b => if b.1 < v then b else acc) (0, 0, 25)
  min (divR .down (500 * v) 100000) (divR .down (lo * basic + (v - lo) * excess) 100000)

def ecAssetJson (g : CanonGlobal) (i : Nat) : Lean.Json := (TaxKernel.K.«assets».arr g.raw).toList.getD i Lean.Json.null

def ecNoRate (g : CanonGlobal) (i : Nat) : Bool :=
  (localEntry? (localRatesJson g) "propertyTax").isNone && (localEntry? (localRatesOf (ecAssetJson g i)) "propertyTax").isNone

def quitoPredial26 : Family :=
  { name := "4100 Impuesto predial urbano (Quito, bienio 2026-2027)", covers := [.propertyRecurrent],
    run := fun _ g _ =>
      g.assets.zipIdx.filterMap fun (a, i) =>
        if !a.kind.isRealEstate || !(ecNoRate g i) then none else
        let due := quitoPredial a.statutoryValue
        if due ≤ 0 then none else
        some (flatCharge .propertyRecurrent "Impuesto predial urbano (tarifa de Quito)" due (event := s!"asset {i + 1}") (level := .local) (base := a.statutoryValue)
          (statute := "COOTAD arts. 501, 504; Código Municipal de Quito art. 1486 (Ordenanza Metropolitana 113-2025): tarifa básica and tarifa excedente by range of cadastral value, 0,25 to 5 per mille")) }

def ecPredialNotes (g : CanonGlobal) : List String :=
  if (g.assets.zipIdx.all fun (a, i) => !a.kind.isRealEstate || ecNoRate g i) then [] else predialUrbano.unknown g

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard quitoPredial 475000 == 336
#guard quitoPredial 40000 == 10
#guard quitoPredial 100000 == 27

/-- Pago a cuenta sobre las utilidades no distribuidas (2 Dec 2026). Ley de Régimen Tributario Interno art. 39.2.1,
as enacted by the Ley Orgánica de Transparencia Social (Registro Oficial, text on asambleanacional.gob.ec, read
2 Dec 2026): «Las sociedades residentes y los establecimientos permanentes en el Ecuador de sociedades no residentes
que, hasta el 31 de julio del ejercicio fiscal corriente, no distribuyan las utilidades acumuladas de los ejercicios
anteriores, pagarán ... un porcentaje de dicho saldo»: to 100.000,00 0,00 %; to 1.000.000,00 0,75 %; to
10.000.000,00 1,25 %; to 100.000.000,00 1,75 %; to 500.000.000,00 2,25 %; above 2,50 %; «En todos los casos se
aplicará una única tarifa sobre el 100% de las utilidades no distribuidas, según el rango de la tabla». The balance
is the company's `retainedProfits` (accumulated profits of earlier years not distributed by 31 July). The payment
can be set against dividend withholding or income tax when the profits are distributed or capitalised and becomes a
non-deductible cost after two further years: that later credit is not modelled. Investment funds and the other
exempt entities of the article are not distinguished. -/
def ecCompanyJson (g : CanonGlobal) : Lean.Json :=
  match g.raw.getObjVal? TaxKernel.K.«company».name with
  | .ok j => j
  | .error _ => Lean.Json.null

def pagoUtilidadesNoDistribuidas26 : Family :=
  { name := "1200 Pago a cuenta sobre las utilidades no distribuidas", covers := [.cit],
    run := fun _ g _ =>
      if g.entity != .company then [] else
      let b := TaxKernel.K.«retainedProfits».int (ecCompanyJson g)
      let bp : Int := if b ≤ 100000 then 0 else if b ≤ 1000000 then 75 else if b ≤ 10000000 then 125
        else if b ≤ 100000000 then 175 else if b ≤ 500000000 then 225 else 250
      let due := divR .down (b * bp) 10000
      if due ≤ 0 then [] else
      [flatCharge .cit "Pago a cuenta sobre las utilidades no distribuidas" due (base := b)
        (statute := "LRTI art. 39.2.1: a single rate on the whole undistributed balance of earlier years' profits at 31 July (0,75 % above 100.000 to 2,50 % above 500.000.000)")] }

def model : GlobalModel :=
  { EcGlobal.model.forYear plan with
    families := (EcGlobal.model.forYear plan).families ++ [EcGlobal.Y2026.Capital.dividendFamily26, alcabala26, predialUrbano26, quitoPredial26, pagoUtilidadesNoDistribuidas26],
    unsupported := fun args g => (EcGlobal.model.forYear plan).unsupported args g ++ ecPredialNotes g }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard EcGlobal.model.families.all (fun f => !plan.isUnknown f)
#guard model.year == "2026"

end EcGlobal.Y2026

namespace EcGlobal
open TaxKernel TaxKernel.Global

/-- Ecuador with its tax years: 2025 (the released model, unchanged) and 2026. -/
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

end EcGlobal
