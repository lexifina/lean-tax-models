import MxGlobal.Model
import MxGlobal.Y2026.Consumption
import MxGlobal.Y2026.Capital
import MxGlobal.Y2026.Social
import MxGlobal.Y2026.PitLine
import TaxKernel.Keys
import TaxKernel.KeyRead
import MxGlobal.FamilyIds

/-!
# Mexico: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: `y2026/research/mx.json` (DOF 22.12.2025 Acuerdo; LIEPS reform). Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/mx_cfg.json`.

| 2025 family | 2026 |
|---|---|
| PIT | changed (B) | tarifas art. 96/152 2026, UMA 2026, subsidio 2026 |
| 5121 excises | changed (Y2026/Consumption.lean): tobacco 200 % + $0.8516, flavoured drinks $3.0818; alcohol and fuels dropped C | LIEPS art. 2o I C), G) |
| others | unknown | |
-/

namespace MxGlobal.Y2026
open TaxKernel TaxKernel.Global


set_option linter.unusedVariables false in
def carriedRaw (j : Lean.Json) : Lean.Json :=
  match Lean.Json.parse ((j.compress.replace "\"year\":2026" "\"year\":2025").replace "\"date\":\"2026-" "\"date\":\"2025-") with
  | .ok r => r
  | .error _ => j
def carriedInput (g : CanonGlobal) : CanonGlobal :=
  { g with year := 2025, raw := carriedRaw g.raw, household := { g.household with year := 2025, raw := carriedRaw g.household.raw } }
def carriedExcise : Family :=
  { name := "5121 carried forward entries", covers := [.excise],
    run := fun a g p =>
      ((MxGlobal.model.families.flatMap fun f => f.run a (carriedInput g) p).filter fun ch => ch.oecd == .excise && (ch.isId MxGlobal.ChargeIds.IEPSBebidasAlcoholicas || ch.isId MxGlobal.ChargeIds.IEPSCerveza || ch.isId MxGlobal.ChargeIds.IEPSVino)).map fun ch =>
        { ch with statute := ch.statute ++ "; carried forward, 2026 unverified" } }

def familyYear (n : String) : FamilyYear :=
  match n with
  | "5120 ISAN" => .replace [MxGlobal.Y2026.Consumption.isanF26]
  | "5121 excises" => .replace (MxGlobal.Y2026.Consumption.families ++ [carriedExcise])
  | "1100 capital income and gains stacked on the 1.x model" => .replace [MxGlobal.Y2026.Capital.capF26]
  | "1100 ISR enajenación de inmuebles (LISR arts. 120, 121, 124)" => .replace [MxGlobal.Y2026.Capital.reF26]
  | "1100 ISR art. 129 (10 %): listed shares held 12 months or less" => .same "LISR art. 129 fr. I (10 %): LISR not reformed between DOF 01-04-2024 and DOF 13-11-2026, whose decree is in force from 1.1.2027 (Cámara de Diputados reform list; errata H3 mx, research mx 1, 2, 6, 7)"
  | "1200 Impuesto sobre la renta (personas morales)" => .same "LISR art. 9 (30 %) and the withholding on non-residents (arts. 140, 164, 166, 167): LISR not reformed between DOF 01-04-2024 and DOF 13-11-2026, whose decree is in force from 1.1.2027 (Cámara de Diputados reform list; errata H3 mx, research mx 1, 2, 6, 7)"
  | "2200 IMSS employer quotas" => .replace [MxGlobal.Y2026.Social.sscF26]
  | "3000 Impuesto sobre Nóminas (Ciudad de México)" =>
    .same "Código Fiscal CDMX art. 158 (nómina 4 %): mexico-mexico-city-law versions to 9.10.2026, last changed 1.1.2025 (errata reviewer H6 mx 17, A)"
  | "5200 tenencia (CDMX)" =>
    .same "Código Fiscal CDMX arts. 160, 161 BIS 2, 4, 5, 9, 10 (tenencia): last changed 2020 or earlier in mexico-mexico-city-law (versions to 9.10.2026); the 19.12.2025 decree touched only 161 BIS 7 and 16 (errata reviewer H6 mx 19, A)"
  | "Impuesto al Valor Agregado" =>
    .same "the Chamber of Deputies reform list of the LIVA (an archived copy 12.10.2026) shows the last reform at DOF 12-11-2021: arts. 1o, 2o-A, 9, 15, 20 unchanged in 2026 to 12.10.2026 (A); a Paquete Económico 2027 reform after the capture (LISR was reformed DOF 13-11-2026) not checked: B. (Reviewer H2; bulk builder, B)"
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun args c => pitLine26 args c.raw) "LISR art. 96 tarifa 2026 (Anexo 8 RMF 2026, DOF 28.12.2025; UNAM transcription, B), art. 152 annual rows as monthly x 12 (B), UMA 2026 (INEGI, A), subsidio para el empleo 2026 (DOF 31.12.2025 via secondary, B); 1.x copy MxGlobal/Y2026/Pit (mxY2026); salario mínimo 2026 not read (2025 value)",
    families := familyYear,
    absent := [{ oecd := .estate, why := "PwC WWTS Mexico (pages last reviewed 6.8.2026, after the 2026 tax reform, which touched IEPS, platforms and invoicing): there is no specific inheritance, estate or gift tax in Mexico; inheritances ... (builder B13)" }, { oecd := .salesTax, why := "bulk-touches: repo mexico-law constitucion: the versions of 2025-10-10, 2025-10-16, 2026-03-03, 2026-04-11, 2026-04-24, 2026-05-07, 2026-06-02, 2026-06-03, 2026-10-08 change 21 unit file(s), none ... (bulk builder)" }, { oecd := .wealth, why := "bulk-touches: repo mexico-law constitucion: the versions of 2025-10-10, 2025-10-16, 2026-03-03, 2026-04-11, 2026-04-24, 2026-05-07, 2026-06-02, 2026-06-03, 2026-10-08 change 21 unit file(s), none ... (bulk builder)" }] ++ [{ oecd := .propertyOther, why := "4500: not levied in 2025 and 2026: reviewer RF 2026-11-23: OECD Global Revenue Statistics (dataflow DSD_REV_COMP_GLOBAL@DF_RSGLOBAL, MEX, general government S13, heading 4500, % of GDP): 2022 0.000, 2023 0.000, 2024 0.000; nil (under 0.001 % of GDP) in every year published, so no tax is booked under this heading around the 2025-26 model years. The contribuciones de mejoras yield no recorded revenue. Grade B (dataset, no tax guide reviewed in 2026 contradicts). (reviewer X3)" }],
    notes := ["Mexico 2026: kernel 2.10.0 dated model; family statuses in MxGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => MxGlobal.Y2026.Consumption.unsupported args g ++ MxGlobal.Capital.unsupported args g ++ MxGlobal.Corporate.unsupported args g ++ MxGlobal.Y2026.Social.unsupported26 g }

def modelBase26 : GlobalModel := MxGlobal.Cover.wrapModel (MxGlobal.model0.forYear plan)

/-- Guadalajara, Jalisco: impuesto predial and impuesto sobre transmisiones patrimoniales (3 Dec 2026). Ley de
Hacienda Municipal del Estado de Jalisco (Congreso del Estado, Biblioteca Virtual, text updated 11 November 2025)
art. 93 I: the predial is owed by «los propietarios, copropietarios y condóminos de predios»; art. 94 I: on «el
valor fiscal de los predios y de las construcciones»; art. 113: the transfer tax is owed by the person who
«adquiera el dominio» of the immovable. Ley de Ingresos del Municipio de Guadalajara para el ejercicio fiscal 2026
(same source, read 3 Dec 2026): art. 23, tabla 1: the predial «se causará y pagará de forma bimestral»,
«((VF-LI)*T)+CF = Impuesto Predial a pagar en el bimestre», ten bands from a rate of 0.0002540 on the first
776,142.90 pesos to 0.0004572 above 42,976,151.22; art. 28, tabla 1: transmisiones patrimoniales, eleven bands
from 2.50 % on the first 337,050.00 pesos to 3.50 % above 42,976,151.22, each with its cuota fija.
Applied to an asset or a purchase whose `region` is Guadalajara (also written GDL). The predial of the year is six
times the two-month amount on the asset's `assessed` value (the valor fiscal), else its market value; the transfer
tax is on the price, or the assessed value where higher. Not applied: the 10 % reduction for paying the year
before 1 March (art. 24), the reliefs of art. 27 (pensioners, persons of 60 or more and others), the restoration
factor of art. 28. Other municipalities of Jalisco have their own yearly laws and are not built. -/
def gdlRegion (r : String) : Bool := let x := r.toLower; x == "guadalajara" || x == "gdl"

/-- (lower limit in centavos, cuota fija in centavos, rate in ten-millionths). -/
def gdlPredialBands : List (Int × Int × Int) :=
  [(0, 0, 2540), (77614291, 19715, 2540), (105340042, 26758, 2794), (132585638, 34371, 3048), (166873976, 44823, 3302),
   (218881900, 61997, 3556), (314668552, 96059, 3810), (494426947, 164547, 4064), (985815602, 364248, 4318),
   (4297615122, 1794284, 4572)]

/-- (lower limit in centavos, cuota fija in centavos, rate in ten-thousandths). -/
def gdlTransmisionBands : List (Int × Int × Int) :=
  [(1, 0, 250), (33705001, 842625, 260), (77614291, 1984266, 270), (105340042, 2732862, 280), (132585638, 3495738, 290),
   (166873976, 4490100, 300), (218881900, 6050338, 310), (314668552, 9019724, 320), (494426947, 14771993, 330),
   (985815602, 30987818, 340), (4297615122, 143589002, 350)]

def gdlBand (bands : List (Int × Int × Int)) (c : Int) : Int × Int × Int :=
  bands.foldl (fun acc b => if b.1 ≤ c then b else acc) (bands.headD (0, 0, 0))

/-- Predial of the year in pesos on a valor fiscal in pesos. -/
def gdlPredial (v : Int) : Int :=
  if v ≤ 0 then 0 else
  let c := 100 * v
  let (lo, cf, t) := gdlBand gdlPredialBands c
  divR .halfUp (6 * (divR .down ((c - lo) * t) 10000000 + cf)) 100

/-- Transfer tax in pesos on a base in pesos. -/
def gdlTransmision (v : Int) : Int :=
  if v ≤ 0 then 0 else
  let c := 100 * v
  let (lo, cf, t) := gdlBand gdlTransmisionBands c
  divR .halfUp (divR .down ((c - lo) * t) 10000 + cf) 100

def guadalajara26 : Family :=
  { name := "4100/4400 Guadalajara: impuesto predial e impuesto sobre transmisiones patrimoniales (2026)", covers := [.propertyRecurrent, .transactions],
    run := fun _ g _ =>
      (g.assets.zipIdx.filterMap fun (a, i) =>
        if !a.kind.isRealEstate || !gdlRegion a.region then none else
        let due := gdlPredial a.statutoryValue
        if due ≤ 0 then none else
        some (flatCharge .propertyRecurrent "Impuesto predial (Guadalajara)" due (event := s!"asset {i + 1}") (level := .local) (base := a.statutoryValue)
          (statute := "Ley de Hacienda Municipal del Estado de Jalisco arts. 92-94; Ley de Ingresos del Municipio de Guadalajara 2026 art. 23 tabla 1: six two-month amounts ((VF-LI)*T)+CF")))
      ++ (g.purchases.zipIdx.filterMap fun (p, i) =>
        if !p.kind.isRealEstate || !gdlRegion p.region then none else
        let v := max p.price p.assessed
        let due := gdlTransmision v
        if due ≤ 0 then none else
        some (flatCharge .transactions "Impuesto sobre transmisiones patrimoniales (Guadalajara)" due (event := s!"purchase {i + 1}") (level := .local) (base := v)
          (statute := "Ley de Hacienda Municipal del Estado de Jalisco arts. 112-114; Ley de Ingresos del Municipio de Guadalajara 2026 art. 28 tabla 1: 2.50 % to 3.50 % by band with a cuota fija, on the acquirer"))) }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard gdlPredial 1000000 == 1524
#guard gdlTransmision 3000000 == 85650
#guard gdlTransmision 300000 == 7500

/-- LISR art. 8 (DOF text in force for 2026): interest includes «la ganancia en la enajenación de bonos, valores y otros
títulos de crédito, siempre que sean de los que se colocan entre el gran público inversionista»; arts. 133-134: an
individual accumulates the real interest into the art. 152 annual base. A disposal of kind bonds with listed true
(publicly placed) adds its gain, less the stated mxInflationAdjustment (the art. 134 adjustment, default 0), to the
household's interest. Bonds not publicly placed (art. 120 disposal of goods) are not computed here. -/
def mxBondRoute (g : CanonGlobal) (c : HouseholdLine) : HouseholdLine :=
  let ds := (match g.raw.getObjValD TaxKernel.K.«disposals».name with | .arr a => a.toList | _ => []).filter fun j =>
    TaxKernel.K.«kind».str j == "bonds" && TaxKernel.K.«listed».bool j
  let gain := isum (ds.map fun j => pos (TaxKernel.K.«proceeds».int j - TaxKernel.K.«cost».int j - TaxKernel.K.«costs».int j - TaxKernel.K.«mxInflationAdjustment».int j))
  match c.raw with
  | .obj _ => if gain == 0 then c else
      { c with interest := c.interest + gain, raw := c.raw.setObjVal! TaxKernel.K.«interest».name (Lean.toJson (c.interest + gain)) }
  | _ => c

def model : GlobalModel :=
  { modelBase26 with
    families := modelBase26.families ++ [guadalajara26],
    route := fun g => mxBondRoute g (modelBase26.route g) }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (MxGlobal.model0.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == 2026

-- provenance: property (L057 reviewer D13: on the base and year models, picking a family by its typed id selects exactly the families its printed name did)
#guard MxGlobal.model0.families.all fun f => (f.name == "1200 Impuesto sobre la renta (personas morales)") == (f.id == some MxGlobal.FamilyIds.fam1200ImpuestoSobreLaRentaPersonasMoral)
#guard model.families.all fun f => (f.name == "1200 Impuesto sobre la renta (personas morales)") == (f.id == some MxGlobal.FamilyIds.fam1200ImpuestoSobreLaRentaPersonasMoral)
end MxGlobal.Y2026

namespace MxGlobal
open TaxKernel TaxKernel.Global

/-- Mexico with its tax years: 2025 (the released model, unchanged) and 2026. -/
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

end MxGlobal
