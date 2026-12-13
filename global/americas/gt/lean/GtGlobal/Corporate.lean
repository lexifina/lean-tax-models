import GtGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# Guatemala 2025 & 2026: ISR actividades lucrativas — régimen sobre las utilidades & régimen opcional simplificado (1200)

Primary official source: Decreto Número 10-2012, Ley de Actualización Tributaria, SAT consolidated text captured
2026-04-17 (`https://portal.sat.gob.gt/portal/descarga/1899/legislacion-tributaria/78389/decreto-no-10-2012-ley-de-actualizacion-tributaria-2.pdf`,
held at `americas/gt/law/sat_decreto_10-2012_lat_wb20260417.pdf`, SHA-256
`e2de77e5e36d616bc8a856e4fc931df952734c04ea0783479026020c8f2768d8`; also 2022-07-02 capture SHA-256 `5433ea7389e70091…`),
in force for both 2025 and 2026 (Grade A):
* **art. 14**: "Se establecen los siguientes regímenes para las rentas de actividades lucrativas: 1. Régimen Sobre las
  Utilidades de Actividades Lucrativas. 2. Régimen Opcional Simplificado Sobre Ingresos de Actividades Lucrativas."
* **art. 50**: "los contribuyentes deben indicar a la Administración Tributaria, el régimen que aplicarán, de lo
  contrario la Administración Tributaria los inscribirá en el Régimen Sobre las Utilidades de Actividades Lucrativas."
* **art. 36** (general/default regime): "Los contribuyentes inscritos a este régimen aplican a la base imponible
  determinada el tipo impositivo del veinticinco por ciento (25%)."
* **art. 24** (interest limitation, régimen sobre las utilidades): "Sin perjuicio de otras normas en materia de
  deducción de intereses, el monto deducible por dicho concepto no podrá exceder al valor de multiplicar la tasa de
  interés referida en los párrafos siguientes por un monto de tres veces el activo neto total promedio presentado por
  el contribuyente en su declaración jurada anual. ... Para efectos del presente artículo, se entiende como activo
  neto total promedio, la suma del activo neto total del cierre del año anterior con la del activo neto total del
  cierre del año actual ... dividida entre dos. El activo neto total corresponde al valor en libros de todos los
  bienes que sean efectivamente de la propiedad del contribuyente. La limitación prevista en este artículo no será
  de aplicación a entidades bancarias y sociedades financieras sujetas a la vigilancia e inspección de la
  Superintendencia de Bancos y a las cooperativas legalmente autorizadas."
  Modelled: `thinCapPct := 300` (interest on debt above 3 × equity disallowed, proxying the 3 × net-assets cap;
  the Junta Monetaria semiannual maximum rate and the regulated-financial-entity exemption are not inputs).
  Conditions met: (1) régimen sobre las utilidades only (not opcionalSimplificado, which taxes gross income without
  expense deductions); (2) applies to deductible interest (arts. 16–24); (3) bank/financial/cooperative exemption
  not modelled (flag not an input).
* **arts. 43-45** (elected `"regime": "opcionalSimplificado"`):
  - **art. 43**: "deben determinar su renta imponible deduciendo de su renta bruta las rentas exentas."
  - **art. 44**: monthly taxable income "Q.0.01 a Q.30,000.00 | Importe fijo Q.0.00 | 5% sobre la renta imponible;
    Q.30,000.01 en adelante | Importe fijo Q.1,500.00 | 7% sobre el excedente de Q.30,000.00".
  - **art. 45**: "En este régimen, el período de liquidación es mensual."
  Conditions: (1) resident entity deriving Guatemalan-source lucrative income (arts. 3, 4, 10, 12: modelled;
  `foreignSourceProfit` excluded via `CxeConcepts`); (2) taxpayer election (arts. 14, 50: read from `"regime"` on the
  entity or company object; default `""` / `"utilidades"` / `"sobreUtilidades"` -> art. 36; `"opcionalSimplificado"` ->
  arts. 43-45; any other non-empty `"regime"` -> not charged, listed in `unsupported`); (3) monthly liquidation (art.
  45: annual `turnover - exemptIncome` spread evenly across the 12 monthly periods: 5 % up to Q.360,000, Q.18,000 +
  7 % above Q.360,000; uneven monthly seasonality not modelled); (4) customer withholding (arts. 46-48: collection
  mechanism, does not alter annual tax liability).
* **Título V, arts. 103-105** (withholding on payments abroad): art. 103 base is amount paid or credited; art. 104:
  5 % on dividends and profit distributions (num. 1 e.), 10 % on interest (num. 2 a.), 15 % on royalties, fees and
  scientific, economic, technical or financial advice (num. 3 c.-e.), 25 % on other income (num. 4); art. 105 final.
-/

namespace GtGlobal.Corporate
open TaxKernel TaxKernel.Global AmerCommon GtGlobal

/-- Art. 24: interest deductible up to Junta Monetaria rate × 3 × average net total assets.
Modelled as thinCapPct = 300 (3:1 debt:equity proxy; JM rate not an input).
In force for 2025 and 2026 (Decreto 10-2012 art. 24, SAT consolidated text 2026-04-17). -/
def regime : CorpRegime :=
  { name := "Impuesto sobre la renta (régimen sobre las utilidades)", sched := Schedule.flat 2500,
    thinCapPct := 300 }

-- provenance: property (well-formedness of the parameter record)
theorem regime_valid : TaxKernel.Global.CorpRegime.wf regime = true := by decide

def citStatute : String :=
  "Decreto 10-2012 arts. 14 num. 1, 36, 50 (SAT consolidated text 2026-04-17): 25 % sobre la renta imponible"

/-- Art. 44-45 annualised over 12 equal monthly liquidation periods (12 x Q.30,000 = Q.360,000; 12 x Q.1,500 = Q.18,000):
5 % up to Q.360,000 and Q.18,000 + 7 % on the excess above Q.360,000. -/
def opcionalArt44 : List CumRow := [⟨0, 0, 500⟩, ⟨360000, 18000, 700⟩]

def opcionalStatute : String :=
  "Decreto 10-2012 arts. 14 num. 2, 43, 44, 45 (SAT consolidated text 2026-04-17): Régimen Opcional Simplificado Sobre Ingresos de Actividades Lucrativas, 5 % hasta Q.30,000 mensuales (Q.360,000 anuales) y Q.1,500 mensuales (Q.18,000 anuales) + 7 % sobre el excedente de renta bruta menos rentas exentas"

def electedRegime (g : CanonGlobal) : String :=
  let r := TaxKernel.K.«regime».str g.raw
  if r != "" then r else TaxKernel.K.«regime».str (g.raw.getObjValD TaxKernel.K.«company».name)

def isUtilidades (r : String) : Bool := r == "" || r == "utilidades" || r == "sobreUtilidades"
def isOpcional (r : String) : Bool := r == "opcionalSimplificado"

def opcionalTax (co : Company) : Int :=
  let base := pos (co.turnover - co.exemptIncome)
  divR .halfUp (cumTicks opcionalArt44 base) BP

def opcionalCharge (co : Company) : Charge :=
  let gross := pos co.turnover
  let base := pos (co.turnover - co.exemptIncome)
  charge .cit "Impuesto sobre la renta (régimen opcional simplificado sobre ingresos)" gross (fun _ => base)
    (fun _ => opcionalTax co) (statute := opcionalStatute)

/-- L057 (reviewer D12 2026-12-12): the typed identity of the year's income-tax charge (either regime), set here at its making
rule; `G2Company15.isrOf` selects it by this id, not by its event ("year") and tax texts. Not printed. -/
def isrId : ChargeId := ⟨"gt.isr"⟩

def citCharges (g : CanonGlobal) : List Charge :=
  let r := electedRegime g
  if isUtilidades r then [(regime.citCharge g.company citStatute).withId isrId]
  else if isOpcional r then [(opcionalCharge g.company).withId isrId]
  else []

def wht : Wht :=
  { name := "Withholding tax (non-residents)", rules := [{ kind := .dividend, rateBp := 500, statute := "Decreto 10-2012 Libro I Título V art. 104 num. 1 e.: dividendos, reparto de utilidades 5 %" }, { kind := .interest, rateBp := 1000, statute := "Decreto 10-2012 Libro I Título V art. 104 num. 2 a.: intereses pagados o acreditados a no residentes 10 %" }, { kind := .royalty, rateBp := 1500, statute := "Decreto 10-2012 Libro I Título V art. 104 num. 3 c.: regalías 15 %" }, { kind := .services, rateBp := 1500, statute := "Decreto 10-2012 Libro I Título V art. 104 num. 3 d., e.: honorarios; asesoramiento científico, económico, técnico o financiero 15 %" }] }

-- provenance: property (well-formedness of the parameter record)
theorem wht_valid : TaxKernel.Global.Wht.wf wht = true := by decide

def citF : Family :=
  { name := "1200 Impuesto sobre la renta (régimen sobre las utilidades)", covers := [.cit, .incomeOther],
    run := fun _ g _ =>
      if g.entity != .company then [] else
      citCharges g ++ wht.charges g.company }

def families : List Family := [citF]

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  let r := electedRegime g
  when (g.entity == .company && isUtilidades r) "losses brought forward (operating losses not carried forward in art. 21; capital losses art. 91) and participation rules not modelled: taxable profit = profit + add-backs − exempt income; art. 24 interest limitation modelled as 3:1 debt:equity (thinCapPct 300; Junta Monetaria semiannual rate and regulated-financial-entity exemption are not inputs)"
  ++ when (g.entity == .company && isOpcional r) "régimen opcional simplificado (arts. 43-45): annual gross income less exempt income spread evenly across the 12 monthly liquidation periods"
  ++ (if g.entity == .company && !isUtilidades r && !isOpcional r then [s!"1200 cit: the elected regime \"{r}\" is not modelled (grade C): no CIT charged"] else [])
  ++ when (g.entity == .company && !g.company.paymentsAbroad.isEmpty) "Decreto 10-2012 art. 104: the num. 2 a. exception for loans from regulated foreign banks, 3 % for news and films, 5 % for transport, insurance and telecoms, and 25 % on other unspecified income (num. 4) not modelled; services are taken as fees or technical advice (15 %)"

-- Art. 36: 25 % of profit with no interest
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard regime.citTax { profit := 1000000 } == 250000
-- Art. 24 thin-cap proxy: debt = 200 × equity (debt 200000, equity 1000):
-- allowed debt = 3 × 1000 = 3000; excess debt = 197000; disallowed fraction = 197000/200000
-- interestExpense 9500, disallowed = 9500 × 197000 / 200000 = 9357 (floor)
-- taxable = profit + disallowed = 500 + 9357 = 9857; CIT = 9857 × 25 % = 2464 (rounded down)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard regime.citTax { profit := 500, interestExpense := 9500, debt := 200000, equity := 1000 } == 2464
-- opcionalSimplificado guards (art. 44-45, not affected by thin-cap)
#guard opcionalTax { turnover := 240000, profit := -50000 } == 12000
#guard opcionalTax { turnover := 360000, profit := 0 } == 18000
#guard opcionalTax { turnover := 35997512, profit := -100000 } == 2512626
#guard opcionalTax { turnover := 1000000, exemptIncome := 700000 } == 15000
#guard wht.amount { kind := .dividend, amount := 1000000 } == 50000
#guard wht.amount { kind := .interest, amount := 1000000 } == 100000
#guard wht.amount { kind := .royalty, amount := 1000000 } == 150000
#guard wht.amount { kind := .services, amount := 1000000 } == 150000

/- hand arithmetic (art. 24 cap read as 3 x equity): equity 1 234 567 -> allowed debt 3 703 701; debt 9 876 543, excess
6 172 842; disallowed interest 1 234 567 x 6172842 / 9876543 = 771 604.3 -> 771 604; profit 1 000 000 + 771 604 =
1 771 604 x 25 % = 442 901 (floor) -/
-- provenance: statute (Decreto 10-2012 art. 24 "tres veces el activo neto total" (3 x proxy), art. 36 25 %)
#guard regime.citTax { profit := 1000000, interestExpense := 1234567, debt := 9876543, equity := 1234567 } == 442901

end GtGlobal.Corporate
