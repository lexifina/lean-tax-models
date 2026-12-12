import TaxKernel.World

/-!
# El Salvador 2025: cumulative December wage withholding for a domiciled natural person

Sources (mh.gob.sv and transparenciafiscal.gob.sv answer a Cloudflare challenge to scripts; Internet Archive copies
of the Ministry's own files were used; not bypassed):
* Decreto Ejecutivo No. 10 of 30 April 2025 "Tablas de retencion del Impuesto sobre la Renta"
  (`transparenciafiscal.gob.sv/downloads/pdf/700-DGII-DC-2025-01.pdf`, capture 2025-05-22, 8 scanned pages, OCR checked
  against the page images), Considerando I: "mediante Decreto Legislativo No. 293, de fecha 30 de abril de 2025, se
  introdujo reforma al articulo 37 ... modificacion de los Tramos I y II de la Tabla para el Calculo del Impuesto de
  Personas Naturales ... se amplio la base exenta ... hasta ... ($6,600.00) de ingresos anuales"; art. 1 f) 2) annual
  recalculation table (December), "guardando consonancia con lo dispuesto en el articulo 37": I 0,01-6.600,00 sin
  retencion; II 6.600,01-10.742,86 10 % sobre el exceso de 6.600,00 mas 212,12; III 10.742,87-24.457,14 20 % sobre el
  exceso de 10.742,86 mas 720,00; IV 24.457,15 en adelante 30 % sobre el exceso de 24.457,14 mas 3.462,86;
  art. 1 e): the deduction of US$1.600 of LISR art. 29 num. 7 for "personas naturales asalariadas cuyo monto anual sea
  igual o inferior a nueve mil cien dolares (US$9,100.00)"; d): labour social-security contributions and pension
  contributions are not taxable remuneration.
* D.L. 293 of 30 April 2025, art. 1, replaces the LISR art. 37 table for annual "RENTA IMPONIBLE". The published
  Assembly decree is distinct from the withholding table below; the annual calculation is not implemented here.
Amounts in cents.
-/

namespace SvTax
open TaxKernel

/-- D.E. 10/2025 art. 1(f)(2) December withholding table (cents): "sobre el exceso de"
+ "mas cuota fija de". -/
def art37 : List CumRow :=
  [⟨0, 0, 0⟩, ⟨660000, 21212, 1000⟩, ⟨1074286, 72000, 2000⟩, ⟨2445714, 346286, 3000⟩]
/-- LISR art. 29 num. 7 (as quoted by D.E. 10 art. 1 e): US$ 1.600 for salaried persons with annual pay at most
US$ 9.100. -/
def wageDeduction : Int := 160000
def wageDeductionLimit : Int := 910000

/-- The table with its "Desde ... Hasta" bounds: each tramo starts one cent above the previous "Hasta", so at exactly
US$ 10.742,86 tramo II still applies (cents; the fixed 212,12 is due from the first cent above US$ 6.600,00). -/
def tax37 (b : Int) : Int :=
  let ticks :=
    if b ≤ 660000 then 0
    else if b ≤ 1074286 then 21212 * BP + 1000 * (b - 660000)
    else if b ≤ 2445714 then 72000 * BP + 2000 * (b - 1074286)
    else 346286 * BP + 3000 * (b - 2445714)
  divR .halfUp ticks BP

structure Person where
  base : Int
  tax : Int
  deriving Repr

/-- Employee contributions of a wage when the line gives no `svEmployeeContrib` (annual dollars; model quality sweep,
1 Dec 2026): ISSS 3 % of the wage up to US$ 1.000 a month (Ley del Seguro Social art. 29; Reglamento para la Aplicación
del Régimen del Seguro Social art. 3; PwC WWTS El Salvador, other taxes: employee 3 %, US$ 30.00 a month above US$ 1.000)
and the pension contribution, 7,25 % "al trabajador" (Ley Integral del Sistema de Pensiones art. 16), on the whole wage as
the employer's 8,75 % in `SvGlobal.Social` (no maximum base applied). D.E. 10/2025 art. 1 d): both are not taxable
remuneration, so `person` takes them off the base. -/
def defaultContrib (wage : Int) : Int :=
  let w := pos wage
  divR .halfUp (min w 12000 * 300) BP + divR .halfUp (w * 725) BP

/-- `contrib` = the person's labour social-security and pension contributions (annual, dollars). -/
def person (wage contrib : Int) : Person :=
  let w := pos wage * 100
  let afterContrib := pos (w - pos contrib * 100)
  let ded := if wage > 0 && w ≤ wageDeductionLimit then wageDeduction else 0
  let base := pos (afterContrib - ded)
  { base, tax := divR .halfUp (tax37 base) 100 }

def out (c : Canon) : Out :=
  let given := c.int? "svEmployeeContrib"
  let contrib := match given with
    | some v => pos v
    | none => sumInts (c.adults.map fun adult => defaultContrib adult.wages)
  let shares := if given.isNone then c.adults.map fun adult => defaultContrib adult.wages else match c.adults with
    | [first, second] =>
      let firstWage := pos first.wages
      let secondWage := pos second.wages
      let wageTotal := firstWage + secondWage
      if wageTotal == 0 then [half1 contrib, half2 contrib]
      else if firstWage ≤ secondWage then
        let firstShare := divR .halfUp (contrib * firstWage) wageTotal
        [firstShare, contrib - firstShare]
      else
        let secondShare := divR .halfUp (contrib * secondWage) wageTotal
        [contrib - secondShare, secondShare]
    | _ => [contrib]
  let ps := (c.adults.zip shares).map fun (adult, share) => person adult.wages share
  let earners := (c.adults.filter fun adult => adult.wages > 0).length
  let contribNotes :=
    if given.isNone then
      (if earners == 0 then [] else
        ["Employee contributions computed from the wage: ISSS 3 % up to US$ 1.000 a month and pension 7,25 % of the whole wage (no maximum base applied; the aguinaldo is not separated); a line's svEmployeeContrib replaces them."])
    else if contrib == 0 then
      if earners == 0 then [] else
        ["Employee social-security and pension contributions are not calculated; no positive svEmployeeContrib was applied to wages."]
    else if earners == 0 then
      ["svEmployeeContrib is reported as employeeSocial, but there are no positive wages to reduce."]
    else if earners > 1 then
      ["The reported svEmployeeContrib household total is allocated in proportion to wages; actual contributions per earner are not verified."]
    else []
  let unsup :=
    contribNotes ++
    ["Wage income tax uses the cumulative December withholding table in D.E. 10/2025 art. 1(f)(2). It does not compute per-period withholding, subtract amounts already withheld, or assess annual liability.",
     (if c.year == 2025 then
        "D.E. 10 applies from May 2025. The separate annual schedule enacted by D.L. 293/2025 art. 1 (LISR art. 37) is not applied here."
      else s!"The {c.year} calculation carries forward the 2025 December withholding table without independent {c.year} verification. It does not apply the annual LISR table."),
     "medical and school-fee deductions (LISR art. 33) for incomes above US$ 9.100 not modelled"] ++
    (if c.adults.any (·.selfEmployment != 0) then ["selfEmployment: not modelled; ignored"] else []) ++
    (if c.interest != 0 || c.dividends != 0 || c.rentalIncome != 0 || c.capitalGains != 0 then ["capital income: final withholdings not read; ignored"] else []) ++
    (if c.adults.any (·.pension != 0) then ["pensions: not modelled"] else [])
  Out.make c "SV" "USD" (sumInts (ps.map (·.tax))) (employeeSocial := contrib)
    (detail := [Out.d "taxableIncome" (divR .down (sumInts (ps.map (·.base))) 100)])
    (unsupported := unsup)

def country : Country :=
  { code := "SV", name := "El Salvador (Impuesto sobre la Renta, personas naturales asalariadas)", currency := "USD",
    year := "2025", compute := out }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard tax37 660000 == 0
#guard tax37 660001 == 21212
#guard tax37 2445714 == 346286
#guard defaultContrib 12000 == 1230
#guard defaultContrib 24000 == 2100
#guard (person 12000 1230).tax == 725

end SvTax
