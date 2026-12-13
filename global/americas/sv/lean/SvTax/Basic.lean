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

def out (c : HouseholdLine) : Out :=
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

-- provenance: statute (D.E. 10/2025 art. 1(f)(2) table: tramo II "212,12 mas 10 % sobre el exceso de 6.600,00",
-- tramo III "720,00 mas 20 % sobre el exceso de 10.742,86", tramo IV "3.462,86 mas 30 % sobre el exceso de 24.457,14";
-- cents, half-up to the cent; arithmetic by hand)
-- 8.000,00: 21212 + 10 % x 140000 = 21212 + 14000 = 35212
#guard tax37 800000 == 35212
-- 6.600,05: 21212 + 10 % x 5 = 21212.5 -> 21213
#guard tax37 660005 == 21213
-- 10.742,86 (top of tramo II): 21212 + 10 % x 414286 = 62640.6 -> 62641
#guard tax37 1074286 == 62641
-- 10.742,87 (tramo III): 72000 + 20 % x 1 = 72000.2 -> 72000
#guard tax37 1074287 == 72000
-- 10.742,89: 72000 + 20 % x 3 = 72000.6 -> 72001
#guard tax37 1074289 == 72001
-- 15.000,00: 72000 + 20 % x 425714 = 72000 + 85142.8 = 157142.8 -> 157143
#guard tax37 1500000 == 157143
-- 24.457,16: 346286 + 30 % x 2 = 346286.6 -> 346287
#guard tax37 2445716 == 346287
-- 30.000,00: 346286 + 30 % x 554286 = 346286 + 166285.8 = 512571.8 -> 512572
#guard tax37 3000000 == 512572
-- provenance: statute (LISR art. 29 num. 7: "DEDUCCIÓN FIJA DE US$1,600.00" for annual pay "no excedan de US$9,100.00")
#guard wageDeduction == 160000
#guard wageDeductionLimit == 910000
-- wage 9.100, no contributions: base 9.100 - 1.600 = 7.500,00; 21212 + 10 % x 90000 = 30212 cents -> US$ 302
#guard (person 9100 0).tax == 302
-- wage 9.101: above the limit, no deduction; base 9.101,00: 21212 + 10 % x 250100 = 46222 cents -> US$ 462
#guard (person 9101 0).tax == 462

-- provenance: statute (Ley del Seguro Social art. 29 / Reglamento art. 3: employee 3 % up to US$ 1.000 a month;
-- Ley Integral del Sistema de Pensiones art. 16: 7,25 %). Wage 15.000: 3 % x 12.000 = 360; 7,25 % x 15.000 = 1.087,5 -> 1.088; 1.448
#guard defaultContrib 15000 == 1448
-- wage 11.000 (below the cap): 3 % x 11.000 = 330; 7,25 % x 11.000 = 797,5 -> 798; 1.128
#guard defaultContrib 11000 == 1128

end SvTax
