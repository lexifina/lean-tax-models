import TaxKernel.World
import TaxKernel.WellFormed

/-!
# Guatemala 2025 & 2026: Impuesto Sobre la Renta de personas individuales (Decreto 10-2012, Libro I)

Primary official source: Decreto Número 10-2012, Ley de Actualización Tributaria, SAT consolidated text captured
2026-04-17 (`https://portal.sat.gob.gt/portal/descarga/1899/legislacion-tributaria/78389/decreto-no-10-2012-ley-de-actualizacion-tributaria-2.pdf`,
held at `americas/gt/law/sat_decreto_10-2012_lat_wb20260417.pdf`, SHA-256
`e2de77e5e36d616bc8a856e4fc931df952734c04ea0783479026020c8f2768d8`; also 2022-07-02 capture SHA-256 `5433ea7389e70091…`),
in force for both 2025 and 2026 (Grade A):
* **Art. 2**: cedular categories ("1. Las rentas de las actividades lucrativas. 2. Las rentas del trabajo. 3. Las rentas
  del capital y las ganancias de capital. ... el impuesto se liquida en forma separada, conforme a cada uno de los
  títulos de este libro").
* **Rentas del trabajo en relación de dependencia (Título III)**:
  - **Art. 70**: "Están exentas del impuesto: ... 5. El aguinaldo hasta el cien por ciento (100%) del sueldo o salario
    ordinario mensual. 6. La bonificación anual ... (bono 14) ... hasta el cien por ciento (100%) del sueldo o salario
    ordinario mensual. 7. Las pensiones, jubilaciones o montepíos que devengaren las personas individuales o sus
    beneficiarios ... y cualesquiera otra persona individual o jurídica que pague o acredite directamente a personas
    mayores de edad o incapacitados definitivamente para el trabajo". Input `gtFourteenPays` (default false): when true,
    `wages` is fourteen equal payments and two monthly salaries (`2 x wages / 14`) are exempt.
  - **Art. 72**: base imponible: a) Q.48,000 personal expenses without proof + up to Q.12,000 VAT paid (`gtVatPaid`);
    b) proven donations (capped at 5 % of renta bruta for non-state entities); c) "Las cuotas por contribuciones al
    Instituto Guatemalteco de Seguridad Social, al Instituto de Previsión Militar y al Estado y sus instituciones por
    cuotas de regímenes de previsión social"; d) non-cash-value life insurance.
  - **Art. 73**: 5 % up to Q.300,000; Q.15,000 + 7 % on the excess above Q.300,000.
* **Rentas de actividades lucrativas de personas individuales (`selfEmployment`, Título II)**:
  - **Art. 10 num. 7 & Art. 12**: resident individuals deriving income from "ejercicio de profesiones, oficios y artes"
    or business activities are taxpayers of Título II.
  - **Art. 14 & Art. 50**: default inscription when no regime is stated ("de lo contrario la Administración Tributaria
    los inscribirá en el Régimen Sobre las Utilidades de Actividades Lucrativas") -> **Art. 36** "veinticinco por ciento
    (25%)" on net taxable income (`pos a.selfEmployment`). When `"regime": "opcionalSimplificado"` is elected ->
    **Arts. 43-45** (5 % up to Q.30,000/month = Q.360,000/year; Q.18,000/year + 7 % above).
* **Rentas de capital y ganancias de capital (Título IV)**:
  - **Art. 88 num. 1 & Art. 92**: movable capital income (`interest`) and capital gains (`capitalGains`) at "diez por
    ciento (10%)".
  - **Art. 88 num. 2 & Art. 92**: immovable capital income (`rentalIncome`) base = gross rent "menos un treinta por
    ciento (30%) de esa renta en concepto de gastos, salvo prueba en contrario", taxed at "diez por ciento (10%)"
    (effective 7 % on gross non-habitual rent).
  - **Art. 93**: dividends "cinco por ciento (5%)".
* **Employee IGSS (`employeeSocial`)**: when `gtIgss` is not given, computed from IGSS Junta Directiva Acuerdos
  (`world/B12-latin-america/gt/law/w5/`): Acuerdo 410 art. 62 b) 2 % + Acuerdo 1002 art. 46 b) 1 % + Acuerdo 1124
  art. 40 b) 1.83 % = 4.83 % of wages, no ceiling, deducted under art. 72 c).
-/

namespace GtTax
open TaxKernel

/-- Art. 73: "Q.0.01 a Q 300,000.00 ... 5% sobre la renta imponible; Q.300,000.01 en adelante Q.15,000.00 + 7% sobre
el excedente de Q.300,000.00". -/
def art73 : List CumRow := [⟨0, 0, 500⟩, ⟨300000, 15000, 700⟩]
def art73Bands : Schedule := Schedule.ofList [(0, 500), (300000, 700)]

-- provenance: property (well-formedness of the parameter record)
theorem art73Bands_valid : TaxKernel.Schedule.wf art73Bands = true := by decide
/-- Art. 44-45 (Régimen Opcional Simplificado annualised over 12 months): 5 % to Q.360,000; Q.18,000 + 7 % above. -/
def art44Annual : List CumRow := [⟨0, 0, 500⟩, ⟨360000, 18000, 700⟩]
/-- Art. 36 (Régimen Sobre las Utilidades): "veinticinco por ciento (25%)". -/
def utilidadesRate : Int := 2500
/-- Art. 72 a): "cuarenta y ocho mil Quetzales (Q.48,000.00) corresponden a gastos personales sin necesidad de
comprobación alguna; y, doce mil Quetzales (Q.12,000.00) que podrá acreditar por el Impuesto al Valor Agregado pagado". -/
def personalExpenses : Int := 48000
def vatCreditCap : Int := 12000
/-- Art. 88 num. 2: "menos un treinta por ciento (30%) de esa renta en concepto de gastos, salvo prueba en contrario". -/
def rentExpenseBp : Int := 3000
/-- Art. 92: capital income (mobiliarias e inmobiliarias) and capital gains "diez por ciento (10%)". -/
def capitalRate : Int := 1000
/-- Art. 93: dividends "cinco por ciento (5%)". -/
def dividendRate : Int := 500

structure Person where
  base : Int
  tax : Int
  deriving Repr

/-- W5 pattern A: employee IGSS 2 % + 1 % + 1.83 % = 4.83 % of wages (Acuerdos 410 art. 62, 1002 art. 46, 1124 art. 40). -/
def igssEmployee (w : Int) : Int := divR .halfUp (483 * pos w) BP

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard igssEmployee 100000 = 4830

def person (wage igss vat : Int) : Person :=
  let base := pos (pos wage - personalExpenses - min (pos vat) vatCreditCap - pos igss)
  { base, tax := divR .halfUp (cumTicks art73 base) BP }

/-- Decreto 10-2012 art. 70 num. 5, 6: aguinaldo and Bono 14 exempt "hasta el cien por ciento (100%) del sueldo o
salario ordinario mensual": with `gtFourteenPays` the annual wage is fourteen equal payments, two of them exempt. -/
def fourteenTaxable (w : Int) : Int := w - divR .down (2 * w) 14

/-- Self-employment cedular tax per adult (Título II, arts. 10 num. 7, 12, 14, 36, 43-45, 50). -/
def selfEmpPerson (regime : String) (se : Int) : Person :=
  let b := pos se
  if b == 0 then { base := 0, tax := 0 }
  else if regime == "" || regime == "utilidades" || regime == "sobreUtilidades" then
    { base := b, tax := divR .halfUp (b * utilidadesRate) BP }
  else if regime == "opcionalSimplificado" then
    { base := b, tax := divR .halfUp (cumTicks art44Annual b) BP }
  else { base := 0, tax := 0 }

def out (c : HouseholdLine) : Out :=
  let n := c.adults.length
  let sh := fun (x : Int) => if n == 2 then [half1 x, half2 x] else [x]
  let socW : List Int := c.adults.map (fun a => pos a.wages)
  let wsumS := sumInts socW
  let socBy (x : Int) (i : Nat) : Int :=
    if n ≤ 1 then x else if wsumS = 0 then (if i = 0 then half1 x else half2 x)
    else if i = 0 then x - divR .down (x * socW.getD 1 0) wsumS else divR .down (x * socW.getD 1 0) wsumS
  let shW := fun (x : Int) => if n == 2 then [socBy x 0, socBy x 1] else [x]
  let w5 := (c.bool? "w5Contrib").getD true
  let statIgss : List Int := c.adults.map fun a => igssEmployee a.wages
  let given := c.int? "gtIgss"
  let igss := match given with
    | some x => x
    | none => if w5 then sumInts statIgss else 0
  let igssBy : List Int := match given with
    | some x => shW x
    | none => if w5 then statIgss else shW 0
  let vat := (c.int? "gtVatPaid").getD 0
  let fourteen := (c.bool? "gtFourteenPays").getD false
  let taxableWage (w : Int) : Int := if fourteen then fourteenTaxable w else w
  let ps := ((c.adults.zip igssBy).zip (sh vat)).map fun ((a, g), v) => person (if a.wages > 0 then taxableWage a.wages else 0) g v
  let seReg := (c.str? "regime").getD ""
  let seUnknown := seReg != "" && seReg != "utilidades" && seReg != "sobreUtilidades" && seReg != "opcionalSimplificado"
  let ses := c.adults.map fun a => selfEmpPerson seReg a.selfEmployment
  let rentNet := pos (pos c.rentalIncome - divR .halfUp (pos c.rentalIncome * rentExpenseBp) BP)
  let capital := divR .halfUp ((pos c.interest + rentNet + pos c.capitalGains) * capitalRate) BP
  let divs := divR .halfUp (pos c.dividends * dividendRate) BP
  let unsup :=
    (if given.isNone && w5 then ["IGSS 4.83 % computed on all wages (with gtFourteenPays, on all fourteen payments: whether the aguinaldo and Bono 14 are contribution wages was not read)"] else
     ["IGSS employee contribution (rate set by IGSS Junta Directiva agreements): pass gtIgss (annual household total) or w5Contrib=true; employeeSocial = gtIgss"]) ++ [
     "VAT-paid deduction (art. 72 a, up to Q 12.000) needs gtVatPaid; taken as 0",
     "aguinaldo and Bono 14 (art. 70 num. 5, 6) exempt only with gtFourteenPays (wages = 14 equal payments); default: none in wages"] ++
    (if c.adults.any (·.selfEmployment > 0) && seUnknown then [s!"selfEmployment: elected regime \"{seReg}\" not modelled (grade C): no tax charged on selfEmployment"] else
     if c.adults.any (·.selfEmployment > 0) then ["selfEmployment: taxed separately under Decreto 10-2012 arts. 2, 10 num. 7, 12, 14, 36, 50 (default Régimen Sobre las Utilidades 25 % on net income; pass \"regime\": \"opcionalSimplificado\" for arts. 43-45 gross-income tariff)"] else []) ++
    (if c.rentalIncome != 0 then ["rentalIncome: Decreto 10-2012 arts. 84 num. 1 a, 88 num. 2, 92 (non-habitual immovable rent: 30 % statutory expense deduction, 10 % rate; proof of higher actual expenses not modelled)"] else []) ++
    (if c.capitalGains != 0 then ["capitalGains (1.x field): art. 92 10 % on the amount given"] else []) ++
    (if c.adults.any (fun a => a.pension > 0 && a.age < 18) then ["pensions: Decreto 10-2012 art. 70 num. 7 exempts public/IGSS/IPM/college pensions for any beneficiary and private pensions paid directly to adults aged 18+ or permanently disabled; minor recipient treated as exempt"] else [])
  Out.make c "GT" "GTQ" (sumInts (ps.map (·.tax)) + sumInts (ses.map (·.tax)) + capital) (surtaxes := [("ISR_dividendos_art93", divs)])
    (employeeSocial := pos igss)
    (detail := [Out.d "taxableIncome" (sumInts (ps.map (·.base)) + sumInts (ses.map (·.base))), Out.d "capitalTax" capital])
    (unsupported := unsup)

def country : Country :=
  { code := "GT", name := "Guatemala (ISR personas individuales, Decreto 10-2012)", currency := "GTQ", year := "2025",
    compute := out }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (person 48000 0 0).tax == 0
#guard (person 348000 0 0).tax == 15000
#guard (selfEmpPerson "" 100000).tax == 25000
#guard (selfEmpPerson "opcionalSimplificado" 240000).tax == 12000
#guard (selfEmpPerson "opcionalSimplificado" 460000).tax == 25000

/- hand arithmetic: 1 234 567 in fourteen payments: monthly 88 183.36; two exempt = 2 x 1 234 567 / 14 = 176 366.7 -> 176 366;
taxable 1 234 567 - 176 366 = 1 058 201 -/
-- provenance: statute (Decreto 10-2012 art. 70 num. 5, 6: aguinaldo and Bono 14, each up to 100 % of the monthly wage)
#guard fourteenTaxable 1234567 == 1058201

end GtTax

/- W5 review pass 2: wages 140,000 in fourteen payments: 20,000 exempt (art. 70 num. 5, 6); base 120,000 - 48,000 =
72,000; tax 5 % = 3,600 (without the input: 92,000, 4,600). -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (GtTax.person (140000 - 2 * 140000 / 14) 0 0).tax = 3600 ∧ (GtTax.person 140000 0 0).tax = 4600

-- B3 band statute tests: begin (expected values: marginal-band arithmetic on the band starts and rates printed in the saved official text, found by the build tools and reviewed by B3; not the model's output)
-- provenance: statute (law/sat_decreto_10-2012_lat_wb20260417.txt: "ositivos y determinación del impuesto. Los tipos impositivos aplicables a la renta imponible calculada conforme el artículo anterior, son del cinco y siete por ciento (5% y 7%), según el rango de renta imponible, y se aplican de acuerdo con la siguiente escala: Rango de renta imponible Importe fijo Tipo impositivo de Q.0.01 a Q 300,000.00 Q.0.00 5% sobre la renta imponible. 7% sobre el e", quoted; bands as printed: from 0: 5 %; from 300,000: 7 %): exact ticks (rate x amount) at each band start - 1, the start, + 1 and 10 % above the top start
#guard GtTax.art73Bands.ticks 299999 == 149999500
#guard GtTax.art73Bands.ticks 300000 == 150000000
#guard GtTax.art73Bands.ticks 300001 == 150000700
#guard GtTax.art73Bands.ticks 330000 == 171000000
-- B3 band statute tests: end

-- B6 statute tests: begin (quetzales, tax year 2026, household with no wages; expected values by arithmetic from the anchored rates (GtTax/Anchors.lean) and the quoted articles of Decreto 10-2012; not the model's output)
/- Art. 88 num. 2: base = gross rent less 30 % for expenses; art. 92: 10 %.
   rent 100 000: 10 % x (100 000 - 30 000) = 7 000
   rent 1 000 000: 10 % x 700 000 = 70 000
   rent 100 000 + interest 100 000 (art. 88 num. 1, no expense deduction): 10 % x (70 000 + 100 000) = 17 000 -/
-- provenance: statute (Decreto 10-2012 art. 88 num. 2 "menos un treinta por ciento (30%) de esa renta en concepto de gastos", via anchor anchor_GtTax_rentExpenseBp; art. 92 10 %)
#guard (GtTax.out { id := "b6", year := 2026, rentalIncome := 100000 }).incomeTax == 7000
#guard (GtTax.out { id := "b6", year := 2026, rentalIncome := 1000000 }).incomeTax == 70000
#guard (GtTax.out { id := "b6", year := 2026, rentalIncome := 100000, interest := 100000 }).incomeTax == 17000
/- Art. 93: dividends 5 %, a separate charge (not in the art. 73 base).
   dividends 100 000: 5 % = 5 000; 1 000 000: 50 000; no income tax on the dividends -/
-- provenance: statute (Decreto 10-2012 art. 93 "es del cinco por ciento (5%)", via anchor anchor_GtTax_dividendRate)
#guard (GtTax.out { id := "b6", year := 2026, dividends := 100000 }).surtaxes == [("ISR_dividendos_art93", 5000)]
#guard (GtTax.out { id := "b6", year := 2026, dividends := 1000000 }).surtaxes == [("ISR_dividendos_art93", 50000)]
#guard (GtTax.out { id := "b6", year := 2026, dividends := 1000000 }).incomeTax == 0
-- B6 statute tests: end
