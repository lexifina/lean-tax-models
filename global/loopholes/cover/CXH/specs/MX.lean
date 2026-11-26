namespace __NS__
open TaxKernel TaxKernel.Global Lean

/-! ## Mexico (Ley del Impuesto sobre la Renta; diputados.gob.mx). UMA 2025: 113.14 diaria, 41 273.52 anual; UMA 2026 (desde el 1 de febrero): 117.31 diaria, 42 794.64 anual (INEGI, DOF 9/1/2026). -/


/-- LISR art. 113-F: tasa sobre el total de los ingresos anuales del RESICO. -/
def resicoRate (r : Int) : Int :=
  if r ≤ 300000 then 100 else if r ≤ 600000 then 110 else if r ≤ 1000000 then 150 else if r ≤ 2500000 then 200 else 250

def resico (a : Json) : Bool := flag a "simplifiedRegime" && num a "businessRevenue" ≤ 3500000

def mxRules (umaC umaA : Int) : List Rule := [
  { key := "retirementLumpSum", who := .adult, name := "ISR sobre retiro en una sola exhibición",
    statute := "LISR art. 93 fr. XIII (exentos hasta 90 veces la UMA por cada año de cotización), art. 95",
    taxable := fun a _ => pos (num a "retirementLumpSum" - 90 * umaC * num a "serviceYears" / 100), acts := [.add "pension" .pit] },
  { key := "terminationPayment", who := .adult, name := "ISR sobre indemnización por separación",
    statute := "LISR art. 93 fr. XIII (exentos hasta 90 veces la UMA por cada año de servicio), art. 95 (tasa del último sueldo)",
    taxable := fun a _ => pos (num a "terminationPayment" - 90 * umaC * num a "serviceYears" / 100), acts := [.add "wages" .pit] },
  { key := "farmIncome", who := .adult, name := "ISR sobre ingresos de actividades agrícolas, ganaderas, silvícolas o pesqueras",
    statute := "LISR art. 74 párrafos 11 y 12 (personas físicas: exentos hasta 40 UMA anuales; reducción del 40 % del impuesto hasta 423 UMA)",
    taxable := fun a _ => let x := num a "farmIncome";
      bp (min (pos (x - 40 * umaA)) (383 * umaA)) 6000 + pos (x - 423 * umaA),
    acts := [.add "selfEmployment" .pit] },
  { key := "businessRevenue", who := .adult, name := "ISR de actividades empresariales y profesionales (régimen general)",
    statute := "LISR art. 100, 109 (ingresos menos deducciones autorizadas)",
    taxable := fun a _ => if resico a then 0 else pos (num a "businessRevenue" - num a "businessCosts"),
    acts := [.add "selfEmployment" .pit] },
  { key := "businessRevenue", who := .adult, name := "ISR del Régimen Simplificado de Confianza",
    statute := "LISR art. 113-E (ingresos hasta 3 500 000 pesos), art. 113-F (1 %, 1.1 %, 1.5 %, 2 % o 2.5 % del total de los ingresos)",
    taxable := fun a _ => if resico a then bp (num a "businessRevenue") (resicoRate (num a "businessRevenue")) else 0,
    acts := [.flat "ISR RESICO" 10000] },
  { key := "homeLoanInterest", who := .household, name := "Deducción de intereses reales de créditos hipotecarios",
    statute := "LISR art. 151 fr. IV (intereses reales de créditos hipotecarios para casa habitación hasta 750 000 UDIS), último párrafo (tope: 5 UMA anuales o 15 % del total de los ingresos, incluidos los exentos); deducción personal del cálculo anual (art. 152: sobre la suma de los ingresos de los capítulos del Título IV, intereses reales acumulables art. 136, arrendamiento con la deducción opcional del 35 %, art. 115)",
    taxable := fun h _ => let a := (arr h "adults").getD 0 Json.null;
      min (num h "homeLoanInterest") (min (5 * umaA) (bp (num a "wages" + num a "selfEmployment" + num a "pension"
        + num h "interest" + num h "dividends" + num h "rentalIncome" + num h "capitalGains") 1500)),
    acts := [.deduct],
    against := ["wages", "selfEmployment", "pension", "interest", "incomes:interest", "rentalIncome*6500", "incomes:rent*6500"] },
  { key := "tuitionPaid", who := .household, name := "Deducción de colegiaturas",
    statute := "Decreto de estímulos fiscales DOF 26/12/2013 art. 1.8 (colegiaturas: límite anual de 24 500 pesos por alumno de bachillerato, menor en otros niveles); en el cálculo anual (LISR art. 152)",
    taxable := fun h _ => min (num h "tuitionPaid") (24500 * max 1 (arr h "children").length), acts := [.deduct],
    against := ["wages", "selfEmployment", "pension", "interest", "incomes:interest", "rentalIncome*6500", "incomes:rent*6500"] },
  { key := "childInvestmentIncome", who := .child, name := "ISR del hijo sobre intereses (contribuyente propio)",
    statute := "LISR art. 1 (personas físicas residentes), art. 133-134 (intereses)",
    taxable := fun c _ => num c "childInvestmentIncome", acts := [.own "interest"] },
  { key := "childEarnings", who := .child, name := "ISR del hijo sobre salarios",
    statute := "LISR art. 1, art. 94",
    taxable := fun c _ => num c "childEarnings", acts := [.own "wages"] },
  { key := "employeeShareBenefit", who := .adult, name := "Ingreso por acciones o títulos otorgados por el empleador",
    statute := "LISR art. 94 fr. VII (diferencia entre el valor de mercado y el precio pagado al ejercer la opción)",
    taxable := fun a _ => num a "employeeShareBenefit", acts := [.add "wages" .pit] } ]

def rules25 : List Rule := mxRules 11314 41274
def rules26 : List Rule := mxRules 11731 42795

def disp25 : List DispRule := [
  { key := "buyerConnected", name := "Operación con parte relacionada",
    statute := "LISR art. 90 penúltimo párrafo (las personas físicas que realicen operaciones con partes relacionadas consideran los precios que hubieran utilizado partes independientes)",
    rw := connectedRw 0 false },
  { key := "acquiredBy", name := "Costo de bienes adquiridos por herencia, legado o donación",
    statute := "LISR art. 124 último párrafo (se considera el costo que pagó el autor de la sucesión o el donante)",
    rw := basisRw false false false } ]

def disp26 : List DispRule := disp25

-- statutory values checked against the printed tables
#guard resicoRate 700000 == 150

end __NS__
