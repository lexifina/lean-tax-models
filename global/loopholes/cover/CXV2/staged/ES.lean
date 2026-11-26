namespace __NS__
open TaxKernel TaxKernel.Global Lean

/-! ## Spain (Ley 35/2006 del IRPF; boe.es) -/

def rules25 : List Rule := [
  { key := "investmentLoanInterest", who := .household, name := "Intereses de préstamos para invertir",
    statute := "LIRPF art. 26.1 a) (de los rendimientos del capital mobiliario solo son deducibles los gastos de administración y depósito)",
    taxable := fun h _ => num h "investmentLoanInterest", acts := [] },
  { key := "terminationPayment", who := .adult, name := "IRPF: indemnización por despido por encima de la obligatoria",
    statute := "LIRPF art. 7 e) (exenta la indemnización obligatoria: 33 días de salario por año, máximo 24 mensualidades, con el límite de 180.000 EUR); LGSS art. 147.2 c)",
    taxable := fun a _ => let x := num a "terminationPayment";
      pos (x - min 180000 (min (2 * num a "wages") (num a "wages" * 33 * num a "serviceYears" / 365))),
    acts := [.add "wages" .pit] },
  { key := "employerPensionContribution", who := .adult, name := "IRPF: contribuciones empresariales a planes de pensiones por encima del límite",
    statute := "LIRPF art. 17.1 e) (imputadas como rendimiento del trabajo), art. 51 y 52.1 (reducción: el menor del 30 % de los rendimientos netos del trabajo y 1.500 EUR incrementados en 8.500 EUR por contribuciones empresariales)",
    taxable := fun a _ => let x := num a "employerPensionContribution";
      pos (x - min 10000 (bp (num a "wages" + x) 3000)), acts := [.add "wages" .pit] },
  { key := "employerPensionContribution", who := .adult, name := "Cotización sobre contribuciones empresariales a planes de pensiones",
    statute := "LGSS art. 147.1 (las contribuciones a planes de pensiones forman parte de la base de cotización)",
    taxable := fun a _ => num a "employerPensionContribution", acts := [.add "wages" .ssc] },
  { key := "companyCarListPrice", who := .adult, name := "Retribución en especie: uso de vehículo",
    statute := "LIRPF art. 43.1.1º b) (20 % anual del coste de adquisición); RIRPF art. 48 bis (reducción 30 % para vehículos eléctricos); LGSS art. 147",
    taxable := fun a _ => let v := bp (num a "companyCarListPrice") 2000;
      if str a "carFuelType" == "electric" then bp v 7000 else v,
    acts := [.add "wages" .income] },
  { key := "employeeShareBenefit", who := .adult, name := "Entrega de acciones a trabajadores",
    statute := "LIRPF art. 42.3 f) (exenta hasta 12.000 EUR anuales para empresas emergentes y 3.000 EUR en general, si la oferta se hace a toda la plantilla), art. 17",
    taxable := fun a _ => let x := num a "employeeShareBenefit"; if flag a "employeeShareScheme" then pos (x - 3000) else x,
    acts := [.add "wages" .pit] },
  { key := "childInvestmentIncome", who := .child, name := "Rendimientos del hijo menor (tributación individual)",
    statute := "LIRPF art. 8 (contribuyentes: personas físicas), art. 11.3; art. 82 (tributación conjunta opcional, no aplicada)",
    taxable := fun c _ => num c "childInvestmentIncome", acts := [.own "interest"] },
  { key := "childEarnings", who := .child, name := "Rendimientos del trabajo del hijo",
    statute := "LIRPF art. 8, art. 17",
    taxable := fun c _ => num c "childEarnings", acts := [.own "wages"] },
  { key := "childEarnings", who := .child, name := "Retribuciones al hijo deducibles en la actividad económica",
    statute := "LIRPF art. 30.2.4ª (retribuciones a hijos menores que trabajen habitualmente en la actividad, con contrato y afiliación, por el importe de mercado)",
    taxable := fun c _ => if flag c "childEmployedByParent" then num c "childEarnings" else 0, acts := [.sub "selfEmployment" .income] } ]

def rules26 : List Rule := rules25

def disp25 : List DispRule := [
  { key := "buyerConnected", name := "Valor de transmisión no inferior al de mercado",
    statute := "LIRPF art. 35.2 (prevalece el valor normal de mercado si es superior al satisfecho), art. 41 (operaciones vinculadas)",
    rw := connectedRw 10000 false },
  { key := "acquiredBy", name := "Valor de adquisición en adquisiciones lucrativas",
    statute := "LIRPF art. 36 (valor a efectos del Impuesto sobre Sucesiones y Donaciones), art. 33.3 b) (no hay ganancia por causa de muerte)",
    rw := basisRw true true true },
  { key := "donatedToCharity", name := "Donación de bienes a entidades sin fines lucrativos",
    statute := "Ley 49/2002 art. 19 (deducción 80 % de los primeros 250 EUR y 40 % del resto), art. 23 (exentas las ganancias derivadas de los donativos), art. 18 (valor contable o de mercado)",
    rw := charityRw true true } ]

def disp26 : List DispRule := disp25

end __NS__
