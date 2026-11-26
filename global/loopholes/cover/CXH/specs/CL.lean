namespace __NS__
open TaxKernel TaxKernel.Global Lean

/-! ## Chile (DL 824, Ley sobre Impuesto a la Renta; Código del Trabajo; bcn.cl). UF ≈ 39 000 CLP. -/

def rules25 : List Rule := [
  { key := "terminationPayment", who := .adult, name := "Indemnización por años de servicio sobre el monto legal",
    statute := "LIR art. 17 N° 13 (un mes de remuneración por año o fracción superior a seis meses; promedio reajustado de últimos 24 meses, sin remuneraciones extraordinarias; sin topes de 11 años ni 90 UF del monto laboral)",
    taxable := fun a _ => pos (num a "terminationPayment" - num a "serviceYears" * (num a "wages" / 12)),
    acts := [.add "wages" .pit] },
  { key := "childInvestmentIncome", who := .child, name := "Impuesto del hijo sobre intereses",
    statute := "LIR art. 3 (personas residentes), art. 20 N° 2, art. 52 (impuesto global complementario)",
    taxable := fun c _ => num c "childInvestmentIncome", acts := [.own "interest"] },
  { key := "childEarnings", who := .child, name := "Impuesto único del hijo sobre sueldos",
    statute := "LIR art. 42 N° 1, art. 43",
    taxable := fun c _ => num c "childEarnings", acts := [.own "wages"] } ]

def rules26 : List Rule := rules25

def disp25 : List DispRule := [
  { key := "buyerConnected", name := "Enajenación a una persona relacionada",
    statute := "LIR art. 17 N° 8 (no se aplica el tratamiento de ingreso no renta ni el impuesto único a enajenaciones a relacionados); Código Tributario art. 64 (tasación al valor corriente en plaza)",
    rw := flagRw "relatedBuyer" } ]

def disp26 : List DispRule := disp25

end __NS__
