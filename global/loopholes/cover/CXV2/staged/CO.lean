namespace __NS__
open TaxKernel TaxKernel.Global Lean

/-! ## Colombia (Estatuto Tributario, Decreto 624 de 1989; secretariasenado.gov.co). UVT 2025: 49 799 COP; 2026: 52 374 COP. -/


def coRules (uvt : Int) : List Rule := [
  { key := "employerPensionContribution", who := .adult, name := "Aportes a fondos de pensiones voluntarias por encima del límite",
    statute := "ET art. 126-1 (aportes voluntarios a fondos de pensiones: renta exenta hasta el 30 % del ingreso, máximo 3 800 UVT al año), art. 336 num. 3 (rentas exentas y deducciones de la cédula general: máximo 40 % y 1 340 UVT anuales); UVT 49 799 en 2025 y 52 374 en 2026 (Resolución DIAN 000238 de 2025)",
    taxable := fun a _ => let x := num a "employerPensionContribution";
      pos (x - min (bp (num a "wages" + x) 3000) (1340 * uvt)), acts := [.add "wages" .pit] },
  { key := "homeLoanInterest", who := .household, name := "Deducción por intereses de vivienda",
    statute := "ET art. 119 (intereses de préstamos para adquisición de vivienda del contribuyente, hasta 1 200 UVT anuales), art. 336 (límite general)",
    taxable := fun h _ => min (num h "homeLoanInterest") (1200 * uvt), acts := [.deduct] },
  { key := "childInvestmentIncome", who := .child, name := "Impuesto del hijo sobre rendimientos financieros",
    statute := "ET art. 7 (personas naturales contribuyentes), art. 330 (cédula general)",
    taxable := fun c _ => num c "childInvestmentIncome", acts := [.own "interest"] },
  { key := "childEarnings", who := .child, name := "Impuesto del hijo sobre rentas de trabajo",
    statute := "ET art. 7, art. 103",
    taxable := fun c _ => num c "childEarnings", acts := [.own "wages"] } ]

def rules25 : List Rule := coRules 49799
def rules26 : List Rule := coRules 52374
def disp25 : List DispRule := []
def disp26 : List DispRule := []

end __NS__
