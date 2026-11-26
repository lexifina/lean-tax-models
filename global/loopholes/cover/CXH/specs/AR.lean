namespace __NS__
open TaxKernel TaxKernel.Global Lean

/-! ## AR: Ley 20.628 de Impuesto a las Ganancias (t.o. 2019) -/

/-- Monotributo, ARCA cuadro de categorías: (upper bound of annual gross income, monthly impuesto integrado for
services, for sales of goods, SIPA contribution, obra social contribution), pesos, categories A to K -/
def arTab25 : List (Int × Int × Int × Int × Int) := [
  (8992598, 4183, 4183, 13663, 19240), (13175202, 7947, 7947, 15029, 19240), (18473166, 13663, 12548, 16532, 19240),
  (22934610, 22307, 20774, 18186, 22865), (26977794, 41826, 33182, 20004, 27884), (33809380, 58835, 43220, 22005, 32067),
  (40431835, 107075, 53537, 30807, 34576), (61344854, 306724, 153362, 43129, 41547), (68664410, 609963, 243985, 60381, 51307),
  (78632949, 731956, 292782, 84533, 57581), (94805683, 1024738, 341579, 118346, 65806)]
def arTab26 : List (Int × Int × Int × Int × Int) := [
  (12009410, 5586, 5586, 18247, 25695), (17595183, 10613, 10613, 20072, 25695), (24670494, 18247, 16757, 22079, 25695),
  (30628651, 29791, 27743, 24287, 30536), (36028231, 55858, 44314, 26715, 37238), (45151659, 78573, 57720, 29387, 42824),
  (53995799, 142996, 71498, 41141, 46176), (81924660, 409623, 204812, 57598, 55485), (91699762, 814592, 325837, 80637, 68519),
  (105012519, 977510, 391004, 112892, 76897), (126610839, 1368514, 456171, 158049, 87883)]

/-- the category of an adult who opted for the simplified regime (`simplifiedRegime`), by its annual gross income
(`businessRevenue`); categories after the first `svcMax` only for sales of goods (`businessActivity` "goods") -/
def arCat (tab : List (Int × Int × Int × Int × Int)) (svcMax : Nat) (a : Json) : Option (Int × Int × Int × Int × Int) :=
  if !flag a "simplifiedRegime" then none else
  let rows := if str a "businessActivity" == "goods" then tab else tab.take svcMax
  rows.find? (fun r => decide (num a "businessRevenue" ≤ r.1))

def arRules (tab : List (Int × Int × Int × Int × Int)) (svcMax : Nat) (src : String) : List Rule := [
  { key := "businessRevenue", who := .adult, name := "Ganancias: rentas de actividades por cuenta propia (régimen general)",
    statute := "Ley 20.628 de Impuesto a las Ganancias (t.o. 2019) arts. 53 y 82 (rentas de actividades por cuenta propia: ingresos menos gastos)",
    taxable := fun a _ => if (arCat tab svcMax a).isSome then 0 else pos (num a "businessRevenue" - num a "businessCosts"),
    acts := [.add "selfEmployment" .pit] },
  { key := "businessRevenue", who := .adult, name := "Monotributo: impuesto integrado",
    statute := "Ley 24.977 Anexo (Régimen Simplificado para Pequeños Contribuyentes) arts. 2, 6, 8 y 11 (categoría por ingresos brutos anuales; impuesto integrado mensual que sustituye el impuesto a las ganancias y el IVA); " ++ src,
    taxable := fun a _ => match arCat tab svcMax a with
      | some r => 12 * (if str a "businessActivity" == "goods" then r.2.2.1 else r.2.1)
      | none => 0,
    acts := [.levy .pit .entity .central "Impuesto integrado (Monotributo)" 10000] },
  { key := "businessRevenue", who := .adult, name := "Monotributo: aportes al SIPA y a la obra social",
    statute := "Ley 24.977 Anexo art. 39 (aportes mensuales al SIPA y al Sistema Nacional del Seguro de Salud); " ++ src,
    taxable := fun a _ => match arCat tab svcMax a with
      | some r => 12 * (r.2.2.2.1 + r.2.2.2.2)
      | none => 0,
    acts := [.levy .sscSelf .entity .social "Aportes SIPA y obra social (Monotributo)" 10000] } ]

def arBase : List Rule := [
  { key := "childInvestmentIncome", who := .child, name := "The child's own tax on investment income",
    statute := "Ley 20.628 de Impuesto a las Ganancias (t.o. 2019) (each individual is taxed on its own income; no rule attributes a minor's income to the parents)",
    taxable := fun c _ => num c "childInvestmentIncome", acts := [.own "interest"] },
  { key := "childEarnings", who := .child, name := "The child's own tax on earnings",
    statute := "Ley 20.628 de Impuesto a las Ganancias (t.o. 2019) (employment income is taxed on the employee, the child included)",
    taxable := fun c _ => num c "childEarnings", acts := [.own "wages"] },
  { key := "ownCompanyShareGain", who := .adult, name := "Impuesto cedular sobre la enajenación de acciones y participaciones sociales",
    statute := "Ley de Impuesto a las Ganancias (t.o. 2019) art. 98 inciso c) (ganancia neta de fuente argentina de las personas humanas por la enajenación de acciones, cuotas y participaciones sociales que no cotizan en bolsas o mercados autorizados: 15 %)",
    taxable := fun a _ => pos (num a "ownCompanyShareGain"),
    acts := [.flat "Impuesto cedular 15 % (enajenación de acciones, art. 98 c)" 1500] } ]

def rules25 : List Rule := arBase ++ arRules arTab25 11
  "ARCA cuadro de categorías vigente del 01/08/2025 al 31/01/2026, monthly amounts times twelve (the table of February to July 2025 is lower)"
def rules26 : List Rule := arBase ++ arRules arTab26 8
  "ARCA cuadro de categorías desde el 01/08/2026 (categories I to K for sales of goods only), monthly amounts times twelve (the table of February to July 2026 is lower)"
def disp25 : List DispRule := []
def disp26 : List DispRule := []

end __NS__
