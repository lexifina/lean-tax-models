import EsGlobal.Pit

/-!
# Spain 2025 (territorio común): Impuesto sobre el Valor Añadido (5111) and Impuestos Especiales (5121)

Sources: BOE legislación consolidada (Ley 37/1992, Ley 38/1992, current text
"Última actualización publicada el 07/10/2026"). Each provision used carries BOE's
amendment notes, which date the 2025 wording: art. 91 last amended by Ley 7/2024 and, "con efectos desde el 1 de
enero de 2025", by RDL 4/2024; art. 60 "con efectos desde el 1 de enero de 2025" by Ley 7/2024 (disp. final 2.9);
arts. 39 and 50 unchanged since 2016 and 2013.
* **LIVA art. 90 Uno**: "El Impuesto se exigirá al tipo del 21 por ciento"; **art. 91 Uno** 10 %: 1.1.º food
  products, 1.4.º "Las aguas aptas para la alimentación humana", 2.1.º "Los transportes de viajeros", 2.2.º "Los
  servicios de hostelería, acampamento y balneario, los de restaurantes", 2.6.º entry to museums, cinemas, theatres;
  **art. 91 Dos** 4 %: 1.1.º basic foods (bread, milk, eggs, fruit, vegetables ...), 1.2.º "Los libros, periódicos y
  revistas", 1.3.º "Los medicamentos de uso humano". Exemptions art. 20 Uno (medical care, education, insurance,
  financial, residential letting).
* **LIIEE art. 50.1**: epígrafe 1.2.2 "Las demás gasolinas sin plomo: 400,69 euros por 1.000 litros de tipo general y
  72 euros por 1.000 litros de tipo especial"; epígrafe 1.3 "Gasóleos para uso general: 307 euros ... y 72 euros".
  **Art. 60.1 epígrafe 2**: cigarettes "Tipo proporcional: 48,5 por 100. Tipo específico: 33,50 euros por cada 1.000
  cigarrillos. El importe del impuesto no puede ser inferior al tipo único de 150 euros por cada 1.000 cigarrillos."
  **Art. 39**: "El impuesto se exigirá al tipo de 958,94 euros por hectolitro de alcohol puro".

## FT review (2026-11-21): heating oil
Same BOE consolidated text. **Ley 38/1992 art. 50.1, epígrafe 1.4**: "Gasóleos utilizables como
carburante en los usos previstos en el apartado 2 del artículo 54 y, en general, como combustible: 78,71 euros por
1.000 litros de tipo general y 18 euros por 1.000 litros de tipo especial" (96,71 euros, the two summed as for
epígrafes 1.2.2 and 1.3). The household's `heatingOil` is gasóleo used as combustible.
-/

namespace EsGlobal.Consumption
open TaxKernel TaxKernel.Global

def vat : Vat :=
  { name := "Impuesto sobre el Valor Añadido", standard := 2100, reduced := 1000, superReduced := 400, threshold := 0,
    classOf := fun gd => match gd with
      | .food | .water | .transport | .hotels | .restaurants => .reduced
      | .books | .newspapers | .medicines => .superReduced
      | .health | .education | .insurance | .financial | .rent => .exempt
      | _ => .standard }

def vatStatute : String := "Ley 37/1992 art. 90 (21 %), art. 91 Uno (10 %), Dos (4 %); art. 20 Uno (exenciones)"

private def basketCharge (spending : List Spend) : Charge :=
  -- LIVA arts. 88.Uno and 90.Uno: «repercutir íntegramente el importe del impuesto»; project to whole euros only for the basket output.
  let embedded := spending.foldl (fun total spend =>
    let rate := vat.rateOf spend.good
    total + ((pos spend.amount * rate : Int) : Rat) / ((BP + rate : Int) : Rat)) (0 : Rat)
  charge .vat vat.name (isum (spending.map (·.amount))) id (fun _ => embedded.floor)
    (event := "basket") (bearer := .consumer) (statute := vatStatute)

def excise : Excise :=
  { rates := [
      { good := .petrol, name := "Impuesto sobre Hidrocarburos (gasolina)", perUnitNum := 47269, perUnitDen := 100000, statute := "Ley 38/1992 art. 50.1 epígrafe 1.2.2: 400,69 + 72 EUR / 1.000 l" },
      { good := .diesel, name := "Impuesto sobre Hidrocarburos (gasóleo)", perUnitNum := 379, perUnitDen := 1000, statute := "Ley 38/1992 art. 50.1 epígrafe 1.3: 307 + 72 EUR / 1.000 l" },
      { good := .cigarettes, name := "Impuesto sobre las Labores del Tabaco (cigarrillos)", perUnitNum := 335, perUnitDen := 10000, adValoremBp := 4850, minNum := 150, minDen := 1000, statute := "Ley 38/1992 art. 60.1 epígrafe 2: 48,5 % + 33,50 EUR / 1.000, mínimo 150 EUR / 1.000" },
      { good := .spirits, name := "Impuesto sobre el Alcohol y Bebidas Derivadas", perUnitNum := 95894, perUnitDen := 10000, onPureAlcohol := true, statute := "Ley 38/1992 art. 39: 958,94 EUR / hl de alcohol puro" },
      { good := .heatingOil, name := "Impuesto sobre Hidrocarburos (gasóleo de calefacción)", perUnitNum := 9671, perUnitDen := 100000, statute := "Ley 38/1992 art. 50.1 epígrafe 1.4: 78,71 + 18 EUR / 1.000 l" }] }

/-- Ley38/1992 art60(1)ep2 and60(2), wording effective1January2025 and unchanged in current2026 consolidated art60, fetched26Nov2026, under Ley7/2024 finalprovision2.9:48.5%maximumretail includingalltaxes plus33.50EUR/1000, minimum150EUR/1000; mainland and Balearic standardcigarettes
https://www.boe.es/buscar/act.php?id=BOE-A-1992-28741#a60
The specific and retail components are combined before final whole-currency reporting. -/
def cigaretteDue2025 (s : Spend) : Int :=
  let ordinary := divR .down (pos s.quantity * 335 * 10000 + pos s.amount * 4850 * 10000 * 1000) (10000 * 1000 * 10000)
  let minimum := divR .down (pos s.quantity * 150) (1000 * 1000)
  max ordinary minimum

def cigaretteCharges (g : CanonGlobal) : List Charge :=
  let lines := g.consumption.filter (fun s => s.good == .cigarettes)
  if g.year != 2025 && g.year != 2026 then excise.charges lines else
  lines.map fun s => charge .excise "Impuesto sobre las Labores del Tabaco (cigarrillos)" s.quantity id
    (fun _ => cigaretteDue2025 s) (event := "cigarettes") (bearer := .consumer)
    (statute := "Ley38/1992 art60(1)ep2 and60(2), wording effective1January2025 and unchanged in current2026 consolidated art60, fetched26Nov2026, under Ley7/2024 finalprovision2.9:48.5%maximumretail includingalltaxes plus33.50EUR/1000, minimum150EUR/1000; mainland and Balearic standardcigarettes; https://www.boe.es/buscar/act.php?id=BOE-A-1992-28741#a60")

set_option linter.unusedVariables false in
/-- LIVA37/1992 arts103(2)(1),105(4)/(6),106(1),2025wording.
https://www.boe.es/buscar/act.php?id=BOE-A-1992-28740&p=20250101&tn=1#a105
Yearend adjustment of earlier-period deductions for a validly elected special method.
The final prorata and prior provisional method/percentage are established facts.
Inputs are otherwise deductible current-year VAT from1T-3T or1M-11M, separately
allocated; final-period supplies/inputs stay in the ordinary VAT charge. Positive
deductionbox44 becomes negative VATliability, and a repayment positive VATliability.
No eligibility inference, separate-sector mixing or multi-year investment adjustment.
Only integral-currency deduction products are priced; cent-rounding rules unread. -/
def esAdjustmentActive (g : CanonGlobal) : Bool :=
  (strField (g.raw.getObjValD "company") "vatRegime").startsWith "esAnnualInputAdjustment"

def esAdjustmentReady (g : CanonGlobal) : Bool :=
  let co := g.raw.getObjValD "company"
  let finalP := intField co "vatFinalProrataPercent" (-1)
  let priorP := intField co "vatProvisionalProrataPercent" (-1)
  let taxable := intField co "vatEarlierInputTaxable" (-1)
  let exempt := intField co "vatEarlierInputExempt" (-1)
  let mixed := intField co "vatEarlierInputMixed" (-1)
  let prior := strField co "vatPriorMethod"
  g.entity == .company && g.year == 2025 && strField g.raw "date" == "2025-12-31"
  && strField co "vatRegime" == "esAnnualInputAdjustment2025"
  && strField co "vatFinalMethod" == "specialElected"
  && boolField co "vatAdjustmentQualificationConfirmed" false
  && ["general", "special", "especial"].contains prior
  && finalP >= 0 && finalP <= 100 && priorP >= 0 && priorP <= 100
  && taxable >= 0 && exempt >= 0 && mixed >= 0
  && mixed*finalP % 100 == 0
  && (if prior == "general" then (taxable+exempt+mixed)*priorP % 100 == 0
      else mixed*priorP % 100 == 0)

def esAnnualAdjustment (g : CanonGlobal) : List Charge :=
  if !esAdjustmentActive g || !esAdjustmentReady g then [] else
  let co := g.raw.getObjValD "company"
  let finalP := intField co "vatFinalProrataPercent" 0
  let priorP := intField co "vatProvisionalProrataPercent" 0
  let taxable := intField co "vatEarlierInputTaxable" 0
  let exempt := intField co "vatEarlierInputExempt" 0
  let mixed := intField co "vatEarlierInputMixed" 0
  let finalDeduction := taxable + mixed*finalP/100
  let earlierDeduction := if strField co "vatPriorMethod" == "general" then
      (taxable+exempt+mixed)*priorP/100 else taxable+mixed*priorP/100
  [flatCharge .vat "Regularizacion anual deducciones IVA (casilla44)"
    (earlierDeduction-finalDeduction) (event := "annual_input_adjustment")
    (base := taxable+exempt+mixed) (bearer := .entity)
    (statute := "Ley37/1992arts103(2)(1),105(4)/(6),106(1): valid finalspecialmethod election; signed correction ofearliercurrent-year deductions only; https://www.boe.es/buscar/act.php?id=BOE-A-1992-28740&p=20250101&tn=1#a105")]

def families : List Family :=
  [{ name := "5111 IVA, 5121 IIEE", covers := [.vat, .excise],
     run := fun args g prev =>
       (if g.consumption.isEmpty then [] else [basketCharge g.consumption])
       ++ (if g.entity == .company && !g.company.sales.isEmpty then [vat.businessCharge g.company vatStatute] else [])
       ++ excise.charges (g.consumption.filter (fun s => s.good != .cigarettes))
       ++ cigaretteCharges g
       ++ esAnnualAdjustment g }]

def absent : List Absent :=
  []

def notes : List String := ["ES 5111/5121: territorio común (Canarias IGIC, Ceuta and Melilla IPSI not modelled)"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if esAdjustmentActive g && !esAdjustmentReady g then
    ["5111 incomplete: December2025 yearend adjustment requires validspecialelection, establishedprior/finalprorata and qualifiedcurrent-year earlier-periodinputVAT; unknowns andfractional-currency deductions unpriced"] else []) ++
  (if g.consumption.any (fun s => s.good == .food) then ["food at 10 % (art. 91 Uno 1.1.º); the basic foods of art. 91 Dos 1.1.º (bread, milk, eggs, fruit, vegetables, oils ...) are 4 %"] else [])
  ++ (if g.consumption.any (fun s => s.good == .beer) then ["Impuesto sobre la Cerveza (by degree Plato, art. 26) not modelled"] else [])
  ++ (if g.consumption.any (fun s => s.good == .recreation) then ["cultural entries at 10 % (art. 91 Uno 2.6.º) not separated from recreation (21 %)"] else [])
  ++ (if g.consumption.any (fun s => s.good == .wine) then ["Impuesto sobre el Vino y Bebidas Fermentadas not modelled (its article not read)"] else [])

#guard vat.embedded { good := .clothing, amount := 121 } == 21
#guard vat.embedded { good := .food, amount := 110 } == 10
#guard vat.embedded { good := .books, amount := 104 } == 4
#guard excise.duty { good := .petrol, amount := 1600, quantity := 1000000 } == 472
#guard excise.duty { good := .diesel, amount := 1500, quantity := 1000000 } == 379
-- 1 000 cigarettes at 200 EUR: 97 + 33 < 150 (the tipo único binds); at 400 EUR: 194 + 33
#guard excise.duty { good := .cigarettes, amount := 200, quantity := 1000000 } == 150
#guard excise.duty { good := .cigarettes, amount := 400, quantity := 1000000 } == 227
#guard excise.duty { good := .spirits, amount := 1500, quantity := 100000, abvBp := 4000 } == 383
#guard excise.duty { good := .heatingOil, amount := 1000, quantity := 1000000 } == 96

end EsGlobal.Consumption
