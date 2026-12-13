import EsGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# Spain 2025 (territorio común): Impuesto sobre el Valor Añadido (5111) and Impuestos Especiales (5121)

Sources: BOE legislación consolidada (`es/law/liva.html` Ley 37/1992, `es/law/liiee.html` Ley 38/1992, current text
"Última actualización publicada el 07/10/2026"; sha256 in `law/SHA256SUMS`). Each provision used carries BOE's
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

## FT review (2026-11-21, third pass): heating oil
Same BOE consolidated text (`es/law/liiee.txt`). **Ley 38/1992 art. 50.1, epígrafe 1.4**: "Gasóleos utilizables como
carburante en los usos previstos en el apartado 2 del artículo 54 y, en general, como combustible: 78,71 euros por
1.000 litros de tipo general y 18 euros por 1.000 litros de tipo especial" (96,71 euros, the two summed as for
epígrafes 1.2.2 and 1.3). The household's `heatingOil` is gasóleo used as combustible.
-/

namespace EsGlobal.Consumption
open TaxKernel TaxKernel.Global

def vat : Vat :=
  { proRataStepBp := 100,  -- Ley 37/1992 art. 104 Dos: "La prorrata de deducción resultante de la aplicación de los criterios anteriores se redondeará en la unidad superior." (OWN1, 2026-11-29)
    name := "Impuesto sobre el Valor Añadido", standard := 2100, reduced := 1000, superReduced := 400, threshold := 0,
    classOf := fun gd => match gd with
      | .food | .water | .transport | .hotels | .restaurants => .reduced
      | .books | .newspapers | .medicines => .superReduced
      | .health | .education | .insurance | .financial | .rent => .exempt
      | _ => .standard }

-- provenance: property (well-formedness of the parameter record)
theorem vat_valid : TaxKernel.Global.Vat.wf vat = true := by decide

def vatStatute : String := "Ley 37/1992 art. 90 (21 %), art. 91 Uno (10 %), Dos (4 %); art. 20 Uno (exenciones)"

def excise : Excise :=
  { rates := [
      { good := .petrol, name := "Impuesto sobre Hidrocarburos (gasolina)", perUnitNum := 47269, perUnitDen := 100000, statute := "Ley 38/1992 art. 50.1 epígrafe 1.2.2: 400,69 + 72 EUR / 1.000 l" },
      { good := .diesel, name := "Impuesto sobre Hidrocarburos (gasóleo)", perUnitNum := 379, perUnitDen := 1000, statute := "Ley 38/1992 art. 50.1 epígrafe 1.3: 307 + 72 EUR / 1.000 l" },
      { good := .cigarettes, name := "Impuesto sobre las Labores del Tabaco (cigarrillos)", perUnitNum := 335, perUnitDen := 10000, adValoremBp := 4850, minNum := 150, minDen := 1000, statute := "Ley 38/1992 art. 60.1 epígrafe 2: 48,5 % + 33,50 EUR / 1.000, mínimo 150 EUR / 1.000" },
      { good := .spirits, name := "Impuesto sobre el Alcohol y Bebidas Derivadas", perUnitNum := 95894, perUnitDen := 10000, onPureAlcohol := true, statute := "Ley 38/1992 art. 39: 958,94 EUR / hl de alcohol puro" },
      { good := .heatingOil, name := "Impuesto sobre Hidrocarburos (gasóleo de calefacción)", perUnitNum := 9671, perUnitDen := 100000, statute := "Ley 38/1992 art. 50.1 epígrafe 1.4: 78,71 + 18 EUR / 1.000 l" }] }

-- provenance: property (well-formedness of the parameter record)
theorem excise_valid : TaxKernel.Global.Excise.wf excise = true := by decide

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
/-- LIVA 37/1992 arts. 103.Dos.1.º, 105.Cuatro/Seis and 106.Uno (2025 and 2026).
https://www.boe.es/buscar/act.php?id=BOE-A-1992-28740&p=20250101&tn=1#a105
Yearend adjustment of earlier-period deductions for a validly elected special method.
The final prorata and prior provisional method/percentage are established facts.
Inputs are otherwise deductible current-year VAT from1T-3T or1M-11M, separately
allocated; final-period supplies/inputs stay in the ordinary VAT charge. Positive
deductionbox44 becomes negative VATliability, and a repayment positive VATliability.
No eligibility inference, separate-sector mixing or multi-year investment adjustment.
Only integral-currency deduction products are priced; cent-rounding rules unread. -/
def esAdjustmentActive (g : CanonGlobal) : Bool :=
  (TaxKernel.K.«vatRegime».str (g.raw.getObjValD TaxKernel.K.«company».name)).startsWith "esAnnualInputAdjustment"

def esAdjustmentReady (g : CanonGlobal) : Bool :=
  let co := g.raw.getObjValD TaxKernel.K.«company».name
  let finalP := TaxKernel.K.«vatFinalProrataPercent».int co (-1)
  let priorP := TaxKernel.K.«vatProvisionalProrataPercent».int co (-1)
  let taxable := TaxKernel.K.«vatEarlierInputTaxable».int co (-1)
  let exempt := TaxKernel.K.«vatEarlierInputExempt».int co (-1)
  let mixed := TaxKernel.K.«vatEarlierInputMixed».int co (-1)
  let prior := TaxKernel.K.«vatPriorMethod».str co
  g.entity == .company && (g.year == 2025 || g.year == 2026)
  && TaxKernel.K.«date».str g.raw == s!"{g.year}-12-31" -- LIVA art. 105.Cuatro: «en la última declaración-liquidación del impuesto correspondiente a cada año natural».
  && TaxKernel.K.«vatRegime».str co == s!"esAnnualInputAdjustment{g.year}"
  && TaxKernel.K.«vatFinalMethod».str co == "specialElected"
  && TaxKernel.K.«vatAdjustmentQualificationConfirmed».bool co false
  && ["general", "special", "especial"].contains prior
  && finalP >= 0 && finalP <= 100 && priorP >= 0 && priorP <= 100
  && taxable >= 0 && exempt >= 0 && mixed >= 0
  && mixed*finalP % 100 == 0
  && (if prior == "general" then (taxable+exempt+mixed)*priorP % 100 == 0
      else mixed*priorP % 100 == 0)

def esAnnualAdjustment (g : CanonGlobal) : List Charge :=
  if !esAdjustmentActive g || !esAdjustmentReady g then [] else
  let co := g.raw.getObjValD TaxKernel.K.«company».name
  let finalP := TaxKernel.K.«vatFinalProrataPercent».int co 0
  let priorP := TaxKernel.K.«vatProvisionalProrataPercent».int co 0
  let taxable := TaxKernel.K.«vatEarlierInputTaxable».int co 0
  let exempt := TaxKernel.K.«vatEarlierInputExempt».int co 0
  let mixed := TaxKernel.K.«vatEarlierInputMixed».int co 0
  let finalDeduction := taxable + mixed*finalP/100
  let earlierDeduction := if TaxKernel.K.«vatPriorMethod».str co == "general" then
      (taxable+exempt+mixed)*priorP/100 else taxable+mixed*priorP/100
  [flatCharge .vat "Regularizacion anual deducciones IVA (casilla44)"
    (earlierDeduction-finalDeduction) (event := "annual_input_adjustment")
    (base := taxable+exempt+mixed) (bearer := .entity)
    (statute := "Ley 37/1992 arts. 103.Dos.1.º, 105.Cuatro/Seis and 106.Uno: annual adjustment of earlier current-year deductions under an elected special pro rata; https://www.boe.es/buscar/act.php?id=BOE-A-1992-28740#a105")]

def families : List Family :=
  [{ name := "5111 IVA, 5121 IIEE", covers := [.vat, .excise],
     run := fun args g prev =>
       (if g.consumption.isEmpty then [] else [vat.basketCharge g.consumption vatStatute])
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
    ["5111 grade C: the 2025 or 2026 year-end adjustment requires the matching year-end date and regime, a valid special-method election, established percentages and eligible earlier-period input VAT. Unknown or fractional-currency deductions are not priced."] else []) ++
  (if g.consumption.any (fun s => s.good == .food) then ["food at 10 % (art. 91 Uno 1.1.º); the basic foods of art. 91 Dos 1.1.º (bread, milk, eggs, fruit, vegetables, oils ...) are 4 %"] else [])
  ++ (if g.consumption.any (fun s => s.good == .beer) then ["Impuesto sobre la Cerveza (by degree Plato, art. 26) not modelled"] else [])
  ++ (if g.consumption.any (fun s => s.good == .recreation) then ["cultural entries at 10 % (art. 91 Uno 2.6.º) not separated from recreation (21 %)"] else [])
  ++ (if g.consumption.any (fun s => s.good == .wine) then ["Impuesto sobre el Vino y Bebidas Fermentadas not modelled (its article not read)"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard vat.embedded { good := .clothing, amount := 121 } == 21
#guard vat.embedded { good := .food, amount := 110 } == 10
#guard vat.embedded { good := .books, amount := 104 } == 4
#guard excise.duty { good := .petrol, amount := 1600, quantity := 1000000 } == 472
#guard excise.duty { good := .diesel, amount := 1500, quantity := 1000000 } == 379
-- 1 000 cigarettes at 200 EUR: 97 + 33 < 150 (the tipo único binds); at 400 EUR: 194 + 33
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard excise.duty { good := .cigarettes, amount := 200, quantity := 1000000 } == 150
#guard excise.duty { good := .cigarettes, amount := 400, quantity := 1000000 } == 227
#guard excise.duty { good := .spirits, amount := 1500, quantity := 100000, abvBp := 4000 } == 383
#guard excise.duty { good := .heatingOil, amount := 1000, quantity := 1000000 } == 96
-- provenance: statute (law/liva_boe_20261211.txt, art. 104 Dos: «La prorrata de deducción resultante ... se redondeará en la unidad superior»): taxable 12,345.67 and exempt 3,456.78 -> 1,234,567 / 1,580,245 = 78.13 % -> 79 % = 7,900 bp
#guard vat.proRataLawBp [{ good := .clothing, net := 1234567 }, { good := .health, net := 345678 }] == 7900
-- provenance: statute (law/iedmt_ley38_1992.txt, art. 60.1 epígrafe 2: «a) Tipo proporcional: 48,5 por 100. b) Tipo específico: 33,50 euros por cada 1.000 cigarrillos», minimum 150 EUR / 1.000): 987,654.321 cigarettes at 7,654,321: 33,086.4198 + 3,712,345.685 = 3,745,432.10 > minimum 148,148.15 -> 3,745,432; 9,876,543.217 cigarettes at 1,234,567: 330,864.20 + 598,765.00 = 929,629.19 < minimum 1,481,481.48 -> 1,481,481 (quantity in thousandths of a cigarette)
#guard cigaretteDue2025 { good := .cigarettes, amount := 7654321, quantity := 987654321 } == 3745432
#guard cigaretteDue2025 { good := .cigarettes, amount := 1234567, quantity := 9876543217 } == 1481481
-- provenance: statute (law/liva_boe_20261211.txt, art. 105.Cuatro «calculará la prorrata de deducción definitiva ... y practicará la consiguiente regularización de las deducciones provisionales»; art. 106.Uno 1.ª-3.ª special pro rata: taxable inputs in full, exempt none, mixed by the percentage): prior general 73 %: earlier = 24,566 x 73 % = 17,933.18 (in units: 2,456,600 x 0.73 = 1,793,318); final special 64 %: 1,234,500 + 987,600 x 0.64 = 1,866,564; charge 1,793,318 - 1,866,564 = -73,246. Prior special 58 %: 1,234,567 + 987,600 x 0.58 = 1,807,375; final 71 %: 1,234,567 + 701,196 = 1,935,763; charge -128,388
#guard (match Lean.Json.parse "{\"id\":\"t\",\"year\":2026,\"date\":\"2026-12-31\",\"entity\":\"company\",\"company\":{\"vatRegime\":\"esAnnualInputAdjustment2026\",\"vatFinalMethod\":\"specialElected\",\"vatAdjustmentQualificationConfirmed\":true,\"vatPriorMethod\":\"general\",\"vatEarlierInputTaxable\":1234500,\"vatEarlierInputExempt\":234500,\"vatEarlierInputMixed\":987600,\"vatProvisionalProrataPercent\":73,\"vatFinalProrataPercent\":64}}" with | .ok j => (match parseGlobal j with | .ok g => (esAnnualAdjustment g).map (·.due) == [-73246] | .error _ => false) | .error _ => false)
#guard (match Lean.Json.parse "{\"id\":\"t\",\"year\":2026,\"date\":\"2026-12-31\",\"entity\":\"company\",\"company\":{\"vatRegime\":\"esAnnualInputAdjustment2026\",\"vatFinalMethod\":\"specialElected\",\"vatAdjustmentQualificationConfirmed\":true,\"vatPriorMethod\":\"special\",\"vatEarlierInputTaxable\":1234567,\"vatEarlierInputExempt\":345678,\"vatEarlierInputMixed\":987600,\"vatProvisionalProrataPercent\":58,\"vatFinalProrataPercent\":71}}" with | .ok j => (match parseGlobal j with | .ok g => (esAnnualAdjustment g).map (·.due) == [-128388] | .error _ => false) | .error _ => false)
-- provenance: property (a percentage is at most 100; the priced case needs whole-unit products): final 100 % accepted (1,234,567 + 987,600 - (1,234,567 + 572,808) = -414,792), final 101 % and prior 101 % rejected
#guard (match Lean.Json.parse "{\"id\":\"t\",\"year\":2026,\"date\":\"2026-12-31\",\"entity\":\"company\",\"company\":{\"vatRegime\":\"esAnnualInputAdjustment2026\",\"vatFinalMethod\":\"specialElected\",\"vatAdjustmentQualificationConfirmed\":true,\"vatPriorMethod\":\"special\",\"vatEarlierInputTaxable\":1234567,\"vatEarlierInputExempt\":345678,\"vatEarlierInputMixed\":987600,\"vatProvisionalProrataPercent\":58,\"vatFinalProrataPercent\":100}}" with | .ok j => (match parseGlobal j with | .ok g => (esAnnualAdjustment g).map (·.due) == [-414792] | .error _ => false) | .error _ => false)
#guard (match Lean.Json.parse "{\"id\":\"t\",\"year\":2026,\"date\":\"2026-12-31\",\"entity\":\"company\",\"company\":{\"vatRegime\":\"esAnnualInputAdjustment2026\",\"vatFinalMethod\":\"specialElected\",\"vatAdjustmentQualificationConfirmed\":true,\"vatPriorMethod\":\"special\",\"vatEarlierInputTaxable\":1234567,\"vatEarlierInputExempt\":345678,\"vatEarlierInputMixed\":987600,\"vatProvisionalProrataPercent\":58,\"vatFinalProrataPercent\":101}}" with | .ok j => (match parseGlobal j with | .ok g => (esAnnualAdjustment g).isEmpty | .error _ => false) | .error _ => false)
#guard (match Lean.Json.parse "{\"id\":\"t\",\"year\":2026,\"date\":\"2026-12-31\",\"entity\":\"company\",\"company\":{\"vatRegime\":\"esAnnualInputAdjustment2026\",\"vatFinalMethod\":\"specialElected\",\"vatAdjustmentQualificationConfirmed\":true,\"vatPriorMethod\":\"special\",\"vatEarlierInputTaxable\":1234567,\"vatEarlierInputExempt\":345678,\"vatEarlierInputMixed\":987600,\"vatProvisionalProrataPercent\":101,\"vatFinalProrataPercent\":71}}" with | .ok j => (match parseGlobal j with | .ok g => (esAnnualAdjustment g).isEmpty | .error _ => false) | .error _ => false)
-- provenance: property (fractional products are not priced): mixed 987,650 x 64 % = 632,096.00 priced; 987,601 x 64 % = 632,064.64 rejected; prior general with total 2,456,601 x 73 % fractional rejected; prior special 987,601 x 58 % fractional rejected
#guard (match Lean.Json.parse "{\"id\":\"t\",\"year\":2026,\"date\":\"2026-12-31\",\"entity\":\"company\",\"company\":{\"vatRegime\":\"esAnnualInputAdjustment2026\",\"vatFinalMethod\":\"specialElected\",\"vatAdjustmentQualificationConfirmed\":true,\"vatPriorMethod\":\"special\",\"vatEarlierInputTaxable\":1234567,\"vatEarlierInputExempt\":345678,\"vatEarlierInputMixed\":987650,\"vatProvisionalProrataPercent\":58,\"vatFinalProrataPercent\":64}}" with | .ok j => (match parseGlobal j with | .ok g => (esAnnualAdjustment g).map (·.due) == [-59259] | .error _ => false) | .error _ => false)
#guard (match Lean.Json.parse "{\"id\":\"t\",\"year\":2026,\"date\":\"2026-12-31\",\"entity\":\"company\",\"company\":{\"vatRegime\":\"esAnnualInputAdjustment2026\",\"vatFinalMethod\":\"specialElected\",\"vatAdjustmentQualificationConfirmed\":true,\"vatPriorMethod\":\"special\",\"vatEarlierInputTaxable\":1234567,\"vatEarlierInputExempt\":345678,\"vatEarlierInputMixed\":987601,\"vatProvisionalProrataPercent\":58,\"vatFinalProrataPercent\":64}}" with | .ok j => (match parseGlobal j with | .ok g => (esAnnualAdjustment g).isEmpty | .error _ => false) | .error _ => false)
#guard (match Lean.Json.parse "{\"id\":\"t\",\"year\":2026,\"date\":\"2026-12-31\",\"entity\":\"company\",\"company\":{\"vatRegime\":\"esAnnualInputAdjustment2026\",\"vatFinalMethod\":\"specialElected\",\"vatAdjustmentQualificationConfirmed\":true,\"vatPriorMethod\":\"general\",\"vatEarlierInputTaxable\":1234500,\"vatEarlierInputExempt\":234501,\"vatEarlierInputMixed\":987600,\"vatProvisionalProrataPercent\":73,\"vatFinalProrataPercent\":64}}" with | .ok j => (match parseGlobal j with | .ok g => (esAnnualAdjustment g).isEmpty | .error _ => false) | .error _ => false)
#guard (match Lean.Json.parse "{\"id\":\"t\",\"year\":2026,\"date\":\"2026-12-31\",\"entity\":\"company\",\"company\":{\"vatRegime\":\"esAnnualInputAdjustment2026\",\"vatFinalMethod\":\"specialElected\",\"vatAdjustmentQualificationConfirmed\":true,\"vatPriorMethod\":\"special\",\"vatEarlierInputTaxable\":1234567,\"vatEarlierInputExempt\":345678,\"vatEarlierInputMixed\":987601,\"vatProvisionalProrataPercent\":58,\"vatFinalProrataPercent\":100}}" with | .ok j => (match parseGlobal j with | .ok g => (esAnnualAdjustment g).isEmpty | .error _ => false) | .error _ => false)

end EsGlobal.Consumption

-- B4 excise statute tests: begin (expected values: the specific rate printed in the saved official text x a round quantity, arithmetic only; not the model's output)
-- provenance: statute (law/iedmt_ley38_1992.txt: "pígrafe, los cigarrillos estarán gravados simultáneamente a los siguientes tipos impositivos: a) Tipo proporcional: 48,5 por 100. b) Tipo específico: 33,50 euros por cada 1.000 cigarrillos. El im", quoted; 33.50 euros por cada 1.000 cigarrillos (plus 48,5 %)): 10,000 sticks x 0.0335 = 335.0000
#guard (EsGlobal.Consumption.excise.rates[2]!).specific { good := .cigarettes, amount := 0, quantity := 10000000 } == 335
-- provenance: statute (law/iedmt_ley38_1992.txt: "n hectolitros, contenido en los productos objeto de impuesto. Subir [Bloque 49: #a39] Artículo 39. Tipo impositivo. El impuesto se exigirá al tipo de 958,94 euros por hectolitro de alcohol puro, s", quoted; 958.94 euros por hectolitro de alcohol puro): 100,000 l at 40 % vol = 40,000 l of pure alcohol x 9.5894 = 383,576.0000
#guard (EsGlobal.Consumption.excise.rates[3]!).specific { good := .spirits, amount := 0, quantity := 100000000, abvBp := 4000 } == 383576
-- B4 excise statute tests: end

-- B8 statute tests: begin
/- B8 (wrong-number detection): Ley 38/1992 (law/liiee.txt) on a million litres so that every digit counts (the existing
1.000-litre guards round the cents away): art. 50.1 epígrafe 1.2.2 petrol 400,69 + 72 = 472,69 EUR per 1.000 l ->
472.690; epígrafe 1.3 gasóleo 307 + 72 = 379 -> 379.000; epígrafe 1.4 gasóleo de calefacción 78,71 + 18 = 96,71 ->
96.710; art. 39 alcohol 958,94 EUR per hl of pure alcohol: 1.000.000 l at 40 % -> 4.000 hl -> 3.835.760. -/
-- provenance: statute (Ley 38/1992 arts. 39, 50.1 epígrafes 1.2.2, 1.3, 1.4, law/liiee.txt)
#guard [(TaxKernel.Global.Good.petrol, 0, 472690), (.diesel, 0, 379000), (.heatingOil, 0, 96710), (.spirits, 4000, 3835760)].all fun (gd, abv, due) =>
  EsGlobal.Consumption.excise.duty { good := gd, amount := 1, quantity := 1000000000, abvBp := abv } == due
-- B8 statute tests: end
