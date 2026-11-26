namespace __NS__
open TaxKernel TaxKernel.Global Lean

/-! ## Peru (TUO Ley del Impuesto a la Renta, D.S. 179-2004-EF; D. Leg. 937 (NRUS); D. Leg. 1269 (RMT)). UIT 2025: S/ 5 350; 2026: S/ 5 500. -/

def peNrus (a : Json) : Bool := flag a "simplifiedRegime" && num a "businessRevenue" ≤ 96000
def peRer (a : Json) : Bool := flag a "simplifiedRegime" && !peNrus a && num a "businessRevenue" ≤ 525000

def peRules (uit : Int) : List Rule := [
  { key := "businessRevenue", who := .adult, name := "Impuesto a la renta del Régimen MYPE Tributario",
    statute := "D. Leg. 1269 art. 3 y 5 (ingresos hasta 1 700 UIT: 10 % hasta 15 UIT de renta neta, 29,5 % por el exceso); LIR art. 28; UIT S/ 5 350 en 2025 y S/ 5 500 en 2026 (D.S. 301-2025-EF)",
    taxable := fun a _ => if (flag a "simplifiedRegime" && num a "businessRevenue" ≤ 525000) || num a "businessRevenue" > 1700 * uit then 0
      else pos (num a "businessRevenue" - num a "businessCosts"),
    acts := [.scale "Impuesto a la renta RMT" [(0, 1000), (15 * uit, 2950)] 10000] },
  { key := "businessRevenue", who := .adult, name := "Impuesto a la renta de tercera categoría (régimen general)",
    statute := "LIR art. 28, 55 (rentas de tercera categoría: 29,5 % de la renta neta); D. Leg. 1269 art. 3 (el RMT no comprende ingresos de más de 1 700 UIT)",
    taxable := fun a _ => if num a "businessRevenue" > 1700 * uit then pos (num a "businessRevenue" - num a "businessCosts") else 0,
    acts := [.flat "Impuesto a la renta (régimen general)" 2950] },
  { key := "businessRevenue", who := .adult, name := "Régimen Especial: cuota de 1,5 % de los ingresos netos",
    statute := "LIR art. 117-120 (Régimen Especial: ingresos hasta S/ 525 000, cuota 1,5 % de los ingresos netos mensuales)",
    taxable := fun a _ => if peRer a then num a "businessRevenue" else 0, acts := [.flat "Régimen Especial (1,5 %)" 150] },
  { key := "businessRevenue", who := .adult, name := "Nuevo Régimen Único Simplificado",
    statute := "D. Leg. 937 art. 7 (cuota mensual S/ 20 hasta S/ 5 000 de ingresos mensuales, S/ 50 hasta S/ 8 000; sustituye el impuesto a la renta, el IGV y el IPM)",
    taxable := fun a _ => if peNrus a then (if num a "businessRevenue" ≤ 60000 then 240 else 600) else 0,
    acts := [.flat "Cuota NRUS" 10000] },
  { key := "childEarnings", who := .child, name := "Impuesto del hijo por rentas de quinta categoría",
    statute := "LIR art. 7, art. 34",
    taxable := fun c _ => num c "childEarnings", acts := [.own "wages"] },
  { key := "ownCompanyShareGain", who := .adult, name := "Renta de segunda categoría por enajenación de acciones y participaciones",
    statute := "LIR art. 2 inciso a) (ganancia de capital por la enajenación de acciones y participaciones representativas del capital), art. 36 (renta neta de segunda categoría: deducción del 20 % de la renta bruta), art. 52-A (6,25 % sobre la renta neta del capital)",
    taxable := fun a _ => bp (pos (num a "ownCompanyShareGain")) 8000,
    acts := [.flat "Impuesto a la renta de segunda categoría (6,25 % de la renta neta)" 625] } ]

def rules25 : List Rule := peRules 5350
def rules26 : List Rule := peRules 5500
def disp25 : List DispRule := [
  { key := "buyerConnected", name := "Valor de mercado en transferencias entre partes vinculadas",
    statute := "LIR art. 32 (valor de mercado en ventas y transferencias), art. 32-A c) (el ajuste entre partes vinculadas procede solo si determina un mayor impuesto en el país)",
    rw := connectedRw 10000 false } ]
def disp26 : List DispRule := disp25

end __NS__
