namespace __NS__
open TaxKernel TaxKernel.Global Lean

/-! ## DO: Código Tributario (Ley 11-92), Título II (held `ct_titulo2_wb20250404.pdf`), and Ley 30-26 (`2026-06-18`) -/

def rules25 : List Rule := [
  { key := "childInvestmentIncome", who := .child, name := "The child's own tax on investment income",
    statute := "Código Tributario, Ley 11-92, Título II (each individual is taxed on its own income; no rule attributes a minor's income to the parents)",
    taxable := fun c _ => num c "childInvestmentIncome", acts := [.own "interest"] },
  { key := "childEarnings", who := .child, name := "The child's own tax on earnings",
    statute := "Código Tributario, Ley 11-92, Título II (employment income is taxed on the employee, the child included)",
    taxable := fun c _ => num c "childEarnings", acts := [.own "wages"] },
  { key := "employerHousingValue", who := .adult, name := "Impuesto sustitutivo sobre retribuciones complementarias (vivienda)",
    statute := "Código Tributario arts. 318 num. 1), 319, 321, 297 Párrafo I (27 % borne by the employer on the market value of housing provided to an employee; employee exempt per art. 299 lit. p); 2025 and Ley 30-26 art. 15 Párrafo I for 2026)",
    taxable := fun a _ => pos (num a "employerHousingValue"),
    acts := [.levy .pit .employer .central "Impuesto sustitutivo sobre retribuciones complementarias (vivienda)" 2700] },
  { key := "businessRevenue", who := .adult, name := "Renta neta de negocios o ejercicio profesional",
    statute := "Código Tributario arts. 283 num. 2), 287, 296 (gross business/professional revenue less necessary expenses, taxed at the art. 296 progressive scale; 2025 and 2026)",
    taxable := fun a _ => pos (num a "businessRevenue" - num a "businessCosts"),
    acts := [.add "selfEmployment" .pit] },
  { key := "ownCompanyDividends", who := .adult, name := "Retención sobre dividendos societarios (art. 308, 10 %)",
    statute := "Código Tributario arts. 299 lit. ñ), 308 (Ley 253-12: 10 % withheld as single and definitive payment on Dominican-source dividends; 2025 and 2026)",
    taxable := fun a _ => pos (num a "ownCompanyDividends"),
    acts := [.flat "Retención sobre dividendos (art. 308, 10 %)" 1000] },
  { key := "ownCompanyShareGain", who := .adult, name := "ISR: ganancia de capital en enajenación de acciones",
    statute := "Código Tributario arts. 283, 289, 296 (gain on sale or disposal of shares taxed at the art. 296 progressive scale; 2025 and 2026)",
    taxable := fun a _ => pos (num a "ownCompanyShareGain"),
    acts := [.add "selfEmployment" .pit] },
  { key := "ownCompanyLiquidationGain", who := .adult, name := "Retención sobre excedente de liquidación societaria (arts. 291, 308, 10 %)",
    statute := "Código Tributario arts. 291 (liquidation distributions above paid-in capital contributions are dividends), 299 lit. ñ), 308 (10 % single and definitive payment; 2025 and 2026)",
    taxable := fun a _ => pos (num a "ownCompanyLiquidationGain"),
    acts := [.flat "Retención sobre distribución de liquidación (arts. 291, 308, 10 %)" 1000] } ]

def rules26 : List Rule := rules25

def disp25 : List DispRule := [
  { key := "acquiredBy", name := "Costo fiscal de bienes adquiridos por donación, herencia o entre esposos",
    statute := "Código Tributario art. 299 lit. j) (donación: mayor valor gravado en cabeza del donante al momento de la donación -> valor de adquisición), art. 289 Párrafo II (herencia o legado: costo de adquisición para el causante), art. 295 (transferencias entre esposos: costo fiscal ajustado del transferente; 2025 and 2026)",
    rw := basisRw true false false } ]

def disp26 : List DispRule := disp25

end __NS__
