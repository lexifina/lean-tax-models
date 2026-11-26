namespace __NS__
open TaxKernel TaxKernel.Global Lean

/-! ## Ukraine (Податковий кодекс України; zakon.rada.gov.ua). Minimum wage 2025: 8 000 UAH. -/

def uaSingle (mzp : Int) (a : Json) : Bool := flag a "simplifiedRegime" && num a "businessRevenue" ≤ 1167 * mzp

def uaRules (mzp : Int) : List Rule := [
  { key := "businessRevenue", who := .adult, name := "ПДФО з доходу фізичної особи-підприємця на загальній системі",
    statute := "ПКУ ст. 177 (чистий оподатковуваний дохід: дохід мінус документально підтверджені витрати, 18 %)",
    taxable := fun a _ => if uaSingle mzp a then 0 else pos (num a "businessRevenue" - num a "businessCosts"), acts := [.add "selfEmployment" .pit] },
  { key := "businessRevenue", who := .adult, name := "Єдиний податок третьої групи і військовий збір",
    statute := "ПКУ п. 291.4 (третя група: дохід до 1 167 мінімальних заробітних плат на 1 січня: 8 000 грн у 2025, 8 647 грн у 2026, Закон № 4695-IX), п. 293.3 (5 % доходу); підрозд. 10 розд. XX п. 16-1 (військовий збір 1 % доходу)",
    taxable := fun a _ => if uaSingle mzp a then num a "businessRevenue" else 0, acts := [.flat "Єдиний податок (5 %)" 500, .flat "Військовий збір (1 %)" 100] },
  { key := "childInvestmentIncome", who := .child, name := "ПДФО дитини з процентів",
    statute := "ПКУ ст. 162 (платники податку), п. 167.1 (18 %)",
    taxable := fun c _ => num c "childInvestmentIncome", acts := [.own "interest"] },
  { key := "childEarnings", who := .child, name := "ПДФО дитини з заробітної плати",
    statute := "ПКУ ст. 162, п. 164.2.1",
    taxable := fun c _ => num c "childEarnings", acts := [.own "wages"] } ]

def rules25 : List Rule := uaRules 8000
def rules26 : List Rule := uaRules 8647
def disp25 : List DispRule := []
def disp26 : List DispRule := []

end __NS__
