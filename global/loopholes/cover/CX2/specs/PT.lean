namespace __NS__
open TaxKernel TaxKernel.Global Lean

/-! ## Portugal (Código do IRS; info.portaldasfinancas.gov.pt) -/

def ptSimpl (a : Json) : Bool := num a "businessRevenue" ≤ 200000

def ptCoeff (a : Json) : Int :=
  if str a "businessActivity" == "goods" then 1500 else if str a "businessActivity" == "profession" then 7500 else 3500

def rules25 : List Rule := [
  { key := "assessmentUnit", who := .household, name := "IRS: tributação separada ou conjunta do casal",
    statute := "CIRS art. 13.º n.º 2 e art. 59.º n.º 1 (casados ou unidos de facto são tributados separadamente, salvo opção pela tributação conjunta), art. 69.º (quociente conjugal: o rendimento coletável conjunto dividido por 2)",
    taxable := fun h _ => if str h "assessmentUnit" == "joint" || str h "assessmentUnit" == "separate" then 1 else 0,
    acts := [.copy "pt_unit"] },
  { key := "employeeShareBenefit", who := .adult, name := "Ganhos de planos de opções e de ações",
    statute := "CIRS art. 2.º n.º 3 b) 5) e art. 24.º n.º 3 (ganhos de opções e de ações atribuídas por virtude do trabalho são rendimentos da categoria A)",
    taxable := fun a _ => let x := num a "employeeShareBenefit"; x, acts := [.add "wages" .pit] },
  { key := "terminationPayment", who := .adult, name := "IRS: compensação por cessação do contrato acima do limite",
    statute := "CIRS art. 2.º n.º 4 a) (exclusão até 1,5 vezes o valor médio das remunerações regulares mensais dos últimos 12 meses por cada ano de antiguidade)",
    taxable := fun a _ => pos (num a "terminationPayment" - (num a "wages" / 12) * 15 * num a "serviceYears" / 10),
    acts := [.add "wages" .pit] },
  { key := "companyCarListPrice", who := .adult, name := "IRS: viatura atribuída ao trabalhador",
    statute := "CIRS art. 24.º n.º 5 (0,75 % do custo de aquisição por cada mês de utilização, com acordo escrito); Código Contributivo art. 46.º n.º 2 s) e art. 46.º-A (mesmo valor na base de incidência)",
    taxable := fun a _ => bp (num a "companyCarListPrice") 900, acts := [.add "wages" .income] },
  { key := "businessRevenue", who := .adult, name := "Rendimentos empresariais e profissionais (regime simplificado ou contabilidade organizada)",
    statute := "CIRS art. 28.º (regime simplificado até 200 000 EUR), art. 31.º n.º 1 (coeficientes: 0,15 vendas, 0,75 atividades profissionais do art. 151.º, 0,35 outras prestações de serviços); art. 32.º (contabilidade organizada)",
    taxable := fun a _ => if ptSimpl a then bp (num a "businessRevenue") (ptCoeff a) else pos (num a "businessRevenue" - num a "businessCosts"),
    acts := [.add "selfEmployment" .income] },
  { key := "homeLoanInterest", who := .household, name := "Dedução de juros de crédito à habitação própria e permanente",
    statute := "CIRS art. 78.º-E (15 % dos juros, até 296 EUR, contratos celebrados até 31 de dezembro de 2011)",
    taxable := fun h _ => num h "homeLoanInterest", acts := [.credit "Dedução juros habitação" 1500 296 false] },
  { key := "tuitionPaid", who := .household, name := "Dedução de despesas de educação e formação",
    statute := "CIRS art. 78.º-D (30 % das despesas de educação, até 800 EUR por agregado)",
    taxable := fun h _ => num h "tuitionPaid", acts := [.credit "Dedução despesas de educação" 3000 800 false] },
  { key := "childInvestmentIncome", who := .child, name := "Rendimentos do dependente no agregado familiar",
    statute := "CIRS art. 13.º n.º 1-4 (a tributação respeita ao agregado familiar, incluindo os dependentes)",
    taxable := fun c _ => if num c "age" < 18 then num c "childInvestmentIncome" else 0, acts := [.add "interest" .pit] },
  { key := "childEarnings", who := .child, name := "Rendimentos de trabalho do dependente no agregado familiar",
    statute := "CIRS art. 13.º (rendimentos dos dependentes englobados no agregado)",
    taxable := fun c _ => num c "childEarnings", acts := [.add "wages" .pit] } ]

def rules26 : List Rule := rules25

def disp25 : List DispRule := [
  { key := "acquiredBy", name := "Valor de aquisição a título gratuito",
    statute := "CIRS art. 45.º (valor considerado para efeitos do imposto do selo ou o valor patrimonial tributário)",
    rw := basisRw true true true } ]

def disp26 : List DispRule := disp25

end __NS__
