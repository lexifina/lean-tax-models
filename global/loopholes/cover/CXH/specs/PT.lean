namespace __NS__
open TaxKernel TaxKernel.Global Lean

/-! ## Portugal (Código do IRS; info.portaldasfinancas.gov.pt) -/

/-- CIRS art.28(2),(3),(6): prior-period eligibility and cessation effective in the following period. -/
def ptSimpl (a : Json) : Bool :=
  if flag a "businessAccountingElected" then false else
  let prior := if has a "priorYearBusinessRevenue" then num a "priorYearBusinessRevenue" else num a "businessRevenue"
  let earlier := num a "secondPriorYearBusinessRevenue"
  if str a "priorYearBusinessRegime" == "entry" then prior ≤ 200000
  else !(prior > 250000 || (prior > 200000 && earlier > 200000))

def ptCoeff (a : Json) : Int :=
  if str a "businessActivity" == "goods" then 1500 else if str a "businessActivity" == "profession" then 7500 else 3500

def ptDep (rmmg14 : Int) (c : Json) (inc : Int) : Bool :=
  let age := num c "age"
  age < 18 || (age ≤ 25 && inc ≤ rmmg14)

def ptRules (rmmg14 : Int) : List Rule := [
  { key := "assessmentUnit", who := .household, name := "IRS: tributação separada ou conjunta do casal",
    statute := "CIRS art. 13.º n.º 2 e art. 59.º n.º 1 (casados ou unidos de facto são tributados separadamente, salvo opção pela tributação conjunta), art. 69.º (quociente conjugal: o rendimento coletável conjunto dividido por 2)",
    taxable := fun h _ => if str h "assessmentUnit" == "joint" || str h "assessmentUnit" == "separate" then 1 else 0,
    acts := [.copy "pt_unit"] },
  { key := "employeeShareBenefit", who := .adult, name := "Ganhos de planos de opções e de ações",
    statute := "CIRS art. 2.º n.º 3 b) 7) e art. 24.º n.º 4 (ganhos derivados de planos de opções, de subscrição ou de atribuição sobre valores mobiliários são rendimentos da categoria A)",
    taxable := fun a _ => let x := num a "employeeShareBenefit"; x, acts := [.add "wages" .pit] },
  { key := "terminationPayment", who := .adult, name := "IRS: compensação por cessação do contrato acima do limite",
    statute := "CIRS art. 2.º n.º 4 b) (tributação na parte que exceda o valor médio das remunerações regulares mensais sujeitas a imposto dos últimos 12 meses multiplicado pelo número de anos ou fração de antiguidade)",
    taxable := fun a _ => pos (num a "terminationPayment" - (num a "wages" / 12) * num a "serviceYears"),
    acts := [.add "wages" .pit] },
  { key := "companyCarListPrice", who := .adult, name := "IRS: viatura atribuída ao trabalhador",
    statute := "CIRS art. 2.º n.º 3 b) 9) e art. 24.º n.º 5 (0,75 % do valor de mercado a 1 de janeiro por cada mês de utilização, com acordo escrito); Código Contributivo art. 46.º n.º 2 s) e art. 46.º-A (mesmo valor na base de incidência)",
    taxable := fun a _ => bp (num a "companyCarListPrice") 900, acts := [.add "wages" .income] },
  { key := "businessRevenue", who := .adult, name := "Rendimentos empresariais e profissionais (regime simplificado ou contabilidade organizada)",
    statute := "CIRS art. 28.º (regime simplificado até 200 000 EUR), art. 31.º n.º 1 (coeficientes: 0,15 vendas, 0,75 atividades profissionais do art. 151.º, 0,35 outras prestações de serviços); art. 32.º (contabilidade organizada)",
    taxable := fun a _ => if ptSimpl a then bp (num a "businessRevenue") (ptCoeff a) else if has a "businessCosts" then pos (num a "businessRevenue" - num a "businessCosts") else 0,
    acts := [.add "selfEmployment" .income] },
  { key := "homeLoanInterest", who := .household, name := "Dedução de juros de crédito à habitação própria e permanente",
    statute := "CIRS art. 78.º-E n.º 1 b) (15 % dos juros, até 296 EUR, contratos celebrados até 31 de dezembro de 2011)",
    taxable := fun h _ => num h "homeLoanInterest", acts := [.credit "Dedução juros habitação" 1500 296 false] },
  { key := "tuitionPaid", who := .household, name := "Dedução de despesas de educação e formação",
    statute := "CIRS art. 78.º-D n.º 1 (30 % das despesas de formação e educação, até 800 EUR por agregado)",
    taxable := fun h _ => num h "tuitionPaid", acts := [.credit "Dedução despesas de educação" 3000 800 false] },
  { key := "childInvestmentIncome", who := .child, name := "Rendimentos do dependente menor no agregado familiar",
    statute := "CIRS art. 13.º n.º 4-6 (a tributação respeita ao agregado familiar, incluindo os dependentes menores)",
    taxable := fun c _ => if num c "age" < 18 then num c "childInvestmentIncome" else 0, acts := [.add "interest" .pit] },
  { key := "childInvestmentIncome", who := .child, name := "IRS autónomo do filho maior sobre juros",
    statute := "CIRS art. 13.º n.º 1 e 6, art. 71.º n.º 1 a) (tributação autónoma do filho maior)",
    taxable := fun c _ => if num c "age" < 18 then 0 else num c "childInvestmentIncome", acts := [.own "interest"] },
  { key := "childEarnings", who := .child, name := "Rendimentos de trabalho do dependente no agregado familiar",
    statute := "CIRS art. 13.º n.º 4-5 (dependentes menores, ou até 25 anos com rendimentos anuais até ao valor da retribuição mínima mensal garantida anual, englobados no agregado)",
    taxable := fun c _ => let x := num c "childEarnings"; if ptDep rmmg14 c x then x else 0, acts := [.add "wages" .pit] },
  { key := "childEarnings", who := .child, name := "IRS e contribuições autónomos do filho não dependente",
    statute := "CIRS art. 13.º n.º 1 e 5 b) (filho maior que exceda o limite de rendimentos ou idade de dependente é tributado autonomamente)",
    taxable := fun c _ => let x := num c "childEarnings"; if ptDep rmmg14 c x then 0 else x, acts := [.own "wages"] } ]

/-- Retribuição mínima mensal garantida anual (14 meses): 870 × 14 = 12 180 EUR em 2025; 920 × 14 = 12 880 EUR em 2026 (DL 1/2025; DL 2026). -/
def rules25 : List Rule := ptRules 12180
def rules26 : List Rule := ptRules 12880

def disp25 : List DispRule := [
  { key := "acquiredBy", name := "Valor de aquisição a título gratuito",
    statute := "CIRS art. 45.º n.º 1 e 3 (valor considerado para efeitos do imposto do selo ou o valor patrimonial tributário; até 2 anos antes da doação nas doações isentas)",
    rw := basisRw true true true } ]

def disp26 : List DispRule := disp25

end __NS__
