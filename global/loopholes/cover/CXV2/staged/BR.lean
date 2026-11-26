namespace __NS__
open TaxKernel TaxKernel.Global Lean

/-! ## Brazil (Lei 7.713/1988, Lei 9.250/1995, LC 123/2006; planalto.gov.br) -/

def mei (a : Json) : Bool := flag a "simplifiedRegime" && num a "businessRevenue" ≤ 81000

def brRules (sm : Int) : List Rule := [
  { key := "terminationPayment", who := .adult, name := "Indenização por despedida",
    statute := "Lei 7.713/1988 art. 6º V (isenta a indenização e o aviso prévio pagos por despedida ou rescisão do contrato de trabalho, até o limite da lei trabalhista)",
    taxable := fun a _ => num a "terminationPayment", acts := [] },
  { key := "employerPensionContribution", who := .adult, name := "Contribuição do empregador a previdência complementar",
    statute := "Lei 9.532/1997 art. 11 e Lei 9.250/1995 art. 4º V (contribuições do empregador a entidade de previdência complementar não são rendimento do empregado no momento do aporte; tributação no resgate)",
    taxable := fun a _ => num a "employerPensionContribution", acts := [] },
  { key := "businessRevenue", who := .adult, name := "Rendimento do trabalho não assalariado (carnê-leão, livro caixa)",
    statute := "Lei 7.713/1988 art. 8º; Lei 8.134/1990 art. 6º (despesas escrituradas em livro caixa); Lei 8.212/1991 art. 21 (contribuinte individual 20 %)",
    taxable := fun a _ => if mei a then 0 else pos (num a "businessRevenue" - num a "businessCosts"),
    acts := [.add "selfEmployment" .income] },
  { key := "businessRevenue", who := .adult, name := "Microempreendedor individual (valor fixo mensal)",
    statute := "LC 123/2006 art. 18-A (receita bruta até R$ 81.000; valores fixos mensais: INSS 5 % do salário mínimo, R$ 1.518 em 2025 e R$ 1.621 em 2026 (Decreto 12.797/2025), ICMS R$ 1, ISS R$ 5)",
    taxable := fun a _ => if mei a then 12 * (bp sm 500 + 6) else 0,
    acts := [.levy .sscSelf .entity .social "DAS-MEI (valor fixo)" 10000] },
  { key := "tuitionPaid", who := .household, name := "Dedução de despesas com instrução",
    statute := "Lei 9.250/1995 art. 8º II b (despesas com instrução do contribuinte e dependentes, até R$ 3.561,50 por pessoa)",
    taxable := fun h _ => min (num h "tuitionPaid") (3561 * (1 + (arr h "children").length)), acts := [.deduct] },
  { key := "childEarnings", who := .child, name := "IRPF do filho sobre rendimentos do trabalho",
    statute := "Lei 7.713/1988 art. 2º, art. 7º (rendimentos do trabalho assalariado)",
    taxable := fun c _ => num c "childEarnings", acts := [.own "wages"] } ]

def rules25 : List Rule := brRules 1518
def rules26 : List Rule := brRules 1621

def disp25 : List DispRule := [
  { key := "acquiredBy", name := "Custo de bens recebidos por herança ou doação",
    statute := "Lei 9.532/1997 art. 23 (os bens podem ser transferidos pelo valor constante da declaração do de cujus ou doador; sem opção pelo valor de mercado, o custo é o do transmitente)",
    rw := basisRw false false false } ]

def disp26 : List DispRule := disp25

end __NS__
