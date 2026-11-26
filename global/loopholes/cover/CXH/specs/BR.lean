namespace __NS__
open TaxKernel TaxKernel.Global Lean

/-! ## Brazil (Lei 7.713/1988, Lei 9.250/1995, LC 123/2006; planalto.gov.br) -/

def mei (a : Json) : Bool := flag a "simplifiedRegime" && num a "businessRevenue" ≤ 81000

/-- The part of the simplified discount (Lei 9.250 art. 10) the complete form's deductions the model counts (INSS of the
employee, dependants) do not reach: a deduction of the complete form saves tax only beyond it. -/
def brStdAt (cap : Int) : Json → Json → Int := fun h _ =>
  let a := (arr h "adults").getD 0 Json.null
  let couple := (arr h "adults").length > 1
  let ti := num a "wages" + num a "selfEmployment" + num a "pension" + (if couple then num h "rentalIncome" / 2 else num h "rentalIncome")
  let bands := if cap ≥ 17640 then [(0, 750), (1621, 900), (2903, 1200), (4354, 1400), (8476, 0)]
    else [(0, 750), (1518, 900), (2794, 1200), (4191, 1400), (8157, 0)]
  let teto := if cap ≥ 17640 then 8476 else 8157
  let inss := 12 * bandTax bands (min (num a "wages" / 12) teto)
  pos (min cap (bp ti 2000) - inss - 2275 * (arr h "children").length)

def brRules (sm : Int) : List Rule := [
  { key := "terminationPayment", who := .adult, name := "Indenização por despedida",
    statute := "Lei 7.713/1988 art. 6º V (isenta a indenização e o aviso prévio pagos por despedida ou rescisão do contrato de trabalho, até o limite da lei trabalhista)",
    taxable := fun a _ => num a "terminationPayment", acts := [] },
  { key := "employerPensionContribution", who := .adult, name := "Contribuição do empregador a previdência complementar",
    statute := "LC 109/2001 art. 69 § 1º; Lei 9.250/1995 art. 4º V (contribuições do empregador a entidade de previdência complementar não sofrem incidência tributária ou previdenciária no aporte; tributação no resgate)",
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
    statute := "Lei 9.250/1995 art. 8º II b (despesas com instrução do contribuinte e dependentes, até R$ 3.561,50 por pessoa); deduzida da base de cálculo anual (art. 8º: rendimentos tributáveis, inclusive aluguéis e pensões; não os de tributação exclusiva ou isentos); a declaração completa substitui o desconto simplificado (art. 10: 20 % dos rendimentos tributáveis, até R$ 16.754,34; R$ 17.640,00 a partir de 2026, Lei 15.270/2025)",
    taxable := fun h _ => min (num h "tuitionPaid") (3561 * (1 + (arr h "children").length)), acts := [.deduct],
    against := ["wages", "selfEmployment", "pension", "rentalIncome", "incomes:rent"],
    std := some (brStdAt (if sm ≥ 1600 then 17640 else 16754)) },
  { key := "childEarnings", who := .child, name := "IRPF do filho sobre rendimentos do trabalho",
    statute := "Lei 7.713/1988 art. 2º, art. 7º (rendimentos do trabalho assalariado)",
    taxable := fun c _ => num c "childEarnings", acts := [.own "wages"] },
  { key := "foreignDividends", who := .adult, name := "IRPF sobre rendimentos do capital aplicado no exterior",
    statute := "Lei 14.754/2023 art. 2º caput e § 1º (os rendimentos do capital aplicado no exterior ficam sujeitos ao IRPF no ajuste anual à alíquota de 15 % sobre a parcela anual dos rendimentos, sem dedução da base de cálculo), art. 3º § 1º II (rendimentos: a remuneração das aplicações financeiras no exterior, incluídos lucros e dividendos)",
    taxable := fun a _ => pos (num a "foreignDividends"),
    acts := [.flat "IRPF 15 % (rendimentos do capital aplicado no exterior)" 1500] } ]

def rules25 : List Rule := brRules 1518
def rules26 : List Rule := brRules 1621

def disp25 : List DispRule := [
  { key := "acquiredBy", name := "Custo de bens recebidos por herança ou doação",
    statute := "Lei 9.532/1997 art. 23 (os bens podem ser transferidos pelo valor constante da declaração do de cujus ou doador; sem opção pelo valor de mercado, o custo é o do transmitente)",
    rw := basisRw false false false } ]

def disp26 : List DispRule := disp25

/-! A sole inherited home interest satisfying the Sao Paulo family residence conditions; the full property value is separately supplied. -/
def transfer25 : List TransferRule := [
  { key := "qualifyingHomeValue", name := "Inherited family residence value",
    statute := "Sao Paulo Lei 10.705/2000 art. 6(I)(a), https://www.al.sp.gov.br/repositorio/legislacao/lei/2000/lei-10705-28.12.2000.html ; Comunicado DICAR 88/2024, https://legislacao.fazenda.sp.gov.br/Paginas/Comunicado-DICAR-88-de-2024.aspx (2025 UFESP R$37.02; whole property not above 5,000 UFESP)",
    rw := fun _ xs => xs.map (fun j =>
      let home := pos (num j "qualifyingHomeValue")
      let full := pos (num j "qualifyingHomeFullValue")
      let v := if has j "assessed" then pos (num j "assessed") else pos (num j "value")
      let kind := str j "assetKind"
      if str j "kind" == "inheritance" && home > 0 && home == v && full >= home &&
         !has j "itcmdPropertyValue" && !has j "itcmdFamilyResidentNoOtherProperty" &&
         (kind == "" || kind == "home" || kind == "realEstate") then
        let j' := setI j "itcmdPropertyValue" full
        let j' := j'.setObjVal! "itcmdFamilyResidentNoOtherProperty" (Json.bool true)
        if kind == "" then j'.setObjVal! "assetKind" (Json.str "home") else j'
      else j) } ]
def transfer26 : List TransferRule := [
  { key := "qualifyingHomeValue", name := "Inherited family residence value",
    statute := "Sao Paulo Lei 10.705/2000 art. 6(I)(a), https://www.al.sp.gov.br/repositorio/legislacao/lei/2000/lei-10705-28.12.2000.html ; Comunicado SRE 15/2025, https://legislacao.fazenda.sp.gov.br/Paginas/Comunicado-SRE-15-de-2025.aspx (2026 UFESP R$38.42; whole property not above 5,000 UFESP)",
    rw := fun _ xs => xs.map (fun j =>
      let home := pos (num j "qualifyingHomeValue")
      let full := pos (num j "qualifyingHomeFullValue")
      let v := if has j "assessed" then pos (num j "assessed") else pos (num j "value")
      let kind := str j "assetKind"
      if str j "kind" == "inheritance" && home > 0 && home == v && full >= home &&
         !has j "itcmdPropertyValue" && !has j "itcmdFamilyResidentNoOtherProperty" &&
         (kind == "" || kind == "home" || kind == "realEstate") then
        let j' := setI j "itcmdPropertyValue" full
        let j' := j'.setObjVal! "itcmdFamilyResidentNoOtherProperty" (Json.bool true)
        if kind == "" then j'.setObjVal! "assetKind" (Json.str "home") else j'
      else j) } ]

def dated (d : DatedModel) : DatedModel :=
  wrapTransferDated transfer25 transfer26 (wrapDated rules25 rules26 disp25 disp26 d)
def model (m : GlobalModel) : GlobalModel := wrapTransfer transfer25 (wrap rules25 disp25 m)

end __NS__
