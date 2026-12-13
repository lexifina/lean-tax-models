import TaxKernel.World
import TaxKernel.WellFormed

/-!
# Brazil: IRPF ano-calendário 2025 (Declaração de Ajuste Anual) and the employee's INSS contribution

Statutes (Global law `brazil/national/acts`, publisher Planalto; texts as in force on 2025-06-30 unless said):
* Lei 7.713/1988 (the tax on individuals' income), Lei 9.250/1995 arts. 4, 8, 10, 11 (deductions, simplified
  discount, annual tax), Lei 11.482/2007 art. 1 (the monthly tables) and its parágrafo único: "O imposto de renda
  anual devido … será calculado de acordo com tabela progressiva anual correspondente à soma das tabelas progressivas
  mensais vigentes nos meses de cada ano-calendário." Lei 11.482 is not in Global law: read from the archived copy of
  the official Planalto page that Global law itself reads (an archived copy, sha256 ef54a34c…; Planalto
  refuses scripted requests). Tables in force in 2025: inciso XI (Lei 15.191/2025 wording: "a partir do mês de
  fevereiro do ano-calendário de 2024 até o mês de abril do ano-calendário de 2025") and inciso XII ("a partir do mês
  de maio do ano-calendário de 2025"), the latter also read in Global law `lei-15191-de-2025/art-002.md`.
* INSS: Emenda Constitucional 103/2019 art. 28 (progressive 7,5 / 9 / 12 / 14 % "aplicadas de forma progressiva …
  incidindo cada alíquota sobre a faixa"; § 2 bands readjusted with the RGPS benefits). 2025 bands: INSS's own table
  page "TABELAS VÁLIDAS A PARTIR DA COMPETÊNCIA JANEIRO DE 2025" (official secondary; archived gov.br page of
  2025-06-11, sha256 6d46594b…): "Até 1.518,00 7,5% / De 1.518,01 a 2.793,88 9% / De 2.793,89 até 4.190,83 12% /
  De 4.190,84 até 8.157,41 14%".

Unit: each spouse files his or her own declaration (no compulsory joint filing; dependants claimed once: we give the
children to the spouse for whom the deduction is worth most). Money in centavos inside, whole reais out (half up).
Assumes the year's wages are paid in 12 equal months (the 13º salário, taxed exclusively at source under Lei 7.713
art. 26 / Lei 8.134 art. 16, is not a contract input).
-/

namespace BrTax
open TaxKernel

/-- Lei 11.482 art. 1 XI (Feb 2024 - Apr 2025), centavos: "Até 2.259,20 0 0 / De 2.259,21 até 2.826,65 7,5 169,44 /
De 2.826,66 até 3.751,05 15 381,44 / De 3.751,06 até 4.664,68 22,5 662,77 / Acima de 4.664,68 27,5 896,00". -/
def tableXI : Schedule := Schedule.ofList [(0, 0), (225920, 750), (282665, 1500), (375105, 2250), (466468, 2750)]

-- provenance: property (well-formedness of the parameter record)
theorem tableXI_valid : TaxKernel.Schedule.wf tableXI = true := by decide
/-- Lei 11.482 art. 1 XII (from May 2025; Lei 15.191/2025 art. 2): "Até 2.428,80 0 0 / … 7,5 182,16 / De 2.826,66 até
3.751,05 15 394,16 / De 3.751,06 até 4.664,68 22,5 675,49 / Acima de 4.664,68 27,5 908,73". -/
def tableXII : Schedule := Schedule.ofList [(0, 0), (242880, 750), (282665, 1500), (375105, 2250), (466468, 2750)]

-- provenance: property (well-formedness of the parameter record)
theorem tableXII_valid : TaxKernel.Schedule.wf tableXII = true := by decide

/-- Annual table = the sum of the monthly tables in force in each month (art. 1 parágrafo único): 4 months of XI
(January-April) and 8 of XII (May-December). Thresholds and rates as a band schedule in centavos. -/
def annual : Schedule :=
  Schedule.ofList [(0, 0), (4 * 225920 + 8 * 242880, 750), (12 * 282665, 1500), (12 * 375105, 2250),
    (12 * 466468, 2750)]

-- provenance: property (well-formedness of the parameter record)
theorem annual_valid : TaxKernel.Schedule.wf annual = true := by decide

/-- The "parcela a deduzir" columns printed in XI and XII agree with the band schedules (checked at the printed
thresholds; the annual form below uses the published annual parcelas). -/
def parcela (rate lo ded : Int) (x : Int) : Int := rate * x - ded * BP
/-- within one centavo (the printed parcelas are rounded to the centavo) -/
def near (a b : Int) : Bool := (a - b).natAbs < BP.natAbs
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard near (tableXI.ticks 300000) (parcela 1500 0 38144 300000)
#guard near (tableXII.ticks 300000) (parcela 1500 0 39416 300000)
#guard near (tableXII.ticks 500000) (parcela 2750 0 90873 500000)
/-- Lei 11.482/2007 art. 1, parágrafo único: annual IRPF, centavos → ticks.
Receita Federal's published table: "A partir do exercício 2026 (ano-calendário 2025)".
URL: https://www.gov.br/receitafederal/pt-br/assuntos/meu-imposto-de-renda/tabelas/2025
Held official page: exchange/law/BR/br_rfb_2025_rates_adj31.html
SHA-256 d52cfbdf9fdb529b67b466baa121aed8dc2d0b42d460d4a076ae8cbcabca56f5.
Use the published annual parcelas; summing monthly parcelas already rounded to centavos differs.
The 2026 annual parcelas in Y2026/PitLine.lean match that year's separate published table. -/
def annualParcela (x : Int) : Int :=
  if x ≤ 2846720 then 0
  else if x ≤ 3391980 then 750 * x - (4 * 16944 + 8 * 18216) * BP
  else if x ≤ 4501260 then 1500 * x - 467903 * BP -- art. 1: "15,0% R$ 4.679,03", calendar 2025.
  else if x ≤ 5597616 then 2250 * x - 805497 * BP -- art. 1: "22,5% R$ 8.054,97", calendar 2025.
  else 2750 * x - 1085378 * BP -- art. 1: "27,5% R$ 10.853,78", calendar 2025.
-- Published rate-minus-parcela results at illustrative annual taxable bases, in centavos.
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (Rule.mk .halfUp 1).ofTicks (annualParcela 4200000) == 162097
#guard (Rule.mk .halfUp 1).ofTicks (annualParcela 5000000) == 319503
#guard (Rule.mk .halfUp 1).ofTicks (annualParcela 6000000) == 564622
/-- The published parcelas and the band sum differ by less than 7 centavos at sample points. -/
def within (k a b : Int) : Bool := (a - b).natAbs < (k * BP).natAbs
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard [3000000, 4000000, 5000000, 6000000, 10000000, 30000000].all fun x => within 7 (annual.ticks x) (annualParcela x)

/-- Lei 9.250 art. 8 II c 9: "R$ 2.275,08 … por dependente … a partir do ano-calendário de 2015" (centavos). -/
def dependent : Int := 227508
/-- Lei 9.250 art. 10: "desconto simplificado … 20% … limitada a … IX - R$ 16.754,34 … a partir do ano-calendário de 2015". -/
def simplifiedPct : Int := 2000
def simplifiedCap : Int := 1675434
/-- Lei 7.713 art. 6 XV (Lei 11.482 art. 2 wording, as later updated by Lei 9.250 art. 4 VI i): pensions from age 65
"R$ 1.903,98 … por mês, a partir do mês de abril do ano-calendário de 2015" exempt (12 months counted here). -/
def pension65 : Int := 12 * 190398

/-- INSS 2025 employee bands (EC 103/2019 art. 28 as readjusted; centavos, monthly). -/
def inss : Contribution :=
  { name := "INSS", sched := Schedule.ofList [(0, 750), (151800, 900), (279388, 1200), (419083, 1400)],
    ceiling := 815741 }

-- provenance: property (well-formedness of the parameter record)
theorem inss_valid : TaxKernel.Contribution.wf inss = true := by decide

def toReais (cv : Int) : Int := divR .halfUp cv 100

/-- Annual INSS of an employee with `annualWage` reais paid in 12 equal months (centavos, each month rounded half up
to the centavo). -/
def inssAnnual (annualWage : Int) : Int :=
  perPeriod 12 (fun m => (Rule.mk .halfUp 1).ofTicks (inss.ticks m)) (annualWage * 100)

/-- One declaration: taxable income `ti`, INSS paid `prev`, `deps` dependants; the cheaper of the complete
(deductions) and simplified (20 %, capped) forms (art. 10 "poderá optar"). Returns (tax, form) in centavos. -/
def decl (ti prev : Int) (deps : Nat) : Int × Bool :=
  let full := (Rule.mk .halfUp 1).ofTicks (annualParcela (pos (ti - prev - dependent * deps)))
  let simp := (Rule.mk .halfUp 1).ofTicks (annualParcela (pos (ti - min simplifiedCap (divR .down (simplifiedPct * ti) BP))))
  if simp < full then (simp, true) else (full, false)

-- Lei 8.134/1990 art. 6º; RFB IRPF 2026 question 428 (2026-04-23, held official PDF,
-- SHA-256 f3740385c07fa4dc52f8614d009dd5bd038fbeb8bd935f89da4e9bc26ed2a3b0):
-- "está limitado ao valor da receita mensal recebida"; December excess is not carried forward.
-- Lei 7.739/1989 art. 14; the same official PDF question 445: "Podem ser excluídos do valor
-- do aluguel recebido, quando o encargo tenha sido exclusivamente do locador".
-- Annual net receipts of each activity are non-negative before combining with wages; neither
-- activity's expenses reduce unrelated receipts. Both non-indexed rules apply in 2025 and 2026.
-- URL: https://www.gov.br/receitafederal/pt-br/centrais-de-conteudo/publicacoes/perguntas-e-respostas/dirpf/p-r-irpf-2026-v1-00-2026-04-23.pdf
-- Held: global/owners/BR/rfb_irpf_2026_questions.pdf
def taxable (a : Adult) (rentShare : Int) : Int :=
  (a.wages + pos a.selfEmployment + pos rentShare) * 100 + pos (a.pension * 100 - (if a.age ≥ 65 then pension65 else 0))

def out (c : HouseholdLine) : Out :=
  let n := c.nChildren
  let a1 := c.adult1
  let prev1 := inssAnnual a1.wages
  -- 2 Dec 2026: Lei 9.250/1995 art. 8º II e) and art. 11 (Lei 9.532/1997 art. 11): contributions
  -- to private pension entities (PGBL, FAPI) are deducted in the complete declaration up to 12 % of the declarant's
  -- taxable income; the household's pensionContributions are the first adult's, who contributes to the RGPS on wages.
  let pgOf := fun (ti : Int) => if a1.wages > 0 then min (max 0 c.pensionContributions * 100) (ti * 12 / 100) else 0
  match c.adult2? with
  | none =>
    let (t, s) := decl (taxable a1 c.rentalIncome) (prev1 + pgOf (taxable a1 c.rentalIncome)) n
    Out.make c "BR" "BRL" (toReais t) (employeeSocial := toReais prev1)
      (detail := [Out.d "taxableIncome" (toReais (taxable a1 c.rentalIncome)), Out.dStr "form" (if s then "simplificado" else "completo")])
      (unsupported := unsup c)
  | some a2 =>
    let prev2 := inssAnnual a2.wages
    let ti1 := taxable a1 (half1 c.rentalIncome)
    let ti2 := taxable a2 (half2 c.rentalIncome)
    -- children go to the declaration where they save most (each child once: Lei 9.250 art. 35 § 2)
    let optA := (decl ti1 (prev1 + pgOf ti1) n).1 + (decl ti2 prev2 0).1
    let optB := (decl ti1 (prev1 + pgOf ti1) 0).1 + (decl ti2 prev2 n).1
    let t := min optA optB
    Out.make c "BR" "BRL" (toReais t) (employeeSocial := toReais (prev1 + prev2))
      (detail := [Out.d "taxableIncome" (toReais (ti1 + ti2)),
        Out.dStr "dependentsOn" (if optA ≤ optB then "adult1" else "adult2")])
      (unsupported := unsup c)
where
  unsup (c : HouseholdLine) : List String :=
    (if c.interest ≠ 0 then ["interest: taxed exclusively at source (Lei 11.033/2004 art. 1, rate by term) - not modelled, not included"] else []) ++
    (if c.capitalGains ≠ 0 then ["capital gains: taxed separately (ganho de capital) - not modelled"] else []) ++
    (if c.dividends ≠ 0 then ["dividends: exempt in 2025 (Lei 9.249/1995 art. 10) - excluded, not taxed"] else []) ++
    (if (c.adults.map (·.selfEmployment)).any (· ≠ 0) then ["self-employed INSS is outside this PIT/employeeSocial result; self-employment income is taxed in the annual table"] else []) ++
    ["13º salário (exclusive source taxation and separate INSS) not a contract input: wages assumed in 12 equal months",
     "medical, education, alimony, private-pension (PGBL) deductions: no contract input"]

/-- Federal monthly wage withholding: Lei 11.482/2007 art. 1 XI-XII (2025) and
Lei 9.250/1995 art. 4 III i, IV and § 2: "desconto simplificado mensal ... 25% ...
caso seja mais benéfico". The annual art. 10 election remains a separate computation.
RFB official tables/2025 (calendar 2025; page updated 2026-04-27), held
exchange/law/BR/br_rfb_2025_rates_adj31.html,
SHA256 d52cfbdf9fdb529b67b466baa121aed8dc2d0b42d460d4a076ae8cbcabca56f5:
Jan-Apr: "Até R$ 2.259,20"; "7,5% R$ 169,44"; "15,0% R$ 381,44";
"22,5% R$ 662,77"; "27,5% R$ 896,00"; "desconto simplificado: R$ 564,80".
May-Dec: "Até R$ 2.428,80"; "7,5% R$ 182,16"; "15,0% R$ 394,16";
"22,5% R$ 675,49"; "27,5% R$ 908,73"; "desconto simplificado: R$ 607,20".
Common thresholds "R$ 2.826,65", "R$ 3.751,05", "R$ 4.664,68".
"Dedução mensal por dependente: R$ 189,59" (art. 4 III i); INSS (art. 4 IV).
Official monthly and annual schedules are distinct; this function uses monthly parcelas. -/
def monthlyWageParcela (may : Bool) (x : Int) : Int :=
  if x ≤ (if may then 242880 else 225920) then 0
  else if x ≤ 282665 then 750 * x - (if may then 18216 else 16944) * BP
  else if x ≤ 375105 then 1500 * x - (if may then 39416 else 38144) * BP
  else if x ≤ 466468 then 2250 * x - (if may then 67549 else 66277) * BP
  else 2750 * x - (if may then 90873 else 89600) * BP

/-- Lei 9.250 art. 3-A (Lei 15.270/2025), calendar 2026 monthly reduction.
Official URL https://www.gov.br/receitafederal/pt-br/assuntos/meu-imposto-de-renda/tabelas/2026;
held exchange/law/BR/br_rfb_2026_rates_adj3.html,
SHA256 b5131f4bd1b10dd6ae6a8aa96f80f6e319d297c2aa61d6b74b39608a02c77e96.
"até R$ 5.000,00 ... imposto devido seja zero"; "R$ 5.000,01 até R$ 7.350,00:
R$ 978,62 - (0,133145 x rendimentos tributáveis sujeitos à incidência mensal)".
Above the upper limit ordinary monthly tax remains payable. -/
def monthlyWageTax (is2026 may : Bool) (employee : Contribution) (gross : Int) (deps : Nat) : Int :=
  let prev := (Rule.mk .halfUp 1).ofTicks (employee.ticks gross)
  let full := prev + 18959 * Int.ofNat deps
  let discount := max full (if may then 60720 else 56480)
  let ticks := pos (monthlyWageParcela may (pos (gross - discount)))
  let ticks := if !is2026 then ticks
    else if gross ≤ 500000 then 0
    else if gross ≤ 735000 then
      pos (ticks - pos (97862 * BP - divR .halfUp (133145 * gross) 100))
    else ticks
  (Rule.mk .halfUp 1).ofTicks ticks

/-- Explicit wage-only IRRF mode: twelve equal ordinary monthly salaries, each employee's
INSS deducted, dependants assigned once to the higher wage earner. Other income sources and
13th salary are outside this quantity. Federal Brazil; no sub-national rule.
The normal `out` remains the annual adjustment and its art. 10 election. -/
def wageWithholdingOut (is2026 : Bool) (employee : Contribution) (c : HouseholdLine) : Out :=
  let wage1 := pos c.adult1.wages
  let wage2 := match c.adult2? with | some a => pos a.wages | none => 0
  let n1 := if wage1 ≥ wage2 then c.nChildren else 0
  let n2 := if wage2 > wage1 then c.nChildren else 0
  let annualTax := fun w n =>
    let gross := divR .down (w * 100) 12
    if is2026 then 12 * monthlyWageTax true true employee gross n
    else 4 * monthlyWageTax false false employee gross n + 8 * monthlyWageTax false true employee gross n
  let social := fun w => perPeriod 12 (fun m => (Rule.mk .halfUp 1).ofTicks (employee.ticks m)) (w * 100)
  Out.make c "BR" "BRL" (toReais (annualTax wage1 n1 + annualTax wage2 n2))
    (employeeSocial := toReais (social wage1 + social wage2))
    (detail := [Out.dStr "incomeTaxPeriod" "monthly wage withholding summed over 12 months",
      Out.dStr "dependentsOn" (if wage1 ≥ wage2 then "adult1" else "adult2")])
    (unsupported := ["IRRF wage mode: ordinary wages paid in twelve equal months; other income, additional employer payments, 13th salary and other monthly deductions require separate inputs"])

-- Official monthly table on saved wage-only inputs: refs 2401.695 and 29253.703 BRL,
-- checked independently to the cent; whole-reais output is 2402 and 29254.
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard toReais (4 * monthlyWageTax false false inss 446591 0 + 8 * monthlyWageTax false true inss 446591 0) == 2402
#guard monthlyWageTax true true inss 500000 0 == 0
#guard monthlyWageTax true true inss 735001 0 > 0

def country : Country := { code := "BR", name := "Brazil (IRPF + INSS)", currency := "BRL", year := "2025", compute := out, computeWith := fun args c => if args.contains "--irrf-wages" then wageWithholdingOut false inss c else out c }

/-- The schedule used by the kernel theorems (annual table, centavos). -/
def sched : Schedule := annual

-- provenance: property (well-formedness of the parameter record)
theorem sched_valid : TaxKernel.Schedule.wf sched = true := by decide
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)
theorem sched_progressive : sched.progressive = true := by decide

end BrTax
