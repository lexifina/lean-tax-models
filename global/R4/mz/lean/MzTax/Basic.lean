import TaxKernel.World
import TaxKernel.WellFormed

/-!
# Mozambique: IRPS on regular employment income (final monthly withholding), 2025

2025 source: CIRPS as republished by Lei n.º 19/2017, de 28 de Dezembro, Boletim da República I Série n.º 202,
7.º Suplemento, pp. 2602-(139)–(140), effective 1 January 2018. Gazette scan linked by the MIC/DASP legislation index:
https://drive.google.com/file/d/1KdV2JNplok3RGk9oxRmdGPlrp9Vd8nGC/view
(SHA-256 `60fde5492251a59a2a2db099c7fdc167b6d12264cd36ece37042ace22fbb7e63`).
* CIRPS art. 65-A n.º 6: "A retenção na fonte do imposto relativo aos rendimentos de trabalho dependente é
  efectuada a título definitivo." The model sums monthly withholdings on regular pay.
* CIRPS art. 65-A n.º 5: holiday and similar allowances and 13th/14th-month payments are "objecto de retenção na
  fonte autónoma"; they are not separately modelled.
* Art. 65-A n.º 1-2: withholding "nos termos da tabela anexa"; "A retenção do IRPS é igual à soma entre o valor do IRPS
  constante da tabela correspondente ao intervalo em que se enquadram as remunerações mensalmente pagas ... e o
  resultado da aplicação dos coeficientes que lhes correspondam ao valor da diferença entre essas remunerações e o
  valor mínimo do intervalo".
* Anexo (art. 65-A): rows "Até 20.249,99 -"; "De 20.250,00 até 20.749,99: 0,00 - - - - | 0,10"; "20.750: 50,00
  0,00 - - - | 0,10"; "21.000: 75,00 25,00 0,00 - - | 0,10"; "21.250: 100,00 50,00 25,00 0,00 - | 0.10"; "21.750: 150,00
  100,00 75,00 50,00 0,00 | 0,10"; "22.250: 200,00 150,00 125,00 100,00 50,00 | 0,15"; "32.750: 1.775,00 1.725,00
  1.700,00 1.675,00 1.625,00 | 0,20"; "60.750: 7.375,00 7.325,00 7.300,00 7.275,00 7.225,00 | 0,25"; "144.750 até
  diante: 28.375,00 28325,00 28.300,00 27.275,00 28.225,00 | 0,32". Nota: "O sinal (-) significa que não há impostos
  a reter e nem se aplica o coeficiente. O (0,00) significa que apenas se aplica o coeficiente." The five value
  columns are "por número de dependentes"; their headings are blank in the gazette (read as 0, 1, 2, 3, 4 or more).
* Art. 56 n.º 1: "Não é tributado o rendimento colectável anual inferior ou igual 225.000,00 MT"; art. 60 n.º 1:
  deductions from the tax "1.800,00MT por cada sujeito passivo", dependants 600 / 900 / 1.200 / 1.800 MT (these govern
  the annual assessment of other income, which the model does not compute).
Computed in centavos and rounded to whole meticais at the end. Unit: individual (CIRPS art. 18 n.º 2); household
dependants may be declared by either spouse but not on more than one return (CIRPS art. 18 n.º 6, Lei n.º 20/2013;
Autoridade Tributária CIRPS Guide Q. 45 and Q. 55; at most 4 count).
W5 pattern A (2026-11-20): the worker's INSS contribution, 3 % of remuneration (no ceiling), is reported and not
deducted. Rate: the INSS page "Taxa contributiva TCO" (inss.gov.mz, fetched 2026-11-20; official secondary): "A taxa
contributiva descontada ao beneficiário (trabalhador) é de 3% valor, taxa que juntamente com os 4% comparticipados
pela entidade empregador perfazem 7% do valor que é descontado e canalizado mensalmente ao INSS". The Regulamento da
Segurança Social Obrigatória (Decreto 51/2017, republished by Decreto 56/2024 de 30 de Julho, BR I Série n.º 147,
INSS copy; `mz/law/w5/`) art. 14 (1): "As contribuições são calculadas pela aplicação da taxa sobre as remunerações
consideradas como base de incidência"; art. 15: the rate is fixed and revised "por diploma conjunto dos Ministros"
(that diploma was not reached). Not deducted from the IRPS base: the AT's "As 100 questões mais frequentes sobre o
CIRPS" (2015, in `mz/law/`), q. 25: "Aos rendimentos do trabalho dependente, não há dedução a fazer, nos termos do
artigo 29, ou seja, o rendimento bruto é igual ao colectável" (official secondary; art. 29 itself in the Lei 33/2007
text not reached). `"w5Contrib": false` restores the pre-W5 model.
-/

namespace MzTax
open TaxKernel

/-- One row: lower limit (MT), values by number of dependants 0..4 (`none` = "-"), coefficient in bp. -/
structure Row where
  lo : Int
  vals : List (Option Int)
  coef : Int

/-- Anexo of art. 65-A, values in centavos. -/
def table : List Row :=
  [ ⟨2025000, [some 0, none, none, none, none], 1000⟩,
    ⟨2075000, [some 5000, some 0, none, none, none], 1000⟩,
    ⟨2100000, [some 7500, some 2500, some 0, none, none], 1000⟩,
    ⟨2125000, [some 10000, some 5000, some 2500, some 0, none], 1000⟩,
    ⟨2175000, [some 15000, some 10000, some 7500, some 5000, some 0], 1000⟩,
    ⟨2225000, [some 20000, some 15000, some 12500, some 10000, some 5000], 1500⟩,
    ⟨3275000, [some 177500, some 172500, some 170000, some 167500, some 162500], 2000⟩,
    ⟨6075000, [some 737500, some 732500, some 730000, some 727500, some 722500], 2500⟩,
    ⟨14475000, [some 2837500, some 2832500, some 2830000, some 2727500, some 2822500], 3200⟩ ]

/-- The row whose interval holds `m` (centavos): the last row with `lo ≤ m`. -/
def rowFor (m : Int) : Option Row := (table.filter fun r => r.lo ≤ m).getLast?

/-- Monthly withholding in centavos for remuneration `m` (centavos) and `d` dependants. -/
def monthlyCents (m : Int) (d : Nat) : Int :=
  match rowFor m with
  | none => 0
  | some r =>
    match r.vals.getD (min d 4) none with
    | none => 0
    | some v => v + divR .down (r.coef * (m - r.lo)) BP

def monthly (meticais : Int) (d : Nat) : Int := divR .halfUp (monthlyCents (100 * meticais) d) 100

/- Each printed value equals the row above continued by its coefficient (the table is continuous), except dependants
   column 3 of the last row: 7.275,00 + 0,25 x 84.000 = 28.275,00, printed 27.275,00 (FINDINGS F1). -/
def contAt (i : Nat) (d : Nat) : Option Int :=
  match table[i]?, table[i+1]? with
  | some a, some b =>
    match a.vals.getD d none, b.vals.getD d none with
    | some va, some vb => some (va + divR .down (a.coef * (b.lo - a.lo)) BP - vb)
    | _, _ => none
  | _, _ => none
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (List.range 4).all fun i => (List.range 5).all fun d => contAt (i + 4) d = some 0 ∨ contAt (i + 4) d = none ∨ (i + 4 = 7 ∧ d = 3)
#guard contAt 7 3 = some 100000
/- So a worker with three dependants pays 1.000 MT a month LESS at 144.750,00 than at 144.749,99. -/
#guard monthly 144749 3 - monthly 144750 3 = 1000

/-- W5 pattern A: INSS worker 3 % of remuneration (INSS page), no ceiling; meticais, rounded down. -/
def inssWorkerBp : Int := 300
def inssWorker (w : Int) : Int := divR .down (pos w * inssWorkerBp) BP
/- The INSS page: 3 % (worker) + 4 % (employer) = 7 %. -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard inssWorkerBp + 400 = 700 ∧ inssWorker 600000 = 18000

/-- CIRPS (Lei 33/2007 as republished by Lei 19/2017, Boletim da República I Série n.º 202, 28.12.2017, pp. 2602-(136)
to (138), official scan read by OCR) art. 54 n.º 1-2: annual taxable income up to 42 000 MT 10 %; 42 001 to 168 000
15 % less 2 100; 168 001 to 504 000 20 % less 10 500; 504 001 to 1 512 000 25 % less 35 700; above 1 512 000 32 % less
141 540 (the printed "parcela a abater" fixes each marginal rate). -/
def scale54 (x : Int) : Int :=
  let x := pos x
  if x ≤ 42000 then x * 10 / 100
  else if x ≤ 168000 then x * 15 / 100 - 2100
  else if x ≤ 504000 then x * 20 / 100 - 10500
  else if x ≤ 1512000 then x * 25 / 100 - 35700
  else x * 32 / 100 - 141540
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard scale54 42000 = 4200 ∧ scale54 168000 = 23100 ∧ scale54 504000 = 90300 ∧ scale54 1512000 = 342300

/-- art. 60 n.º 1 b): 600 MT with one dependant, 900 with two, 1 200 with three, 1 800 with four or more. -/
def depCredit (n : Nat) : Int := if n == 0 then 0 else if n == 1 then 600 else if n == 2 then 900 else if n == 3 then 1200 else 1800

/-- art. 56 n.º 1: « Não é tributado o rendimento colectável anual inferior ou igual a 225.000,00MT, ficando o
excedente sujeito a imposto »; art. 60 n.º 1 a): 1 800 MT off the tax for each taxpayer. -/
def annualTax (base : Int) (deps : Nat) : Int :=
  if base ≤ 225000 then 0 else pos (scale54 (base - 225000) - 1800 - depCredit deps)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard annualTax 1000000 0 = 156250 ∧ annualTax 1822500 0 = 367860 ∧ annualTax 225000 0 = 0

/-- Dependant IRPS reduction for adult `a` at index `i` claiming `d` dependants.
    CIRPS (Lei n.º 33/2007, amended by Lei n.º 20/2013) art. 18 n.º 2 and n.º 6: individual
    taxation; no dependant may appear on more than one return. Either spouse may declare the
    dependants by agreement (Autoridade Tributária CIRPS Guide, Q. 45 and Q. 55). -/
def depSaving (a : Adult) (i : Nat) (rent : Int) (d : Nat) : Int :=
  if d == 0 then 0
  else if a.wages > 0 then
    let m := divR .down a.wages 12
    12 * (monthly m 0 - monthly m d)
  else
    let base := pos a.selfEmployment + (if i == 0 then rent else 0)
    annualTax base 0 - annualTax base d

/-- Index of the single adult claiming household dependants when no explicit choice is
    supplied in the input (CIRPS art. 18 n.º 6; AT CIRPS Guide Q. 45, Q. 55).
    Selects the adult with the largest dependant tax reduction, breaking ties by higher
    wages, then higher self-employment income, then lowest adult index. -/
def depClaimantIdx (c : HouseholdLine) : Nat :=
  let r := c.rentalIncome
  let rent := if r ≤ 0 then r else if c.year ≥ 2026 then r else r - r * 30 / 100
  let indexed := c.adults.zip (List.range c.adults.length)
  let better (a b : Adult × Nat) : Bool :=
    let sa := depSaving a.1 a.2 rent c.nChildren
    let sb := depSaving b.1 b.2 rent c.nChildren
    if sa ≠ sb then sa > sb
    else if a.1.wages ≠ b.1.wages then a.1.wages > b.1.wages
    else if a.1.selfEmployment ≠ b.1.selfEmployment then a.1.selfEmployment > b.1.selfEmployment
    else a.2 < b.2
  match indexed with
  | [] => 0
  | x :: xs => (xs.foldl (fun best cur => if better cur best then cur else best) x).2

/-- The annual assessment of the income that is not wages (wages bear the final monthly withholding of art. 65-A):
each adult's net business or professional profit (second category, `selfEmployment`), and for the first adult the
property income (art. 48: gross rents less maintenance, presumed at 30 % up to 2025; from 1.1.2026, Lei 11/2025 art. 1,
only documented costs up to 30 %, none being an input), on the art. 54 scale after the art. 56 minimum and the art. 60
credits (dependants' credit only for the dependant claimant adult without wages, whose table already carries it).
Art. 57 final rates on the gross amount: n.º 3 a) term-deposit interest 10 %; n.º 2 a) income of shares 20 %;
n.º 3 b) 10 % for securities listed on the Bolsa de Valores de Moçambique (`dividendsListed` true). -/
def otherTaxAt (c : HouseholdLine) (depIdx : Nat) : Int :=
  let r := c.rentalIncome
  let rent := if r ≤ 0 then r else if c.year ≥ 2026 then r else r - r * 30 / 100
  let annual := sumInts ((c.adults.zip (List.range c.adults.length)).map fun (a, i) =>
    annualTax (pos a.selfEmployment + (if i == 0 then rent else 0)) (if i == depIdx && a.wages ≤ 0 then c.nChildren else 0))
  annual + pos c.interest * 10 / 100 + pos c.dividends * (if (c.bool? "dividendsListed").getD false then 10 else 20) / 100

def otherTax (c : HouseholdLine) : Int := otherTaxAt c (depClaimantIdx c)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard otherTax { id := "m", year := 2025, rentalIncome := 4374000 } = 764436
#guard otherTax { id := "m", year := 2026, rentalIncome := 437400 } = 30180

def out (c : HouseholdLine) : Out :=
  let w5 := (c.bool? "w5Contrib").getD true
  let es := if w5 then sumInts (c.adults.map fun a => inssWorker a.wages) else 0
  let depIdx := depClaimantIdx c
  let rows := (c.adults.zip (List.range c.adults.length)).map fun (a, i) =>
    let d : Nat := if i == depIdx then c.nChildren else 0
    12 * monthly (divR .down a.wages 12) d
  let it := sumInts rows + otherTaxAt c depIdx
  Out.make c "MZ" "MZN" it (employeeSocial := es)
    (detail := [Out.d "taxBeforeCredits" it, Out.dStr "note" "CIRPS art. 65-A n.º 6 and annex (Lei 19/2017 republication), final withholding on regular wages, 12 equal months"])
    (unsupported := (if c.interest ≠ 0 ∨ c.dividends ≠ 0 ∨ c.rentalIncome ≠ 0 then ["capital and property income: interest taken as term-deposit interest 10 % (art. 57 n.º 3 a)), dividends 20 % (art. 57 n.º 2 a); 10 % with dividendsListed, n.º 3 b)), rent on the art. 54 scale after art. 48, the 225 000 MT minimum (art. 56) and the 1 800 MT credit (art. 60)"] else []) ++
      (if c.capitalGains ≠ 0 then ["capital gains (mais-valias): not modelled"] else []) ++
      (if (c.adults.any fun a => a.selfEmployment ≠ 0) then ["self-employment: taken as the net second-category profit of organised accounts, art. 54 scale after the art. 56 minimum and the art. 60 credit, separately from the final wage withholding; ISPC and the simplified regime not read"] else []) ++
      (if (c.adults.any fun a => a.pension ≠ 0) then ["pensions: not modelled"] else []) ++
      ["CIRPS art. 65-A n.º 5: separate withholding on holiday and similar allowances and 13th/14th-month pay not modelled", if w5 then "INSS worker 3 % from the INSS page (official secondary; the joint ministerial diploma fixing it not reached), reported, not deducted (AT FAQ q. 25)" else "INSS employee contributions not reached"])

-- Dependant allocation symmetry across adult orderings (CIRPS art. 18 n.º 6).
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (out { id := "qa", year := 2025, married := true, children := [{ age := 10 }], adults := [{ age := 45, wages := 400000 }, { age := 45, wages := 0 }] }).incomeTax == 22104
#guard (out { id := "qa", year := 2025, married := true, children := [{ age := 10 }], adults := [{ age := 45, wages := 0 }, { age := 45, wages := 400000 }] }).incomeTax == 22104
#guard (out { id := "qa", year := 2025, married := true, children := [{ age := 10 }, { age := 8 }], adults := [{ age := 45, wages := 400000 }, { age := 45, wages := 200000 }] }).incomeTax == (out { id := "qa", year := 2025, married := true, children := [{ age := 10 }, { age := 8 }], adults := [{ age := 45, wages := 200000 }, { age := 45, wages := 400000 }] }).incomeTax
#guard (out { id := "qa", year := 2025, married := true, children := [{ age := 10 }], adults := [{ age := 45, selfEmployment := 400000 }, { age := 45 }] }).incomeTax == (out { id := "qa", year := 2025, married := true, children := [{ age := 10 }], adults := [{ age := 45 }, { age := 45, selfEmployment := 400000 }] }).incomeTax

def country : Country := { code := "MZ", name := "Mozambique (IRPS on wages, 2025)", currency := "MZN", year := "2025", compute := out }

def sched : Schedule := Schedule.ofList [(0, 0), (20250, 1000), (22250, 1500), (32750, 2000), (60750, 2500), (144750, 3200)]

-- provenance: property (well-formedness of the parameter record)
theorem sched_valid : TaxKernel.Schedule.wf sched = true := by decide
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)
theorem sched_progressive : sched.progressive = true := by decide
/- Column 0 of the table equals this marginal schedule (in meticais) at every row limit. -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard table.all fun r => match r.vals.head? with
  | some (some v) => sched.ticks (r.lo / 100) = v / 100 * BP
  | _ => true

end MzTax
