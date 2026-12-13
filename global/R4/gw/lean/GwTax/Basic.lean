import TaxKernel.World
import TaxKernel.Tariff
import TaxKernel.WellFormed

/-!
# Guinea-Bissau: Imposto Profissional (IP), 2025

Employee table: CIP art. 27(1), replaced by Lei n.º 1/2022 art. 12, effective 1 January 2022
(art. 65), published in Boletim Oficial n.º 5, supplement, 1 February 2022, p. 5.
Official source: https://alfandegas.mef.gw/wp-content/uploads/2025/03/Lei-no-1-OGE-2022.pdf
The DGCI DIPA 1.0 workbook, approved 25 April 2025 and modified 29 April 2025, reproduces the monthly
employee table and cites that amendment. Provenance, original quotations and condition matrix:
`global/owners/GW/PIT_AMENDMENT.md`. Other CIP provisions use the DGCI consolidation through
31 January 2021 plus LGT 2022 (https://kontaktu.mef.gw/legislation).
The separate 2026 plan explicitly carries this calculation with 2026 law unverified; no budget draft is activated.
Self-employment is unchanged: the 2022 Gazette and the 2025 DIPA worksheet disagree on its rates;
the later amendment/correction chain has not been established.

* art. 1 (Lei 9/2013 art. 19): the IP "incide sobre os rendimentos do trabalho, em dinheiro ou espécie" (dependent work,
  services, liberal professions). art. 2 (Lei 9/2013): not income: c) "As pensões de reforma e aposentação de valor igual
  ou inferior a 200.000 Fcfa mensais".
* art. 18(1): employers deduct from every payment "o imposto profissional correspondente às mesmas remunerações,
  calculado pela aplicação à respectiva importância das taxas previstas no artigo 27º".
* art. 27(1) (Lei 1/2022 art. 12), employees, monthly column (annual = 12x): 0-41.667 1 % (parcela 0); 41.668-83.333
  6 % (2.083); 83.334-208.333 8 % (3.750); 208.334-300.000 10 % (7.917); 300.001-400.500 12 % (13.917);
  400.501-750.000 14 % (21.927); 750.001-1.100.000 16 % (36.927); 1.100.001-1.500.000 18 % (58.927); superior a
  1.500.000 20 % (88.927). Annual parcelas printed: 0; 24.996; 45.000; 95.004; 167.004; 263.124; 443.124; 707.124;
  1.067.124.
* art. 27(2) (Lei 8/2020 art. 17, Lei 1/2021 art. 17), self-employed and author's rights, annual column:
  0-2.199.996 10 %; 2.199.997-9.999.996 20 % (parcela 220.000); superior a 9.999.996 25 % (720.000).
* art. 27(3): "As percentagens indicadas na coluna B ... representam taxas marginais, sendo cada uma delas válida dentro
  dos limites do correspondente escalão ... As importâncias da coluna C são valores a abater ao resultado obtido da
  aplicação da taxa sobre o valor do rendimento auferido". art. 28 (1983): "As taxas ... aplicam-se apenas ao rendimento
  que excede o escalão máximo tributado pela taxa anterior."

The 2022 employee table replaces the earlier upper-band deductions. The printed monthly table is applied
as rate on the whole monthly payment less its parcela; `ipMarginalMonth` remains a separate diagnostic.

Household mapping: `wages` = gross annual pay, paid in 12 equal monthly payments (the last takes the remainder);
`pension` = annual retirement/old-age pension, paid in 12 equal monthly payments, with CIP art. 27(1) applied to the
monthly excess above 200.000 FCFA per CIP art. 2(c) (Lei n.º 9/2013 art. 19) as administered by DGCI DECIRF 4.0
(Instrução de Serviço Nº 11/DGCI/2022, p. 17 / PDF p. 18, and official DECIRF 4.0 workbook); `selfEmployment` =
annual taxable income of art. 13 under the art. 27(2) annual column. Rounding: not
printed; whole francs down. Unsupported: INSS contributions, the Imposto de Democracia (Lei 1/2021 art. 14, text not
reached), the Imposto Complementar (CIP art. 10 refers to it; code not reached), capital and property income taxes.
-/

namespace GwTax
open TaxKernel

/-- CIP art. 27(1) (Lei 1/2022 art. 12): monthly column; rate (bp) on the whole income less the printed monthly parcela. -/
def ipRows : List SubRow :=
  [⟨0, 100, 0⟩, ⟨41668, 600, 2083⟩, ⟨83334, 800, 3750⟩, ⟨208334, 1000, 7917⟩, ⟨300001, 1200, 13917⟩,
   ⟨400501, 1400, 21927⟩, ⟨750001, 1600, 36927⟩, ⟨1100001, 1800, 58927⟩, ⟨1500001, 2000, 88927⟩]

/-- Printed annual parcelas of art. 27(1) (column "Parcela a abater (XOF) Anual (P.A.A)"). -/
def ipAnnualParcelas : List Int := [0, 24996, 45000, 95004, 167004, 263124, 443124, 707124, 1067124]

/-- art. 27(3) first sentence / art. 28: the same rates read as marginal rates on the bands of column A. -/
def ipMarginal : Schedule := Schedule.ofList
  [(0, 100), (41667, 600), (83333, 800), (208333, 1000), (300000, 1200), (400500, 1400), (750000, 1600),
   (1100000, 1800), (1500000, 2000)]

-- provenance: property (well-formedness of the parameter record)
theorem ipMarginal_valid : TaxKernel.Schedule.wf ipMarginal = true := by decide

/-- Monthly IP on a monthly payment `m` (printed table; whole francs down; never below 0). -/
def ipMonth (m : Int) : Int := if m ≤ 0 then 0 else max 0 ((Rule.downTo 1).ofTicks (subTicks ipRows m))
def ipMarginalMonth (m : Int) : Int := if m ≤ 0 then 0 else ipMarginal.tax (Rule.downTo 1) m

/-- Twelve equal monthly payments, the last with the remainder. -/
def twelve (f : Int → Int) (annual : Int) : Int :=
  let q := pos annual / 12
  11 * f q + f (pos annual - 11 * q)

def wageTax (w : Int) : Int := twelve ipMonth w

/-- CIP art. 2(c) (Lei n.º 9/2013 art. 19), as administered by DGCI DECIRF 4.0 Instruções de Preenchimento
(Instrução de Serviço Nº 11/DGCI/2022, effective 1 June 2022, PDF p. 18 / printed p. 17,
https://kontaktu.mef.gw/api/public_files/2A2kxYIBVxKCKoELfd3W.pdf):
«(Os Impostos Profissional, para Democracia e de Selos sobre as pensões de reforma ou aposentação incide apenas
sobre a parcela excedente a 200.000 FCFA mensais. Portanto, até 200.000 é isento).»
Official DECIRF 4.0 workbook (`dgci_dcirf40.xlsm`, sheet `Legislação e Tabelas` and `Anexo A!F28`,
https://kontaktu.mef.gw/api/download/5A17sIIBVxKCKoELMMN-):
«Aplicar a tabela mensal sobre o valor que exceder este montante (art. 2º do CIP, redação atribuída pelo
artigo 19º da Lei nº09/2013).» -/
def pensionLimitMonthly : Int := 200000
def pensionTax (p : Int) : Int := twelve (fun m => ipMonth (pos (m - pensionLimitMonthly))) p

/-- CIP art. 27(2): self-employed and author's rights, annual column. -/
def selfRows : List SubRow := [⟨0, 1000, 0⟩, ⟨2199997, 2000, 220000⟩, ⟨9999997, 2500, 720000⟩]
def selfSchedule : Schedule := Schedule.ofList [(0, 1000), (2199996, 2000), (9999996, 2500)]

-- provenance: property (well-formedness of the parameter record)
theorem selfSchedule_valid : TaxKernel.Schedule.wf selfSchedule = true := by decide
def selfTax (x : Int) : Int := if x ≤ 0 then 0 else max 0 ((Rule.downTo 1).ofTicks (subTicks selfRows x))

-- Internal consistency of the enacted employee table; these are not independent referee expectations.
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard subAgrees ipRows ipMarginal [1, 41667, 41668, 83333, 83334, 208333, 208334, 300000, 300001,
  400500, 400501, 750000, 750001, 1100000, 1100001, 1500000, 1500001, 2000000] (tol := BP)
#guard ipMonth 400500 = 34143 ∧ ipMonth 400501 = 34143
#guard ((ipRows.map (fun r => 12 * r.subtract)).zip ipAnnualParcelas).all (fun (a, b) => a == b)
-- 1 % from the first franc: no exempt band.
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ipMonth 41667 = 416 ∧ ipMonth 1 = 0 ∧ ipMonth 100 = 1
-- art. 27(2): the self-employed table is continuous (agrees with its bands within one franc).
#guard subAgrees selfRows selfSchedule [1, 2199996, 2199997, 9999996, 9999997, 20000000] (tol := BP)
#guard selfTax 2199996 = 219999 ∧ selfTax 9999996 = 1779999
-- art. 2(c) (DGCI DECIRF 4.0): monthly excess above 200.000 FCFA taxed under art. 27(1);
-- official DECIRF 4.0 worked examples (p. 17 / PDF p. 18): 300.000/mo -> 4.250/mo, 450.000/mo -> 17.083/mo.
-- provenance: official-example (cited, unverified)
#guard pensionTax 2400000 = 0 ∧ pensionTax 2400012 = 0 ∧ pensionTax 2401200 = 12
#guard pensionTax 3600000 = 12 * 4250 ∧ pensionTax 5400000 = 12 * 17083

def out (c : HouseholdLine) : Out :=
  let w := sumInts (c.adults.map fun a => wageTax a.wages)
  let p := sumInts (c.adults.map fun a => pensionTax a.pension)
  let s := sumInts (c.adults.map fun a => selfTax a.selfEmployment)
  let wMarg := sumInts (c.adults.map fun a => twelve ipMarginalMonth a.wages)
  /- Regulamento do regime geral de segurança social (Decreto-Lei n.º 5/86) art. 84 n.º 1, as read by the owner on the
  held copy: « A taxa contributiva do regime é de 22%, correspondendo 14% à entidade empregadora e 8% ao trabalhador »;
  the official INSS Declaração de Remunerações of 2025 prints « 8%- Trabalhador », « 14% Patronato ». The worker's 8 %
  of the wages is booked (no ceiling in the regulation); it is not deducted from the wage tax here (not read). -/
  let inssWorker := sumInts (c.adults.map fun a => pos a.wages * 8 / 100)
  /- Código do Imposto de Capitais (Decreto n.º 8/84; Ministry of Finance consolidated text "Atualizado até 31-12-2020 e
  LGT de 2022", kontaktu.mef.gw/legislation) art. 1 (c): « Dividendos atribuídos aos sócios ou repatriação de lucros »;
  art. 22 n.º 1, last item: « 15% para os demais casos previstos no artigo 1º do presente código »; art. 18: withheld
  « no acto do pagamento ou crédito em conta ». `dividends` is read as dividends of Guinea-Bissau companies paid to the
  household; the three interest rates of art. 22 depend on the instrument and its maturity and stay unmodelled. -/
  let capDiv := pos c.dividends * 15 / 100
  Out.make c "GW" "XOF" (w + p + s + capDiv)
    (employeeSocial := inssWorker)
    (detail := [Out.d "impostoCapitaisDividendos" capDiv, Out.d "ipTrabalhoContaOutrem" w, Out.d "ipPensoes" p, Out.d "ipContaPropria" s,
      Out.d "ipMarginalReadingWages" wMarg,
      Out.dStr "note" "CIP (Decreto 23/83) arts. 1, 2(c), 18, 27, 28; employee table art. 27(1) as replaced by Lei 1/2022 art. 12, corroborated by DGCI DIPA 1.0 (2025); printed monthly rate x income - parcela"])
    (unsupported := ["INSS employee contribution: 8 % of the wages (Decreto-Lei 5/86 regulation art. 84 n.º 1; INSS 2025 remuneration return); exceptions, monthly rounding and the 2026 amendment chain not read; not deducted from the wage tax",
      "Imposto de Democracia (Lei 1/2021 art. 14, levied with the IP): text not reached",
      "Imposto Complementar (CIP art. 10): code not reached",
      "CIP employee table: Lei 1/2022 art. 12 read and corroborated by 2025 DGCI form; complete later amendment chain not read. Self-employment rates: 2022 statute and 2025 DIPA worksheet disagree; existing computation retained pending reconciliation"] ++
      (if c.interest ≠ 0 then ["interest (Imposto de Capitais art. 22: 15 %, 10 % or 5 % by instrument and maturity): not modelled"] else []) ++
      (if c.dividends ≠ 0 then ["dividends: Imposto de Capitais 15 % withheld (arts. 1 (c), 18, 22 n.º 1); exemptions of arts. 4-6 and amendments after the 2022 consolidated text not read"] else []) ++
      (if c.rentalIncome ≠ 0 then ["rental income (Contribuição Predial Urbana): not modelled"] else []) ++
      (if c.capitalGains ≠ 0 then ["capital gains: not modelled"] else []))

def country : Country := { code := "GW", name := "Guinea-Bissau", currency := "XOF", year := "2025", compute := out }
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)

theorem marginal_progressive : ipMarginal.progressive = true := by decide
theorem self_progressive : selfSchedule.progressive = true := by decide

end GwTax
