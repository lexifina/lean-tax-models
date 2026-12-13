import TlTax.Basic
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Timor-Leste: 2026 individual income tax, social security, and Bolsa da Mãe cash child transfer

2026 wage income tax, other-income tax, rental withholding tax, and employee social security
contributions are unchanged from 2025 (`TlTax.out`):
* Lei n.º 8/2008, de 30 de junho (Lei Tributária), republished by Lei n.º 5/2019, de 27 de agosto
  (not amended for 2026).
* OGE 2026 (Lei n.º 8/2025), art. 3.º n.º 5 (INSS contribution rate 10 %: employer 6 %, employee 4 %).

## Bolsa da Mãe conditional cash child transfer (tax year 2026)

Official sources (Jornal da República, `mj.gov.tl/jornal`):
1. Decreto-Lei n.º 18/2012, de 4 de abril (Série I, N.º 13, 2012;
   URL `https://www.mj.gov.tl/jornal/public/docs/2012/serie_1/serie1_no13.pdf`,
   SHA256 `6951ad77cd45d7e0e08183f5161e3f3d1b7cc215f47213a15fc86354b9a81046`):
   - Art. 1.º: "destinado a agregados familiares, em situação de vulnerabilidade económica e social, com crianças a cargo."
   - Art. 7.º: applicant must be Timorese citizen, aged >= 17 ("Ter idade igual ou superior a 17 anos"),
     resident in Timor-Leste for at least 1 year, assume parental responsibility, and sign the written
     Acordo (Arts. 24.º-25.º: school attendance and primary health care).
   - Art. 8.º n.º 2: "excluindo-se previamente os agregados cujo rendimento per capita se situe acima do
     limiar oficial de pobreza."
2. Decreto-Lei n.º 1/2024, de 3 de janeiro (Série I, N.º 1, 2024;
   URL `https://www.mj.gov.tl/jornal/public/docs/2024/serie_1/SERIE_I_NO_1.pdf`,
   SHA256 `03df1b2e5ef913a4898770eaae652115953db045a365d276a6723564e1945b41`):
   - Amends DL 18/2012 art. 10.º n.º 2 (preserved in force in 2026 by DL 23/2026):
     "As crianças portadoras de deficiência que frequentam a escola, têm direito aos valores referidos no n.º 1 acresidos de US$ 5."
3. Diploma Ministerial n.º 27/2012, de 19 de setembro (Série I, N.º 32, 2012;
   URL `https://www.mj.gov.tl/jornal/public/docs/2012/serie_1/serie1_no32.pdf`,
   SHA256 `b5d021cbb476c920cd5ec5aaa1d74e36b2db02f3e2d4997aa654c33f8c6ef630`),
   as amended and republished by Diploma Ministerial n.º 24/2024, de 30 de abril (Série I, N.º 18, 2024;
   URL `https://www.mj.gov.tl/jornal/public/docs/2024/serie_1/SERIE_I_NO_18.pdf`,
   SHA256 `314e8e7cba4839cc6dd57b1f7eaf1b80d7353d7a36f98e5e5978e203e55c9ef4`):
   - Art. 1.º n.º 1: "os agregados familiares que vivem acima do limiar oficial da pobreza são aqueles que
     apresentam um rendimento per capita superior a $ 1,90 USD (um dólar norte-americano e noventa centavos) diários."
   - Art. 2.º (vulnerability scale): top eligible annual per-capita bracket is
     "Rendimento anual per capita de $ 456 USD a $ 693,50 USD" ($1.90 * 365 = $693.50/year per capita).
   - Art. 3.º n.º 4: "No máximo, três são as crianças e/ou jovens contemplados em cada agregado familiar que
     tiver seu requerimento deferido, com preferência para aqueles para os quais são atribuídos os mais altos
     valores componentes do subsídio."
   - Art. 4.º n.º 1: "O pagamento do subsídio é feito através de transferência bancária para a conta indicada
     pelo(a) requerente, com periodicidade de doze meses, sempre no mês de junho de cada ano."
4. Lei n.º 4/2026, de 1 de abril (Lei de Bases da Educação Pré-Escolar, dos Ensinos Básico e Secundário;
   Série I, N.º 13, 2026;
   URL `https://www.mj.gov.tl/jornal/public/docs/2026/serie_1/SERIE_I_NO_13.pdf`,
   SHA256 `a595567bb15d081799ecc0e16c531bdcaff624a0d0fe7756333ed279e3f4bf0e`):
   - Art. 10.º n.º 1: pre-primary education ages 3-5 ("entre os três anos e a idade de ingresso no ensino básico").
   - Arts. 13.º n.º 1-2, 15.º n.º 1: basic education ages 6-14 (1st cycle 4 yrs: ages 6-9; 2nd cycle 2 yrs: ages 10-11;
     3rd cycle 3 yrs: ages 12-14).
   - Arts. 16.º n.º 1, 18.º n.º 1: secondary education 3 years (ages 15-17).
5. Decreto-Lei n.º 23/2026, de 12 de agosto (Terceira alteração ao DL 18/2012; Série I, N.º 32, 2026;
   URL `https://www.mj.gov.tl/jornal/public/docs/2026/serie_1/SERIE_I_NO_32.pdf`,
   SHA256 `187e6e7533d5dd286d18f4dcc54a388ae4b029bea63a2ce98a85f9e9fc75cba8`; in force 13 August 2026):
   - Amends DL 18/2012 art. 10.º n.º 1:
     - a) "US$ 7 para cada criança que frequente a educação pré-escolar;" (ages 3-5, US$ 84/year)
     - b) "US$ 8 para cada criança que frequente o 1.º ou o 2.º ciclo do ensino básico;" (ages 6-11, US$ 96/year)
     - c) "US$ 9 para cada criança que frequente o 3.º ciclo do ensino básico;" (ages 12-14, US$ 108/year)
     - d) "US$ 10 para cada criança que frequente o ensino secundário geral ou ensino técnico-vocacional." (ages 15-17, US$ 120/year)
   - Preserves art. 10.º n.º 2 (+ US$ 5/month = + US$ 60/year for disabled children attending school).

Conditions tracking (DL 18/2012, DM 27/2012 as republished by DM 24/2024, DL 1/2024, Lei 4/2026, DL 23/2026):
- Modelled: household per-capita income <= US$ 1.90/day (US$ 693.50/year); at least one resident adult aged >= 17;
  dependent children mapped by statutory school-age bracket (3-5, 6-11, 12-14, 15-17); 3-child household cap
  selecting the highest component amounts; 12-month annualised benefit.
- Input flag: child disability (`children[i].disabled`, default `false`) for the US$ 5/month art. 10.º n.º 2 supplement;
  adult residence (`adults[i].resident`, `adults[i].taxResident`, default `true`).
- Not modelled: Timorese citizenship, >= 1 year prior residence duration, school-attendance and health-check
  conditionality compliance (assumed met for school-age children), administrative vulnerability-index ranking
  and budget-quota selection among households below the poverty threshold, and the regional BdMK SANUTRIO pilot
  (DL 29/2025, DM 28/2026 art. 2.º n.º 2: Covalima, Ermera, RAEOA only).
-/

namespace TlGlobal.Y2026
open TaxKernel

/-- Total annual positive household income used for the official poverty threshold test. -/
def householdIncome (c : HouseholdLine) : Int :=
  sumInts (c.adults.map fun a => pos a.wages + pos a.selfEmployment + pos a.pension) +
    pos c.interest + pos c.dividends + pos c.capitalGains + pos c.rentalIncome

/-- Optional per-child disability flag (`children[i].disabled`, default `false`). -/
def childDisabled (c : HouseholdLine) (idx : Nat) : Bool :=
  boolField ((TaxKernel.K.«children».arr c.raw)[idx]?.getD Lean.Json.null) "disabled" false

/-- DL 18/2012 art. 10.º n.º 1 (as amended by DL 23/2026) and n.º 2 (as amended by DL 1/2024),
    with school-age brackets from Lei n.º 4/2026 arts. 10.º, 13.º, 15.º, 16.º, 18.º.
    Returns the monthly benefit in whole US dollars for one child. -/
def childMonthlyBolsa2026 (age : Nat) (disabled : Bool) : Int :=
  let base : Int :=
    if 3 <= age && age <= 5 then 7
    else if 6 <= age && age <= 11 then 8
    else if 12 <= age && age <= 14 then 9
    else if 15 <= age && age <= 17 then 10
    else 0
  if base > 0 && disabled then base + 5 else base

private def insertDesc (x : Int) : List Int → List Int
  | [] => [x]
  | y :: ys => if x >= y then x :: y :: ys else y :: insertDesc x ys

private def sortDesc : List Int → List Int
  | [] => []
  | x :: xs => insertDesc x (sortDesc xs)

/-- Annual Bolsa da Mãe benefit (USD) for tax year 2026.
    Poverty threshold: US$ 1.90/day = US$ 693.50/year per capita (`2 * income <= 1387 * members`,
    DM 27/2012 arts. 1.º n.º 1 and 2.º as republished by DM 24/2024).
    Cap: at most 3 children per household, preferring highest component amounts (DM 27/2012 art. 3.º n.º 4). -/
def bolsaDaMae2026 (c : HouseholdLine) : Int :=
  let hasEligibleAdult :=
    c.adults.zipIdx.any fun (a, i) => a.age >= 17 && TlTax.isTaxResident c i
  let members : Int := c.adults.length + c.children.length
  if c.children.isEmpty || !hasEligibleAdult || members <= 0 then
    0
  else if householdIncome c * 2 > 1387 * members then
    0
  else
    let monthlyEligible :=
      (c.children.zipIdx.map fun (ch, idx) =>
        childMonthlyBolsa2026 ch.age (childDisabled c idx)).filter (· > 0)
    let topThreeMonthly := (sortDesc monthlyEligible).take 3
    12 * sumInts topThreeMonthly

/-- 2026 PIT + social security + Bolsa da Mãe output. -/
def out2026 (c : HouseholdLine) : Out :=
  let o := TlTax.out c
  let bdm := bolsaDaMae2026 c
  { o with
    benefits := o.benefits + bdm,
    detail := o.detail ++ [Out.d "bolsaDaMae" bdm] }

/-- 2026 PIT line function for `TlGlobal.Y2026.plan`. -/
def pit2026 (_args : List String) (c : HouseholdLine) : Lean.Json :=
  (out2026 c).toJson

private def mkTestCanon (wages : Int) (ages : List Nat)
    (raw : Lean.Json := Lean.Json.null) : HouseholdLine :=
  { id := "test",
    year := 2026,
    adults := [{ age := 35, wages := wages }],
    children := ages.map fun a => { age := a },
    raw := raw }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard bolsaDaMae2026 (mkTestCanon 0 []) = 0
#guard bolsaDaMae2026 (mkTestCanon 0 [5, 8, 13]) = 288
#guard bolsaDaMae2026 (mkTestCanon 0 [4, 7, 13, 16]) = 324
#guard bolsaDaMae2026 (mkTestCanon 0 [2]) = 0
#guard bolsaDaMae2026 (mkTestCanon 0 [18]) = 0
#guard bolsaDaMae2026 (mkTestCanon 2774 [5, 8, 13]) = 288
#guard bolsaDaMae2026 (mkTestCanon 2775 [5, 8, 13]) = 0
#guard bolsaDaMae2026 (mkTestCanon 6000 [5, 8, 13]) = 0
#guard bolsaDaMae2026 (mkTestCanon 0 [10]
  (Lean.Json.mkObj [("children", Lean.Json.arr #[Lean.Json.mkObj [("age", 10), ("disabled", true)]])])) = 156
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard bolsaDaMae2026 (mkTestCanon 0 [8]
  (Lean.Json.mkObj [("adults", Lean.Json.arr #[Lean.Json.mkObj [("age", 35), ("resident", false)]])])) = 0

end TlGlobal.Y2026
