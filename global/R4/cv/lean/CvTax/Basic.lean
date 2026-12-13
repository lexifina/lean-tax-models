import CvTax.Params

/-!
# Cabo Verde 2025: IRPS (englobamento of category A), liberatory taxes on capital and property income

Art. 45.º: on englobamento the tax is: gross income of each category less its specific deductions → collectable
income; less the mínimo de existência; times the art. 46.º rates → colecta; less the deductions of art. 53.º-55.º.
Art. 45.º 2.: "Da soma dos rendimentos colectáveis é subtraído o mínimo de existência, dividindo-se o resultado por
dois, quando se trata de casados dois titulares" (splitting, as Portugal's quociente conjugal): reading, a married
couple subtracts one mínimo per spouse (art. 46.º 2.: "Por cada sujeito passivo") and the tax is twice the tax on half.
The category A specific deductions (art. 28.º 2.: compulsory social-security contributions, union dues): the INPS
quotização is deducted from wages (W5 pattern A, below). Pensions are category A income (art. 57.º 3.).
W5 pattern A (2026-11-20): Portaria Conjunta nº 28/2024 de 16 de julho (B.O. I Série nº 66, 16/07/2024, pp. 1482-1483,
boe.incv.cv; `cv/law/w5/`), art. 2.º 1.: "A taxa global de contribuições é fixada em 24,5% das remunerações devidas
... sendo: a) a quotização a cargo do trabalhador igual à 8,5% da sua remuneração ilíquida"; art. 4.º revokes Portaria
Conjunta 27/2017; art. 5.º in force the day after publication (17/07/2024), so all of 2025. No ceiling or floor in the
Portaria. Deducted under art. 28.º 2. a). Input `"w5Contrib": false` drops it and its deduction.
-/

namespace CvTax
open TaxKernel

/-- Art. 46.º 1. ("a) 16,5% para rendimentos até 960.000$00 ... anuais; b) 23,1% para rendimentos superiores a
960.000$00 ... e até 1.800.000$00 ... anuais; c) 27,5% para rendimentos superiores a 1.800.000$00") does not say
whether each rate falls on the slice of income in its row or on the whole income. Two readings, both computable:
* `band` (default, the model's reading since the import): each rate on the part of the income in its row, as the
  progressive withholding of art. 71.º is drafted (marginal rate less a parcela, `wageWithholding100`);
* `whole`: the rate of the income's row on the whole income (a slab tariff; FINDINGS F2).
No DNRE guidance, ruling or official worked example settling the point was found (search 2026-12-11; readings.json
CV-1: open). -/
inductive Art46Reading where
  | band
  | whole
  deriving Repr, DecidableEq

/-- Art. 46.º 1. read as a slab tariff: the row's rate on the whole collectable income (whole escudos, down). -/
def wholeRateTax (x : Int) : Int :=
  if x ≤ 960000 then x * 1650 / BP else if x ≤ 1800000 then x * 2310 / BP else x * 2750 / BP

def taxOn (x : Int) (r : Art46Reading := .band) : Int :=
  match r with
  | .band => divR .down (sched.ticks (pos x)) BP
  | .whole => wholeRateTax (pos x)

/-- Art. 45.º-46.º, 54.º: the englobamento tax of a tax unit with `n` taxpayers (1, or 2 married), collectable income
`inc`, `deps` dependants; `r` the reading of art. 46.º 1. (default `band`). -/
def irps (n inc deps : Int) (r : Art46Reading := .band) : Int :=
  let base := pos (inc - n * minimoExistencia)
  let colecta := if n == 2 then 2 * taxOn (base / 2) r else taxOn base r
  pos (colecta - min dependantCap (perDependant * deps))

/-- Portaria Conjunta 28/2024 art. 2.º 1. a): worker's quotização 8,5 % of gross remuneration. -/
def inps (w : Int) : Int := divR .down (850 * pos w) BP

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard inps 1000000 = 85000

/-- CIRPS art. 71(4), (7), (8): monthly ordinary employee withholding in hundredths of CVE. -/
def wageWithholding100 (m : Int) : Int :=
  if m < 36607 then 0 else
    max 10000 (if m ≤ 80000 then 14 * m - 512500
      else if m ≤ 150000 then 21 * m - 1072500
      else 25 * m - 1672500)

/-- An annual aggregate is distributed across twelve ordinary payments; payment details may differ. -/
def annualWageWithholding (w : Int) : Int := perPeriod 12 wageWithholding100 (pos w) / 100

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard annualWageWithholding 1963200 = 290100

def out (c : HouseholdLine) : Out :=
  let kids : Int := c.childrenUnder childAgeLimit
  let w5 := (c.bool? "w5Contrib").getD true
  let q (a : Adult) : Int := if w5 then inps a.wages else 0
  -- 2026-11-30: CIRPS art. 6.º 2 (Lei 116/IX/2021, BO 2 Feb 2021): "Estão isentas as pensões referidas na alínea a) do
  -- número 1 do artigo 4.º até ao montante anual de 960.000$00" (retirement, old-age, disability, survivors' pensions); only the
  -- excess enters category A. 2026 key.
  let incs := c.adults.map fun a => pos a.wages - q a + (if c.year == 2026 then pos (a.pension - pensionExemption) else pos a.pension)
  -- CIRPS art. 45(2): splitting requires two married holders of aggregated income.
  let married := c.married && c.adults.length == 2 && incs.all (fun x => 0 < x)
  -- CIRPS arts. 28(1), 71(3): aggregation is optional; flag defaults to false.
  -- Preserve the prior annual assessment for pensions and category B, which need separate facts.
  let annual := (c.bool? "englobamento").getD false ||
    c.adults.any (fun a => a.pension != 0 || a.selfEmployment != 0)
  let catA :=
    if !annual then sumInts (c.adults.map fun a => annualWageWithholding a.wages)
    else if married then irps 2 (sumInts incs) kids
    -- 2026 key: CIRPS (Lei n.º 78/VIII/2014, rep. Lei n.º 116/IX/2021) arts. 19.º(2)(b), 45.º(1)-(2), 46.º(2),
    -- 53.º(1), 54.º(a): under englobamento a married couple is assessed as a single agregado familiar; when only
    -- one spouse has positive collectable income (no two-holder splitting under art. 45.º(2)), the art. 54.º(a)
    -- dependant deduction applies to the household colecta regardless of adult order.
    else if c.year == 2026 && c.married && c.adults.length == 2 then
      let tot := sumInts (incs.map pos)
      if tot ≤ 0 then 0 else irps 1 tot kids
    else sumInts ((incs.zipIdx).map fun (x, i) => if x ≤ 0 then 0 else irps 1 x (if i == 0 then kids else 0))
  let capT := divR .down ((pos c.interest + pos c.dividends) * capitalRate) BP
  let rentT := divR .down (pos c.rentalIncome * rentalRate) BP
  let unsup :=
    (if annual then ["category A: annual englobamento is computed; pension and category B treatment requires further facts"]
     else ["category A: ordinary wage withholding assumes twelve equal monthly payments; special payments and actual payment dates are not modelled"]) ++
    ["IRPS: standalone amendment continuity and payment-specific conditions remain to be checked for the applicable year",
     "art. 46.º rates read as band rates (reading A); see FINDINGS for the whole-income reading"] ++
    (if c.capitalGains != 0 then ["capitalGains: category E (1 % / 20 %) not modelled"] else []) ++
    (if c.adults.any (·.selfEmployment != 0) then ["selfEmployment: category B not modelled"] else [])
  -- Employee INPS (OECD 2100) only: Portaria Conjunta n.º 28/2024 art. 2.º(1)(a).
  -- 2026 self-employed INPS (Decreto-Lei n.º 48/2009 arts. 4.º, 17.º, 27.º, 30.º) is booked under OECD 2300
  -- in CvGlobal/Y2026/Model.lean (`seInps26`).
  let es := sumInts (c.adults.map q)
  Out.make c "CV" "CVE" (catA + capT + rentT) (employeeSocial := es)
    (detail := [Out.d "inpsEmployee" es, Out.d "irpsCategoryA" catA, Out.d "capitalTax" capT, Out.d "rentalTax" rentT,
                Out.d "taxableIncome" (if married then pos (sumInts incs - 2 * minimoExistencia)
                  else sumInts (incs.map fun x => pos (x - minimoExistencia))), -- CIRPS arts. 45(2), 46(2)
                Out.dStr "note" "Código do IRPS (Lei 78/VIII/2014, republished by Lei 116/IX/2021): ordinary wage withholding art. 71 or elected englobamento arts. 45-46; cat. D 20 %, cat. C 10 %"])
    (unsupported := unsup)

/-- 2026 key: CIRPS (Lei n.º 78/VIII/2014, rep. Lei n.º 116/IX/2021) arts. 1.º(2), 19.º(2)(b), 28.º(2)(a),
29.º(1)(b), 32.º(2)-(3), 45.º(1)-(2), 46.º(1)-(2), 53.º(1), 54.º(a): annual englobamento combining category A
(wages less art. 28.º(2)(a) employee INPS, plus pensions above the art. 6.º(2) 960,000 CVE exemption) and
category B (net business/professional income under contabilidade organizada, without employee INPS deduction). -/
def englobamentoCatAB (c : HouseholdLine) (catB : List Int) : Int :=
  let kids : Int := c.childrenUnder childAgeLimit
  let w5 := (c.bool? "w5Contrib").getD true
  let q (a : Adult) : Int := if w5 then inps a.wages else 0
  let incs := c.adults.zipIdx.map fun (a, i) =>
    pos a.wages - q a + pos (a.pension - pensionExemption) + pos (catB.getD i 0)
  let married := c.married && c.adults.length == 2 && incs.all (fun x => 0 < x)
  if married then irps 2 (sumInts incs) kids
  else if c.married && c.adults.length == 2 then
    let tot := sumInts (incs.map pos)
    if tot ≤ 0 then 0 else irps 1 tot kids
  else sumInts ((incs.zipIdx).map fun (x, i) => if x ≤ 0 then 0 else irps 1 x (if i == 0 then kids else 0))

def country : Country :=
  { code := "CV", name := "Cabo Verde (IRPS)", currency := "CVE", year := "2025", compute := out }

/- O9 pins (2026 path). wageWithholding100, CIRPS art. 71.º(4),(7),(8) (owners/CV/REFEREE_NOTES.md, printed p. 242):
monthly Rm in CVE, result in hundredths: 0,14 Rm − 5.125 up to 80.000; 0,21 Rm − 10.725 up to 150.000; 0,25 Rm − 16.725
above; nothing below 36.607$00; minimum 100$00 (= 10000 hundredths).
36606 → 0 (below threshold); 36607 → 14·36607 − 512500 = 0 → minimum 10000; 77777 → 1,088,878 − 512,500 = 576,378;
80000 → 1,120,000 − 512,500 = 607,500; 80001 → 21·80001 − 1,072,500 = 1,680,021 − 1,072,500 = 607,521;
123457 → 2,592,597 − 1,072,500 = 1,520,097; 150000 → 3,150,000 − 1,072,500 = 2,077,500;
150001 → 25·150001 − 1,672,500 = 3,750,025 − 1,672,500 = 2,077,525. -/
-- provenance: statute (CIRPS art. 71.º(4),(7),(8): "0,14 Rm - 5.125", "0,21 Rm - 10.725", "0,25 Rm - 16.725", 36.607$00, 100$00; in force 2026)
#guard [36606, 36607, 77777, 80000, 80001, 123457, 150000, 150001].map wageWithholding100 ==
  [0, 10000, 576378, 607500, 607521, 1520097, 2077500, 2077525]

/- O9 pins (2026 path). Single adult, wages 2,345,678, englobamento elected, one child.
inps = ⌊2,345,678 × 850 / 10000⌋ = 199,382; inc = 2,146,296; base = 2,146,296 − 220,000 = 1,926,296;
art. 46.º band tax = (960,000×1650 + 840,000×2310 + 126,296×2750)/10000 = 158,400 + 194,040 + 34,731.4 → 387,171 (down);
art. 54.º a) dependant deduction 5,000 for a child aged 17 (art. 19.º 3 a) "menores"): 382,171; a child aged 18 is not a
minor: 387,171. -/
-- provenance: statute (CIRPS arts. 19.º 3 a) "Os filhos, adoptados, enteados, menores não emancipados", 46.º, 54.º a); in force 2026)
#guard (out { id := "t", year := 2026, adults := [{ wages := 2345678 }], children := [{ age := 17 }], raw := Lean.Json.mkObj [("englobamento", Lean.Json.bool true)] }).incomeTax == 382171
#guard (out { id := "t", year := 2026, adults := [{ wages := 2345678 }], children := [{ age := 18 }], raw := Lean.Json.mkObj [("englobamento", Lean.Json.bool true)] }).incomeTax == 387171

/- O9 pins (2026 path). Pension 1,234,546 (annual assessment): art. 6.º 2 exempts 960,000, so inc = 274,546;
base = 274,546 − 220,000 = 54,546; tax = ⌊54,546 × 1650 / 10000⌋ = ⌊90,000,900 / 10000⌋ = 9,000. englobamentoCatAB, same facts: 9,000. -/
-- provenance: statute (CIRPS art. 6.º 2 "até ao montante anual de 960.000$00", arts. 46.º 1 a), 46.º 2; in force 2026)
#guard (out { id := "t", year := 2026, adults := [{ pension := 1234546 }] }).incomeTax == 9000
#guard englobamentoCatAB { id := "t", year := 2026, adults := [{ pension := 1234546 }] } [0] == 9000

/- O9 pins (2026 path). Rental (category C) 1,234,567 at art. 49.º 10 %: ⌊123,456.7⌋ = 123,456. -/
-- provenance: statute (CIRPS art. 49.º 1 "taxa de retenção na fonte de 10%, (dez porcentos) com caracter liberatório"; in force 2026)
#guard (out { id := "t", year := 2026, rentalIncome := 1234567 }).incomeTax == 123456

end CvTax
