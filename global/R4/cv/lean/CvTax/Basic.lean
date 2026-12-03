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
boe.incv.cv), art. 2.º 1.: "A taxa global de contribuições é fixada em 24,5% das remunerações devidas
... sendo: a) a quotização a cargo do trabalhador igual à 8,5% da sua remuneração ilíquida"; art. 4.º revokes Portaria
Conjunta 27/2017; art. 5.º in force the day after publication (17/07/2024), so all of 2025. No ceiling or floor in the
Portaria. Deducted under art. 28.º 2. a). Input `"w5Contrib": false` drops it and its deduction.
-/

namespace CvTax
open TaxKernel

def taxOn (x : Int) : Int := divR .down (sched.ticks (pos x)) BP

/-- Art. 45.º-46.º, 54.º: the englobamento tax of a tax unit with `n` taxpayers (1, or 2 married), collectable income
`inc`, `deps` dependants. -/
def irps (n inc deps : Int) : Int :=
  let base := pos (inc - n * minimoExistencia)
  let colecta := if n == 2 then 2 * taxOn (base / 2) else taxOn base
  pos (colecta - min dependantCap (perDependant * deps))

/-- Portaria Conjunta 28/2024 art. 2.º 1. a): quotização 8,5 % of gross remuneration. -/
def inps (w : Int) : Int := divR .down (850 * pos w) BP

#guard inps 1000000 = 85000

/-- CIRPS art. 71(4), (7), (8): monthly ordinary employee withholding in hundredths of CVE. -/
def wageWithholding100 (m : Int) : Int :=
  if m < 36607 then 0 else
    max 10000 (if m ≤ 80000 then 14 * m - 512500
      else if m ≤ 150000 then 21 * m - 1072500
      else 25 * m - 1672500)

/-- An annual aggregate is distributed across twelve ordinary payments; payment details may differ. -/
def annualWageWithholding (w : Int) : Int := perPeriod 12 wageWithholding100 (pos w) / 100

#guard annualWageWithholding 1963200 = 290100

def out (c : Canon) : Out :=
  let kids : Int := c.childrenUnder childAgeLimit
  let w5 := (c.bool? "w5Contrib").getD true
  let q (a : Adult) : Int := if w5 then inps a.wages else 0
  -- 2026-11-30: CIRPS art. 6.º 2 (Lei 116/IX/2021, BO 2 Feb 2021): "Estão isentas as pensões referidas na alínea a) do
  -- número 1 do artigo 4.º até ao montante anual de 960.000$00" (retirement, old-age, disability, survivors' pensions); only the
  -- excess enters category A. 2026 key.
  let incs := c.adults.map fun a => pos a.wages - q a + (if c.year == 2026 then pos (a.pension - 960000) else pos a.pension)
  -- CIRPS art. 45(2): splitting requires two married holders of aggregated income.
  let married := c.married && c.adults.length == 2 && incs.all (fun x => 0 < x)
  -- CIRPS arts. 28(1), 71(3): aggregation is optional; flag defaults to false.
  -- Preserve the prior annual assessment for pensions and category B, which need separate facts.
  let annual := (c.bool? "englobamento").getD false ||
    c.adults.any (fun a => a.pension != 0 || a.selfEmployment != 0)
  let catA :=
    if !annual then sumInts (c.adults.map fun a => annualWageWithholding a.wages)
    else if married then irps 2 (sumInts incs) kids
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
  -- INPS self-employed (Trabalhador por Conta Própria) ordinary regime, inps.cv contribution table of February 2026:
  -- 19.5 % of the declared monthly base, at least CVE 17,000 (CVE 3,315 a month). Adults with selfEmployment in 2026;
  -- adults[].cvInpsMonthlyBase for a higher declared base; cvRempe true (REMPE unified tax) leaves it out.
  let raws := (arrField c.raw "adults").toList
  let seInps := if c.year != 2026 || (c.bool? "cvRempe").getD false then 0 else
    sumInts ((c.adults.zipIdx).map fun (a, i) => if a.selfEmployment <= 0 then 0 else
      let m := max 17000 (intField (raws.getD i Lean.Json.null) "cvInpsMonthlyBase")
      12 * divR .halfUp (1950 * m) BP)
  let es := sumInts (c.adults.map q) + seInps
  Out.make c "CV" "CVE" (catA + capT + rentT) (employeeSocial := es)
    (detail := [Out.d "inpsEmployee" es, Out.d "irpsCategoryA" catA, Out.d "capitalTax" capT, Out.d "rentalTax" rentT,
                Out.d "taxableIncome" (if married then pos (sumInts incs - 2 * minimoExistencia)
                  else sumInts (incs.map fun x => pos (x - minimoExistencia))), -- CIRPS arts. 45(2), 46(2)
                Out.dStr "note" "Código do IRPS (Lei 78/VIII/2014, republished by Lei 116/IX/2021): ordinary wage withholding art. 71 or elected englobamento arts. 45-46; cat. D 20 %, cat. C 10 %"])
    (unsupported := unsup)

def country : Country :=
  { code := "CV", name := "Cabo Verde (IRPS)", currency := "CVE", year := "2025", compute := out }

end CvTax
