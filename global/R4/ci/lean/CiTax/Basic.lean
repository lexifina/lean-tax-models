import CiTax.Params
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Côte d'Ivoire 2025: impôt sur les traitements, salaires, pensions et rentes viagères (ITS), IRVM, CNPS

The ITS is withheld monthly on the month's gross pay (art. 121-123; the annual regularisation of art. 132 recomputes
it on the same monthly basis); the year is the sum of twelve equal months (the contract's annual wage split by
`monthOf`). The RICF (art. 120) is a fixed monthly reduction by number of parts, not an income quotient.

Parts (art. 120 2°): single/divorced/widowed without child 1; married without child 2; single with k ≥ 1 children
1,5 + k/2; married with k children 2 + k/2; at most 5. Reading: each married spouse with pay is "marié"; the children
are counted by the spouse with the higher pay (the article does not say which spouse counts them).
-/

namespace CiTax
open TaxKernel

def months : List Int := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
def monthOf (annual : Int) (m : Int) : Int := annual * m / 12 - annual * (m - 1) / 12

/-- Art. 119 bis: tax on one month's gross pay (rounded down to the franc). -/
def monthTax (g : Int) : Int := divR .down (monthly.ticks (pos g)) BP

/-- Half-parts (art. 120 2°). -/
def halfParts (married : Bool) (kids : Int) : Int :=
  let base : Int := if married then 4 else 2
  let k : Int := if kids > 0 then (if married then kids else kids + 1) else 0
  min 10 (base + k)

/-- One month's ITS after the RICF, floored at 0. -/
def monthNet (n2 g : Int) : Int := pos (monthTax g - ricfMonthly n2)

/-- Annual ITS on wages and taxable pensions of one person; retired people over 70 get 75 % off (art. 120 1°). -/
def itsYear (n2 wages pension : Int) (over70retired : Bool) : Int :=
  let pTaxable (m : Int) : Int := pos (monthOf pension m - pensionExemptMonthly)
  let t := sumInts (months.map fun m => monthNet n2 (monthOf wages m + pTaxable m))
  if over70retired then t - t * retiree70Abat / BP else t

/-- CNPS retirement contribution of one month (6,3 % of pay between the SMIG floor and the ceiling). -/
def cnpsMonth (g : Int) : Int :=
  if g ≤ 0 then 0 else divR .down (clamp smigMonthly pensionCeilingMonthly g * pensionEmployeeRate) BP

def cnpsYear (w : Int) : Int := sumInts (months.map fun m => cnpsMonth (monthOf w m))

/-- Business and professional income of an individual, Code général des impôts (DGI-linked edition cgici.com V2025).
Art. 73: « Sont soumises à la taxe d'Etat de l'Entreprenant, les personnes physiques ou morales dont le chiffre d'affaires
annuel, toutes taxes incluses, est compris entre 5 000 001 francs et 50 000 000 de francs »; art. 72: it « se substitue à la
patente, à l'impôt sur les bénéfices et à la taxe sur la valeur ajoutée »; art. 77: « Le taux de la taxe est fixé à 5%. Pour
les contribuables exerçant des activités de commerce ou de négoce, ce taux est ramené à 4% ».
Art. 71 bis: « Le régime des microentreprises est applicable aux contribuables dont le chiffre d'affaires annuel toutes taxes
incluses, est compris entre 50 000 001 francs et 200 000 000 de francs. L'impôt est déterminé par application d'un taux au
chiffre d'affaires annuel ... Le taux de l'impôt est fixé à 6 % » (4 % for members of an approved management centre: not
modelled). Above 200 000 000 francs: the impôt sur les bénéfices, « 25 % pour les personnes morales et les personnes
physiques » (BNC: art. 90, 25 %; « Toute fraction de revenu n'excédant pas 1 000 francs est négligée »), not below the
minimum forfaitaire (0,5 % of the turnover, 3 000 000 to 35 000 000 francs, as for companies).
Turnover = the adult's `businessRevenue`, else the profit (`selfEmployment`) taken as the turnover; `businessActivity`
"goods" = commerce ou négoce. Up to 5 000 000 francs the State tax does not apply (the communal tax is not modelled). The
options for another regime (arts. 46, 71 ter) are not modelled. -/
def businessTax (se rev : Int) (goods : Bool) : Int :=
  let turn := if rev > 0 then rev else pos se
  if turn ≤ 5000000 then 0
  else if turn ≤ 50000000 then divR .down (turn * (if goods then 400 else 500)) BP
  else if turn ≤ 200000000 then divR .down (turn * 600) BP
  else max (pos se / 1000 * 1000 * 25 / 100) (min 35000000 (max 3000000 (divR .down (turn * 50) BP)))

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard businessTax 20000000 0 false = 1000000 ∧ businessTax 20000000 0 true = 800000 ∧ businessTax 4000000 0 false = 0
#guard businessTax 30000000 100000000 false = 6000000 ∧ businessTax 300000000 0 false = 75000000
#guard businessTax (-5000000) 400000000 false = 3000000 ∧ businessTax 0 0 false = 0

/-- Art. 120 2° gives the parts of "the" taxpayer ("Marié sans enfant à charge 2") without saying how two married
earners share them (readings.json CI-1):
* `eachSpouse` (default): each married spouse with pay is "marié" (2 parts), the children counted by the higher-paid;
* `oneSpouse`: only the higher-paid spouse takes the married parts and the children; the other is taxed on 1 part.
No DGI statement on the point was found (search 2026-12-11): open. -/
inductive RicfReading where
  | eachSpouse
  | oneSpouse
  deriving Repr, DecidableEq

/-- The household's taxes under reading `r` of art. 120 2°. -/
def outR (r : RicfReading) (c : HouseholdLine) : Out :=
  let kids : Int := c.childrenUnder childAgeLimit
  -- CGI 2025/2026 art. 120(2): « Marié sans enfant à charge 2 »; the spouse need not have a separate income record.
  -- DGI-linked CGI https://cgici.com/V2025/page-326.html SHA-256 322ea001ca62f33f73c2338d320ea802b28e18bcd0bc17f3b2e291d4f793bce1;
  -- https://cgici.com/V2026/page-326.html SHA-256 404c8b784e479150e311408e614b22cca51c4200957bf918bbfa66050ad5eabb.
  let married := c.married
  let ws := c.adults.map (·.wages)
  let top := ws.foldl max 0
  let idxTop := (ws.findIdx? (· == top)).getD 0
  let its := sumInts ((c.adults.zipIdx).map fun (a, i) =>
    if a.wages ≤ 0 && a.pension ≤ 0 then 0 else
    itsYear (halfParts (married && (r == .eachSpouse || i == idxTop)) (if i == idxTop then kids else 0)) a.wages a.pension
      (a.age > 70 && a.pension > 0 && a.wages ≤ 0))
  let divT := divR .down (pos c.dividends * dividendRate) BP
  let raws := (TaxKernel.K.«adults».arr c.raw).toList
  let bus := sumInts ((c.adults.zipIdx).map fun (a, i) =>
    let j := raws.getD i Lean.Json.null
    businessTax a.selfEmployment (TaxKernel.K.«businessRevenue».int j) (match j.getObjVal? TaxKernel.K.«businessActivity».name with | .ok (.str s) => s == "goods" | _ => false))
  let soc := sumInts (ws.map cnpsYear)
  let unsup :=
    (if c.interest != 0 then ["interest: impôt sur le revenu des créances (CGI chapter on IRC) not read; not taxed here"] else []) ++
    (if c.rentalIncome != 0 then ["rentalIncome: impôt sur le revenu foncier not modelled"] else []) ++
    (if c.capitalGains != 0 then ["capitalGains: not modelled"] else []) ++
    (if c.adults.any (·.selfEmployment != 0) then ["selfEmployment: by turnover (businessRevenue, else the profit): 5 000 001 to 50 000 000 F taxe d'Etat de l'entreprenant 5 % (4 % with businessActivity goods; CGI arts. 73, 77); to 200 000 000 F microentreprises 6 % (art. 71 bis); above, 25 % of the profit with the minimum forfaitaire; up to 5 000 000 F no State tax (communal tax not modelled); options and the 4 % management-centre rate not modelled"] else []) ++
    ["employeeSocial: CNPS retirement 6,3 % only (CNPS page, official secondary); CMU health contribution not modelled",
     "children aged 18-26 in education (art. 120 2°) cannot be expressed; not counted"]
  Out.make c "CI" "XOF" (its + divT + bus) (employeeSocial := soc)
    (detail := [Out.d "its" its, Out.d "dividendTax" divT, Out.d "businessTax" bus,
                Out.d "taxableIncome" (sumInts (c.adults.map fun a => pos a.wages)),
                Out.dStr "note" "CGI art. 119 bis monthly barème on gross pay, RICF art. 120 by parts (Ord. 2023-719); IRVM 17 % (LF 2025 art. 37); CNPS 6,3 %"])
    (unsupported := unsup)

/-- The model: art. 120 2° under its default reading. -/
def out (c : HouseholdLine) : Out := outR .eachSpouse c

def country : Country :=
  { code := "CI", name := "Côte d'Ivoire (ITS, IRVM, CNPS)", currency := "XOF", year := "2025", compute := out }

-- PwC Worldwide Tax Summaries, Côte d'Ivoire, individual other taxes (last reviewed 09 Sep 2026):
-- "The employees only pay 6.3% for the CNPS Retirement Fund"; "The monthly ceiling for the CNPS Retirement Fund is XOF 3,375,000".
-- Expected values: hand arithmetic (3,375,000 x 6.3 % = 212,625; 1,000,000 x 6.3 % = 63,000).
-- provenance: independent (secondary: PwC, Worldwide Tax Summaries Côte d'Ivoire, 2026)
#guard pensionEmployeeRate == 630
#guard pensionCeilingMonthly == 3375000
#guard cnpsMonth 5000000 == 212625
#guard cnpsMonth 1000000 == 63000

end CiTax
