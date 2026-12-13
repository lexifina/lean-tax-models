import TaxKernel.World
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

-- Copied from the vendored 1.x `CdTax/Basic.lean` by y2026/tools/pit_copy.py (namespace CdTax26); only the
-- 2026 parameters are patched (marked `-- Y2026`). Never edit the vendored original.
/-!
# DR Congo: impôt professionnel sur les rémunérations (IPR), Ordonnance-loi n° 69/009 du 10 février 1969 relative
aux impôts cédulaires sur les revenus, as consolidated in the DGI's "Code des impôts mis à jour au 10 juillet 2023"
(dgi.gouv.cd, `cd/law/CODE-DES-IMPOTS-2023.pdf`), calendar year 2025

* art. 47: taxable remunerations (wages, salaries, allowances, pensions "de toute nature"...).
* art. 48 1°-3°: immune: family allowances within the legal rates; statutory old-age pensions; housing allowance "ne
  dépasse 30% du traitement brut", transport within six taxi/bus fares a day, medical costs.
* art. 50: deductible: payments "à des caisses de pension officielles" (employee pension contributions).
* art. 84 (L.F. 18/025, 19/005) §1: "3% ... de 0,00 FC à 1.944.000,00 FC ; 15% ... de 1.944.001,00 FC à 21.600.000,00
  FC ; 30% ... de 21.600.001,00 FC à 43.200.000,00 FC ; 40% pour le surplus"; §2 "En aucun cas, l'impôt total ne peut
  excéder 30% du revenu imposable"; §4 "l'impôt professionnel individuel ... après déduction des charges de famille
  prévues à l'article 89 ... ne peut être inférieur à 2.000 Francs congolais par mois".
* art. 88: incomes "arrondis à la dizaine de Franc congolais inférieure ou supérieure" (nearest 10, 5 down).
* art. 89 (L.F. 19/005): "réduit d'une quotité de 2% pour chacun des membres de la famille à charge ... avec un maximum
  de 9 personnes"; art. 90: dependants = the wife, unmarried children, ascendants in the household.
The IS/IRPP reform (Loi n° 23/053 du 30 novembre 2023, JO numéro spécial 29 décembre 2023; dgi.gouv.cd copy, OCR)
"entre en vigueur après vingt-quatre mois à compter du 31 décembre de l'année de sa promulgation" (art. 153): from
2026, so 2025 is still under the IPR. The 2024 and 2025 finance laws were not reached (the consolidation stops at
10 July 2023): access B. Employee CNSS contribution: rate not reached; optional input `cnssEmployee` (annual
household total, deducted per art. 50).
W5 pattern A (2026-11-20): **Décret n° 18/041 du 24 novembre 2018 fixant les taux de cotisations dues à la CNSS**
(Leganet copy, Internet Archive capture 2020-04-18; `cd/law/w5/`), art. 3: "Le taux des cotisations sociales dues à la
Caisse Nationale de Sécurité Sociale au titre de la branche des pensions est fixé à 10 % réparti comme suit : - 5 % à
charge de l'employeur ; - 5 % à charge du travailleur"; art. 10: the transitional 3,5 % applied only until 1 January
2019; art. 11: in force on signature. Family allowances (art. 2, 6,5 %) and occupational risks (art. 4, 1,5 %) are the
employer's alone (Loi n° 16/009 du 15 juillet 2016 art. 16; art. 18: the pension rate is shared, the worker's part at
most half). No ceiling in the Decree or the Law; Loi 16/009 art. 13 and Decree art. 8: the base is never below the SMIG
(not applied: the model has no SMIG and an annual wage need not be 12 full months). The worker's 5 % is a payment to an
official pension fund, deducted under art. 50. Input `cnssEmployee` (annual household total), when given, replaces the
statutory amount as before; `"w5Contrib": false` restores the pre-W5 model (no contribution unless the input is given).
-/

namespace CdTax26
open TaxKernel

def pct (bp x : Int) : Int := divR .halfUp (x * bp) 10000

/-- art. 84 §1. -/
def sched : Schedule := Schedule.ofList [(0, 300), (1944000, 1500), (21600000, 3000), (43200000, 4000)]

-- provenance: property (well-formedness of the parameter record)
theorem sched_valid : TaxKernel.Schedule.wf sched = true := by decide
def capRate : Int := 3000           -- art. 84 §2
def perDependant : Int := 200       -- art. 89 (2 % of the tax)
def maxDependants : Nat := 9        -- art. 89
def minMonth : Int := 2000          -- art. 84 §4

/-- W5 pattern A: Décret 18/041 art. 3, the worker's share of the pensions branch (5 % of remuneration, no ceiling). -/
def cnssWorkerBp : Int := 500
def cnssWorker (w : Int) : Int := divR .down (pos w * cnssWorkerBp) 10000
/- Decree art. 3 prints 10 % = 5 % + 5 %: the worker's half of the pensions branch. -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard cnssWorkerBp * 2 = 1000 ∧ cnssWorker 12000000 = 600000 ∧ cnssWorker (-5) = 0

/-- art. 88: nearest 10 FC, a fraction of 5 FC rounds down. -/
def round10 (x : Int) : Int := 10 * divR .halfDown x 10

/-- Tax on one earner's yearly taxable remuneration `r` with `deps` dependants. -/
def ipr (r : Int) (deps : Nat) : Int :=
  if r ≤ 0 then 0 else
  let r := round10 r
  let t := min (sched.tax Rule.unitHalfUp r) (pct capRate r)
  let d : Int := min deps maxDependants
  let reduced := t - pct (perDependant * d) t
  max (12 * minMonth) reduced

-- Y2026
/-- Loi 23/053 art. 123: the dependants' reduction does not reach the tax of the income above the third bracket. -/
def thirdBracketTop : Int := 43200000

-- Y2026
/-- IRPP of one person's yearly global net income `r` (Loi 23/053 arts. 118, 123): rounded down to the thousand FC; the
art. 118 barème capped at 30 % of the income; less 2 % per dependant (max 9) of the tax on the income up to the third
bracket; no minimum (art. 122 concerns business income only). Article 150 rounds the final tax
first to a whole franc and then to the nearest hundred francs, half upwards. -/
def irpp (r : Int) (deps : Nat) : Int :=
  if r ≤ 0 then 0 else
  let r := 1000 * divR .down r 1000
  let t := min (sched.tax Rule.unitHalfUp r) (pct capRate r)
  let d : Int := min deps maxDependants
  let tLow := min t (sched.tax Rule.unitHalfUp (min r thirdBracketTop))
  -- Art. 150: « tranche supérieure ou égale à 50 Francs congolais ... centaine ... supérieure ».
  -- Official DGI Law 23/053, JO 29.12.2023 p. 83; effective 2026 (art. 153).
  100 * divR .halfUp (t - pct (perDependant * d) tLow) 100

def out (c : HouseholdLine) : Out :=
  let socIn := (c.int? "cnssEmployee").getD 0
  let w5 := (c.bool? "w5Contrib").getD true
  let useStat := w5 && socIn == 0
  let stat : List Int := c.adults.map (fun a => cnssWorker a.wages)
  let soc := if useStat then sumInts stat else socIn
  let n := c.adults.length
  /- W5 review pass 2 (sweep P2-6): the household-total employee contribution is allotted to the adults in
  proportion to their wages (each person's own contribution is deducted from that person's income); it was halved, which
  gave a one-earner couple half its deduction. Halves only when nobody has wages. -/
  let socW : List Int := c.adults.map (fun a => pos a.wages)
  let wsumS := sumInts socW
  let socBy (x : Int) (i : Nat) : Int :=
    if n ≤ 1 then x else if wsumS = 0 then (if i = 0 then half1 x else half2 x)
    else if i = 0 then x - divR .down (x * socW.getD 1 0) wsumS else divR .down (x * socW.getD 1 0) wsumS
  let share (i : Nat) : Int := if useStat then stat.getD i 0 else socBy soc i
  -- Y2026: Loi n° 23/053 du 30 novembre 2023 (JO RDC 29.12.2023 n° spécial, in force 2026 by art. 153),
  -- arts. 123–124: « le conjoint » (gender-neutral, replacing old O.-L. 69/009 art. 90 « l'épouse ») and
  -- unmarried children are family dependants for the 2 % reduction (max 9, up to the third bracket).
  -- Assign dependants symmetrically to the adult whose art. 123 reduction is largest, never by list index.
  let totalDeps : Nat := c.nChildren + (if c.married && n = 2 then 1 else 0)
  -- Y2026: Loi 23/053 arts. 72, 81, 116: the household's dividends and interest enter the global income (gross),
  -- split equally between two adults
  -- Loi 23/053 arts. 58 3., 82, 84: gains of individuals on private assets are a category of the global income
  -- (the 20 % withheld under art. 120 is credited, art. 121): the household's `capitalGains` joins it
  let cap := pos c.dividends + pos c.interest + pos c.capitalGains
  -- Y2026
  /- Loi 23/053 arts. 58-59: the IRPP is on « la somme des revenus nets catégoriels, dont dispose le contribuable »: an
  `incomes[]` dividend or interest record belongs to its `person`. The route (Y2026/Capital.lean) states the records'
  totals per adult (`cdCapRec0`, `cdCapRec1`); the capital income then follows that ownership, and is split equally
  only when no record names an owner (household aggregates). -/
  let rec0 := pos ((c.int? "cdCapRec0").getD 0)
  let rec1 := pos ((c.int? "cdCapRec1").getD 0)
  let capBy (i : Nat) : Int :=
    if n == 2 then
      (if rec0 + rec1 > 0 then (if i = 0 then divR .down (cap * rec0) (rec0 + rec1) else cap - divR .down (cap * rec0) (rec0 + rec1))
       else if i = 0 then half1 cap else half2 cap)
    else if i = 0 then cap else 0
  -- Y2026: the IRPP of art. 118 on net wages (art. 71 deductions) plus capital income
  -- Loi 23/053 art. 58 4.-6.: business, professional and agricultural profits are categories of the global income
  -- (each adult's net `selfEmployment`); art. 122: the IRPP is then not below 1 % of the turnover of the year (the
  -- adult's `businessRevenue`); micro-enterprises and the small-enterprise regime (art. 91) are not read
  let raws := (TaxKernel.K.«adults».arr c.raw).toList
  let turn (i : Nat) : Int := pos (TaxKernel.K.«businessRevenue».int (raws.getD i Lean.Json.null))
  /- Loi 23/053 arts. 91, 105-110, 127 (JO n° spécial 29.12.2023, read on the page): « Est soumise au régime d'imposition
  des Petites entreprises, toute entreprise qui réalise un chiffre d'affaires annuel hors taxes, compris entre
  25.000.001,00 de Francs congolais et 300.000.000,00 »; the IRPP of a small enterprise is « pour les activités de
  vente, à 1% du chiffre d'affaires annuel ... pour les activités de prestation de services, à 2% »; art. 110: option
  for the real regime. Keys on the adult: `businessRevenue` (turnover), `businessKind` ("services" or "sales", the main
  activity), `businessRegime` = "real" for the option. Without `businessKind` the old result stands (real regime).
  Micro-enterprises (art. 107, up to 25 000 000): the forfait is fixed by ministerial order (art. 128), not read. -/
  let smallBp (i : Nat) : Int :=
    let j := raws.getD i Lean.Json.null
    let k := (match j.getObjVal? TaxKernel.K.«businessKind».name with | .ok (.str s) => s | _ => "")
    if (match j.getObjVal? TaxKernel.K.«businessRegime».name with | .ok (.str s) => s | _ => "") == "real" || turn i < 25000001 || turn i > 300000000 then 0
    else if k == "services" then 200 else if k == "sales" || k == "goods" then 100 else 0
  let adultTax (a : Adult) (i : Nat) (d : Nat) : Int :=
    if smallBp i > 0 then irpp (pos (pos a.wages - share i) + capBy i) d + turn i * smallBp i / 10000
    else max (irpp (pos (pos a.wages - share i) + capBy i + pos a.selfEmployment) d) (turn i / 100)
  let pairs := c.adults.zip (List.range n)
  let baseTax := sumInts (pairs.map fun (a, i) => adultTax a i 0)
  let maxSaving := (pairs.map fun (a, i) => adultTax a i 0 - adultTax a i totalDeps).foldl max 0
  let tax := baseTax - maxSaving
  -- Rents are outside the IRPP (Loi 23/053, exposé des motifs: « les revenus locatifs ne sont pas repris parmi les
  -- revenus catégoriels ... l'impôt y relatif relève de la compétence exclusive des Provinces »): the impôt sur les
  -- revenus locatifs stays at 22 % of the gross rent (O.-L. 69/009 titre II art. 11)
  let tax := tax + pos c.rentalIncome * 22 / 100
  let unsup :=
    (if (c.adults.map (·.selfEmployment)).any (· ≠ 0) then ["business income: net profit in the IRPP global income (Loi 23/053 art. 58), minimum 1 % of businessRevenue (art. 122); small and micro enterprise regimes (art. 91) not read"] else []) ++
    (if c.rentalIncome ≠ 0 || c.capitalGains ≠ 0 then ["rent: impôt sur les revenus locatifs 22 % of the gross rent (provincial; O.-L. 69/009 titre II art. 11), outside the IRPP; capitalGains in the IRPP global income (Loi 23/053 arts. 58, 82, 84; exemptions of art. 83 not read)"] else []) ++
    (if c.interest ≠ 0 || c.dividends ≠ 0 then ["dividends and interest (Loi 23/053 arts. 72, 81) in the IRPP global income, split equally between two adults; the 20 % withheld at source (art. 120) is credited against the IRPP (art. 121), an excess is set against other tax obligations (not refunded); Government Eurobond interest (exempt by LFR 26/032 art. 19) is not separated"] else []) ++
    (if (c.adults.map (·.pension)).any (· ≠ 0) then ["pension income is not computed; exemption depends on the pension category (Loi 23/053 arts. 68–69)"] else []) ++
    (if useStat then ["CNSS worker 5 % (Décret 18/041 art. 3) on wages: the SMIG floor of the base (Loi 16/009 art. 13) not applied"]
     else if soc = 0 then ["employee CNSS contribution not modelled (rate not reached): give cnssEmployee to deduct it (art. 50)"] else [])
  Out.make c "CD" "CDF" tax (employeeSocial := soc)
    (detail := [Out.d "ipr" tax,
      Out.dStr "note" "IRPP 2026 (Loi 23/053; detail key ipr kept): net wages (pension contributions deducted, art. 71) plus dividends and interest, rounded down to 1 000 FC, art. 118 bands 3/15/30/40 % capped at 30 % of the income, less 2 % per dependant (max 9) on the tax up to the third bracket (art. 123); final tax rounded to 100 FC (art. 150); no minimum"])
    (unsupported := unsup ++ ["art. 124 dependants (spouse and children) are assigned to the adult maximizing the art. 123 reduction; ascendants and child resource limits (art. 124 al. 2) are not in the household contract", "housing/transport allowances immune within art. 48 3° limits are not in the household contract",
      "IRPP (Loi 23/053, in force for 2026 by its art. 153): arts. 68-72, 81, 116-125, 150 read in the JO scan (OCR); LF 2026 (n. 25/060) and LFR 26/032 read by article (reviewer R4)"])

def country : Country := { code := "CD", name := "DR Congo (IRPP)", currency := "CDF", year := "2026", compute := out }
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)

theorem sched_progressive : sched.progressive = true := by decide

/- Hand-computed: 12 000 000 FC, no dependant: 58 320 + 15 % x 10 056 000 = 1 566 720. With 3 dependants: less 6 %. -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ipr 12000000 0 = 1566720 ∧ ipr 12000000 3 = 1472717
/- The 30 % cap binds above 77 932 800: at 100 000 000 the tax is 30 000 000, not 9 486 720 + 40 % x 56 800 000. -/
#guard ipr 100000000 0 = 30000000
/- The monthly minimum: 1 000 000 a year would give 30 000, the minimum is 24 000; 600 000 gives 18 000 -> 24 000. -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ipr 600000 0 = 24000

-- Y2026 guards (builder B5): 11 400 000 rounded to the hundred; 57 000 000 with 3 dependants (reduction on 9 486 720 only);
-- 570 000 without the 2 000 FC monthly minimum; 5 000 901 rounded down to the thousand
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard irpp 11400000 0 = 1476700 ∧ ipr 11400000 0 = 1476720
#guard irpp 57000000 3 = 14437500 ∧ ipr 57000000 3 = 14106317
#guard irpp 570000 0 = 17100 ∧ ipr 570000 0 = 24000
#guard irpp 5000901 0 = 516700 ∧ ipr 5000901 0 = 516855

-- Y2026 Loi 23/053 arts. 123–124 symmetry guards: swapping spouses must not change household IRPP
private def qaMarried (w0 w1 : Int) (nCh : Nat) : HouseholdLine :=
  { id := "qa", year := 2026, married := true, children := List.replicate nCh { age := 10 },
    adults := [{ age := 45, wages := w0 }, { age := 45, wages := w1 }] }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (out (qaMarried 0 2000000 0)).incomeTax = 55900 ∧
       (out (qaMarried 2000000 0 0)).incomeTax = 55900
#guard (out (qaMarried 1000000 10000000 2)).incomeTax =
       (out (qaMarried 10000000 1000000 2)).incomeTax

-- provenance: statute (Loi 23/053 art. 91: « chiffre d'affaires annuel hors taxes, compris entre 25.000.001,00 de Francs congolais et 300.000.000,00 »; small-enterprise IRPP « pour les activités de vente, à 1% du chiffre d'affaires annuel ... prestation de services, à 2% »; art. 122: minimum 1 % of turnover; O.-L. 69/009 titre II art. 11: rents 22 %)
-- arithmetic: services 25000001 -> 2 % = 500000 (500000.02); 25000000 is not small -> max(0, 1 %) = 250000;
-- services 300000000 -> 6000000; 300000001 is not small -> 3000000; sales 300000000 -> 1 % = 3000000 (services there: 6000000)
-- arithmetic: rent 1234567 -> floor(1234567*22/100) = 271604
#guard (out { id := "sb", year := 2026, adults := [{ age := 45 }], raw := Lean.Json.mkObj [("adults", Lean.Json.arr #[Lean.Json.mkObj [("businessRevenue", Lean.toJson (25000001 : Int)), ("businessKind", .str "services")]])] }).incomeTax = 500000
#guard (out { id := "sb", year := 2026, adults := [{ age := 45 }], raw := Lean.Json.mkObj [("adults", Lean.Json.arr #[Lean.Json.mkObj [("businessRevenue", Lean.toJson (25000000 : Int)), ("businessKind", .str "services")]])] }).incomeTax = 250000
#guard (out { id := "sb", year := 2026, adults := [{ age := 45 }], raw := Lean.Json.mkObj [("adults", Lean.Json.arr #[Lean.Json.mkObj [("businessRevenue", Lean.toJson (300000000 : Int)), ("businessKind", .str "services")]])] }).incomeTax = 6000000
#guard (out { id := "sb", year := 2026, adults := [{ age := 45 }], raw := Lean.Json.mkObj [("adults", Lean.Json.arr #[Lean.Json.mkObj [("businessRevenue", Lean.toJson (300000001 : Int)), ("businessKind", .str "services")]])] }).incomeTax = 3000000
#guard (out { id := "sb", year := 2026, adults := [{ age := 45 }], raw := Lean.Json.mkObj [("adults", Lean.Json.arr #[Lean.Json.mkObj [("businessRevenue", Lean.toJson (300000000 : Int)), ("businessKind", .str "sales")]])] }).incomeTax = 3000000
#guard (out { id := "rt", year := 2026, adults := [{ age := 45 }], rentalIncome := 1234567 }).incomeTax = 271604

end CdTax26
