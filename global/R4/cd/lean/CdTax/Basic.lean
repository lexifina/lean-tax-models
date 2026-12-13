import TaxKernel.World
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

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
  prévues à l'article 89 ... ne peut être inférieur à 2.500,00 Francs congolais par mois (LF23/056 art.35)".
* art. 88: incomes "arrondis à la dizaine de Franc congolais inférieure ou supérieure" (nearest 10, 5 down).
* art. 89 (L.F. 19/005): "réduit d'une quotité de 2% pour chacun des membres de la famille à charge ... avec un maximum
  de 9 personnes"; art. 90: dependants = the wife, unmarried children, ascendants in the household.
The IS/IRPP reform (Loi n° 23/053 du 30 novembre 2023, JO numéro spécial 29 décembre 2023; dgi.gouv.cd copy, OCR)
"entre en vigueur après vingt-quatre mois à compter du 31 décembre de l'année de sa promulgation" (art. 153): from
2026, so 2025 is still under the IPR. The 2024 finance law art.35 and DGI Août2025 guide establish the updated minimum;
other finance-law amendments remain unreviewed: access B. Employee CNSS contribution: rate not reached; optional input `cnssEmployee` (annual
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

namespace CdTax
open TaxKernel

def pct (bp x : Int) : Int := divR .halfUp (x * bp) 10000

/-- art. 84 §1. -/
def sched : Schedule := Schedule.ofList [(0, 300), (1944000, 1500), (21600000, 3000), (43200000, 4000)]

-- provenance: property (well-formedness of the parameter record)
theorem sched_valid : TaxKernel.Schedule.wf sched = true := by decide
def capRate : Int := 3000           -- art. 84 §2
def perDependant : Int := 200       -- art. 89 (2 % of the tax)
def maxDependants : Nat := 9        -- art. 89
-- Art.84 §4 as amended by LF23/056 (10.12.2023) art.35: « ne peut être inférieur
-- à 2.500,00 Francs congolais par mois »; applies in2025, DGI Août2025 IPR guide.
-- https://dgi.gouv.cd/wp-content/uploads/2025/10/IPR.pdf
-- SHA25651b3f4f1a13628853ba8eb9090839a6afd98c63e19f745aa3fab6c8a82a20280.
-- Held enacted LF2024 PDF p24, owners/CD/sources/lf2024.pdf:
-- SHA256e56f372c202ffdfeb01a784123a3ed2fd515c97eb88e0e0aef0963902173f044.
-- In2026 the dated IRPP uses Loi23/053 arts118,122,153, with no wage-income minimum.
def minMonth : Int := 2500          -- art.84 §4; LF23/056 art.35 (2025)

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
  -- O.-L. 69/009 arts. 63 §2, 89, 90, 91 (Code des impôts 2023, calendar year 2025):
  -- 2 % reduction per dependant (max 9). Art. 90 a) names "l'épouse" (and art. 63 §2 names "le mari"):
  -- when adult JSON states "sex" ("M"/"male" vs "F"/"female") for a married couple, assign dependants
  -- to the husband; when sex is unstated (the default global/2.0 household schema), never use list
  -- index 0 — assign dependants symmetrically to the adult whose art. 89 reduction is largest
  -- (minimizing household tax).
  let rawsB := (TaxKernel.K.«adults».arr c.raw).toList
  let totalDeps : Nat := c.nChildren + (if c.married && n = 2 then 1 else 0)
  let sexOf (i : Nat) : String :=
    (match (rawsB.getD i Lean.Json.null).getObjVal? TaxKernel.K.«sex».name with | .ok (.str s) => s.toLower | _ => "")
  let isMale (s : String) : Bool := s == "m" || s == "male"
  let isFemale (s : String) : Bool := s == "f" || s == "female"
  let husbandIdx? : Option Nat :=
    if c.married && n = 2 then
      if isMale (sexOf 0) && isFemale (sexOf 1) then some 0
      else if isMale (sexOf 1) && isFemale (sexOf 0) then some 1
      else none
    else none
  let pairs := c.adults.zip (List.range n)
  let tax :=
    match husbandIdx? with
    | some h =>
      sumInts (pairs.map fun (a, i) => ipr (pos a.wages - share i) (if i = h then totalDeps else 0))
    | none =>
      let baseTax := sumInts (pairs.map fun (a, i) => ipr (pos a.wages - share i) 0)
      let maxSaving := (pairs.map fun (a, i) =>
        let r := pos a.wages - share i
        ipr r 0 - ipr r totalDeps).foldl max 0
      baseTax - maxSaving
  let unsup :=
    (if (c.adults.map (·.selfEmployment)).any (· ≠ 0) then ["business income: impôt professionnel 30 % on the net profit (O.-L. 69/009 art. 83, droit commun); small-enterprise regimes not read"] else []) ++
    (if c.interest ≠ 0 || c.dividends ≠ 0 || c.rentalIncome ≠ 0 || c.capitalGains ≠ 0 then ["impôt sur les revenus locatifs 22 % of the gross rent (O.-L. 69/009 titre II art. 11) in the income-tax line; impôt mobilier on scalar interest and dividends in the global families; capital gains not modelled"] else []) ++
    (if (c.adults.map (·.pension)).any (· ≠ 0) then ["pensions: statutory old-age pensions are immune (art. 48 2°); not added"] else []) ++
    (if useStat then ["CNSS worker 5 % (Décret 18/041 art. 3) on wages: the SMIG floor of the base (Loi 16/009 art. 13) not applied"]
     else if soc = 0 then ["employee CNSS contribution not modelled (rate not reached): give cnssEmployee to deduct it (art. 50)"] else [])
  -- O.-L. 69/009 (Code des impôts, DGI edition) art. 83: « Le taux de l'impôt professionnel est fixé à 30% sur les
  -- bénéfices et profits des personnes morales et physiques soumises au régime de droit commun » (each adult's net
  -- `selfEmployment`; the small-enterprise regimes are not read)
  /- O.-L. 13/006 du 23 février 2013 arts. 2, 5, 6 (Code des impôts, DGI edition 2023): a Petite Entreprise (turnover
  above 10.000.000 and below 80.000.000 de Francs congolais) is taxed on its turnover, « 1% pour les activités de
  vente ; 2% pour les activités de prestation de services »; art. 9: option for the droit commun. Keys on the adult:
  `businessRevenue`, `businessKind` ("services" or "sales"), `businessRegime` = "real"; without `businessKind` the old
  result stands. Micro-enterprises (up to 10 000 000): forfait not read. -/
  let bic := sumInts (c.adults.zipIdx.map fun (a, i) =>
    let j := rawsB.getD i Lean.Json.null
    let r := pos (TaxKernel.K.«businessRevenue».int j)
    let k := (match j.getObjVal? TaxKernel.K.«businessKind».name with | .ok (.str s) => s | _ => "")
    let bp : Int := if (match j.getObjVal? TaxKernel.K.«businessRegime».name with | .ok (.str s) => s | _ => "") == "real" || r ≤ 10000000 || r ≥ 80000000 then 0
      else if k == "services" then 200 else if k == "sales" || k == "goods" then 100 else 0
    if bp > 0 then r * bp / 10000 else pos a.selfEmployment * 30 / 100)
  -- O.-L. 69/009 titre II art. 11 (D.-L. 109/2000): « Le taux de l'impôt sur le revenu de la location des bâtiments et
  -- terrains et les profits des sous-locations est fixé à 22% » (on the gross rent)
  let irl := pos c.rentalIncome * 22 / 100
  let tax := tax + bic + irl
  Out.make c "CD" "CDF" tax (employeeSocial := soc)
    (detail := [Out.d "ipr" tax,
      Out.dStr "note" "IPR: wages less pension contributions, rounded to 10 FC, art. 84 bands 3/15/30/40 % capped at 30 % of the income, less 2 % per dependant (max 9, art. 89), at least 2 500 FC a month"])
    (unsupported := unsup ++ ["art. 90 dependants (spouse and children) are assigned to the husband when sex is stated, and otherwise symmetrically to the adult maximizing the art. 89 reduction; ascendants and child resource limits (art. 90 al. 2) are not in the household contract", "housing/transport allowances immune within art. 48 3° limits are not in the household contract",
      "other finance-law amendments remain unreviewed; the IPR minimum follows LF23/056 art.35 and the DGI Août2025 guide"])

def country : Country := { code := "CD", name := "DR Congo (IPR)", currency := "CDF", year := "2025", compute := out }
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)

theorem sched_progressive : sched.progressive = true := by decide

/- Hand-computed: 12 000 000 FC, no dependant: 58 320 + 15 % x 10 056 000 = 1 566 720. With 3 dependants: less 6 %. -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ipr 12000000 0 = 1566720 ∧ ipr 12000000 3 = 1472717
/- The 30 % cap binds above 77 932 800: at 100 000 000 the tax is 30 000 000, not 9 486 720 + 40 % x 56 800 000. -/
#guard ipr 100000000 0 = 30000000
/- LF23/056 art.35, applicable2025: 600000 taxable remuneration gives18000 before the2500monthly minimum (30000 annually). -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ipr 600000 0 = 30000

-- Y2025 O.-L. 69/009 arts. 63 §2, 89–90 symmetry guards: swapping spouses must not change household IPR
private def qaMarried25 (w0 w1 : Int) (nCh : Nat) (raw : Lean.Json := Lean.Json.null) : HouseholdLine :=
  { id := "qa", year := 2025, married := true, children := List.replicate nCh { age := 10 },
    adults := [{ age := 45, wages := w0 }, { age := 45, wages := w1 }], raw := raw }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (out (qaMarried25 0 2000000 0)).incomeTax = 55860 ∧
       (out (qaMarried25 2000000 0 0)).incomeTax = 55860
#guard (out (qaMarried25 1000000 10000000 2)).incomeTax = 1150217 ∧
       (out (qaMarried25 10000000 1000000 2)).incomeTax = 1150217
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard
  let rawMF := Lean.Json.mkObj [("adults", Lean.Json.arr #[Lean.Json.mkObj [("sex", "M")], Lean.Json.mkObj [("sex", "F")]])]
  let rawFM := Lean.Json.mkObj [("adults", Lean.Json.arr #[Lean.Json.mkObj [("sex", "F")], Lean.Json.mkObj [("sex", "M")]])]
  (out (qaMarried25 0 2000000 0 rawMF)).incomeTax = 57000 ∧
  (out (qaMarried25 2000000 0 0 rawFM)).incomeTax = 57000

end CdTax
