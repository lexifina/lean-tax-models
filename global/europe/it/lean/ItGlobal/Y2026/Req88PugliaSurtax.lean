import TaxKernel.Global
import ItGlobal.Y2026.PitLine
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# Puglia regional IRPEF surtax and art. 3 child deductions — tax year 2026
(L.R. Puglia 29 dicembre 2015, n. 40, art. 3; Decreto Commissario ad acta n. 3 del 28 maggio 2026)

Primary official statutory sources (fetched 2026-12-04):
* Regione Puglia, L.R. 29 dicembre 2015, n. 40 ("Autorizzazione all'esercizio provvisorio del bilancio
  di previsione della Regione Puglia per l'anno finanziario 2016 e disposizioni in materia tributaria
  e urgenti diverse", BURP n. 167 del 30-12-2015), art. 3 ("Detrazioni all'addizionale regionale
  all'IRPEF per carichi di famiglia"), Consiglio Regionale della Puglia — Codice delle Leggi:
  `https://portale2015.consiglio.puglia.it/documentazione/leges/modulo.aspx?id=12885`
  (sha256 `0db587ed273705b31e3f182925cad34dc477717d27a295afadf0bce6ce6957cd`).
* MEF — Dipartimento delle Finanze, Addizionale regionale all'IRPEF 2026 — Regione Puglia (codice 14),
  Delibera 1 (Data di pubblicazione `29-MAG-26`), reporting **Decreto n. 3 del 28 maggio 2026**
  adottato dal Presidente della Regione Puglia in qualità di Commissario ad acta ai sensi dell'art. 1,
  comma 174, della Legge n. 311/2004 (copertura disavanzo SSR 4° trimestre 2025) and confirming
  **Art. 3 della L.R. 29 dicembre 2015, n. 40** in force for 2026:
  `https://www1.finanze.gov.it/finanze2/dipartimentopolitichefiscali/fiscalitalocale/addregirpef/addregirpef.php?reg=14&anno=2026&delibera=1`
  (sha256 `f5a0d889ddd630e33825d5a2193706be665abea6f668f06c1d6dbe6f1dd5a18a`).
* D.Lgs. 6 maggio 2011, n. 68, art. 6 cc. 1, 5, 6, 8 (Normattiva `vig=2026-07-01`,
  sha256 `228320dbf087480062f1aecbca57852e1daa0c10ef106ac17db8bb125325dc75`):
  base regional surtax rate `1,23 per cento`; family deductions under art. 6 c. 5 non-refundable against
  the regional surtax, with separate regional direct economic support for taxpayers lacking tax capacity.
* D.Lgs. 15 dicembre 1997, n. 446, art. 50 cc. 1, 2, 5 (Normattiva `vig=2026-07-01`,
  sha256 `8b07dcfe0b5e10e34d3b0021a0cef7b5d895e3d259c6edaa163b1d2124faa667`):
  base equals IRPEF `imponibile`; due only if net IRPEF `risulta dovuta` (`netta > 0`);
  fiscal domicile on 1 January.
* D.P.R. 22 dicembre 1986, n. 917 (TUIR), art. 12 cc. 1(c), 2, 4 e art. 24 c. 3
  (held official Normattiva `vig=2026-11-26`, `dependent_tuir12_2026_c14.html`,
  sha256 `b239ea8b4631507eb55b366824a830454b97e3bee57c99e009df8f36f9849723`).

Operative Italian text (2026 figures):
* Decreto n. 3 del 28 maggio 2026 (Commissario ad acta, art. 1 c. 174 L. 311/2004), 2026 progressive
  brackets (MEF Delibera 1, published 29-MAG-26, superseding L.R. 8/2022 rates of 1,33/1,43/1,63/1,85%):
  - fino a 15.000,00 euro: `1,33%` (133 bp);
  - oltre 15.000,00 e fino a 28.000,00 euro: `2,13%` (213 bp);
  - oltre 28.000,00 e fino a 50.000,00 euro: `3,23%` (323 bp);
  - oltre 50.000,00 euro: `3,33%` (333 bp).
* L.R. Puglia 29 dicembre 2015, n. 40, art. 3 cc. 1–2:
  "1. A decorrere dal periodo d'imposta 2016, le detrazioni previste dall'articolo 12, comma 1, lettera c),
   del d.P.R. 917/1986 sono maggiorate, nell'ambito dell'addizionale regionale all'IRPEF e secondo quanto
   previsto dall'articolo 6, comma 5, del d.lgs. 68/2011, dei seguenti importi:
   a) 20 euro per i contribuenti con più di tre figli a carico, per ciascun figlio, a partire dal primo,
      compresi i figli naturali riconosciuti, i figli adottivi o affidati;
   b) la detrazione spettante ai sensi della lettera a) è aumentata di un importo pari a 375 euro per ogni
      figlio con diversa abilità ai sensi dell'articolo 3 della legge 5 febbraio 1992, n. 104 ...
   2. Ai fini della spettanza e della ripartizione delle detrazioni si applicano le disposizioni previste
      dall'articolo 12, comma 1, lettera c) e comma 2, del d.P.R. 917/1986."
* TUIR art. 12 c. 1(c) (in force 2026, post-D.Lgs. 230/2021 and L. 207/2024):
  "950 euro per ciascun figlio ... di età pari o superiore a 21 anni ma inferiore a 30 anni, nonché per
   ciascun figlio di età pari o superiore a 30 anni con disabilità accertata ai sensi dell'articolo 3 della
   legge 5 febbraio 1992, n. 104."
  Children under age 21 (including disabled minors) are outside TUIR art. 12 c. 1(c), so under the literal
  cross-reference of L.R. Puglia 40/2015 art. 3 cc. 1–2 they confer no entitlement to the regional child
  surtax deductions. In addition, lett. b) ("la detrazione spettante ai sensi della lettera a) è aumentata
  di un importo pari a 375 euro") increases the lett. a) deduction only when the taxpayer has > 3 qualifying
  children under TUIR art. 12 c. 1(c) & c. 2.

Conditions checklist:
1. Tax year 2026: modelled (`g.year == 2026`).
2. Puglia fiscal domicile (`region` in `IT-75` / `IT75` / `Puglia` / `Apulia` / `Regione Puglia`):
   modelled (`ITTax.LocalScope.select` omits regional surtax for Puglia, so no double-counting occurs).
3. IRPEF due after deductions (`netta > 0`, D.Lgs. 446/1997 art. 50 c. 2): modelled.
4. Progressive 2026 Puglia surtax brackets (Decreto Commissario ad acta n. 3/2026) on IRPEF `imponibile`:
   modelled.
5. Child age and disability scope under L.R. 40/2015 art. 3 c. 2 -> TUIR art. 12 c. 1(c) (age 21..29, or
   30+ with Art. 3 L. 104/1992 disability; age < 21 excluded): modelled via `children[].age` and child
   disability flag `itDependentDisabilityArticle3` (aliases `disabilityArticle3`, `disabled`).
6. Child dependent income limit (TUIR art. 12 c. 2: <= EUR 4,000 if age <= 24, <= EUR 2,840.51 otherwise):
   modelled via optional child key `income` (EUR; assumed dependent if omitted).
7. More than 3 qualifying children (`nQual > 3`, i.e. >= 4) for lett. a) EUR 20/child and lett. b)
   +EUR 375/disabled qualifying child increase to lett. a): modelled.
8. Taxpayer income-ratio entitlement ceiling (TUIR art. 12 c. 1(c) & c. 4: `0 < r4 (d - r) d < 10000`
   with `d = 95,000 + 15,000 * (nQual - 1)`): modelled; fixed regional EUR 20 / EUR 375 amounts are not
   prorated by the income ratio.
9. Parent allocation (TUIR art. 12 c. 1(c): 100% single / dependent spouse; 50/50 married two-earner; or
   100% to higher-earning parent by agreement): modelled; optional household input key
   `itChildDeductionHigherEarner` (Bool).
10. Non-resident adults (TUIR art. 24 c. 3): modelled (`allAdultsNonResident` denies family deductions).
11. Non-refundability against regional surtax (D.Lgs. 68/2011 art. 6 c. 5–6): modelled
    (`pos (grossCents - dedCents)`).
12. Monthly proration (TUIR art. 12 c. 3), legal separation / custody allocation, non-EU foreign-resident
    children (TUIR art. 12 c. 2-bis), direct regional economic support for tax-capacity shortfall
    (L.R. 40/2015 art. 3 cc. 3–4, DGR implementing grant), and Puglia municipal surtax:
    not modelled (noted in `unsupported`).

Optional new input keys (shared with IT regional surtax modules):
* `household.children[].itDependentDisabilityArticle3` (Bool, existing IT key; aliases `disabilityArticle3`, `disabled`):
  Article 3 L. 104/1992 legally established disability.
* `household.children[].income` (Int, EUR): child's own gross income for the TUIR art. 12 c. 2 ceiling.
* `household.itChildDeductionHigherEarner` (Bool): parent agreement to allocate 100% of child deduction
  to the higher-earning married spouse (TUIR art. 12 c. 1(c)).
-/

namespace ItGlobal.Y2026.Req88PugliaSurtax
open TaxKernel TaxKernel.Global Lean

/-- Sub-national region string extracted from household JSON or top-level JSON, lowercased and trimmed. -/
def regionStr (g : CanonGlobal) : String :=
  let r1 := (TaxKernel.K.«region».str g.household.raw).trimAscii.toString
  let r2 := if r1.isEmpty then (TaxKernel.K.«region».str g.raw).trimAscii.toString else r1
  let r3 := if r2.isEmpty then (TaxKernel.K.«region».str (g.raw.getObjValD TaxKernel.K.«household».name)).trimAscii.toString else r2
  r3.toLower

/-- True when the household's fiscal domicile is in Regione Puglia (`IT-75`). -/
def isPuglia (g : CanonGlobal) : Bool :=
  let r := regionStr g
  r == "it-75" || r == "it75" || r == "puglia" || r == "apulia" || r == "regione puglia"

/-- True when the standalone Puglia 2026 regional IRPEF surtax family applies. -/
def on (g : CanonGlobal) : Bool :=
  g.year == 2026 && g.entity == .household && !g.household.adults.isEmpty && isPuglia g

/-- Decreto Commissario ad acta n. 3 del 28 maggio 2026 (art. 1 c. 174 L. 311/2004; MEF Delibera 1
    pubblicata 29-MAG-26): 2026 progressive Puglia regional IRPEF surtax brackets (cents, basis points). -/
def pugliaSched26 : Schedule :=
  Schedule.ofUpper
    [(ITTax26.eur 15000, 133), (ITTax26.eur 28000, 213), (ITTax26.eur 50000, 323)]
    333

-- provenance: property (well-formedness of the parameter record)
theorem pugliaSched26_valid : TaxKernel.Schedule.wf pugliaSched26 = true := by decide

/-- Gross 2026 Puglia regional IRPEF surtax in cents for an IRPEF taxable base (in cents), before deductions. -/
def grossSurtaxCents (imponibileCents : Int) : Int :=
  if imponibileCents ≤ 0 then 0
  else pugliaSched26.tax Rule.unitHalfUp imponibileCents

/-- L.R. Puglia 40/2015 art. 3 c. 1 lett. a): EUR 20.00 per qualifying child when > 3 qualifying children. -/
def largeFamilyPerChildCents : Int := ITTax26.eur 20

/-- L.R. Puglia 40/2015 art. 3 c. 1 lett. b): +EUR 375.00 increase to the lett. a) deduction per
    qualifying child with Art. 3 L. 104/1992 disability. -/
def disabledChildIncreaseCents : Int := ITTax26.eur 375

/-- Child-level Article 3 L. 104/1992 disability flag from child JSON. -/
def childDisabled (cj : Json) : Bool :=
  TaxKernel.K.«itDependentDisabilityArticle3».bool cj
  || TaxKernel.K.«disabilityArticle3».bool cj
  || TaxKernel.K.«disabled».bool cj

/-- TUIR art. 12 c. 2 dependent-income eligibility for a child (omitted `income` assumed dependent). -/
def childIncomeDependent (age : Nat) (cj : Json) : Bool :=
  match cj.getObjVal? TaxKernel.K.«income».name with
  | .error _ => true
  | .ok Json.null => true
  | .ok _ =>
    let incCents := ITTax26.eur (pos (TaxKernel.K.«income».int cj))
    let limit := if age ≤ 24 then ITTax26.eur 4000 else ITTax26.caricoLimit
    incCents ≤ limit

/-- Children JSON array from the household record (falling back to top-level raw household if needed). -/
def childrenJson (g : CanonGlobal) : List Json :=
  let a1 := TaxKernel.K.«children».arr g.household.raw
  if !a1.isEmpty then a1.toList
  else (TaxKernel.K.«children».arr (g.raw.getObjValD TaxKernel.K.«household».name)).toList

/-- Count `(nQual, nQualDisabled)` of children qualifying under L.R. Puglia 40/2015 art. 3 c. 2
    -> TUIR art. 12 c. 1(c) & c. 2 (age 21..29, or 30+ with Art. 3 L. 104/1992 disability;
    children under age 21 are excluded). -/
def qualifyingChildCounts (children : List Child) (cJson : List Json) : Nat × Nat :=
  children.zipIdx.foldl (fun (nQ, nD) (k, idx) =>
    let cj := cJson.getD idx Json.null
    let dis := childDisabled cj
    let dep := childIncomeDependent k.age cj
    let qual := dep && (21 ≤ k.age && (k.age < 30 || dis))
    if qual then (nQ + 1, if dis then nD + 1 else nD) else (nQ, nD)
  ) (0, 0)

/-- Full household Puglia L.R. 40/2015 art. 3 c. 1 deduction in cents (before parent split and capienza).
    Lett. a) grants EUR 20 per qualifying child only when `nQual > 3` (>= 4); lett. b) increases
    "la detrazione spettante ai sensi della lettera a)" by EUR 375 per qualifying disabled child. -/
def fullDeductionCents (nQual nQualDisabled : Nat) : Int :=
  if nQual > 3 then
    (nQual : Int) * largeFamilyPerChildCents
    + (nQualDisabled : Int) * disabledChildIncreaseCents
  else 0

/-- TUIR art. 12 c. 1(c) & c. 4 income-ratio entitlement check (`0 < r4 (d - r) d < 10000`). -/
def incomeEntitled (nQual : Nat) (redditoRifCents : Int) : Bool :=
  if nQual = 0 then false else
  let d := ITTax26.figlioBase + ITTax26.figlioStep * ((nQual : Int) - 1)
  let q := ITTax26.r4 (d - redditoRifCents) d
  0 < q && q < 10000

/-- Optional TUIR art. 12 c. 1(c) parent agreement assigning 100% to the higher-earning married spouse. -/
def higherEarnerAgreement (g : CanonGlobal) : Bool :=
  TaxKernel.K.«itChildDeductionHigherEarner».bool g.household.raw
  || TaxKernel.K.«itChildDeductionHigherEarner».bool (g.raw.getObjValD TaxKernel.K.«household».name)
  || TaxKernel.K.«itChildDeductionHigherEarner».bool g.raw

/-- Parent allocation percentage (0, 50, or 100) for adult `i` under TUIR art. 12 c. 1(c). -/
def adultSharePct (married higherEarner : Bool) (people : List (ITTax26.Person × ITTax26.Irpef × Int × Int × Int))
    (i : Nat) (p : ITTax26.Person) : Int :=
  if married && higherEarner then
    match people with
    | [(_, t0, _, _, _), (_, t1, _, _, _)] =>
      if t1.redditoRif > t0.redditoRif then (if i == 1 then 100 else 0)
      else (if i == 0 then 100 else 0)
    | _ => p.kids2129Share
  else p.kids2129Share

/-- Per-adult `(grossCents, dedCents, netCents, baseCents)` computation for a Puglia 2026 household. -/
def adultBreakdown (args : List String) (g : CanonGlobal) : List (Int × Int × Int × Int) :=
  let c : HouseholdLine := { g.household with year := 2026 }
  let res := ITTax26.computeBest args c
  let nonRes := ITTax26.allAdultsNonResident c.raw
  let (nQual, nQualDis) := qualifyingChildCounts c.children (childrenJson g)
  let fullDed := fullDeductionCents nQual nQualDis
  let hiAgree := higherEarnerAgreement g
  res.people.zipIdx.map fun ((p, t, _, _, _), i) =>
    if !t.dovuta then (0, 0, 0, 0)
    else
      let baseC := pos t.imponibile
      let grossC := grossSurtaxCents baseC
      let sharePct := adultSharePct c.married hiAgree res.people i p
      let dedC :=
        if nonRes || fullDed ≤ 0 || !incomeEntitled nQual t.redditoRif then 0
        else divR .halfUp (fullDed * sharePct) 100
      let netC := pos (grossC - dedC)
      (grossC, dedC, netC, baseC)

/-- Household totals `(grossBaseEur, grossSurtaxEur, dedAppliedEur, netSurtaxEur)`. -/
def householdTotals (args : List String) (g : CanonGlobal) : Int × Int × Int × Int :=
  let rows := adultBreakdown args g
  let grossC := rows.foldl (fun a (gr, _, _, _) => a + gr) 0
  let netC := rows.foldl (fun a (_, _, nt, _) => a + nt) 0
  let baseC := rows.foldl (fun a (_, _, _, b) => a + b) 0
  let dedAppC := pos (grossC - netC)
  (divR .halfUp baseC 100, divR .halfUp grossC 100, divR .halfUp dedAppC 100, divR .halfUp netC 100)

def statute (g : CanonGlobal) : String :=
  let (nQual, nQualDis) := qualifyingChildCounts g.household.children (childrenJson g)
  let nAll := g.household.children.length
  "Regione Puglia Decreto Commissario ad acta n. 3 del 28 maggio 2026 (art. 1 c. 174 L. 311/2004; MEF Delibera 1 del 29-MAG-26): "
  ++ "addizionale regionale IRPEF 2026 (1,33% <=15.000; 2,13% 15.000-28.000; 3,23% 28.000-50.000; 3,33% >50.000); "
  ++ "L.R. Puglia 29 dicembre 2015, n. 40, art. 3 cc. 1-2 (EUR 20/figlio con >3 figli a carico; +EUR 375/figlio disabile L. 104/1992 art. 3 in aumento alla detrazione lett. a); "
  ++ "rinvio a TUIR art. 12 c. 1 lett. c) e c. 2: figli 21-29 anni o 30+ disabili; minori <21 esclusi); "
  ++ "D.Lgs. 446/1997 art. 50 c. 2 (dovuta solo se IRPEF netta > 0); D.Lgs. 68/2011 art. 6 cc. 5-6 (non rimborsabile)"
  ++ s!"; children={nAll}, qualifying_tuir12_1c={nQual}, qualifying_disabled={nQualDis}"

def family : Family :=
  { name := "1100 Addizionale regionale IRPEF Puglia (L.R. 40/2015 art. 3; Decr. Comm. 3/2026)", covers := [.pit],
    run := fun args g _ =>
      if !on g then [] else
      let (baseEur, grossEur, _, netEur) := householdTotals args g
      if grossEur ≤ 0 then [] else
      [charge .pit "Addizionale regionale IRPEF Puglia (L.R. 40/2015 art. 3; Decr. Comm. 3/2026)"
        baseEur id (fun _ => grossEur)
        (credit := pos (grossEur - netEur))
        (level := .state)
        (event := "annual Puglia regional IRPEF surtax net of L.R. 40/2015 art. 3 child deductions")
        (statute := statute g)] }

def unsupported (g : CanonGlobal) : List String :=
  if !on g then [] else
  ["1100 Puglia regional IRPEF surtax (L.R. Puglia 40/2015 art. 3; Decreto Commissario ad acta n. 3/2026, 2026): art. 3 cc. 1-2 tie entitlement and allocation to TUIR art. 12 c. 1(c) and c. 2, so children under age 21 (including disabled minors) do not qualify for the art. 3 child deductions; monthly proration (TUIR art. 12 c. 3), legal separation/custody rules, non-EU foreign-resident children (TUIR art. 12 c. 2-bis), direct economic support for insufficient tax capacity (L.R. 40/2015 art. 3 cc. 3-4), and Puglia municipal surtax are not modelled"]

-- Statutory unit guards (2026 brackets and L.R. Puglia 40/2015 art. 3 cc. 1-2)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard grossSurtaxCents (ITTax26.eur 0) == 0
#guard grossSurtaxCents (ITTax26.eur 15000) == 19950
#guard grossSurtaxCents (ITTax26.eur 28000) == 47640
#guard grossSurtaxCents (ITTax26.eur 50000) == 118700
#guard grossSurtaxCents (ITTax26.eur 60000) == 152000
-- IT_pug3 imponibile = EUR 31,678.50 -> 199.50 + 276.90 + 118.82 = EUR 595.22
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard grossSurtaxCents 3167850 == 59522

-- Qualifying child counts under TUIR art. 12(1)(c): minors (<21) excluded even if disabled
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard qualifyingChildCounts [{ age := 7 }, { age := 10 }] [] == (0, 0)
#guard qualifyingChildCounts [{ age := 5 }, { age := 7 }, { age := 10 }, { age := 12 }] [] == (0, 0)
#guard qualifyingChildCounts [{ age := 5 }, { age := 7 }, { age := 10 }, { age := 12 }]
  [Json.mkObj [("itDependentDisabilityArticle3", true)], Json.mkObj [], Json.mkObj [], Json.mkObj []] == (0, 0)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard qualifyingChildCounts [{ age := 21 }, { age := 23 }, { age := 25 }, { age := 27 }] [] == (4, 0)
#guard qualifyingChildCounts [{ age := 21 }, { age := 23 }, { age := 25 }, { age := 32 }]
  [Json.mkObj [], Json.mkObj [], Json.mkObj [], Json.mkObj [("itDependentDisabilityArticle3", true)]] == (4, 1)
#guard qualifyingChildCounts [{ age := 21 }, { age := 23 }, { age := 25 }, { age := 32 }]
  [Json.mkObj [], Json.mkObj [], Json.mkObj [], Json.mkObj [("itDependentDisabilityArticle3", false)]] == (3, 0)
-- TUIR art. 12 c. 2 income ceiling: <= 4,000 for age <= 24; <= 2,840.51 for age > 24
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard qualifyingChildCounts [{ age := 23 }, { age := 26 }]
  [Json.mkObj [("income", 3500)], Json.mkObj [("income", 3500)]] == (1, 0)

-- Full deduction amounts (cents): requires > 3 qualifying children for both lett. a) and lett. b)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard fullDeductionCents 0 0 == 0
#guard fullDeductionCents 3 0 == 0
#guard fullDeductionCents 3 1 == 0
#guard fullDeductionCents 4 0 == 8000
#guard fullDeductionCents 4 1 == 45500
#guard fullDeductionCents 5 2 == 85000

-- Income-ratio entitlement cutoff (TUIR art. 12 c. 1(c) & c. 4)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard incomeEntitled 4 3167850 == true
#guard incomeEntitled 4 (ITTax26.eur 140000) == false
#guard incomeEntitled 4 (ITTax26.eur 139990) == false -- 10/140000 = 0.00007 -> 0.0000
#guard incomeEntitled 4 (ITTax26.eur 139980) == true  -- 20/140000 = 0.00014 -> 0.0001

end ItGlobal.Y2026.Req88PugliaSurtax
