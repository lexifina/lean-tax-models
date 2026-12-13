import TaxKernel.Global
import ItGlobal.Y2026.PitLine
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# Piedmont regional IRPEF surtax and family deductions — tax year 2026 (L.R. Piemonte 4/2022 artt. 1–2)

Primary official statutory sources (fetched 2026-12-04):
* Regione Piemonte, L.R. 28 marzo 2022, n. 4 ("Disposizioni in materia di addizionale regionale all'imposta sul
  reddito delle persone fisiche"), artt. 1 e 2, testo vigente coordinato con L.R. 16/2025, L.R. 20/2025 e
  L.R. 17/2026 (Arianna — Banca Dati Normativa del Consiglio Regionale del Piemonte):
  `http://arianna.cr.piemonte.it/iterlegcoordweb/dettaglioLegge.do?urnLegge=urn:nir:regione.piemonte:legge:2022;4`
  (sha256 `7c90a1fefcbaa53696865dc562610051a4fd955e803d223e8098d0c9dec3022b`).
* Regione Piemonte, L.R. 23 dicembre 2025, n. 16 ("Legge di stabilità regionale 2026"), artt. 11–13
  (inserting art. 1 c. 1-bis and art. 2 c. 1-bis of L.R. 4/2022 from tax year 2026).
* D.Lgs. 6 maggio 2011, n. 68, art. 6 cc. 1, 5, 6 (Normattiva `vig=2026-07-01`):
  base regional surtax rate `1,23 per cento`; regional deductions non-refundable against regional surtax.
* D.Lgs. 15 dicembre 1997, n. 446, art. 50 cc. 2, 5 (Normattiva `vig=2026-07-01`):
  base equals IRPEF `imponibile`; due only if IRPEF `al netto delle detrazioni ... risulta dovuta` (`netta > 0`);
  fiscal domicile on 1 January.
* D.P.R. 22 dicembre 1986, n. 917 (TUIR), art. 12 cc. 1(c), 2, 2-bis, 3, 4, 4-bis, 4-ter and art. 24 c. 3
  (held official Normattiva `vig=2026-07-01`, `it_tuir_art12_2026_adj12.html`).

Operative Italian text (2026 figures):
* L.R. Piemonte 4/2022 art. 1 c. 1 & c. 1-bis + D.Lgs. 68/2011 art. 6 c. 1 (progressive brackets):
  - fino a euro 15.000,00: 1,23% + 0,39% = 1,62% (162 bp);
  - oltre euro 15.000,00 e fino a euro 28.000,00: 1,23% + 0,90% + 0,55% = 2,68% (268 bp) [art. 1 c. 1-bis lett. a), 2026-2027];
  - oltre euro 28.000,00 e fino a euro 50.000,00: 1,23% + 1,52% + 0,56% = 3,31% (331 bp) [art. 1 c. 1-bis lett. b), 2026-2028];
  - oltre euro 50.000,00: 1,23% + 2,10% = 3,33% (333 bp).
* L.R. Piemonte 4/2022 art. 2 c. 1-bis (from tax year 2026):
  "1-bis. A decorrere dal periodo di imposta 2026, si applicano le seguenti detrazioni:
   a) euro 100,00 per i contribuenti con più di due figli a carico, per ciascun figlio, a partire dal primo,
      compresi i figli naturali riconosciuti, i figli adottivi o affidati;
   b) euro 500,00 per i contribuenti con figli a carico, portatori di handicap ai sensi dell'articolo 3 della
      legge 5 febbraio 1992, n. 104 ..., per ciascun figlio, compresi i figli naturali riconosciuti, i figli
      adottivi o affidati."
* L.R. Piemonte 4/2022 art. 2 c. 2:
  "2. Ai fini della spettanza e della ripartizione delle detrazioni si applicano le disposizioni indicate
   nell'articolo 12, comma 1, lettera c), e commi seguenti del decreto del Presidente della Repubblica 917/1986."
* TUIR art. 12 c. 1(c) (in force 2026, post-D.Lgs. 230/2021 and L. 207/2024):
  "di età pari o superiore a 21 anni ma inferiore a 30 anni, nonché per ciascun figlio di età pari o superiore
   a 30 anni con disabilità accertata ai sensi dell'articolo 3 della legge 5 febbraio 1992, n. 104".
  Children under age 21 (including minors with Article 3 L. 104/1992 disability) are outside TUIR art. 12(1)(c),
  so under the literal cross-reference of L.R. Piemonte 4/2022 art. 2 c. 2 they do not confer entitlement to
  the art. 2 c. 1-bis deductions.

Conditions checklist:
1. Tax year 2026: modelled (`g.year == 2026`).
2. Piedmont fiscal domicile (`region` in `IT-21` / `Piemonte` / `Piedmont`): modelled (`ITTax.LocalScope.select`
   omits regional surtax for Piedmont, so no double-counting occurs).
3. IRPEF due after deductions (`netta > 0`, D.Lgs. 446/1997 art. 50 c. 2): modelled.
4. Progressive 2026 Piedmont surtax brackets on IRPEF `imponibile`: modelled.
5. Child age and disability scope under TUIR art. 12 c. 1(c) (age 21..29, or 30+ with Art. 3 L. 104 disability;
   age < 21 excluded): modelled via `children[].age` and child disability flag `itDependentDisabilityArticle3`
   (aliases `disabilityArticle3`, `disabled`).
6. Child dependent income limit (TUIR art. 12 c. 2: <= EUR 4,000 if age <= 24, <= EUR 2,840.51 otherwise):
   modelled via optional child key `income` (EUR; assumed dependent if omitted).
7. Taxpayer income-ratio entitlement ceiling (TUIR art. 12 c. 1(c) & c. 4: `redditoRif < 95,000 + 15,000 * (n - 1)`
   with `0 < r4 (d - r) d < 10000`): modelled; fixed regional EUR 100 / EUR 500 amounts are not prorated by ratio.
8. Parent allocation (TUIR art. 12 c. 1(c): 100% single / dependent spouse; 50/50 married two-earner; or 100% to
   higher-earning parent by agreement): modelled; optional household input key `itChildDeductionHigherEarner` (Bool).
9. Non-resident adults (TUIR art. 24 c. 3): modelled (`allAdultsNonResident` denies family deductions).
10. Non-refundability (D.Lgs. 68/2011 art. 6 c. 6): modelled (`pos (grossCents - adultDedCents)`).
11. Monthly proration (TUIR art. 12 c. 3), legal separation / custody allocation, non-EU foreign-resident children
    (TUIR art. 12 c. 2-bis), and Piedmont municipal surtax: not modelled (noted in `unsupported`).

Optional new input keys:
* `household.children[].itDependentDisabilityArticle3` (Bool, existing IT key; aliases `disabilityArticle3`, `disabled`):
  Article 3 L. 104/1992 legally established disability.
* `household.children[].income` (Int, EUR): child's own gross income for the TUIR art. 12 c. 2 ceiling.
* `household.itChildDeductionHigherEarner` (Bool): parent agreement to allocate 100% of child deduction to the
  higher-earning married spouse (TUIR art. 12 c. 1(c)).
-/

namespace ItGlobal.Y2026.Req78PiedmontSurtax
open TaxKernel TaxKernel.Global Lean

/-- Sub-national region string extracted from household JSON or top-level JSON, lowercased and trimmed. -/
def regionStr (g : CanonGlobal) : String :=
  let r1 := (TaxKernel.K.«region».str g.household.raw).trimAscii.toString
  let r2 := if r1.isEmpty then (TaxKernel.K.«region».str g.raw).trimAscii.toString else r1
  let r3 := if r2.isEmpty then (TaxKernel.K.«region».str (g.raw.getObjValD TaxKernel.K.«household».name)).trimAscii.toString else r2
  r3.toLower

/-- True when the household's fiscal domicile is in Regione Piemonte (`IT-21`). -/
def isPiedmont (g : CanonGlobal) : Bool :=
  let r := regionStr g
  r == "it-21" || r == "it21" || r == "piemonte" || r == "piedmont" || r == "regione piemonte"

/-- True when the standalone Piedmont 2026 regional IRPEF surtax family applies. -/
def on (g : CanonGlobal) : Bool :=
  g.year == 2026 && g.entity == .household && !g.household.adults.isEmpty && isPiedmont g

/-- L.R. Piemonte 4/2022 art. 1 cc. 1, 1-bis + D.Lgs. 68/2011 art. 6 c. 1 (2026 progressive brackets, cents). -/
def piedmontSched26 : Schedule :=
  Schedule.ofUpper
    [(ITTax26.eur 15000, 162), (ITTax26.eur 28000, 268), (ITTax26.eur 50000, 331)]
    333

-- provenance: property (well-formedness of the parameter record)
theorem piedmontSched26_valid : TaxKernel.Schedule.wf piedmontSched26 = true := by decide

/-- Gross 2026 Piedmont regional IRPEF surtax in cents for an IRPEF taxable base (in cents), before deductions. -/
def grossSurtaxCents (imponibileCents : Int) : Int :=
  if imponibileCents ≤ 0 then 0
  else piedmontSched26.tax Rule.unitHalfUp imponibileCents

/-- L.R. Piemonte 4/2022 art. 2 c. 1-bis lett. a): EUR 100.00 per qualifying child when > 2 qualifying children. -/
def largeFamilyPerChildCents : Int := ITTax26.eur 100

/-- L.R. Piemonte 4/2022 art. 2 c. 1-bis lett. b): EUR 500.00 per qualifying child with Art. 3 L. 104 disability. -/
def disabledChildPerChildCents : Int := ITTax26.eur 500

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

/-- Count `(nQual, nQualDisabled)` of children qualifying under L.R. Piemonte 4/2022 art. 2 c. 2
    -> TUIR art. 12 c. 1(c) & c. 2 (age 21..29, or 30+ with Art. 3 L. 104 disability; age < 21 excluded). -/
def qualifyingChildCounts (children : List Child) (cJson : List Json) : Nat × Nat :=
  children.zipIdx.foldl (fun (nQ, nD) (k, idx) =>
    let cj := cJson.getD idx Json.null
    let dis := childDisabled cj
    let dep := childIncomeDependent k.age cj
    let qual := dep && (21 ≤ k.age && (k.age < 30 || dis))
    if qual then (nQ + 1, if dis then nD + 1 else nD) else (nQ, nD)
  ) (0, 0)

/-- Full household Piedmont art. 2 c. 1-bis deduction in cents (before parent split and capienza). -/
def fullDeductionCents (nQual nQualDisabled : Nat) : Int :=
  (if nQual > 2 then (nQual : Int) * largeFamilyPerChildCents else 0)
  + (nQualDisabled : Int) * disabledChildPerChildCents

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

/-- Per-adult `(grossCents, dedCents, netCents, baseCents)` computation for a Piedmont 2026 household. -/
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
        if nonRes || nQual == 0 || !incomeEntitled nQual t.redditoRif then 0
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
  "Regione Piemonte L.R. 28 marzo 2022, n. 4, art. 1 cc. 1 e 1-bis (mod. L.R. 16/2025 art. 11) e D.Lgs. 68/2011 art. 6 c. 1: "
  ++ "addizionale regionale IRPEF 2026 (1,62% <=15.000; 2,68% 15.000-28.000; 3,31% 28.000-50.000; 3,33% >50.000); "
  ++ "L.R. 4/2022 art. 2 c. 1-bis (mod. L.R. 16/2025 art. 12: EUR 100/figlio con >2 figli; EUR 500/figlio disabile L. 104/1992 art. 3) "
  ++ "e art. 2 c. 2 (rinvio a TUIR art. 12 c. 1 lett. c) e commi seguenti: figli 21-29 anni o 30+ disabili; minori <21 esclusi); "
  ++ "D.Lgs. 446/1997 art. 50 c. 2 (dovuta solo se IRPEF netta > 0); D.Lgs. 68/2011 art. 6 c. 6 (non rimborsabile)"
  ++ s!"; children={nAll}, qualifying_tuir12_1c={nQual}, qualifying_disabled={nQualDis}"

def family : Family :=
  { name := "1100 Addizionale regionale IRPEF Piemonte (L.R. 4/2022 artt. 1-2)", covers := [.pit],
    run := fun args g _ =>
      if !on g then [] else
      let (baseEur, grossEur, _, netEur) := householdTotals args g
      if grossEur ≤ 0 then [] else
      [charge .pit "Addizionale regionale IRPEF Piemonte (L.R. 4/2022 artt. 1-2)"
        baseEur id (fun _ => grossEur)
        (credit := pos (grossEur - netEur))
        (level := .state)
        (event := "annual Piedmont regional IRPEF surtax net of art. 2 family deductions")
        (statute := statute g)] }

def unsupported (g : CanonGlobal) : List String :=
  if !on g then [] else
  ["1100 Piedmont regional IRPEF surtax (L.R. Piemonte 4/2022 artt. 1-2, 2026): art. 2 c. 2 ties entitlement and allocation to TUIR art. 12 c. 1(c) and following paragraphs, so children under age 21 (including disabled minors) do not qualify for the art. 2 c. 1-bis deductions; monthly proration (TUIR art. 12 c. 3), legal separation/custody rules, non-EU foreign-resident children (TUIR art. 12 c. 2-bis), and Piedmont municipal surtax are not modelled"]

-- Statutory unit guards (2026 brackets and L.R. Piemonte 4/2022 art. 2 c. 1-bis & c. 2)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard grossSurtaxCents (ITTax26.eur 0) == 0
#guard grossSurtaxCents (ITTax26.eur 15000) == 24300
#guard grossSurtaxCents (ITTax26.eur 28000) == 59140
#guard grossSurtaxCents (ITTax26.eur 50000) == 131960
#guard grossSurtaxCents (ITTax26.eur 60000) == 165260
-- IT_pie2 imponibile = EUR 40,729.50 -> 243.00 + 348.40 + 421.35 = EUR 1,012.75
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard grossSurtaxCents 4072950 == 101275

-- Qualifying child counts under TUIR art. 12(1)(c): minors (<21) excluded even if disabled
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard qualifyingChildCounts [{ age := 8 }, { age := 10 }, { age := 12 }] [] == (0, 0)
#guard qualifyingChildCounts [{ age := 22 }, { age := 24 }, { age := 26 }] [] == (3, 0)
#guard qualifyingChildCounts [{ age := 10 }] [Json.mkObj [("itDependentDisabilityArticle3", true)]] == (0, 0)
#guard qualifyingChildCounts [{ age := 25 }] [Json.mkObj [("itDependentDisabilityArticle3", true)]] == (1, 1)
#guard qualifyingChildCounts [{ age := 35 }] [Json.mkObj [("itDependentDisabilityArticle3", true)]] == (1, 1)
#guard qualifyingChildCounts [{ age := 35 }] [Json.mkObj [("itDependentDisabilityArticle3", false)]] == (0, 0)
#guard qualifyingChildCounts [{ age := 22 }, { age := 25 }, { age := 32 }]
  [Json.mkObj [], Json.mkObj [], Json.mkObj [("itDependentDisabilityArticle3", true)]] == (3, 1)
-- TUIR art. 12 c. 2 income ceiling: <= 4,000 for age <= 24; <= 2,840.51 for age > 24
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard qualifyingChildCounts [{ age := 23 }, { age := 26 }]
  [Json.mkObj [("income", 3500)], Json.mkObj [("income", 3500)]] == (1, 0)

-- Full deduction amounts (cents)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard fullDeductionCents 0 0 == 0
#guard fullDeductionCents 2 0 == 0
#guard fullDeductionCents 3 0 == 30000
#guard fullDeductionCents 4 0 == 40000
#guard fullDeductionCents 1 1 == 50000
#guard fullDeductionCents 3 1 == 80000

-- Income-ratio entitlement cutoff (TUIR art. 12 c. 1(c) & c. 4)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard incomeEntitled 3 4072950 == true
#guard incomeEntitled 3 (ITTax26.eur 125000) == false
#guard incomeEntitled 1 (ITTax26.eur 95000) == false
#guard incomeEntitled 1 (ITTax26.eur 94999) == false  -- 1/95000 = 0.00001 -> 0.0000 (art. 12 c. 4)
#guard incomeEntitled 1 (ITTax26.eur 94990) == true   -- 10/95000 = 0.0001

end ItGlobal.Y2026.Req78PiedmontSurtax
