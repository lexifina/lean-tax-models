import TaxKernel.World

-- Copied from the vendored 1.x `McTax/Basic.lean` by y2026/tools/pit_copy.py (namespace McTax26); only the
-- 2026 parameters are patched (marked `-- Y2026`). Never edit the vendored original.
/-!
# Monaco 2025: no personal income tax on residents' wages (French nationals excepted); employee contributions

Sources (read 2026-11-20; `mc/law/`). Access tier B: the rates and ceilings come from the Caisses Sociales de
Monaco's published tables (official secondary), in the Internet Archive copies of their page "Cotisations" for an
employer (captures 2025-04-21, 2025-09-10 and 2025-12-15, `csm_cotis_*.txt`); the ordonnances and arrêtés
ministériels that fix them were not read.
* C.A.R. (Caisse Autonome des Retraites), employee "Salarié 01/10/2024 6,15 % 0,70 % - 6,85 %"; ceiling "C.A.R.
  01/10/2024 6 028,00 €" a month, and "C.A.R. 01/10/2025 6 112,00 €" (the rate unchanged at 6,85 %).
* Assurance chômage: "Salarié 01/01/2025 2,40 %" (and from 01/05/2025, unchanged); ceiling "15 700,00 €" a month
  (from 01/01/2025 and 01/05/2025; four French social security ceilings).
* CMRC (complementary pensions): Tranche A ceiling "3.947 €" (from 1 October 2024) and "3 971 €" (from 1 October
  2025); rates TA "7,87 % d'acquisition des droits" + "2,15 % non générateur de droits", TB (between TA and 8 TA)
  "21,59 %" + "2,70 %"; "Répartition de la cotisation 60 % pour l'employeur et 40 % pour le salarié".
  Employee: TA 40 % × 10,02 % = 4,008 %; TB 40 % × 24,29 % = 9,716 %.
* C.C.S.S. (health and family): employer only ("Employeur 13,15 %").
2025 = 9 months (January-September) under the October 2024 ceilings + 3 months (October-December) under the
October 2025 ceilings; wages spread evenly over 12 months.

Income tax: none of the texts read levies a tax on residents' wages; by the Franco-Monegasque tax convention of
18 May 1963 French nationals resident in Monaco pay French income tax (not modelled: `"nationality": "french"` →
`unsupported`). The absence of a Monegasque personal income tax is not established from a text read (FINDINGS F1).
-/

namespace McTax26
open TaxKernel

/-- Rates in parts per million. -/
def carRate : Int := 68500
def unempRate : Int := 24000
def cmrcA : Int := 40080      -- 40 % × (7,87 % + 2,15 %)
def cmrcB : Int := 97160      -- 40 % × (21,59 % + 2,70 %)

/-- Monthly ceilings for a period. -/
structure Period where
  months : Int
  car : Int
  unemp : Int
  ta : Int

-- Y2026: January-September 2026 under the 1.10.2025 ceilings; unemployment EUR 16,020 from 1.1.2026 (CSM tables)
def p1 : Period := { months := 9, car := 6112, unemp := 16020, ta := 3971 }
-- Y2026: October-December 2026 under the 1.10.2026 ceilings (CSM tables)
def p2 : Period := { months := 3, car := 6276, unemp := 16020, ta := 4067 }
def periods : List Period := [p1, p2]

/-- Annual wage `w` capped at a monthly ceiling `m` (annualised). -/
def capA (m w : Int) : Int := min (pos w) (12 * m)

/-- Each period's share of the year: months/12 of the annualised base × rate (ppm); ticks = € × ppm × months. -/
def carTicks (w : Int) : Int := sumInts (periods.map fun p => p.months * carRate * capA p.car w)
def unempTicks (w : Int) : Int := sumInts (periods.map fun p => p.months * unempRate * capA p.unemp w)
def cmrcTicks (w : Int) : Int :=
  sumInts (periods.map fun p => p.months * (cmrcA * capA p.ta w + cmrcB * (capA (8 * p.ta) w - capA p.ta w)))

/-- Nearest-euro conversion (half-up): CSM Spécificités de l'Assurance Chômage (« le montant de la cotisation doivent être arrondis à l'euro le plus proche »); OS n° 13.827 art. 1 & CSM DSM schema (CAR/CMRC in euro cents, never floored to whole euros). -/
def toEuros (t : Int) : Int := divR .halfUp t (12 * 1000000)

def car (w : Int) : Int := toEuros (carTicks w)
def unemp (w : Int) : Int := toEuros (unempTicks w)
def cmrc (w : Int) : Int := toEuros (cmrcTicks w)

-- Y2026: CCSS/CAMTI statutory allocations familiales (Loi n° 595 du 15 juillet 1954 arts. 1–7;
-- OS n° 1.447 du 28 décembre 1956 arts. 1, 5 bis; Loi n° 1.048 du 28 juillet 1982).
-- Period 1 (Jan–Sep 2026, 9 months; 1.10.2025 scale, CSM Lettre d'information aux Travailleurs indépendants
--   oct. 2025, an archived copy 2025-10-16, SHA-256 83a38905c9576ede75bddd38138b26e7c083221a93675338cd7833781153cefd):
--   "Avant 3 ans : 171 € ; de 3 à 6 ans : 256,50 € ; de 6 à 10 ans : 307,80 € ; 10 ans et plus : 359,10 €".
-- Period 2 (Oct–Dec 2026, 3 months; 1.10.2026 scale, CSM CCSS allocations-familiales page & Lettre d'info
--   salariés oct. 2026, SHA-256 3f4dd7510f8dd55506e5d6db667db6ded4d3c63cc6b21ac7d58bb4cb54edd9d1):
--   "0 - 3 ans : 175,10 € ; 3 - 6 ans : 262,70 € ; 6 - 10 ans : 315,20 € ; + 10 ans : 367,80 €".
-- Conditions:
--   - Qualifying activity (Loi 595 arts. 1, 3; Loi 1.048): modelled via `wages > 0 || selfEmployment > 0`
--     (paid once per household per child under OS 1.447 art. 5 bis).
--   - Monthly hours (OS 1.447 art. 1: >= 75h min, >= 145h full): not in HouseholdLine; full-time assumed.
--   - Child age (Loi 595 art. 7(2°)): modelled as `age < 21` (ages 0–15 unconditional; ages 16–20 assume
--     schooling, apprenticeship or disability as dependent children in HouseholdLine; no student flag in HouseholdLine).
--   - Residence & non-cumul (Loi 595 arts. 3, 10): Monaco resident assumed; cross-border differential not modelled.
--   - Extra-statutory social-action fund extras (allocation de rentrée, prime de scolarité, prime de fin d'année)
--     and allocations prénatales (pregnancy not in HouseholdLine) are not modelled.
/-- Monthly CCSS/CAMTI allocations familiales in euro cents per eligible child. -/
def afMonthCents (p1Scale : Bool) (age : Nat) : Int :=
  if age ≥ 21 then 0
  else if p1Scale then
    if age < 3 then 17100
    else if age < 6 then 25650
    else if age < 10 then 30780
    else 35910
  else
    if age < 3 then 17510
    else if age < 6 then 26270
    else if age < 10 then 31520
    else 36780

/-- Annual 2026 allocations familiales in euro cents for one eligible child (9 months P1 + 3 months P2). -/
def afChildCents (age : Nat) : Int :=
  p1.months * afMonthCents true age + p2.months * afMonthCents false age

/-- Annual 2026 CCSS/CAMTI allocations familiales in whole euros (half-up) for the household. -/
def allocationsFamiliales (c : HouseholdLine) : Int :=
  if c.adults.any (fun a => a.wages > 0 || a.selfEmployment > 0) then
    divR .halfUp (sumInts (c.children.map fun ch => afChildCents ch.age)) 100
  else 0

-- provenance: statute (monthly amounts anchored in anchor_McTax26_afMonthCents_o7b: 9 x 171,00 + 3 x 175,10 = 2 064,30 €; 9 x 256,50 + 3 x 262,70 = 3 096,60 €; 9 x 307,80 + 3 x 315,20 = 3 715,80 €; 9 x 359,10 + 3 x 367,80 = 4 335,30 €; Loi 595 art. 7(2°) under 21 -> age 21 nothing)
#guard afChildCents 2 == 206430 && afChildCents 5 == 309660 && afChildCents 9 == 371580 && afChildCents 20 == 433530 && afChildCents 21 == 0
-- provenance: independent (employee shares at 512 345 €: CAR 6,85 % x (9/12 x 73 344 + 3/12 x 75 312) = 5 057,766 -> 5 058; chômage 2,40 % x 192 240 = 4 613,76 -> 4 614; CMRC 40 %: 9/12 x (0,04008 x 47 652 + 0,09716 x 333 564) + 3/12 x (0,04008 x 48 804 + 0,09716 x 341 628) = 34 526,388 -> 34 526)
#guard car 512345 == 5058 && unemp 512345 == 4614 && cmrc 512345 == 34526
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard afChildCents 1 == 206430 && afChildCents 4 == 309660 && afChildCents 8 == 371580 && afChildCents 12 == 433530 && afChildCents 21 == 0

def out (c : HouseholdLine) : Out :=
  let ws := c.adults.map (·.wages)
  let a := sumInts (ws.map car); let u := sumInts (ws.map unemp); let m := sumInts (ws.map cmrc)
  let af := allocationsFamiliales c
  let uns :=
    (if c.str? "nationality" = some "french" then
      ["French national resident in Monaco: French income tax under the 1963 Franco-Monegasque convention, not modelled"] else [])
    ++ (if c.adults.any (fun a => a.selfEmployment > 0) then ["self-employed CAMTI and CARTI contributions: fixed quarterly amounts, on a line of their own (2300) on the 2026 key"] else [])
  Out.make c "MC" "EUR" 0 (employeeSocial := a + u + m) (benefits := af)
    (detail := [Out.d "car" a, Out.d "unemploymentInsurance" u, Out.d "cmrc" m]
      ++ (if af > 0 then [Out.d "allocationsFamiliales" af] else [])
      ++ [Out.dStr "note" "no Monegasque tax on residents' wages; rates and ceilings: Caisses Sociales de Monaco tables (official secondary)"])
    (unsupported := uns)

def country : Country :=
  { code := "MC", name := "Monaco (private-sector employee)", currency := "EUR", year := "2025", compute := out }

end McTax26
