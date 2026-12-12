import ItGlobal.Model
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Italy 2026: IRAP, imposta regionale sulle attività produttive (D.Lgs. 15 dicembre 1997, n. 446)

Sources: Normattiva, D.Lgs. 446/1997 artt. 5, 11, 16 (vigente 30.6.2026, fetched 30.11.2026); Emilia-Romagna l.r.
20 dicembre 2006, n. 19 art. 1 cc. 1, 1 bis (as written by l.r. 31 marzo 2025, n. 1; global-law italy/emilia-romagna).

* Art. 5 c. 1 (società di capitali, art. 3 c. 1 a)): the base is "la differenza tra il valore e i costi della produzione di
  cui alle lettere A) e B) dell'articolo 2425 del codice civile, con esclusione delle voci di cui ai numeri 9), 10), lettere
  c) e d), 12) e 13)"; art. 11 c. 4-octies: "è ammesso in deduzione il costo complessivo per il personale dipendente con
  contratto a tempo indeterminato". Model base: `irapBase` when given, otherwise profit + interest expense − dividends
  received (financial items are outside A − B) + `irapNonDeductibleLabour` (staff other than permanent employees).
* Art. 11 c. 4-bis: deduction of 8.000 / 6.000 / 4.000 / 2.000 euro for a base up to 180.759,91 / 180.839,91 /
  180.919,91 / 180.999,91.
* Art. 16 c. 1: 3,9 per cento (L. 244/2007 art. 1 c. 50; the 3,50 of D.L. 66/2014 art. 2 c. 1, still printed by Normattiva,
  was abrogated from its start by L. 190/2014 art. 1 c. 22); c. 1-bis: 3,80 % concessionaires, 4,20 % banks and
  financial intermediaries (art. 6), 5,30 % insurers (art. 7); L. 199/2025 art. 1 c. 74: art. 16 c. 1-bis b) and c) + 2
  points for 2026-2028 (subjects other than art. 6 cc. 2, 3, 4, 9); D.L. 21/2026 art. 3 c. 1: + 2 points for 2026-2027 for
  the ATECO codes of its tabella 1 (input `irapDl21Table1`); c. 3: regions may vary the rate by up to 0,92 points (input
  `irapRegionalRateBp`, the region's rate; default the national rate).
* Emilia-Romagna, l.r. 19/2006 art. 1 c. 1: 5,25 % for the ATECOFIN divisions 23, 40, 64, 65, 66, 67 (input
  `irapErHighDivision`); c. 1 bis "A decorrere dal periodo di imposta successivo a quello in corso al 31 dicembre 2025,
  l'aliquota ... di cui all'articolo 16, comma 1 ... è maggiorata di 0,30 punti percentuali" for the sectors of allegato A
  (input `irapErAnnexA`; the allegato is not in the held text). Region: company `region` Emilia-Romagna / IT-45 / ER.

Inputs (company object). IRAP is charged on a 2026 company line that carries `irap: true` or any of the keys below; a line
without them is unchanged (keep_build gate: lines without the new keys keep their output, and the OECD statutory-rate tests
read IRES alone): `irapBase`, `irapNonDeductibleLabour`, `irapKind`
(bank | insurance | concessionaire), `irapDl21Table1`, `irapRegionalRateBp`, `irapErAnnexA`, `irapErHighDivision`,
`irapExempt` (a statutory or regional exemption the line asserts).
-/

namespace ItGlobal.Y2026.Irap
open TaxKernel TaxKernel.Global

def cj (g : CanonGlobal) : Lean.Json :=
  match g.raw.getObjVal? TaxKernel.K.«company».name with
  | .ok j => j
  | .error _ => Lean.Json.mkObj []

def has (j : Lean.Json) (k : String) : Bool :=
  match j.getObjVal? k with
  | .ok _ => true
  | .error _ => false

def irapKeys : List String :=
  ["irap", "irapBase", "irapNonDeductibleLabour", "irapKind", "irapDl21Table1", "irapRegionalRateBp", "irapErAnnexA",
   "irapErHighDivision", "irapExempt"]

/-- The line asks for IRAP. -/
def on (g : CanonGlobal) : Bool := g.entity == .company && irapKeys.any (has (cj g))

/-- Art. 5 c. 1 and art. 11 c. 4-octies (model base, euro). -/
def grossBase (g : CanonGlobal) : Int :=
  let j := cj g
  if TaxKernel.K.«irapBase».hasEntry j then pos (TaxKernel.K.«irapBase».int j) else
  pos (g.company.profit + pos g.company.interestExpense - pos g.company.dividendsReceived
    + pos (TaxKernel.K.«irapNonDeductibleLabour».int j))

/-- Art. 11 c. 4-bis, the base in euro cents. -/
def ded4bisCents (bCents : Int) : Int :=
  if bCents ≤ 18075991 then 800000 else if bCents ≤ 18083991 then 600000
  else if bCents ≤ 18091991 then 400000 else if bCents ≤ 18099991 then 200000 else 0

def netBase (g : CanonGlobal) : Int :=
  let b := grossBase g
  pos (b - ded4bisCents (100 * b) / 100)

def isER (g : CanonGlobal) : Bool :=
  let r := g.company.region.toLower
  r == "emilia-romagna" || r == "emilia romagna" || r == "it-45" || r == "er"

/-- The rate in hundredths of a basis point (3,9 % = 39000), so that 0,30 points and 0,92 points are exact. -/
def rateHbp (g : CanonGlobal) : Int :=
  let j := cj g
  let kind := TaxKernel.K.«irapKind».str j ""
  let natl : Int := if kind == "bank" then 42000 + 20000 else if kind == "insurance" then 53000 + 20000
    else if kind == "concessionaire" then 38000 else 39000
  let dl21 : Int := if TaxKernel.K.«irapDl21Table1».bool j then 20000 else 0
  let regional : Int :=
    if TaxKernel.K.«irapRegionalRateBp».hasEntry j then 10 * TaxKernel.K.«irapRegionalRateBp».int j
    else if isER g && TaxKernel.K.«irapErHighDivision».bool j then 52500
    else if isER g && TaxKernel.K.«irapErAnnexA».bool j && kind == "" then natl + 3000
    else natl
  regional + dl21

def statute (g : CanonGlobal) : String :=
  "D.Lgs. 446/1997 art. 5 c. 1 (A − B of art. 2425 c.c., without B9, B10 c-d, B12, B13), art. 11 c. 4-octies (permanent staff deducted) and c. 4-bis (8.000-2.000 euro up to 180.999,91), art. 16 c. 1 (3,9 %), c. 1-bis (3,80 / 4,20 / 5,30 %), L. 199/2025 art. 1 c. 74 (+2 points banks and insurers 2026-2028), D.L. 21/2026 art. 3 c. 1 (+2 points, tabella 1)"
  ++ (if isER g then "; Emilia-Romagna l.r. 19/2006 art. 1 c. 1 (5,25 %, ATECOFIN 23, 40, 64-67) and c. 1 bis (+0,30 points from 2026, allegato A; l.r. 1/2025)" else "")
  ++ s!"; rate {rateHbp g / 10} bp"

def family : Family :=
  { name := "1200 IRAP (imposta regionale sulle attività produttive)", covers := [.cit],
    run := fun _ g _ =>
      if !on g || TaxKernel.K.«irapExempt».bool (cj g) then [] else
      [charge .cit "IRAP (imposta regionale sulle attività produttive)" (grossBase g) (fun _ => netBase g)
        (fun b => divR .halfUp (rateHbp g * b) 1000000) (level := .state) (statute := statute g)] }

def unsupported (g : CanonGlobal) : List String :=
  if !on g then [] else
  ["1200 IRAP: base from profit + interest expense − dividends received unless irapBase is given; regional rate variations (art. 16 c. 3) other than Emilia-Romagna only through irapRegionalRateBp; art. 11 c. 1 deductions (INAIL, apprentices, disabled, R&D staff) and c. 4-bis.1 not modelled"]

-- 500 000 base at 3,9 % = 19 500; 100 000 base: (100 000 − 8 000) x 3,9 % = 3 588; ER annex A 4,2 %: 21 000
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard divR .halfUp (39000 * 500000) 1000000 == 19500
#guard divR .halfUp (39000 * (100000 - ded4bisCents 10000000 / 100)) 1000000 == 3588
#guard divR .halfUp ((39000 + 3000) * 500000) 1000000 == 21000
#guard ded4bisCents 18099991 == 200000 && ded4bisCents 18099992 == 0

end ItGlobal.Y2026.Irap
