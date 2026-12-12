import ItGlobal.Y2026.Irap
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Italy 2026: Emilia-Romagna 0.30pp regional IRAP surcharge (L.R. ER 20 dicembre 2006, n. 19, art. 1, c. 1-bis; L.R. ER 31 marzo 2025, n. 1, art. 1)

Primary official sources (fetched 2026-12-04, verified against Demetra Emilia-Romagna and Normattiva):
* Emilia-Romagna L.R. 31 marzo 2025, n. 1, art. 1 ("Disposizioni collegate alla legge regionale di stabilità per il 2025"),
  https://demetra.regione.emilia-romagna.it/al/articolo?urn=er:assemblealegislativa:legge:2025;1
* Emilia-Romagna L.R. 20 dicembre 2006, n. 19, art. 1, commi 1, 1-bis, 2 (testo coordinato con L.R. 1/2025; no later 2025/2026 amendment to art. 1),
  https://demetra.regione.emilia-romagna.it/al/articolo?urn=er:assemblealegislativa:legge:2006;19
* Allegato A — `CODICI ATECO.pdf` (Demetra attachment to L.R. 1/2025, id_doc=d784bdf1-cdef-934e-92ba-67ebf503e01c,
  sha256 `98582eff2197662ece69115f7bc3791dba60ceb598615795ce9be74e3979d8aa`): 1,118 6-digit ATECO 2007 (aggiornato 2022)
  codes across 74 2-digit divisions (`01-03, 06, 08-33, 35-39, 41-43, 45-47, 49-53, 55-56, 58-66, 68-75, 77-82, 92, 95-96`),
  excluding 14 divisions (`05, 07, 84, 85, 86, 87, 88, 90, 91, 93, 94, 97, 98, 99`).
* D.Lgs. 15 dicembre 1997, n. 446, artt. 4 c. 2 (regional apportionment), 5 c. 1 (net value of production),
  11 c. 4-bis (deduction 8.000/6.000/4.000/2.000 EUR up to 180.999,91 EUR), 16 c. 1 (ordinary 3.90% rate, L. 190/2014 art. 1 c. 22)
  and c. 1-bis (concessionaires 3.80%, banks 4.20%, insurers 5.30%), Normattiva vig=2026-07-01.

Operative Italian text (L.R. ER 19/2006 art. 1, c. 1-bis, inserted by L.R. ER 1/2025 art. 1):
  "1 bis. A decorrere dal periodo di imposta successivo a quello in corso al 31 dicembre 2025, l'aliquota dell'imposta
   regionale sulle attività produttive (IRAP) di cui all'articolo 16, comma 1, del decreto legislativo 15 dicembre 1997,
   n. 446 ... è maggiorata di 0,30 punti percentuali per gli esercenti attività nei settori economici classificati dal
   codice ATECO 2025 di cui al Regolamento delegato (Ue) 2023/137 della Commissione del 10 ottobre 2022 ... indicati
   nell'allegato A redatto secondo la classificazione ATECO 2007 (aggiornato 2022)."

Effective-scope and statutory drafting points modelled:
1. Tax year: applies from the tax period following the one in progress on 31 December 2025 (2026 for calendar-year
   companies; 0 in 2025; 0 for a non-calendar FY still in progress on 31 Dec 2025 via `erIrapNonCalendarFy2025`).
2. Rate: +0.30 percentage points (30 bp = 3,000 hbp) on top of D.Lgs. 446/1997 art. 16 c. 1 ordinary rate (3.90% -> 4.20%).
3. Ordinary art. 16 c. 1 scope only: although Allegato A lists divisions 19, 35, 53, 61, 64, 65, 66, comma 1-bis amends
   only D.Lgs. 446/1997 art. 16 c. 1 (not art. 16 c. 1-bis banks/insurers/concessionaires and not L.R. 19/2006 art. 1 c. 1
   5.25% high-division rates). Entities with `erIrapKind`/`irapKind` in {bank, insurance, concessionaire, erHighDivision}
   or `irapErHighDivision: true` receive 0 surcharge.
4. ATECO 2025 vs ATECO 2007 (aggiornato 2022) classification mismatch: comma 1-bis references ATECO 2025 codes listed in
   Allegato A drafted in ATECO 2007 (aggiornato 2022), without enacting a statutory concordance table (Allegato A header
   points informally to ISTAT's website). Under `erIrapStrictScope: true`, an `erIrapAteco2025` code that does not match an
   explicit identical ATECO 2007 code in Allegato A yields 0 surcharge; under default concordance (`false`), the supplied
   ATECO 2007 or ATECO 2025 division is tested against Allegato A's 74 enacted divisions.
5. Territorial apportionment: L.R. 19/2006 art. 1 c. 2 refers only to comma 1; territoriality for c. 1-bis falls back to
   D.Lgs. 446/1997 art. 4 c. 2 (`erIrapShareBp`, 0..10000 bp, default 10000 = 100%).

New input keys (in `company` JSON object; lines without these keys are unchanged and `Irap.lean` `irapErAnnexA` lines are
never double-charged):
* `erIrapSurcharge` (Bool): activate the standalone ER 0.30pp regional IRAP surcharge charge family.
* `erIrapAteco` / `erIrapAteco2007` (String; also accepts `ateco` / `ateco2007` when `region` is Emilia-Romagna):
  ATECO 2007 (aggiornato 2022) 6-digit code ("XX.YY.ZZ") or 2-digit division ("XX").
* `erIrapAteco2025` (String): ATECO 2025 code (Reg. delegato UE 2023/137).
* `erIrapStrictScope` (Bool, default `false`): apply strict literal ATECO 2025 / Allegato A (2007) scope check.
* `erIrapProductionValue` (Int, EUR): net value of production (D.Lgs. 446/1997 art. 5 c. 1) before art. 11 c. 4-bis
  deduction; defaults to `Irap.grossBase` (`irapBase` or `profit + interestExpense - dividendsReceived + irapNonDeductibleLabour`).
* `erIrapShareBp` (Int, 0..10000, default `10000`): Emilia-Romagna territorial share in basis points (D.Lgs. 446/1997 art. 4 c. 2).
* `erIrapNonCalendarFy2025` (Bool, default `false`): FY ending in 2026 was still in progress on 31 Dec 2025 -> 0 surcharge.
* `erIrapApplyArt11Deduction` (Bool, default `true`): apply D.Lgs. 446/1997 art. 11 c. 4-bis deduction before apportionment.
* `erIrapKind` (String; falls back to `irapKind`): `""` | `"ordinary"` (eligible) vs `"bank"` | `"insurance"` |
  `"concessionaire"` | `"erHighDivision"` (outside art. 16 c. 1 -> 0).
* `erIrapExempt` (Bool; also respects `irapExempt`): statutory/regional exemption -> 0.
-/

namespace ItGlobal.Y2026.Req52ErIrapSurcharge

private def trimStr (s : String) : String :=
  String.ofList (((s.toList.dropWhile Char.isWhitespace).reverse.dropWhile Char.isWhitespace).reverse)

open TaxKernel TaxKernel.Global
open ItGlobal.Y2026.Irap (cj has isER ded4bisCents)

/-- Official Allegato A (`CODICI ATECO.pdf`, L.R. ER 1/2025) 74 included ATECO 2007 (aggiornato 2022) 2-digit divisions.
Excluded 14 divisions: 05, 07, 84, 85, 86, 87, 88, 90, 91, 93, 94, 97, 98, 99. -/
def annexADivisions : List String :=
  ["01", "02", "03", "06", "08", "09",
   "10", "11", "12", "13", "14", "15", "16", "17", "18", "19",
   "20", "21", "22", "23", "24", "25", "26", "27", "28", "29",
   "30", "31", "32", "33", "35", "36", "37", "38", "39",
   "41", "42", "43", "45", "46", "47", "49",
   "50", "51", "52", "53", "55", "56", "58", "59",
   "60", "61", "62", "63", "64", "65", "66", "68", "69",
   "70", "71", "72", "73", "74", "75", "77", "78", "79",
   "80", "81", "82", "92", "95", "96"]

/-- Extract the leading 2-digit ATECO division from a code such as "28.29.99", "28.29", or "28". -/
def atecoDivision (code : String) : String :=
  let digits := ((trimStr code).toList.filter Char.isDigit).take 2
  String.ofList digits

/-- True when `code` belongs to one of the 74 ATECO 2007 (aggiornato 2022) divisions in Allegato A. -/
def inAnnexA (code : String) : Bool :=
  let d := atecoDivision code
  d.length == 2 && annexADivisions.contains d

/-- Keys in `company` that explicitly invoke this standalone ER 0.30pp regional IRAP surcharge family. -/
def explicitKeys : List String :=
  ["erIrapAteco", "erIrapAteco2007", "erIrapAteco2025", "erIrapProductionValue", "erIrapShareBp"]

/-- True if `ItGlobal.Y2026.Irap` already applied the +0.30pp ER Allegato A surcharge on this line. -/
def alreadyChargedInIrap (g : CanonGlobal) : Bool :=
  let j := cj g
  Irap.on g && isER g && TaxKernel.K.«irapErAnnexA».bool j
    && TaxKernel.K.«irapKind».str j "" == ""
    && !TaxKernel.K.«irapErHighDivision».bool j
    && !TaxKernel.K.«irapRegionalRateBp».hasEntry j
    && !TaxKernel.K.«irapExempt».bool j

/-- Region check: requires Emilia-Romagna, or empty `company.region` when explicit `erIrap*` keys are supplied.
Explicitly naming another Italian region (e.g. Lazio, Lombardia) never triggers the ER surcharge. -/
def regionEligible (g : CanonGlobal) : Bool :=
  isER g || (trimStr g.company.region) == ""

def on (g : CanonGlobal) : Bool :=
  let j := cj g
  if g.entity != .company || alreadyChargedInIrap g || !regionEligible g then false
  else if TaxKernel.K.«erIrapSurcharge».bool j || explicitKeys.any (has j) then true
  else isER g && (TaxKernel.K.«ateco».hasEntry j || TaxKernel.K.«ateco2007».hasEntry j)

def ateco2007Code (j : Lean.Json) : String :=
  let a := TaxKernel.K.«erIrapAteco2007».str j ""
  if (trimStr a) != "" then (trimStr a) else
  let b := TaxKernel.K.«erIrapAteco».str j ""
  if (trimStr b) != "" then (trimStr b) else
  let c := TaxKernel.K.«ateco2007».str j ""
  if (trimStr c) != "" then (trimStr c) else
  trimStr (TaxKernel.K.«ateco».str j "")

def ateco2025Code (j : Lean.Json) : String :=
  trimStr (TaxKernel.K.«erIrapAteco2025».str j "")

/-- Effective-scope eligibility under L.R. ER 19/2006 art. 1 c. 1-bis and Allegato A. -/
def scopeEligible (g : CanonGlobal) : Bool :=
  let j := cj g
  let c07 := ateco2007Code j
  let c25 := ateco2025Code j
  let strict := TaxKernel.K.«erIrapStrictScope».bool j
  if strict && c25 != "" then
    -- Literal wording check: ATECO 2025 code must match an explicit unchanged ATECO 2007 code in Allegato A
    c07 != "" && c07 == c25 && inAnnexA c07
  else if c07 != "" then
    inAnnexA c07
  else if c25 != "" then
    inAnnexA c25
  else
    -- Activated via `erIrapSurcharge: true` or `erIrapProductionValue` without specifying an excluded ATECO code
    true

/-- Ordinary D.Lgs. 446/1997 art. 16 c. 1 subject check (excludes c. 1-bis banks/insurers/concessionaires and L.R. 19/2006 art. 1 c. 1 5.25% divisions). -/
def isOrdinaryArt16c1 (g : CanonGlobal) : Bool :=
  let j := cj g
  let k := let ek := TaxKernel.K.«erIrapKind».str j ""
           if ek != "" then ek.toLower else (TaxKernel.K.«irapKind».str j "").toLower
  (k == "" || k == "ordinary") && !TaxKernel.K.«irapErHighDivision».bool j

/-- Gross national IRAP net value of production (D.Lgs. 446/1997 art. 5 c. 1), EUR. -/
def grossProductionValue (g : CanonGlobal) : Int :=
  let j := cj g
  if TaxKernel.K.«erIrapProductionValue».hasEntry j then pos (TaxKernel.K.«erIrapProductionValue».int j)
  else Irap.grossBase g

/-- National IRAP base after optional D.Lgs. 446/1997 art. 11 c. 4-bis deduction (8.000-2.000 EUR up to 180.999,91 EUR). -/
def netProductionValue (g : CanonGlobal) : Int :=
  let j := cj g
  let b := grossProductionValue g
  let applyDed := !TaxKernel.K.«erIrapApplyArt11Deduction».hasEntry j || TaxKernel.K.«erIrapApplyArt11Deduction».bool j
  if applyDed then pos (b - ded4bisCents (100 * b) / 100) else b

/-- Emilia-Romagna territorial apportionment share in basis points (0..10000; default 10000 = 100%, D.Lgs. 446/1997 art. 4 c. 2). -/
def erShareBp (g : CanonGlobal) : Int :=
  let j := cj g
  if !TaxKernel.K.«erIrapShareBp».hasEntry j then 10000
  else
    let s := TaxKernel.K.«erIrapShareBp».int j
    if s < 0 then 0 else if s > 10000 then 10000 else s

/-- Apportioned Emilia-Romagna IRAP taxable base, EUR. -/
def erTaxableBase (g : CanonGlobal) : Int :=
  divR .halfUp (netProductionValue g * erShareBp g) 10000

/-- Surcharge rate in hundredths of a basis point: 3000 (= 0.30 percentage points = 30 bp) when all statutory conditions hold, else 0. -/
def surchargeRateHbp (g : CanonGlobal) : Int :=
  let j := cj g
  if TaxKernel.K.«erIrapExempt».bool j || TaxKernel.K.«irapExempt».bool j then 0
  else if TaxKernel.K.«erIrapNonCalendarFy2025».bool j then 0
  else if !isOrdinaryArt16c1 g then 0
  else if !scopeEligible g then 0
  else 3000

def surchargeDue (rateHbp : Int) (base : Int) : Int :=
  divR .halfUp (rateHbp * pos base) 1000000

def statute (g : CanonGlobal) : String :=
  "Emilia-Romagna L.R. 20 dicembre 2006, n. 19, art. 1, c. 1-bis (inserito da L.R. 31 marzo 2025, n. 1, art. 1): maggiorazione regionale IRAP di 0,30 punti percentuali (3,90 % -> 4,20 %) sull'aliquota di cui al D.Lgs. 446/1997 art. 16 c. 1, a decorrere dal periodo d'imposta successivo a quello in corso al 31 dicembre 2025, per i settori ATECO di cui all'Allegato A (74 divisioni ATECO 2007 agg. 2022); ripartizione territoriale D.Lgs. 446/1997 art. 4 c. 2; base artt. 5 c. 1 e 11 c. 4-bis"
  ++ s!"; share {erShareBp g} bp; rate {surchargeRateHbp g / 10} bp"

def family : Family :=
  { name := "1200 Maggiorazione regionale IRAP Emilia-Romagna (+0,30 pp, L.R. 1/2025)", covers := [.cit],
    run := fun _ g _ =>
      if !on g then [] else
      let r := surchargeRateHbp g
      let eb := erTaxableBase g
      if r ≤ 0 || eb ≤ 0 then [] else
      [charge .cit "Maggiorazione regionale IRAP Emilia-Romagna (+0,30 pp, L.R. 1/2025)"
        (grossProductionValue g) (fun _ => eb) (fun b => surchargeDue r b)
        (level := .state) (statute := statute g)] }

def unsupported (g : CanonGlobal) : List String :=
  if !on g then [] else
  ["1200 ER IRAP surcharge (L.R. 1/2025 art. 1): Allegato A lists ATECO 2007 (agg. 2022) codes while art. 1 c. 1-bis refers to ATECO 2025 without a statutory concordance table (set erIrapStrictScope: true for literal check); L.R. 19/2006 art. 1 c. 2 omits c. 1-bis so territoriality uses D.Lgs. 446/1997 art. 4 c. 2 (erIrapShareBp)"]

-- Statutory unit guards
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard annexADivisions.length == 74
#guard inAnnexA "28.29.99" == true   -- manufacturing (included)
#guard inAnnexA "01.11.10" == true   -- agriculture (included)
#guard inAnnexA "92.00.01" == true   -- gambling (included in Allegato A)
#guard inAnnexA "96.02.01" == true   -- personal services div 96 (included in Allegato A)
#guard inAnnexA "86.10.10" == false  -- health care (excluded from Allegato A)
#guard inAnnexA "85.10.00" == false  -- education (excluded from Allegato A)
#guard inAnnexA "84.11.10" == false  -- public administration (excluded)
#guard inAnnexA "90.01.09" == false  -- arts/culture (excluded)
#guard inAnnexA "94.99.90" == false  -- associations (excluded)
#guard inAnnexA "05.10.00" == false  -- coal mining (excluded)
#guard surchargeDue 3000 500000 == 1500
#guard surchargeDue 3000 2000000 == 6000
#guard surchargeDue 3000 (180000 - ded4bisCents 18000000 / 100) == 516
#guard surchargeDue 0 2000000 == 0

end ItGlobal.Y2026.Req52ErIrapSurcharge
