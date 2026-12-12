import RoTax.Basic
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Romania 2026: self-employed interest deduction cap on non-bank loans (Codul fiscal art. 68 alin. (5) lit. n))

## Primary statutory authority (verified held official copy, in force tax year 2026)
- Act: Legea nr. 227/2015 privind Codul fiscal (consolidated 2026-11-22)
- Official URL: https://legislatie.just.ro/Public/DetaliiDocument/171282
- Held official copy: global/y2026/research/src/ro/codfiscal_171282_20261122.html
- SHA256: 94caae61ffb20d9f037aefe57df7dabe769da19fa9bf2b2113a6bea988be6b80

## Verbatim provisions (2026)
- Art. 68 alin. (1) (Legea 239/2025 art. XII pct. 4, in force 1 Jan 2026):
  "Venitul net anual din activități independente se determină în sistem real, pe baza datelor din contabilitate, ca
  diferență între venitul brut și cheltuielile deductibile efectuate în scopul realizării de venituri, cu excepția
  situațiilor în care sunt aplicabile prevederile art. 68^1, 68^3 și 69."
- Art. 68 alin. (4) lit. a)-b):
  "a) să fie efectuate în cadrul activităților independente, justificate prin documente;
   b) să fie cuprinse în cheltuielile exercițiului financiar al anului în cursul căruia au fost plătite;"
- Art. 68 alin. (5) lit. n):
  "n) dobânzi aferente împrumuturilor de la persoane fizice și juridice, altele decât instituțiile care desfășoară
  activitatea de creditare cu titlu profesional, utilizate în desfășurarea activității, pe baza contractului încheiat
  între părți, în limita nivelului dobânzii de referință a Băncii Naționale a României, pentru împrumuturile în lei, în
  vigoare la data restituirii împrumutului și, respectiv, nivelul ratei dobânzii pentru împrumuturile în valută,
  prevăzută la art. 27 alin. (7) lit. b) ;"
- Art. 68 alin. (7) lit. a):
  "(7) Nu sunt cheltuieli deductibile: a) sumele sau bunurile utilizate de contribuabil pentru uzul personal sau al
  familiei sale;"
- Art. 27 (repealed cross-reference):
  "Articolul 27 Abrogat. (la 01-01-2018, Articolul 27 din Capitolul II, Titlul II a fost abrogat de Punctul 4,
  Articolul I din ORDONANȚA DE URGENȚĂ nr. 79 din 8 noiembrie 2017, publicată în MONITORUL OFICIAL nr. 885 din
  10 noiembrie 2017)"
- Art. 64 alin. (1) lit. a) (10% PIT on independent activities), art. 118 alin. (2) lit. b) (deduction of CAS and
  CASS own contribution from net income), art. 148 alin. (2) (CAS 25% on 0 / 12 / 24 Jan-1 minimum wages = 4,050 lei),
  art. 170 alin. (1) (Legea 239/2025 art. XII pct. 19, in force 1 Jan 2026: CASS 10% on net income capped at 72
  minimum wages = 291,600 lei; 6-minimum-wage floor unless exempt under art. 174 alin. (7)).

## Conditions modelled
1. Natural person in `sistem_real` (art. 68(1)): `entity != .company` and `system == "sistem_real"` (input flag;
   `norma_venit`, `art68_1`, `art68_3`, `forfetar` excluded).
2. Non-bank lender (art. 68(5)(n)): `lenderType` input flag (`"non_bank"` default; `"bank"`, `"credit_institution"`,
   `"ifn"`, `"professional_lender"` outside the art. 68(5)(n) rate ceiling).
3. Business use (art. 68(4)(a), (5)(n), (7)(a)): `usedInActivity` (Bool, default `true`) and `businessUsePct`
   (Int 0..100, default `100`); personal share disallowed under art. 68(7)(a).
4. Written contract (art. 68(5)(n)): `writtenContract` (Bool, default `true`); if `false`, business interest disallowed.
5. Supporting documents & cash-basis payment in 2026 (art. 68(4)(a)-(b)): `justifiedByDocs` (Bool, default `true`),
   `paidInYear` (Bool, default `true`); if either is `false`, business interest disallowed in 2026.
6. RON ceiling (art. 68(5)(n)): pro-rata `bizPrincipal * bnrRateBp * loanDays / (10000 * yearDays)`, using the BNR
   reference rate in force on the repayment date (`bnrRateBp`, explicit input in basis points).
7. Foreign-currency loans (broken cross-reference to repealed art. 27(7)(b)): `fxCapMode` input flag:
   - `"repealed_no_cap"` (default, literal 2026 text): 0 rate excess disallowed; statutory note emitted.
   - `"fx_rate_bp"` (counterfactual rate in `fxCapRateBp`, basis points): applies pro-rata FX rate ceiling.
   - `"repealed_disallow_all"`: disallows 100% of business FX interest absent a valid statutory ceiling.
8. Not modelled: multi-year fiscal loss carry-forward interaction (art. 118 alin. (4)-(5)), intra-year partial
   repayments on multiple dates with different BNR rates (represent as separate loan items in the array).

## New input keys (all optional; absent => zero charges, existing lines unchanged)
- Adult-level (preferred) or household-level `roSeNonBankLoans`: array of loan objects:
  - `interest` (Int, RON interest claimed in 2026)
  - `principal` (Int, RON equivalent principal)
  - `currency` (String, default `"RON"`)
  - `bnrRateBp` (Int, BNR reference rate in basis points in force at repayment date; required for RON ceiling)
  - `lenderType` (String, default `"non_bank"`; `"bank"` | `"credit_institution"` | `"ifn"` | `"professional_lender"`)
  - `system` (String, default `"sistem_real"`; `"norma_venit"` | `"art68_1"` | `"art68_3"` | `"forfetar"`)
  - `writtenContract` (Bool, default `true`)
  - `usedInActivity` (Bool, default `true`)
  - `businessUsePct` (Int 0..100, default `100`)
  - `justifiedByDocs` (Bool, default `true`)
  - `paidInYear` (Bool, default `true`)
  - `loanDays` (Int, default `365`), `yearDays` (Int, default `365`)
  - `fxCapMode` (String, default `"repealed_no_cap"`; `"fx_rate_bp"` | `"repealed_disallow_all"`)
  - `fxCapRateBp` (Int, basis points; used only when `fxCapMode == "fx_rate_bp"`)
  - `interestAlreadyAddedBack` (Bool, default `false`)
- Also reads `selfEmployment` (canonical) with fallback to `self_employment` (example line key) and optional adult
  flags `roSeSystem` and `cassTopUpExempt`.
-/

namespace RoGlobal.Y2026.Req69InterestCap
open TaxKernel TaxKernel.Global Lean

private def strFld (j : Json) (k d : String) : String :=
  match j.getObjVal? k with
  | .ok (.str s) => s
  | _ => d

private def boolFld (j : Json) (k : String) (d : Bool) : Bool :=
  match j.getObjVal? k with
  | .ok (.bool b) => b
  | _ => d

private def intOpt (j : Json) (k : String) : Option Int :=
  match j.getObjVal? k with
  | .ok (.num n) => some (numToInt n)
  | _ => none

private def isSistemReal (s : String) : Bool :=
  s != "norma_venit" && s != "art68_1" && s != "art68_3" && s != "forfetar"

private def isProfessionalLender (s : String) : Bool :=
  s == "bank" || s == "credit_institution" || s == "ifn" || s == "professional_lender"

private def isRonCurrency (c : String) : Bool :=
  c == "RON" || c == "LEI"

/-- Pro-rata interest ceiling in RON, rounded down: `principal * rateBp * loanDays / (10000 * yearDays)`. -/
def proRataCap (principal rateBp loanDays yearDays : Int) : Int :=
  divR .down (pos principal * pos rateBp * pos loanDays) (10000 * max 1 (pos yearDays))

/-- Disallowed interest (RON) on one loan under Codul fiscal art. 68 alin. (4), (5) lit. n), and (7) lit. a). -/
def disallowedOf (defaultSystem : String) (l : Json) : Int :=
  let sys := strFld l "system" defaultSystem
  if !isSistemReal sys || boolFld l "interestAlreadyAddedBack" false then 0 else
  let interest := pos (TaxKernel.K.«interest».int l)
  if interest == 0 then 0 else
  let usedInAct := boolFld l "usedInActivity" true
  let rawPct := (intOpt l "businessUsePct").getD 100
  let bizPct := if !usedInAct then 0 else min 100 (pos rawPct)
  let bizInterest := divR .down (interest * bizPct) 100
  let personalPart := interest - bizInterest
  if bizInterest == 0 then personalPart else
  let justified := boolFld l "justifiedByDocs" true
  let paid := boolFld l "paidInYear" true
  if !justified || !paid then interest else
  let lender := strFld l "lenderType" "non_bank"
  if isProfessionalLender lender then personalPart else
  let written := boolFld l "writtenContract" true
  if !written then interest else
  let principal := pos (TaxKernel.K.«principal».int l)
  let bizPrincipal := divR .down (principal * bizPct) 100
  let loanDays := (intOpt l "loanDays").getD 365
  let yearDays := (intOpt l "yearDays").getD 365
  let cur := strFld l "currency" "RON"
  let rateExcess :=
    if isRonCurrency cur then
      match intOpt l "bnrRateBp" with
      | some bp => pos (bizInterest - proRataCap bizPrincipal bp loanDays yearDays)
      | none => 0
    else
      match strFld l "fxCapMode" "repealed_no_cap" with
      | "fx_rate_bp" =>
        match intOpt l "fxCapRateBp" with
        | some bp => pos (bizInterest - proRataCap bizPrincipal bp loanDays yearDays)
        | none => 0
      | "repealed_disallow_all" => bizInterest
      | _ => 0
  personalPart + rateExcess

private def rawAdultsOf (g : CanonGlobal) : List Json :=
  let fromHh := (TaxKernel.K.«adults».arr g.household.raw).toList
  if !fromHh.isEmpty then fromHh else (TaxKernel.K.«adults».arr g.raw).toList

private def hhFallbackLoans (g : CanonGlobal) : List Json :=
  let fromHh := (TaxKernel.K.«roSeNonBankLoans».arr g.household.raw).toList
  if !fromHh.isEmpty then fromHh else (TaxKernel.K.«roSeNonBankLoans».arr g.raw).toList

private def loansForAdult (g : CanonGlobal) (idx : Nat) (rawA : Json) : List Json :=
  let direct := (TaxKernel.K.«roSeNonBankLoans».arr rawA).toList
  if !direct.isEmpty then direct
  else if idx == 0 then hhFallbackLoans g
  else []

private def allLoansWithLegacy (g : CanonGlobal) : List Json :=
  let raws := rawAdultsOf g
  let fromAdults := raws.foldl (fun acc a =>
    acc ++ (TaxKernel.K.«roSeNonBankLoans».arr a).toList ++ (TaxKernel.K.«roNonBankLoans».arr a).toList) []
  let fromHh := hhFallbackLoans g
  if fromAdults.isEmpty then fromHh else fromAdults

/-- Net taxable PIT base in `RoTax.pfa` for reporting `relieved` consistently with art. 118 alin. (2) lit. b). -/
private def pfaTaxableBase (mw se cap : Int) : Int :=
  if se ≤ 0 then 0 else
  let cas := RoTax.pctOf RoTax.casRate (RoTax.pfaCasBase mw se)
  let cassOwn := RoTax.pctOf RoTax.cassRate (min se (cap * mw))
  pos (se - min se (cas + cassOwn))

private def singleAdultInvCassExempt (g : CanonGlobal) (mw : Int) : Bool :=
  let hh := g.household
  if hh.adults.length != 1 then false else
  let tI := RoTax.pctIncomeYear 2026 RoTax.interestRate (pos hh.interest)
  let tD := RoTax.pctIncomeYear 2026 RoTax.dividendRate2026 (pos hh.dividends)
  let rentNet := pos hh.rentalIncome - RoTax.pctOf RoTax.rentForfeit (pos hh.rentalIncome)
  let inc := (pos hh.interest - tI) + (pos hh.dividends - tD) + pos hh.capitalGains + rentNet
  decide (RoTax.cassPfaFloor * mw ≤ RoTax.invCassBase mw inc)

/-- Incremental 2026 PIT, CAS and CASS charges for one adult from disallowed non-bank loan interest. -/
def adultCharges (g : CanonGlobal) (idx nAdults : Nat) (a : Adult) (rawA : Json) : List Charge :=
  let loans := loansForAdult g idx rawA
  if loans.isEmpty then [] else
  let defSys := strFld rawA "roSeSystem" "sistem_real"
  let disallow := loans.foldl (fun s l => s + disallowedOf defSys l) 0
  if disallow ≤ 0 then [] else
  let se := if a.selfEmployment != 0 then a.selfEmployment else TaxKernel.K.«self_employment».int rawA
  let wages := if a.wages != 0 then a.wages else TaxKernel.K.«wages».int rawA
  let pension := if a.pension != 0 then a.pension else TaxKernel.K.«pension».int rawA
  let mw := RoTax.minWage2025
  let capMw := RoTax.cassPfaCapForYear 2026
  let exemptTopUp :=
    decide (RoTax.cassPfaFloor * mw ≤ wages)
    || decide (0 < pension)
    || singleAdultInvCassExempt g mw
    || boolFld rawA "cassTopUpExempt" false
  let (cas0, cass0, tax0) := RoTax.pfa mw se exemptTopUp capMw 2026
  let (cas1, cass1, tax1) := RoTax.pfa mw (se + disallow) exemptTopUp capMw 2026
  let dCas := cas1 - cas0
  let dCass := cass1 - cass0
  let dTax := tax1 - tax0
  let ev := if nAdults ≤ 1 then "year" else s!"year (adult {idx + 1})"
  let taxBaseDelta := pfaTaxableBase mw (se + disallow) capMw - pfaTaxableBase mw se capMw
  let casBaseDelta := RoTax.pfaCasBase mw (se + disallow) - RoTax.pfaCasBase mw se
  let cassBaseDelta :=
    (if se + disallow ≤ 0 then 0 else min (se + disallow) (capMw * mw)) -
    (if se ≤ 0 then 0 else min se (capMw * mw))
  let cPit : List Charge :=
    if dTax == 0 then [] else
    [{ oecd := .pit
       tax := "Impozit pe venit — ajustare dobânzi împrumuturi nebancare (art. 68 alin. (5) lit. n))"
       event := ev
       level := .central
       bearer := .entity
       base := disallow
       relieved := taxBaseDelta
       gross := pos dTax
       credit := pos (-dTax)
       due := dTax
       statute := "Legea 227/2015 (Codul fiscal, 2026) art. 68 alin. (5) lit. n), art. 64 alin. (1) lit. a), art. 118 alin. (2) lit. b)" }]
  let cCas : List Charge :=
    if dCas ≤ 0 then [] else
    [{ oecd := .sscEmployee
       tax := "CAS activități independente — ajustare dobânzi împrumuturi nebancare (art. 68 alin. (5) lit. n), art. 148)"
       event := ev
       level := .social
       bearer := .entity
       base := disallow
       relieved := pos casBaseDelta
       gross := dCas
       credit := 0
       due := dCas
       statute := "Legea 227/2015 (Codul fiscal, 2026) art. 68 alin. (5) lit. n), art. 148 alin. (2)" }]
  let cCass : List Charge :=
    if dCass ≤ 0 then [] else
    [{ oecd := .sscEmployee
       tax := "CASS activități independente — ajustare dobânzi împrumuturi nebancare (art. 68 alin. (5) lit. n), art. 170)"
       event := ev
       level := .social
       bearer := .entity
       base := disallow
       relieved := pos cassBaseDelta
       gross := dCass
       credit := 0
       due := dCass
       statute := "Legea 227/2015 (Codul fiscal, 2026) art. 68 alin. (5) lit. n), art. 170 alin. (1) (plafon 72 salarii minime, Legea 239/2025)" }]
  cPit ++ cCas ++ cCass

/-- All 2026 art. 68(5)(n) adjustment charges for a household; returns `[]` for companies or when no loans are given. -/
def charges (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else
  let raws := rawAdultsOf g
  let n := max g.household.adults.length raws.length
  (List.range n).foldl (fun acc i =>
    let a := g.household.adults.getD i {}
    let rawA := raws.getD i Json.null
    acc ++ adultCharges g i n a rawA) []

/-- Statutory limitations and cross-reference notes; returns `[]` when no non-bank loan arrays are supplied. -/
def unsupported (g : CanonGlobal) : List String :=
  if g.entity == .company then [] else
  let loans := allLoansWithLegacy g
  if loans.isEmpty then [] else
  let hasFx := loans.any fun l =>
    !isProfessionalLender (strFld l "lenderType" "non_bank") && !isRonCurrency (strFld l "currency" "RON")
  let hasRonMissingBnr := loans.any fun l =>
    !isProfessionalLender (strFld l "lenderType" "non_bank")
    && isRonCurrency (strFld l "currency" "RON")
    && (intOpt l "bnrRateBp").isNone
  let raws := rawAdultsOf g
  let hasSnakeSe := (List.range (max g.household.adults.length raws.length)).any fun i =>
    let a := g.household.adults.getD i {}
    let rawA := raws.getD i Json.null
    !(loansForAdult g i rawA).isEmpty && a.selfEmployment == 0 && TaxKernel.K.«self_employment».int rawA != 0
  (if hasFx then
    ["1100 2026 art. 68 alin. (5) lit. n): foreign-currency non-bank loan ceiling cross-references art. 27 alin. (7) lit. b), repealed from 1 Jan 2018 by OUG 79/2017 art. I pct. 4; under the consolidated 2026 text no statutory FX interest-rate ceiling is in force (default fxCapMode=\"repealed_no_cap\" leaves FX business interest deductible; use fxCapMode=\"fx_rate_bp\" with fxCapRateBp or fxCapMode=\"repealed_disallow_all\" for sensitivity comparisons)."]
   else [])
  ++ (if hasRonMissingBnr then
    ["1100 2026 art. 68 alin. (5) lit. n): RON non-bank loan cap requires the BNR reference rate in force on the repayment date (bnrRateBp, basis points); without bnrRateBp no RON rate ceiling is applied."]
   else [])
  ++ (if hasSnakeSe then
    ["1100 2026 art. 68 alin. (5) lit. n): incremental adjustment read snake_case self_employment; supply camelCase selfEmployment for the full baseline 2026 PFA PIT/CAS/CASS calculation."]
   else [])

/-- Standalone 2026 charge family (`covers := []` so `covered`/`notModelled` remain unchanged on all existing lines). -/
def family : Family :=
  { name := "1100 Ajustare dobânzi împrumuturi nebancare activități independente (art. 68 alin. (5) lit. n))"
    covers := []
    run := fun _ g _ => charges g }

-- Unit guards (exact statutory arithmetic)
private def mkLoan (fs : List (String × Json)) : Json := Json.mkObj fs

-- 1. RON non-bank loan: 200,000 principal, 20,000 interest, 6.50% BNR rate -> cap 13,000, disallowed 7,000
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard disallowedOf "sistem_real"
  (mkLoan [("interest", toJson (20000 : Int)), ("principal", toJson (200000 : Int)), ("bnrRateBp", toJson (650 : Int))]) == 7000
-- 2. Bank / credit institution loan: outside art. 68(5)(n) -> 0 disallowed
#guard disallowedOf "sistem_real"
  (mkLoan [("interest", toJson (20000 : Int)), ("principal", toJson (200000 : Int)), ("bnrRateBp", toJson (650 : Int)), ("lenderType", toJson "credit_institution")]) == 0
-- 3. EUR non-bank loan under literal 2026 text (repealed art. 27(7)(b)) -> 0 disallowed
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard disallowedOf "sistem_real"
  (mkLoan [("interest", toJson (20000 : Int)), ("principal", toJson (200000 : Int)), ("currency", toJson "EUR")]) == 0
-- 4. EUR non-bank loan with counterfactual 4.00% FX cap -> cap 8,000, disallowed 12,000
#guard disallowedOf "sistem_real"
  (mkLoan [("interest", toJson (20000 : Int)), ("principal", toJson (200000 : Int)), ("currency", toJson "EUR"), ("fxCapMode", toJson "fx_rate_bp"), ("fxCapRateBp", toJson (400 : Int))]) == 12000
-- 5. No written contract -> full 20,000 disallowed
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard disallowedOf "sistem_real"
  (mkLoan [("interest", toJson (20000 : Int)), ("principal", toJson (200000 : Int)), ("bnrRateBp", toJson (650 : Int)), ("writtenContract", toJson false)]) == 20000
-- 6. 50% personal use -> 10,000 personal disallowed + (10,000 - 6,500) rate excess = 13,500 disallowed
#guard disallowedOf "sistem_real"
  (mkLoan [("interest", toJson (20000 : Int)), ("principal", toJson (200000 : Int)), ("bnrRateBp", toJson (650 : Int)), ("businessUsePct", toJson (50 : Int))]) == 13500
-- 7. Income norm (art. 69) -> art. 68(5)(n) does not apply -> 0 disallowed
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard disallowedOf "sistem_real"
  (mkLoan [("interest", toJson (20000 : Int)), ("principal", toJson (200000 : Int)), ("bnrRateBp", toJson (650 : Int)), ("system", toJson "norma_venit")]) == 0
-- 8. Pro-rata 182/365 days on 200,000 at 6.50%: cap = floor(200000*650*182/3650000) = 6,482; 10,000 interest -> 3,518 disallowed
#guard disallowedOf "sistem_real"
  (mkLoan [("interest", toJson (10000 : Int)), ("principal", toJson (200000 : Int)), ("bnrRateBp", toJson (650 : Int)), ("loanDays", toJson (182 : Int)), ("yearDays", toJson (365 : Int))]) == 3518

end RoGlobal.Y2026.Req69InterestCap
