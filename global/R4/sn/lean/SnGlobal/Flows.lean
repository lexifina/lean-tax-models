import TaxKernel.Global2
import SnGlobal.Consumption
import SnGlobal.EmployerHealth

/-! # SN: droit de timbre des quittances on cash payments (CGI art. 516, Loi 2025-17 art. 9), kernel 2.14.0 payment flows

Kernel maintainer K1, 2026-11-23 (SN 2025-FIX-1; research SN 13, first param):

* CGI art. 516 "Timbre des quittances" as in the CGI annoté janvier 2025 (Loi 2015-06; y2026/research/src/sn/r5/
  cgi2025.txt): "dispensé pour les sommes comprises entre 0 et 100.000 francs ; fixé à 1% sur le montant total du
  paiement lorsque les sommes ont supérieures à 100.000 francs";
* Loi n° 2025-17 du 27.9.2025 art. 9 (JO n° 7853 du 2.10.2025; research/src/sn/r5/jo7853.txt): "Sauf pour des
  acquisitions de produits limitativement énumérées par arrêté du Ministre en charge des Finances, le droit de timbre
  des quittances est fixé à 1% sur le montant total du paiement en espèces": from 5.10.2025, the date the 2025 model
  takes for every Loi 2025-17 change (SnGlobal.loi17From: loi 70-14 art. 2, 3rd day after the JO's deposit, B);
* CGI art. 520: "Le droit de timbre est à la charge du débiteur": the payer bears it.

Input (`"flows"`): `cashPayments` (payments the entity made in cash against a receipt), at 1 % from 5.10.2025 (an
undated 2025 line: 88/365 of the year's flow; all of 2026). Before 5.10.2025 the duty depended on each payment (none up
to 100 000 F, 1 % of the whole payment above, any means of payment): not computed from annual flows and listed. The
products excepted by arrêté are not applied (listed). -/

namespace SnGlobal.Flows
open TaxKernel TaxKernel.Global

def name : String := "4400 Droit de timbre des quittances (paiements en espèces)"

-- L057 D5: the day as a typed value (table bound); its text below
def from17Day : TaxKernel.Global.CalDay := TaxKernel.Global.CalDay.ymd 2025 10 5
def from17 : String := from17Day.iso
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard from17 == SnGlobal.loi17From

def tax : String := "Droit de timbre des quittances (paiements en espèces, 1 %)"

def levies : List FlowLevy :=
  [{ flow := .cashPayments, oecd := .transactions, tax := tax, rateNum := 1, rateDen := 100, validFrom := some from17Day,
     statute := "CGI art. 516 (timbre des quittances) as amended by Loi n° 2025-17 art. 9 (JO 7853, 2.10.2025): 1 % of the whole cash payment, from 5.10.2025 (loi 70-14 art. 2, B); art. 520: borne by the debtor" }]

def family : Family := flowFamily name levies

/-- The days of `year` before 5.10.2025 that a 2025 line covers (the old per-payment rule). -/
def oldDays (year : Nat) : Nat := startDay year from17

def transferNotes (g : CanonGlobal) : List String :=
  let afterPublication := match dayOfYear? g.year (flowsDate g.raw) with
    | some day => decide (startDay g.year "2025-10-02" ≤ day)
    | none => true
  if !afterPublication then [] else
    (if (flowAmount? g .mobileMoneyTransfers).getD 0 > 0 then
      ["Taxe sur les transferts d'argent (CGI arts. 395–399 bis): not computed for mobile-money transfers; the aggregate does not identify individual amounts or exempt payments such as salaries"]
     else []) ++
    (if (flowAmount? g .mobileMoneyWithdrawals).getD 0 > 0 then
      ["Taxe sur les transferts d'argent (CGI arts. 395–399 bis): not computed for mobile-money withdrawals; individual amounts and withdrawals within each 24-hour period are needed"]
     else [])

def notes (g : CanonGlobal) : List String :=
  let d := flowsDate g.raw
  let before := match dayOfYear? g.year d with
    | some k => decide (k < oldDays g.year)
    | none => decide (0 < oldDays g.year)
  SnGlobal.EmployerHealth.notes g ++ transferNotes g ++ flowNotes levies g ++
  (if (flowAmount? g .cashPayments).isSome && g.year == 2025 && before then
    ["Droit de timbre des quittances before 5.10.2025 (CGI art. 516: none up to 100 000 F, 1 % of the whole payment above, any means of payment): not computed (per-payment amounts not given)"]
   else []) ++
  (if (flowAmount? g .cashPayments).isSome then
    ["Droit de timbre des quittances: the products excepted by arrêté (Loi 2025-17 art. 9) are not applied: an upper bound"]
   else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard oldDays 2025 == 277
#guard oldDays 2026 == 0

def t (s : String) : CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => match parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default
def hh (y : Nat) (flows : String) : CanonGlobal :=
  t ("{\"id\":\"h\",\"year\":" ++ toString y ++ ",\"household\":{\"id\":\"h\",\"adults\":[{\"age\":40}]}" ++
     (if flows == "" then "" else ",\"flows\":" ++ flows) ++ "}")
def dues (g : CanonGlobal) : List Int := (family.run [] g []).map (·.due)
-- 2026: 1 % of 3 650 000 paid in cash
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard dues (hh 2026 "{\"cashPayments\":3650000}") == [36500]
-- 2025: from 5.10.2025 only (88 of 365 days); the earlier part is listed
#guard dues (hh 2025 "{\"cashPayments\":3650000}") == [8800]
#guard (notes (hh 2025 "{\"cashPayments\":3650000}")).length == 2
#guard (notes (hh 2026 "{\"cashPayments\":3650000}")).length == 1
-- dated before 5.10.2025: nothing charged, the old rule listed
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard dues (hh 2025 "{\"cashPayments\":500000,\"date\":\"2025-06-01\"}") == []
#guard (notes (hh 2025 "{\"cashPayments\":500000,\"date\":\"2025-06-01\"}")).length == 2
-- nothing given: not computed, listed
#guard dues (hh 2025 "") == []
#guard notes (hh 2025 "") == ["4400 Droit de timbre des quittances (paiements en espèces, 1 %): not computed: input absent (\"flows\".\"cashPayments\")"]

end SnGlobal.Flows
