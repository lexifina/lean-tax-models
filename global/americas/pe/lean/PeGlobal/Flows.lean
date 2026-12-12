import TaxKernel.Global2

/-! # PE: Impuesto a las Transacciones Financieras (ITF, 0,005 %), kernel 2.14.0 payment flows

Kernel maintainer K1, 2026-11-23 (PE 2025-FIX-2; research PE 13). TUO de la Ley 28194 (D.S. 150-2007-EF) as consolidated by
SUNAT (official; www.sunat.gob.pe/legislacion/itf/ds150_07.pdf, "Texto actualizado al 3.3.2022", Last-Modified
6.10.2023, fetched 2026-11-23: y2026/research/src/k1/pe_ds150_07.*):

* art. 9 a): the ITF taxes "La acreditación o débito realizados en cualquier modalidad de cuentas abiertas en las
  empresas del Sistema Financiero, excepto la acreditación, débito o transferencia entre cuentas de un mismo titular";
* art. 10 (Ley 29667 art. 2, from 1.4.2011): "La alícuota del Impuesto a las Transacciones Financieras (ITF) es cero
  coma cero cero cinco por ciento (0,005%)";
* art. 11 and Apéndice: exempt operations, among them c) pay and pension accounts opened by the employer, d) CTS
  accounts.

Inputs (`"flows"`): `bankCredits` and `bankDebits` (own transfers excluded by definition), each at 0,005 %. The
Apéndice exemptions (pay, pension and CTS accounts) cannot be separated from these flows: they are listed, and the
charge is an upper bound when such accounts are included. Same rule in 2025 and 2026 (no amendment since the 2022
consolidation; file unchanged since 6.10.2023). -/

namespace PeGlobal.Flows
open TaxKernel TaxKernel.Global

def name : String := "4400 impuesto a las transacciones financieras (ITF)"

def statute : String :=
  "TUO Ley 28194 (D.S. 150-2007-EF) art. 9 a) (credits and debits in any account; own transfers excluded), art. 10 (Ley 29667: 0,005 % from 1.4.2011); SUNAT consolidated text, read 2026-11-23"

def levies : List FlowLevy :=
  [{ flow := .bankCredits, oecd := .transactions, tax := "Impuesto a las Transacciones Financieras (acreditaciones)",
     rateNum := 5, rateDen := 100000, statute := statute },
   { flow := .bankDebits, oecd := .transactions, tax := "Impuesto a las Transacciones Financieras (débitos)",
     rateNum := 5, rateDen := 100000, statute := statute }]

def family : Family := flowFamily name levies

def notes (g : CanonGlobal) : List String :=
  flowNotes levies g ++
  (if (flowAmount? g .bankDebits).isSome || (flowAmount? g .bankCredits).isSome then
    ["ITF: not applied: the Apéndice exemptions (pay and pension accounts opened by the employer, CTS accounts and the others): the flows given are all taxed (an upper bound when they include such accounts)"]
   else [])

def t (s : String) : CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => match parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default
def hh (y : Nat) (flows : String) : CanonGlobal :=
  t ("{\"id\":\"h\",\"year\":" ++ toString y ++ ",\"household\":{\"id\":\"h\",\"adults\":[{\"age\":40}]}" ++
     (if flows == "" then "" else ",\"flows\":" ++ flows) ++ "}")
def dues (g : CanonGlobal) : List Int := (family.run [] g []).map (·.due)
-- 0,005 % of 60 000 credited and 58 000 debited: 3 and 2 (rounded down from 2,9)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard dues (hh 2025 "{\"bankCredits\":60000,\"bankDebits\":58000}") == [3, 2]
#guard dues (hh 2026 "{\"bankCredits\":10000000,\"bankDebits\":10000000}") == [500, 500]
#guard dues (hh 2026 "") == []
#guard (notes (hh 2026 "")).length == 2

end PeGlobal.Flows
