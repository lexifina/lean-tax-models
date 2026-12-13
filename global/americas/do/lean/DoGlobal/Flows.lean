import TaxKernel.Global2

/-! # DO: impuesto sobre cheques y transferencias electrónicas (Código Tributario art. 382), kernel 2.14.0 payment flows

Kernel maintainer K1, 2026-11-23 (DO 2025-FIX-1; research DO 4, third param). Código Tributario (Ley 11-92):

* 2025: art. 382 as modified by Ley 495-06 art. 27 (DGII Título IV PDF of the 2025 build, americas/do/law/
  ct_titulo4_isc.txt): "Se establece un impuesto del 0.0015 (1.5 por mil) sobre el valor de cada cheque de cualquier
  naturaleza, pagado por las entidades de intermediación financiera así como los pagos realizados a través de
  transferencias electrónicas"; excluded: cash withdrawals, credit-card use, social-security and tax payments, pension
  funds' and the Central Bank's transactions.
* from 18.6.2026: art. 382 as substituted by Ley 30-26 art. 40 (promulgated 18.6.2026; art. 62: in force on
  promulgation and publication; y2026/research/src/do/r3/l3026.txt): "un impuesto del 0.002 (2.0 por mil) sobre el
  valor de cada cheque ... así como los pagos realizados a través de transferencias electrónicas"; the same exclusions
  plus "las transferencias bancarias entre cuentas de una misma persona" (outside `transfersSent` by definition).

Inputs (`"flows"`): `chequesPaid`, `transfersSent`, each at 1,5 per mil to 17.6.2026 and 2 per mil from 18.6.2026 (an
undated 2026 line: 168/365 and 197/365 of the year's flow). The excluded payments (social security, taxes) are to be
left out of `transfersSent`; the date 18.6.2026 is the promulgation (publication in the Gaceta not read). -/

namespace DoGlobal.Flows
open TaxKernel TaxKernel.Global

def name : String := "4400 impuesto sobre cheques y transferencias electrónicas (CT art. 382)"

-- L057 D5: the day as a typed value (table bounds); its text below for messages
def ley3026Day : TaxKernel.Global.CalDay := TaxKernel.Global.CalDay.ymd 2026 6 18
def ley3026 : String := ley3026Day.iso

def st25 : String := "Código Tributario art. 382 (Ley 495-06 art. 27): 0.0015 (1,5 por mil) of each cheque paid and each electronic transfer payment, to 17.6.2026"
def st26 : String := "Código Tributario art. 382 as substituted by Ley 30-26 art. 40 (promulgated 18.6.2026): 0.002 (2 por mil) of each cheque paid and each electronic transfer payment, from 18.6.2026"

def levies : List FlowLevy :=
  [{ flow := .chequesPaid, oecd := .transactions, tax := "Impuesto sobre cheques y transferencias electrónicas (cheques)", rateNum := 15, rateDen := 10000,
     validTo := some ley3026Day, statute := st25 },
   { flow := .chequesPaid, oecd := .transactions, tax := "Impuesto sobre cheques y transferencias electrónicas (cheques)", rateNum := 2, rateDen := 1000,
     validFrom := some ley3026Day, statute := st26 },
   { flow := .transfersSent, oecd := .transactions, tax := "Impuesto sobre cheques y transferencias electrónicas (transferencias)", rateNum := 15, rateDen := 10000,
     validTo := some ley3026Day, statute := st25 },
   { flow := .transfersSent, oecd := .transactions, tax := "Impuesto sobre cheques y transferencias electrónicas (transferencias)", rateNum := 2, rateDen := 1000,
     validFrom := some ley3026Day, statute := st26 }]

def family : Family := flowFamily name levies

def notes (g : CanonGlobal) : List String := flowNotes levies g

def t (s : String) : CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => match parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default
def hh (y : Nat) (flows : String) (extra : String := "") : CanonGlobal :=
  t ("{\"id\":\"h\",\"year\":" ++ toString y ++ extra ++ ",\"household\":{\"id\":\"h\",\"adults\":[{\"age\":40}]}" ++
     (if flows == "" then "" else ",\"flows\":" ++ flows) ++ "}")
def dues (g : CanonGlobal) : List Int := (family.run [] g []).map (·.due)
-- 2025: 1,5 per mil of 200 000 in cheques and 1 000 000 transferred
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard dues (hh 2025 "{\"chequesPaid\":200000,\"transfersSent\":1000000}") == [300, 1500]
-- 2026 undated: 168/365 at 1,5 per mil, 197/365 at 2 per mil (365 000 transferred: 168 000 x 1,5 = 252, 197 000 x 2 = 394)
#guard dues (hh 2026 "{\"transfersSent\":365000}") == [252, 394]
-- dated: before and from 18.6.2026
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard dues (hh 2026 "{\"transfersSent\":1000000,\"date\":\"2026-06-17\"}") == [1500]
#guard dues (hh 2026 "{\"transfersSent\":1000000,\"date\":\"2026-06-18\"}") == [2000]
-- nothing given: listed (cheques and transfers, once each per window that applies)
#guard dues (hh 2025 "") == []
#guard (notes (hh 2025 "")).length == 2
#guard (notes (hh 2026 "")).length == 2

end DoGlobal.Flows
