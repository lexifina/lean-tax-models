import TaxKernel.Global2

/-! # AR: impuesto sobre los créditos y débitos en cuentas bancarias (Ley 25.413), kernel 2.14.0 payment flows

Kernel maintainer K1, 2026-11-23 (AR 2025-FIX-2; research AR 13). Read on ARCA's Biblioteca Electrónica (official, the
tax authority's consolidated texts, fetched 2026-11-23; y2026/research/src/k1/arca_ley25413.*, arca_dec380.*):

* Ley 25.413 art. 1 (text per Ley 27.541): a tax "cuya alícuota será fijada por el Poder Ejecutivo nacional hasta un
  máximo del SEIS POR MIL (6 o/oo)" on "a) Los créditos y débitos efectuados en cuentas -cualquiera sea su naturaleza-
  abiertas en las entidades regidas por la Ley de Entidades Financieras"; borne by the account holder; the base is the
  gross amount of each credit and debit.
* Decreto 380/2001 art. 7: "La alícuota general del impuesto será del SEIS POR MIL (6‰) para los créditos y del SEIS
  POR MIL (6‰) para los débitos"; payment accounts the same. Art. 10 u) exempts "Los débitos y créditos en cuentas de
  caja de ahorro" (the 2024-26 amendments, Decretos 847/2024, 408/2026, 475/2026, touch only other art. 10
  exemptions, not art. 7 or 10 u)). Art. 13: 33 % of the tax at the general rate is creditable against income tax.
* In force in 2025 and 2026: Ley 27.432 art. 2 prorogued arts. 1-6 of Ley 25.413 to 31.12.2022 and Ley 27.702 art. 1
  "Prorrógase hasta el 31 de diciembre de 2027, inclusive, el plazo establecido en el artículo 2° de la ley 27.432"
  (ARCA Biblioteca, LEY_C_027702_2022_11_16; the Ministry's table "vigencia de los impuestos al 30-09-2024" gives
  31/12/2027 for this tax).

Inputs (`"flows"`): `bankCredits`, `bankDebits` (all accounts, own transfers excluded) less `savingsCredits`,
`savingsDebits` (caja de ahorro, exempt). Not applied (listed): the double rate on cash withdrawals by companies that
are not micro or small enterprises (Ley 25.413 art. 1, third paragraph), reduced rates (2,5 ‰ / 5 ‰) and the other
art. 10 exemptions, and the art. 13 income-tax credit. Same rule in 2025 and 2026 (open window). -/

namespace ArGlobal.Flows
open TaxKernel TaxKernel.Global

def name : String := "4400 impuesto sobre los créditos y débitos en cuentas bancarias (Ley 25.413)"

def statute : String :=
  "Ley 25.413 art. 1 a) (text per Ley 27.541); Decreto 380/2001 art. 7 (alícuota general 6 ‰ on credits and 6 ‰ on debits), art. 10 u) (caja de ahorro accounts exempt); in force to 31.12.2027 (Ley 27.432 art. 2, Ley 27.702 art. 1); ARCA Biblioteca Electrónica, read 2026-11-23"

def levies : List FlowLevy :=
  [{ flow := .bankCredits, oecd := .transactions, tax := "Impuesto sobre los créditos y débitos en cuentas bancarias (créditos)",
     rateNum := 6, rateDen := 1000, exemptFlow := some .savingsCredits, statute := statute },
   { flow := .bankDebits, oecd := .transactions, tax := "Impuesto sobre los créditos y débitos en cuentas bancarias (débitos)",
     rateNum := 6, rateDen := 1000, exemptFlow := some .savingsDebits, statute := statute }]

def family : Family := flowFamily name levies

/-- Absent flows (not computed), and what the charge leaves out when flows are given. -/
def notes (g : CanonGlobal) : List String :=
  flowNotes levies g ++
  (if (flowAmount? g .bankDebits).isSome || (flowAmount? g .bankCredits).isSome then
    ["Impuesto sobre los créditos y débitos (Ley 25.413): not applied: 33 % credit against income tax (Decreto 380/2001 art. 13), double rate on cash withdrawals of companies that are not micro or small enterprises (art. 1), reduced rates and the other art. 10 exemptions"]
   else [])

def t (s : String) : CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => match parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default
def hh (y : Nat) (flows : String) : CanonGlobal :=
  t ("{\"id\":\"h\",\"year\":" ++ toString y ++ ",\"household\":{\"id\":\"h\",\"adults\":[{\"age\":40}]}" ++
     (if flows == "" then "" else ",\"flows\":" ++ flows) ++ "}")
def dues (g : CanonGlobal) : List Int := (family.run [] g []).map (·.due)
-- 6 per mil of each, caja de ahorro movements exempt
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard dues (hh 2025 "{\"bankCredits\":12000000,\"bankDebits\":10000000,\"savingsCredits\":12000000,\"savingsDebits\":4000000}") == [0, 36000]
#guard dues (hh 2026 "{\"bankCredits\":100000000,\"bankDebits\":90000000}") == [600000, 540000]
-- nothing given: nothing charged, both listed as not computed
#guard dues (hh 2025 "") == []
#guard (notes (hh 2025 "")).length == 2
#guard (notes (hh 2026 "{\"bankDebits\":1000}")).length == 2

end ArGlobal.Flows
