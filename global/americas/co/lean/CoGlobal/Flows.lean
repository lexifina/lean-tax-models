import TaxKernel.Global2

/-! # CO: Gravamen a los Movimientos Financieros (GMF, 4 por mil), kernel 2.14.0 payment flows

Kernel maintainer K1, 2026-11-23 (CO 2025-FIX-2; research CO 16). Estatuto Tributario as consolidated in the DIAN normograma
(official; copy taken 2026-11-22, y2026/research/src/co/et_index.htm, and the Senado copy of 2026-11-21 in
americas/co/law/et/estatuto_tributario_pr035.txt; both show no 2023-26 amendment of these articles):

* art. 871: the GMF is due on "la realización de las transacciones financieras, mediante las cuales se disponga de
  recursos depositados en cuentas corrientes o de ahorros"; art. 874: base = "el valor total de la transacción
  financiera mediante la cual se dispone de los recursos"; art. 875: borne by the users of the financial system;
* art. 872 (Ley 1819 de 2016 art. 214): "La tarifa del gravamen a los movimientos financieros será del cuatro por mil
  (4 x 1.000)";
* art. 879 num. 1 (Ley 1739 de 2014 art. 47): exempt "Los retiros efectuados de las cuentas de ahorro ... que no
  excedan mensualmente de trescientos cincuenta (350) UVT", one account per holder. With annual flows the cap is taken
  as 12 x 350 UVT a year (UVT 49 799 in 2025, 52 374 in 2026: Res. DIAN 000193/2024 and 000238/2025, research CO).

Inputs (`"flows"`): `bankDebits` (dispositions; transfers between own accounts, exempt by art. 879 num. 14, are
outside it by definition) less `savingsDebits` up to the cap. Not applied (listed): the deduction of 50 % of the GMF
paid for income tax (ET art. 115) and the other art. 879 exemptions. -/

namespace CoGlobal.Flows
open TaxKernel TaxKernel.Global

def name : String := "4400 gravamen a los movimientos financieros (GMF)"

def tax : String := "Gravamen a los Movimientos Financieros (GMF, 4 x 1.000)"

def statute (uvtNote : String) : String :=
  "ET arts. 871, 872 (Ley 1819 de 2016 art. 214: 4 x 1.000), 874, 879 num. 1 (savings withdrawals up to 350 UVT a month exempt, " ++ uvtNote ++ "); DIAN normograma, read 2026-11-23"

def uvt25 : Int := 49799
def uvt26 : Int := 52374

def levies : List FlowLevy :=
  [{ flow := .bankDebits, oecd := .transactions, tax := tax, rateNum := 4, rateDen := 1000, exemptFlow := some .savingsDebits,
     exemptCap := some (12 * 350 * uvt25), validFrom := some (TaxKernel.Global.CalDay.ymd 2025 1 1), validTo := some (TaxKernel.Global.CalDay.ymd 2026 1 1),
     statute := statute "UVT 2025 = 49 799: 12 x 350 UVT = 209 155 800 a year" },
   { flow := .bankDebits, oecd := .transactions, tax := tax, rateNum := 4, rateDen := 1000, exemptFlow := some .savingsDebits,
     exemptCap := some (12 * 350 * uvt26), validFrom := some (TaxKernel.Global.CalDay.ymd 2026 1 1),
     statute := statute "UVT 2026 = 52 374: 12 x 350 UVT = 219 970 800 a year" }]

def family : Family := flowFamily name levies

def notes (g : CanonGlobal) : List String :=
  flowNotes levies g ++
  (if (flowAmount? g .bankDebits).isSome then
    ["GMF: not applied: deduction of 50 % of the GMF paid for income tax (ET art. 115) and the other art. 879 exemptions; the 350 UVT monthly exemption is taken as 12 x 350 UVT a year"]
   else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard 12 * 350 * uvt25 == 209155800
#guard 12 * 350 * uvt26 == 219970800

def t (s : String) : CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => match parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default
def hh (y : Nat) (flows : String) : CanonGlobal :=
  t ("{\"id\":\"h\",\"year\":" ++ toString y ++ ",\"household\":{\"id\":\"h\",\"adults\":[{\"age\":40}]}" ++
     (if flows == "" then "" else ",\"flows\":" ++ flows) ++ "}")
def dues (g : CanonGlobal) : List Int := (family.run [] g []).map (·.due)
-- 4 x 1.000 of 60 000 000 debits, 20 000 000 from the exempt savings account: 160 000 in both years
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard dues (hh 2025 "{\"bankDebits\":60000000,\"savingsDebits\":20000000}") == [160000]
#guard dues (hh 2026 "{\"bankDebits\":60000000,\"savingsDebits\":20000000}") == [160000]
-- savings withdrawals above the cap: 2025 cap 209 155 800, 2026 cap 219 970 800
#guard dues (hh 2025 "{\"bankDebits\":300000000,\"savingsDebits\":300000000}") == [363376]
#guard dues (hh 2026 "{\"bankDebits\":300000000,\"savingsDebits\":300000000}") == [320116]
-- no savings part given: nothing exempted
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard dues (hh 2026 "{\"bankDebits\":1000000}") == [4000]
#guard dues (hh 2025 "") == []
#guard (notes (hh 2025 "")).length == 1
#guard (notes (hh 2026 "{\"bankDebits\":1}")).length == 1

end CoGlobal.Flows
