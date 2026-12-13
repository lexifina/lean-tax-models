import VeTax.Legacy
import TaxKernel.Global
import AmerCommon

namespace VeGlobal
open TaxKernel TaxKernel.Global Lean

/-! 2025 fix (2026-11-22, found by the 2026 work, FIXES_2025.md ve). The 1.x model computes in unidades tributarias and
charges nothing without the input `veUT`. Código Orgánico Tributario (G.O. 6.507 Ext., 29.1.2020) art. 3 Parágrafo
Tercero: "En los casos de tributos que se liquiden por períodos anuales, la unidad tributaria aplicable será la que esté
vigente al cierre del ejercicio fiscal respectivo"; Providencia SENIAT (G.O. 43.140, 2.6.2025) "se reajusta el valor de
la Unidad Tributaria de nueve bolívares (Bs. 9,00) a cuarenta y tres bolívares (Bs. 43,00)". So ejercicio 2025 uses
Bs 43 (B: no later 2025 providencia was looked for). The vendored 1.x code is not edited: the 2025 global model gives the
1.x `veUT` = 43 when the line gives none. Legacy mode (no `--global`) is the 1.x program and still needs `veUT`. -/

/-- `j` with `k` set to `v` unless `k` is present. -/
def setIfAbsent (j : Json) (k : String) (v : Int) : Json :=
  match j.getObjVal? k with
  | .ok _ => j
  | .error _ => match j with
    | .obj _ => j.setObjVal! k (toJson v)
    | _ => Json.mkObj [(k, toJson v)]

/-- The canon with the U.T. at the close of 2025 (Bs 43) as the 1.x input `veUT` (unless given). -/
def withUT (c : HouseholdLine) : HouseholdLine := { c with raw := setIfAbsent c.raw "veUT" 43 }

def noteUT : String :=
  "veUT: Bs 43 (Providencia SENIAT, G.O. 43.140 of 2.6.2025; COT art. 3 Paragrafo Tercero: the U.T. in force at the close of the year) unless veUT is given"

/-- The 1.x output with the note on the U.T. used when the line gave none. -/
def fixOut (hasUT : Bool) (o : Out) : Out := if hasUT then o else { o with unsupported := o.unsupported ++ [noteUT] }

/-- The 1.x country with the 2025 U.T. (2025 fix). -/
def country25 : Country :=
  { VeTax.country with
    compute := fun c => fixOut (c.int? "veUT").isSome (VeTax.country.compute (withUT c)),
    computeWith := fun args c => fixOut (c.int? "veUT").isSome (VeTax.country.computeWith args (withUT c)) }

/-- The 1.x model with the 2025 U.T. (`ofCountry`; 2025 fix 2026-11-22). -/
def base : GlobalModel := GlobalModel.ofCountry country25

-- 2025 fix guards: 1 774 U.T. of wages (= Bs 76 282): 50 U.T. = Bs 2 150; a given veUT is kept
def gUT : HouseholdLine := { id := "g", adults := [{ age := 40, wages := 76282 }] }
def gUT9 : HouseholdLine := { gUT with raw := Json.mkObj [("veUT", toJson (9 : Int))] }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (VeTax.country.compute gUT).incomeTax == 0
#guard (country25.compute gUT).incomeTax == 2150
#guard (country25.compute gUT9).incomeTax == (VeTax.country.compute gUT9).incomeTax
#guard (withUT gUT).int? "veUT" == some 43

/-- The 1.x income tax (income tax + surtaxes + local income tax) of a household: for stacking (`stackedTax`). -/
def pitOf (args : List String) (c : HouseholdLine) : Int := jsonIncomeTax (base.pit args c)

end VeGlobal
