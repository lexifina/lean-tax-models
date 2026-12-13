import CuTax.Legacy
import TaxKernel.Global
import AmerCommon

/-! 2025 fix (builder B15, 2026-11-23, FIXES_2025.md cu, FINDINGS CU 2025-FIX-B15; research errata "reviewer R16" CU pit; the
follow-up of CU 2025-CHECK-1, 2025 fixes batch 3). The 1.x note on self-employment cites "Ley 174 art. 65", the scale for
the 2024 declarations. For income obtained in 2025 the scale is Ley 181/2025 (Presupuesto 2026, G.O. No. 99 Ordinaria of
29.12.2025, `y2026/fix2025/cu_src/goc-2025-o99_1.pdf`) art. 49.1 ("por los ingresos obtenidos en el año 2025, la
siguiente escala progresiva": 5 % to 25 000 ... 50 % above 1 000 000 CUP), and it binds only artists and intellectuals,
journalists, designers, the self-employed, representatives of foreign firms, local-project holders and staff of foreign
representations; wage earners keep Ley 113 arts. 22 and 26 (art. 51.1), as the model computes them (not a bug, batch 3).
Only that note changes. The vendored 1.x code is not edited: `country25` maps the 1.x output's note; legacy mode (no
`--global`) is the 1.x program. -/

namespace CuGlobal
open TaxKernel TaxKernel.Global Lean

def selfNote1x : String := "self-employed (trabajadores por cuenta propia): Ley 174 art. 65 scale and quotas not modelled"

/-- The 1.x output with its self-employment note replaced. -/
def withSelfNote (s : String) (o : Out) : Out :=
  { o with unsupported := o.unsupported.map fun u => if u == selfNote1x then s else u }

def selfNote25 : String :=
  "self-employment: this PIT line excludes the income; a separate global 1100 charge may apply under Ley 181/2025 art. 49.1; see global unsupported messages for scope and uncomputed amounts"

def out25 (c : HouseholdLine) : Out := withSelfNote selfNote25 (CuTax.out c)

def country25 : Country := { CuTax.country with compute := out25, computeWith := fun _ c => out25 c }

def hh (w se : Int) : HouseholdLine := { id := "t", adults := [{ wages := w, selfEmployment := se }] }
-- without self-employment the line is the 1.x line; with it only the note differs
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard [hh 0 0, hh 60000 0, hh 600000 0].all fun c => (out25 c).toJson == (CuTax.out c).toJson
#guard (out25 (hh 60000 1000)).unsupported.contains selfNote25 && (CuTax.out (hh 60000 1000)).unsupported.contains selfNote1x
#guard (out25 (hh 60000 1000)).incomeTax == (CuTax.out (hh 60000 1000)).incomeTax

/-- The 1.x model with the 2025 note (`ofCountry country25`). -/
def base : GlobalModel := GlobalModel.ofCountry country25

/-- The 1.x income tax (income tax + surtaxes + local income tax) of a household: for stacking (`stackedTax`). -/
def pitOf (args : List String) (c : HouseholdLine) : Int := jsonIncomeTax (base.pit args c)

end CuGlobal
