import CuGlobal.Pit

/-! # Cuba 2026: the PIT line and the stacked capital-income family

Ley 181/2025 "Del Presupuesto del Estado para el Año 2026" (G.O. No. 99 Ordinaria of 29.12.2025, read from the Ministerio
de Finanzas y Precios copy; pit): art. 20.3 keeps the Contribución Especial a la Seguridad
Social at 5 % of monthly income to CUP 15,000 and 10 % above (Ley 174 art. 20.2 in 2025); art.51.1 keeps wages taxable. Resolution41/2023 III-VI gives monthly marginal withholding,
CUP3260 exempt, then3/5/7.5/10/15/20%, and exempts covered workers from annual declaration, as in2025. The art. 49.1 scale (5 % to 25 000 ... 50 %
above 1 000 000) applies only to the annual settlement of artists, the self-employed and the other listed groups (not
modelled, as in 2025), never to wages. For the modelled wage earner the 2026 PIT is the 2025 one; only the self-employment
note changes. -/

namespace CuGlobal.Y2026
open TaxKernel TaxKernel.Global AmerCommon CuGlobal Lean

def selfNote26 : String :=
  "self-employed, artists and the other groups of Ley 181/2025 art. 49.1: the annual settlement scale for 2026 income (set by the following budget law) and quotas not modelled; wages: Resolution41/2023 III-VI monthly withholding (Ley181 art.51.1)"

def out26 (c : Canon) : Out := withSelfNote selfNote26 (CuTax.out c)

def k26 : Country := { CuTax.country with compute := out26, computeWith := fun _ c => out26 c }

def pitEvidence26 : String :=
  "Ley 181/2025 (Presupuesto 2026, G.O. No. 99 Ordinaria 29.12.2025): art. 20.3 Contribucion Especial a la Seguridad Social 5 % to CUP 15,000 a month and 10 % above, as in 2025; art.51.1 wages taxable; Resolution41/2023 III-VI monthly withholding, verified by MFP pdf828.pdf, as in2025; the art. 49.1 scale binds artists, the self-employed and the listed groups only (not modelled), not wage earners (pit corrected)"

/-- The stacked family rebuilt on this key's PIT (`k26`; PATTERN 2: never `.same`). -/
def capF26 : Family :=
  stackFamily (fun args c => jsonIncomeTax ((k26.computeWith args c).toJson))
    "1.x model income tax on household interest, dividends, rentalIncome, capitalGains (stackedTax); 2026: Ley 113 art. 26 scale unchanged (Ley 181/2025 art. 51.1)"

def hh (w se : Int) : Canon := { id := "t", adults := [{ wages := w, selfEmployment := se }] }
-- wage earners: the 2026 line is the 2025 line (2025 model country25 and the 1.x alike)
#guard [hh 0 0, hh 60000 0, hh 600000 0, hh 2400000 0].all fun c => (out26 c).toJson == (CuTax.out c).toJson && (out26 c).toJson == (out25 c).toJson
-- Wages600,000: CESS51,000; gross50,000/month PIT2087+4000=6087, annual73044.
#guard (out26 (hh 600000 0)).employeeSocial == 51000
#guard (out26 (hh 600000 0)).incomeTax == 73044
-- self-employment: only the note differs from 2025
#guard (out26 (hh 60000 1000)).unsupported.contains selfNote26 && (out26 (hh 60000 1000)).incomeTax == (out25 (hh 60000 1000)).incomeTax

end CuGlobal.Y2026
