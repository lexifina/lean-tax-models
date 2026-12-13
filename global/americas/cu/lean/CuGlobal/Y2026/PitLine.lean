import CuGlobal.Pit

/-! # Cuba 2026: the PIT line and the stacked capital-income family (builder B15)

Ley 181/2025 "Del Presupuesto del Estado para el Año 2026" (G.O. No. 99 Ordinaria of 29.12.2025, read from the Ministerio
de Finanzas y Precios copy; research cu pit, errata reviewer R16): art. 20.3 keeps the Contribución Especial a la Seguridad
Social at 5 % of monthly income to CUP 15,000 and 10 % above (Ley 174 art. 20.2 in 2025); art.51.1 keeps wages taxable. Resolution41/2023 III-VI gives monthly marginal withholding,
CUP3260 exempt, then3/5/7.5/10/15/20%, and exempts covered workers from annual declaration, as in2025. Article 49.1 provides a scale for 2025 income of the listed groups, including the self-employed. The 2026 PIT line addresses wages; a separate global family may assess qualifying self-employment income. -/

namespace CuGlobal.Y2026
open TaxKernel TaxKernel.Global AmerCommon CuGlobal Lean

def selfNote26 : String :=
  "self-employment: this PIT line excludes the income; a separate global 1100 charge may apply under Ley 113 art. 26.1; see global unsupported messages for scope and uncomputed amounts"

def out26 (c : HouseholdLine) : Out := withSelfNote selfNote26 (CuTax.out c)

def k26 : Country := { CuTax.country with compute := out26, computeWith := fun _ c => out26 c }

def pitEvidence26 : String :=
  "Ley 181/2025 (Presupuesto 2026, G.O. No. 99 Ordinaria 29.12.2025): art. 20.3 Contribucion Especial a la Seguridad Social 5 % to CUP 15,000 a month and 10 % above, as in 2025; art.51.1 wages taxable; Resolution41/2023 III-VI monthly withholding, verified by MFP pdf828.pdf, as in2025; art. 49.1 provides a scale for 2025 income of listed groups including the self-employed; qualifying self-employment may be assessed by a separate global 1100 family (research cu pit corrected by errata reviewer R16; builder B15)"

/-- The stacked family rebuilt on this key's PIT (`k26`; PATTERN 2: never `.same`). -/
def capF26 : Family :=
  stackFamily (fun args c => jsonIncomeTax ((k26.computeWith args c).toJson))
    "1.x model income tax on household interest, dividends, rentalIncome, capitalGains (stackedTax); 2026: Ley 113 art. 26 scale unchanged (Ley 181/2025 art. 51.1)"

def hh (w se : Int) : HouseholdLine := { id := "t", adults := [{ wages := w, selfEmployment := se }] }
-- wage earners: the 2026 line is the 2025 line (2025 model country25 and the 1.x alike)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard [hh 0 0, hh 60000 0, hh 600000 0, hh 2400000 0].all fun c => (out26 c).toJson == (CuTax.out c).toJson && (out26 c).toJson == (out25 c).toJson
-- Wages600,000: CESS51,000; gross50,000/month PIT2087+4000=6087, annual73044.
#guard (out26 (hh 600000 0)).employeeSocial == 51000
#guard (out26 (hh 600000 0)).incomeTax == 73044
-- self-employment: only the note differs from 2025
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (out26 (hh 60000 1000)).unsupported.contains selfNote26 && (out26 (hh 60000 1000)).incomeTax == (out25 (hh 60000 1000)).incomeTax

end CuGlobal.Y2026
