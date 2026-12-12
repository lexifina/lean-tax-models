import RoGlobal.Property
import TaxKernel.Global2

/-! RO2026 high-value residential buildings and registered cars.
Read held official Portal Legislativ consolidated FiscalCode art.500^1,500^2 and500^3;
art.500^2 a/b amended by Legea239/15Dec2025 art.XII pct.51, effective1Jan2026:
0.9% of residential taxable value above2500000lei, and acquisition value above375000lei
for cars for5 fiscal years from handover. Full-year tax under500^3(1).
Statutory values and handover year are explicit inputs; unpriced facts appear in shared hvNotes.
-/
/- Generated from owner high_value_basis_year26.current.json via generate_high_value_basis_year.py.
Both-year source conditions and limitations: HIGH_VALUE_BASIS_REVIEW.md. -/
namespace RoGlobal.Y2026.Property
open TaxKernel TaxKernel.Global

def hvBase (a : Asset) : Int := a.assessed
def hvBuilding (b : Int) : Int := divR .down (9 * pos (b - 2500000)) 1000
def hvCar (v : Int) : Int := divR .down (9 * pos (v - 375000)) 1000

def hvF : Family := RoGlobal.Property.hvFamily 9
  "Legea239/2025 art.XII pct.51, effective1Jan2026; Codul fiscal art.500^1, 500^2, 500^3: 2026, 0.9% above 2500000 lei for buildings and 375000 lei for cars; full fiscal year"

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard hvBuilding 3000000 == 4500
#guard hvBuilding 2500000 == 0
#guard hvCar 500000 == 1125
#guard hvCar 375000 == 0
end RoGlobal.Y2026.Property
