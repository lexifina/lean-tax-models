import MuGlobal.Model
import TaxKernel.Global2.MultiYear
import MuGlobal.Y2026.Pit.Basic
import TaxKernel.Keys
import TaxKernel.KeyRead

/-! # Mauritius 2026 = income year 2026-27 (1 July 2026 - 30 June 2027; the 2025 model is income year 2025-26): the 1.x
model copied to `Y2026/Pit` (namespace `MuTax26`, `pit_copy.py`) and patched by `build/b3/mu_patch26.py`: FA 2026
s. 7 (v) First Schedule Part I (0 / 10 / 20 / 35 %, 35 % above Rs 12 million); no individual fair share contribution
(s. 16C ends with income year 2025-26, FA 2026 s. 7 (b)); CSG untouched (FA 2026 s. 18 only adds s. 30AA). Third
Schedule dependent deductions retained; NSF cap updated to29,710 for1July2026 from the MRA contribution table; ages18-64 per NSF Act s2/Second Schedule. Builder 3. -/

namespace MuGlobal.Y2026
open TaxKernel TaxKernel.Global

/-- ITA 1995 s. 27 (1) (MRA consolidation): "No person shall be entitled to personal reliefs, deductions and
allowances under Sub-part C, D or E of Part III unless he is resident in Mauritius in the income year in which the
income is derived." The dependents deduction (s. 27 (2), Third Schedule; Sub-part C) is claimed by the first adult in
this model, so a first adult with `resident = false` gets none (as with `muDependentDeductionClaimed = false`). The
First Schedule rate bands (0 % band included) are rates, not reliefs, and stay the same. -/
def noReliefsIfNonResident (c : HouseholdLine) : HouseholdLine :=
  match (TaxKernel.K.«adults».arr c.raw)[0]? with
  | some j =>
    match j.getObjVal? TaxKernel.K.«resident».name with
    | .ok (.bool false) => { c with raw := c.raw.setObjVal! TaxKernel.K.«muDependentDeductionClaimed».name (Lean.Json.bool false) }
    | _ => c
  | none => c

-- Per-adult residency for ITA 1995 s. 27 (1) is enforced symmetrically in `MuTax26.out`.
def k26 : Country :=
  { MuTax26.country with
    year := "2026-27"
    name := "Mauritius (income year 2026-27)" }

def evidence : String :=
  "income year 2026-27: FA 2026 s. 7 (v) First Schedule Part I 0/10/20/35 % (35 % above Rs 12 m), s. 7 (b) no individual FSC (A); CSG untouched (s. 18); dependent deductions not re-read (B); NSF cap29,710 from MRA1July2026 table and statutory ages18-64; 1.x copy MuTax26 + build/b3/mu_patch26.py (builder 3)"

def hHi : HouseholdLine := { id := "a", adults := [{ age := 40, wages := 15000000 }] }
def hDiv : HouseholdLine := { id := "a", adults := [{ age := 40, wages := 13000000 }], dividends := 2000000 }
def hLo : HouseholdLine := { id := "a", adults := [{ age := 40, wages := 1000000 }] }
-- 15 m: 50 000 + 20 % x 11 m + 35 % x 3 m = 3 300 000 (2025-26: 50 000 + 20 % x 14 m = 2 850 000, plus FSC 450 000)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (k26.computeWith [] hHi).incomeTax == 3300000
#guard (MuTax.country.computeWith [] hHi).incomeTax == 2850000
-- the 12 m edge: 2026-27 tax on 12 000 001 is 0.35 above 12 m (rounded down: 0)
#guard (k26.computeWith [] { id := "a", adults := [{ age := 40, wages := 12000000 }] }).incomeTax == 2250000
#guard (k26.computeWith [] { id := "a", adults := [{ age := 40, wages := 12000100 }] }).incomeTax == 2250035
-- dividends: FSC 15 % on (13 m + 2 m - 12 m) in 2025-26, none in 2026-27; tax on 13 m: 2 250 000 + 350 000
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (k26.computeWith [] hDiv).incomeTax == 2600000
#guard (MuTax.country.computeWith [] hDiv).surtaxes == [("FairShareContribution", 450000)]
#guard (k26.computeWith [] hDiv).surtaxes == [("FairShareContribution", 0)]
-- PIT below12m is unchanged; the higher2026 NSF ceiling adds132 rupees annually here.
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (k26.computeWith [] hLo).incomeTax == (MuTax.country.computeWith [] hLo).incomeTax
#guard (k26.computeWith [] hLo).employeeSocial == (MuTax.country.computeWith [] hLo).employeeSocial + 132
-- ITA 1995 s. 27 (2), (4), (5) (a), (6): dependent claiming is symmetric across both spouses.
private def hSwapA : HouseholdLine := { id := "sa", married := true, adults := [{ age := 45, wages := 1000000 }, { age := 45, wages := 0 }] }
private def hSwapB : HouseholdLine := { id := "sb", married := true, adults := [{ age := 45, wages := 0 }, { age := 45, wages := 1000000 }] }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (MuTax.country.computeWith [] hSwapA).incomeTax == 39000
#guard (MuTax.country.computeWith [] hSwapB).incomeTax == 39000
#guard (k26.computeWith [] hSwapA).incomeTax == 39000
#guard (k26.computeWith [] hSwapB).incomeTax == 39000
private def hChA : HouseholdLine := { id := "ca", married := true, children := [{ age := 5 }], adults := [{ age := 45, wages := 2000000 }, { age := 45, wages := 500000 }] }
private def hChB : HouseholdLine := { id := "cb", married := true, children := [{ age := 5 }], adults := [{ age := 45, wages := 500000 }, { age := 45, wages := 2000000 }] }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (MuTax.country.computeWith [] hChA).incomeTax == 228000
#guard (MuTax.country.computeWith [] hChB).incomeTax == 228000
#guard (k26.computeWith [] hChA).incomeTax == 228000
#guard (k26.computeWith [] hChB).incomeTax == 228000
private def hChSpA : HouseholdLine := { id := "csa", married := true, children := [{ age := 5 }], adults := [{ age := 45, wages := 2000000 }, { age := 45, wages := 110000 }] }
private def hChSpB : HouseholdLine := { id := "csb", married := true, children := [{ age := 5 }], adults := [{ age := 45, wages := 110000 }, { age := 45, wages := 2000000 }] }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (MuTax.country.computeWith [] hChSpA).incomeTax == 234000
#guard (MuTax.country.computeWith [] hChSpB).incomeTax == 234000
#guard (k26.computeWith [] hChSpA).incomeTax == 234000
#guard (k26.computeWith [] hChSpB).incomeTax == 234000

end MuGlobal.Y2026
