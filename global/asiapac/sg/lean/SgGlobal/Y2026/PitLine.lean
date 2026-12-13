import SgGlobal.Model
import SgGlobal.Y2026.Pit.Basic

/-! # Singapore 2026 (income year 2026, YA 2027): the 1.x model copied to `Y2026/Pit` (namespace `SgTax26`,
`pit_copy.py`) and patched by `build/b3/sg_patch26.py` (each change marked `-- Y2026`): CPF Board "CPF contribution
rates from 1 Jan 2026" Table 1: OW ceiling $8,000 (2025: $7,400); employee share above 55-60 18 % (17 %), above 60-65
12.5 % (11.5 %), phase-in factors 0.54 / 0.375; the resident schedule "From YA 2024 onwards" (IRAS page, Nov 2026)
unchanged; no YA 2027 rebate listed. Reliefs (EIR, QCR, spouse) kept at their YA 2026 values (not re-read).
Builder 3. -/

namespace SgGlobal.Y2026
open TaxKernel TaxKernel.Global

def k26 : Country := { SgTax26.country with year := "2026", name := "Singapore (YA 2027)" }

def evidence : String :=
  "CPF Board table from 1 Jan 2026 (cpf_rates_2026.pdf): OW ceiling $8,000, employee 18 % (55-60), 12.5 % (60-65), phase-in 0.54 / 0.375; IRAS resident rates 'From YA 2024 onwards' (official secondary, ITA Second Schedule not read); reliefs not re-read; 1.x copy SgTax26 + build/b3/sg_patch26.py (builder 3)"

def h40 : HouseholdLine := { id := "a", adults := [{ age := 40, wages := 96000 }] }
def h57 : HouseholdLine := { id := "a", adults := [{ age := 57, wages := 96000 }] }
def h62 : HouseholdLine := { id := "a", adults := [{ age := 62, wages := 7200 }] }
def hLo : HouseholdLine := { id := "a", adults := [{ age := 40, wages := 60000 }] }
-- OW ceiling: 20 % x 8,000 x 12 (2026) vs 20 % x 7,400 x 12 (2025)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (k26.computeWith [] h40).employeeSocial == 19200
#guard (SgTax.country.computeWith [] h40).employeeSocial == 17760
-- above 55-60: 18 % x 8,000 x 12 vs 17 % x 7,400 x 12
#guard (k26.computeWith [] h57).employeeSocial == 17280
#guard (SgTax.country.computeWith [] h57).employeeSocial == 15096
-- above 60-65 phase-in, TW $600 a month: 0.375 x 100 = 37.5 -> 37 (rounded down) x 12; 2025 0.345 -> 34 x 12
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (k26.computeWith [] h62).employeeSocial == 444
#guard (SgTax.country.computeWith [] h62).employeeSocial == 408
-- below the ceiling at age 40 nothing moves
#guard (k26.computeWith [] hLo).employeeSocial == (SgTax.country.computeWith [] hLo).employeeSocial
#guard (k26.computeWith [] hLo).incomeTax == (SgTax.country.computeWith [] hLo).incomeTax
-- a higher CPF relief lowers the tax (same schedule)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (k26.computeWith [] h40).incomeTax < (SgTax.country.computeWith [] h40).incomeTax

end SgGlobal.Y2026
