import R4Common

/-! # GQ 2025: Social (P3-P7; generated from specs/pkgs/gq.json)

INSESO employer contribution (21,5 % of wages, all branches, no ceiling) (US SSA, Social Security Programs Throughout the World (SSPTW), Africa 2019, Equatorial Guinea (copy of 2020-08-02, facts restated): employer 21,5 % of gross covered monthly pay, with no earnings ceiling; the contribution also finances sickness, maternity, work injury and family allowances; official secondary, edition 2019 (flagged)): One employer rate for all branches. (FT 4: family not modelled). -/

namespace GqGlobal
open TaxKernel TaxKernel.Global

def inseso : Family :=
  -- Decreto 13/1985 arts. 1-2: "26% sobre los Salarios"; "Aportación De la Empresa": 19,5 + 2,0 = 21,5.
  -- Reglamento 100/1990 arts. 87-90: monthly "carácter periódico y fijo" pay;
  -- "sin que pueda ser inferior al mínimo legal que corresponda en cada caso".
  -- National general regime; covered fixed periodic wages are the input assumption.
  -- Current-year minimum, special coverage and later amendments are not modelled.
  -- 2025/2026: existing fixed rate retained; current-year consolidation unread.
  R4.payrollCapFamily .sscEmployer "INSESO employer contribution (21,5 % of wages, all branches, no ceiling)" 2150 (-1) "INSESO official BOE compilation, https://www.inseso.org/descargas/normativas/seguridad-social (retrieved 2026-11-26; compilation through Decreto97/2020; SHA256 7fa7d3a9b020fb0a43187b14acb4a27c56f5e4e4f80ab28476f594d19a5cd82f): Decreto13/1985 arts1-2, effective 1985-01-01 under art6, employer 19,5+2,0=21,5%; Reglamento100/1990 arts87-90, fixed periodic monthly remuneration and legal minimum; no earnings ceiling in the cited provisions; current-year minimum, special coverage and later amendments not modelled; existing fixed rate retained on 2025 and 2026, current-year consolidation unread" (level := .social)

def insesoT : CanonGlobal := { id := "c", entity := .company, household := { id := "c" }, company := { payroll := 1000000, employees := 1 } }
#guard ((inseso.run [] insesoT []).map (·.due)) == [215000]

def socialNotes (g : CanonGlobal) : List String :=
  []

end GqGlobal
