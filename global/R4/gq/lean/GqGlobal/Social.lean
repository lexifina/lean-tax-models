import R4Common

/-! # GQ 2025: Social (P3-P7; generated from specs/pkgs/gq.json)

INSESO employer contribution (21,5 % of wages, all branches, no ceiling) (US SSA, Social Security Programs Throughout the World (SSPTW), Africa 2019, Equatorial Guinea (copy of 2020-08-02, facts restated): employer 21,5 % of gross covered monthly pay, with no earnings ceiling; the contribution also finances sickness, maternity, work injury and family allowances; official secondary, edition 2019 (flagged)): One employer rate for all branches. (FT 4: family not modelled). -/

namespace GqGlobal
open TaxKernel TaxKernel.Global

def inseso : Family :=
  R4.payrollCapFamily .sscEmployer "INSESO employer contribution (21,5 % of wages, all branches, no ceiling)" 2150 (-1) "US SSA, Social Security Programs Throughout the World (SSPTW), Africa 2019, Equatorial Guinea (copy of 2020-08-02, facts restated): employer 21,5 % of gross covered monthly pay, with no earnings ceiling; the contribution also finances sickness, maternity, work injury and family allowances; official secondary, edition 2019 (flagged)" (level := .social)

def insesoT : CanonGlobal := { id := "c", entity := .company, household := { id := "c" }, company := { payroll := 1000000, employees := 1 } }
#guard ((inseso.run [] insesoT []).map (·.due)) == [215000]

def socialNotes (g : CanonGlobal) : List String :=
  []

end GqGlobal
