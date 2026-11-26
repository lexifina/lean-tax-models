import R4Common

/-! # SZ 2025: Social (P3-P7; generated from specs/pkgs/sz.json)

Eswatini National Provident Fund, employer contribution (5 % of wages up to E4 000 a month) (Eswatini National Provident Fund Order 1974; ENPF (Statutory Contributions) Regulations, Legal Notice No. 5 of 2025 reg. 2 (1) (a) (as reproduced by the Fund); rate 5 % + 5 % from the Fund's 'Statutory Contributions Calculations 2023' table (archive)): LN 5/2025 reg. 2 (1): statutory contributions are payable in respect of wages of '(a) Four Thousand Emalangeni (E4,000.00) or less during any calendar month for 2025'; ENPF table: on wages of 300,00 the amount submitted is 30,00, employee's share 15,00 and employer's share 15,00 (5 % each). -/

namespace SzGlobal
open TaxKernel TaxKernel.Global

def enpf : Family :=
  R4.payrollCapFamily .sscEmployer "Eswatini National Provident Fund, employer contribution (5 % of wages up to E4 000 a month)" 500 (48000) "Eswatini National Provident Fund Order 1974; ENPF (Statutory Contributions) Regulations, Legal Notice No. 5 of 2025 reg. 2 (1) (a) (as reproduced by the Fund); rate 5 % + 5 % from the Fund's 'Statutory Contributions Calculations 2023' table (archive)" (level := .social)

def enpfT : CanonGlobal := { id := "c", entity := .company, household := { id := "c" }, company := { payroll := 96000, employees := 1 } }
#guard ((enpf.run [] enpfT []).map (·.due)) == [2400]

def socialNotes (g : CanonGlobal) : List String :=
  []

end SzGlobal
