import R4Common

/-! # SZ 2025: Social (P3-P7; generated from specs/pkgs/sz.json)

Eswatini National Provident Fund, employer contribution (5 % of wages up to E4 000 a month) (Eswatini National Provident Fund Order 1974; ENPF (Statutory Contributions) Regulations, Legal Notice No. 5 of 2025 reg. 2 (1) (a)-(b) (as reproduced by the Fund); rate 5 % + 5 % from the Fund's 'Statutory Contributions Calculations 2023' table (archive)): LN 5/2025 reg. 2 (1): statutory contributions are payable in respect of wages of '(a) Four Thousand Emalangeni (E4,000.00) or less during any calendar month for 2025; (b) Four Thousand Three Hundred Emalangeni (E4,300.00) or less during any calendar month for 2026'. The 2025-26 tax year (1 Jul 2025 – 30 Jun 2026) covers both calendar years. Following the declared deviation of the FT grid (pa/YEARCHECK_FT.md 'SZ … USE, year deviation (2025-26 tax year)'): the app's Settings are dated 2026-01-01 and apply the 2026 cap (E4,300 × 12 = E51,600 annual) to the entire 2025-26 year; the annual cap is set to E51,600 accordingly (employer 5 % × E51,600 = E2,580). -/

namespace SzGlobal
open TaxKernel TaxKernel.Global

def enpf : Family :=
  R4.payrollCapFamily .sscEmployer "Eswatini National Provident Fund, employer contribution (5 % of wages up to E4 000 a month)" 500 (51600) "Eswatini National Provident Fund Order 1974; ENPF (Statutory Contributions) Regulations, Legal Notice No. 5 of 2025 reg. 2 (1) (a)-(b) (as reproduced by the Fund); FT grid declared deviation: 2026 cap (E4,300/month = E51,600/year) applied to 2025-26 tax year (pa/YEARCHECK_FT.md)" (level := .social)

def enpfT : CanonGlobal := { id := "c", entity := .company, household := { id := "c" }, company := { payroll := 96000, employees := 1 } }
#guard ((enpf.run [] enpfT []).map (·.due)) == [2580]

def socialNotes (g : CanonGlobal) : List String :=
  []

end SzGlobal
