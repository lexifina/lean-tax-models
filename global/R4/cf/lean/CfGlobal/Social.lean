import R4Common

/-! # CF 2025: Social (P3-P7; generated from specs/pkgs/cf.json and owners/CF/generators/social_scope_config.json)

CNSS employer contributions (pensions 4 %, work injury 3 %, family and maternity 12 %; up to 600 000 FCFA a month) (US SSA, Social Security Programs Throughout the World (SSPTW), Africa 2019, Central African Republic (an archived copy 2020-08-02, R4/fetch/p14/ssptw_central-african-republic.txt): employer 4 % (old age), 3 % (work injury), 12 % (family allowances, also maternity), each with maximum monthly earnings of 600,000 CFA francs; official secondary, edition 2019 (flagged)): 4 + 3 + 12 = 19 % of wages up to 600 000 FCFA a month per employee. Fourteenth pass (FT reviewer 4: family not modelled). -/

namespace CfGlobal
open TaxKernel TaxKernel.Global

def cnss : Family :=
  R4.payrollCapFamily .sscEmployer "CNSS employer contributions (pensions 4 %, work injury 3 %, family and maternity 12 %; up to 600 000 FCFA a month)" 1900 (7200000) "US SSA, Social Security Programs Throughout the World (SSPTW), Africa 2019, Central African Republic (an archived copy 2020-08-02, R4/fetch/p14/ssptw_central-african-republic.txt): employer 4 % (old age), 3 % (work injury), 12 % (family allowances, also maternity), each with maximum monthly earnings of 600,000 CFA francs; official secondary, edition 2019 (flagged)" (level := .social)

def cnssT : CanonGlobal := { id := "c", entity := .company, household := { id := "c" }, company := { payroll := 14400000, employees := 1 } }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((cnss.run [] cnssT []).map (·.due)) == [1368000]

def socialNotes (g : CanonGlobal) : List String :=
  if (g.entity == .company && g.company.payroll > 0) ||
      (g.entity != .company && g.household.adults.any (fun a => a.wages > 0)) then
    ["3000 contribution de développement social: employer eligibility, base and current-year amount not computed (CGI arts. 237-244)"] else []

end CfGlobal

-- B2 payroll tests: begin (expected values: arithmetic on the rate and ceiling quoted in this module, checked by the build tools; not the model's output)
-- provenance: statute (US SSA, Social Security Programs Throughout the World (SSPTW), Africa 2019, Central African Republic (an archived copy 2020-08-02, R4/fetch/p14/ssptw_central-african-rep; rate 19 %, ceiling monthly 600 000 a month x 12 = 7,200,000 a year, quoted): 10,000 employees paid the ceiling - 1, the ceiling, the ceiling + 1 each; due = rate x min(wage, ceiling) x 10,000
#guard ((CfGlobal.cnss.run [] ({ id := "c", entity := .company, household := { id := "c" }, company := { payroll := 71999990000, employees := 10000 } } : TaxKernel.Global.CanonGlobal) []).map (·.due)) == [13679998100]
#guard ((CfGlobal.cnss.run [] ({ id := "c", entity := .company, household := { id := "c" }, company := { payroll := 72000000000, employees := 10000 } } : TaxKernel.Global.CanonGlobal) []).map (·.due)) == [13680000000]
#guard ((CfGlobal.cnss.run [] ({ id := "c", entity := .company, household := { id := "c" }, company := { payroll := 72000010000, employees := 10000 } } : TaxKernel.Global.CanonGlobal) []).map (·.due)) == [13680000000]
-- B2 payroll tests: end
