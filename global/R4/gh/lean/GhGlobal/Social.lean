import R4Common

/-! # GH 2025: Social (P3-P7; generated from specs/pkgs/gh.json)

SSNIT first-tier contribution, employer's part (13 % less the 5 % second tier = 8 %) (National Pensions Act 2008 (Act 766) s. 3 (1)-(3), 63 as amended by Act 883 of 2014 (GhaLII consolidation at 2014-12-31, copy of 2026-04-16); SSNIT FAQ 'contribution rates' (2015)): s. 3 (2): 'An employer ... shall pay for each month in respect of each worker, an employer's contribution of an amount equal to thirteen per centum of salary'; (3): out of the total of eighteen and a half per centum the employer transfers thirteen and a half per centum to the first tier (SSNIT) and five per centum to the second tier occupational scheme. The worker pays 5,5 % (s. 3 (1)), so the employer's part of the first tier is 13,5 - 5,5 = 8 %. -/

namespace GhGlobal
open TaxKernel TaxKernel.Global

/-- Act 766 s. 63 (3): the first-tier "maximum contribution shall not exceed thirteen and half per centum of a maximum
amount": the employer's 8 % of the first tier stops, like 5.5 %, at the maximum insurable earnings (SSNIT
notice of 13 January 2026: GHS 61,000 a month in 2025, GHS 69,000 from 1 January 2026; wages taken as 12 equal months). -/
def ssnit : Family :=
  R4.payrollCapFamily .sscEmployer "SSNIT first-tier contribution, employer's part (13 % less the 5 % second tier = 8 %)" 800 (12 * 61000) "National Pensions Act 2008 (Act 766) s. 3 (1)-(3), 63 as amended by Act 883 of 2014 (GhaLII consolidation at 2014-12-31, copy of 2026-04-16); SSNIT FAQ 'contribution rates' (2015)" (level := .social)

def ssnit26 : Family :=
  R4.payrollCapFamily .sscEmployer "SSNIT first-tier contribution, employer's part (13 % less the 5 % second tier = 8 %)" 800 (12 * 69000) "National Pensions Act 2008 (Act 766) s. 3 (1)-(3), 63 as amended by Act 883 of 2014 (GhaLII consolidation at 2014-12-31, copy of 2026-04-16); SSNIT FAQ 'contribution rates' (2015)" (level := .social)

def ssnitT : CanonGlobal := { id := "c", entity := .company, household := { id := "c" }, company := { payroll := 1000000, employees := 1 } }
#guard ((ssnit.run [] ssnitT []).map (·.due)) == [58560]

def socialNotes (g : CanonGlobal) : List String :=
  []

end GhGlobal
