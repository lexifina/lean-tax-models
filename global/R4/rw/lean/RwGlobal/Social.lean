import R4Common

/-! # RW 2025: Social (P3-P7; generated from specs/pkgs/rw.json)

Mandatory pension scheme, employer share (6 % = half of 12 %) (Presidential Order n° 086/01 of 12/12/2024 (O.G. n° Special of 13/12/2024) art. 1 (a) (12 % from 1 January 2025; art. 5 repeals P.O. n° 009/01 of 10/05/2016) and Law n° 05/2015 art. 8 (employer and employee contribute equally) [text version: Presidential Order n° 086/01 as published (12 % from 1 January 2025); Law n° 05/2015 as published]): P.O. 086/01 art. 1: contribution rate 12 % of the remuneration subject to contribution from 1 January 2025 (14 % from 2027, rising to 20 % in 2030); Law 05/2015 art. 8: shared equally between employer and employee.

Maternity leave benefits scheme, employer share (0,3 % of gross salary) (Law n° 003/2016 establishing and governing maternity leave benefits scheme (Official Gazette n° Special of 20/04/2016) art. 6-7; Law n° 049/2024 of 04/06/2024 amends registration, audit, benefit calculation, payment and reimbursement, not the rate of art. 7 [text version: Law n° 003/2016 as published (Official Gazette n° Special of 20/04/2016), with Law n° 049/2024 of 04/06/2024]): art. 6: contributions are based on the gross salary; art. 7: the contribution is 0,6 % of the salary, the employer and the employee each paying 0,3 %.

Occupational hazards scheme, employer contribution (2 % of salary) (RSSB page 'Occupational Hazards' (copy of 2013-07-09): 'A contribution of 2% of salary is paid on behalf of mandatory members by employers'; Law n° 06/2003 of 22/03/2003 (RSSB copy, damaged: art. 1-5 OCR'd, the rate articles lost) not usable; edition 2013 flagged): Employer only, no employee share, no ceiling stated. (FT 4 gap). -/

namespace RwGlobal
open TaxKernel TaxKernel.Global

def pension : Family :=
  R4.payrollCapFamily .sscEmployer "Mandatory pension scheme, employer share (6 % = half of 12 %)" 600 (-1) "Presidential Order n° 086/01 of 12/12/2024 (O.G. n° Special of 13/12/2024) art. 1 (a) (12 % from 1 January 2025; art. 5 repeals P.O. n° 009/01 of 10/05/2016) and Law n° 05/2015 art. 8 (employer and employee contribute equally) [text version: Presidential Order n° 086/01 as published (12 % from 1 January 2025); Law n° 05/2015 as published]" (level := .social)

def pensionT : CanonGlobal := { id := "c", entity := .company, household := { id := "c" }, company := { payroll := 1000000, employees := 1 } }
#guard ((pension.run [] pensionT []).map (·.due)) == [60000]
-- FIXES_2025 batch 3 (row 58): P.O. 086/01 art. 1 (a) 'from 1st January 2025: 12%', Law 05/2015 art. 8 equal shares: employer 6 %, no ceiling
#guard ((pension.run [] pensionT []).map (·.statute.startsWith "Presidential Order n° 086/01 of 12/12/2024")) == [true]
#guard ((pension.run [] { pensionT with company := { payroll := 250000, employees := 1 } } []).map (·.due)) == [15000]
#guard ((pension.run [] { pensionT with company := { payroll := 90000000, employees := 3 } } []).map (·.due)) == [5400000]

def maternity : Family :=
  R4.payrollCapFamily .sscEmployer "Maternity leave benefits scheme, employer share (0,3 % of gross salary)" 30 (-1) "Law n° 003/2016 establishing and governing maternity leave benefits scheme (Official Gazette n° Special of 20/04/2016) art. 6-7; Law n° 049/2024 of 04/06/2024 amends registration, audit, benefit calculation, payment and reimbursement, not the rate of art. 7 [text version: Law n° 003/2016 as published (Official Gazette n° Special of 20/04/2016), with Law n° 049/2024 of 04/06/2024]" (level := .social)

def maternityT : CanonGlobal := { id := "c", entity := .company, household := { id := "c" }, company := { payroll := 1000000, employees := 1 } }
#guard ((maternity.run [] maternityT []).map (·.due)) == [3000]

def hazards : Family :=
  R4.payrollCapFamily .sscEmployer "Occupational hazards scheme, employer contribution (2 % of salary)" 200 (-1) "RSSB page 'Occupational Hazards' (copy of 2013-07-09): 'A contribution of 2% of salary is paid on behalf of mandatory members by employers'; Law n° 06/2003 of 22/03/2003 (RSSB copy, damaged: art. 1-5 OCR'd, the rate articles lost) not usable; edition 2013 flagged" (level := .social)

def hazardsT : CanonGlobal := { id := "c", entity := .company, household := { id := "c" }, company := { payroll := 1000000, employees := 1 } }
#guard ((hazards.run [] hazardsT []).map (·.due)) == [20000]

def socialNotes (g : CanonGlobal) : List String :=
  []

end RwGlobal
