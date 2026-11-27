import R4Common

/-! # SN 2025: Social (P3-P7; generated from specs/pkgs/sn.json)

Contribution forfaitaire à la charge de l'employeur (CGI art. 267 (3 %)): art. 267: the employer contribution (CFCE) at 3 % of salaries paid.

CSS family benefits 7 % and work accidents 1 % (employer, up to 63 000 F a month) (Code de la sécurité sociale, arts. 137, 142–143; APIX, Guide de l’investisseur, oct. 2025, p. 64: « Prestations familiales » 7 %, « Accidents du travail et maladies professionnelles » 1 %, 3 % ou 5 %, plafond de 63 000 FCFA/mois. The model uses the low-risk rate. The June 2025 decision has not been verified.): The October guide reports monthly ceilings per employee; the risk class, pay-period distribution and minimum base are not determined by annual wages alone.

IPRES general pension scheme, employer share (8,4 % up to 432 000 F a month) (IPRES, règlement intérieur n° 1, arts. 6, 7 et 9; APIX, Guide de l’investisseur, oct. 2025, p. 64: « Retraite (Régime Général) » 8,40 % employeur, « Plafond de 432 000 FCFA/mois ». The June 2025 board decision has not been verified.): This line is the employer contribution to the general pension scheme. It does not establish supplementary pension eligibility or a health-fund rate. -/

namespace SnGlobal
open TaxKernel TaxKernel.Global

def cfce : Family :=
  R4.payrollFamily .payroll "Contribution forfaitaire à la charge de l'employeur" 300 "CGI art. 267 (3 %)" (level := .central)

def cfceT : CanonGlobal := { id := "c", entity := .company, household := { id := "c" }, company := { payroll := 1000000 } }
#guard ((cfce.run [] cfceT []).map (·.due)) == [30000]

def css : Family :=
  R4.payrollCapFamily .sscEmployer "CSS family benefits 7 % and work accidents 1 % (employer, up to 63 000 F a month)" 800 (756000) "Code de la sécurité sociale, arts. 137, 142–143; APIX, Guide de l’investisseur, oct. 2025, p. 64: « Prestations familiales » 7 %, « Accidents du travail et maladies professionnelles » 1 %, 3 % ou 5 %, plafond de 63 000 FCFA/mois. The model uses the low-risk rate. The June 2025 decision has not been verified." (level := .social)

def cssT : CanonGlobal := { id := "c", entity := .company, household := { id := "c" }, company := { payroll := 1512000, employees := 1 } }
#guard ((css.run [] cssT []).map (·.due)) == [60480]

def ipres : Family :=
  R4.payrollCapFamily .sscEmployer "IPRES general pension scheme, employer share (8,4 % up to 432 000 F a month)" 840 (5184000) "IPRES, règlement intérieur n° 1, arts. 6, 7 et 9; APIX, Guide de l’investisseur, oct. 2025, p. 64: « Retraite (Régime Général) » 8,40 % employeur, « Plafond de 432 000 FCFA/mois ». The June 2025 board decision has not been verified." (level := .social)

def ipresT : CanonGlobal := { id := "c", entity := .company, household := { id := "c" }, company := { payroll := 10368000, employees := 1 } }
#guard ((ipres.run [] ipresT []).map (·.due)) == [435456]

def socialNotes (g : CanonGlobal) : List String :=
  []

end SnGlobal
