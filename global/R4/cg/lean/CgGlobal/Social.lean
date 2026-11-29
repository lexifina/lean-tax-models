import R4Common

/-! # CG 2025: Social (P3-P7; generated from specs/pkgs/cg.json)

CNSS family benefits 10,03 % and work accidents 2,25 % (employer, up to 600 000 F a month) (Loi n° 47-2024 (LF 2025) art. 9 (CNSS employer total 20,28 %, read); branch split and ceilings from CLEISS 'Les cotisations au Congo' (1 Jan 2023)): LF 2025 art. 9: CNSS 'cotisations patronales : 20,28 %'. CLEISS: prestations familiales 10,03 % and accidents du travail 2,25 % (employer only) up to 600 000 FCFA a month; pensions 8 % employer up to 1 200 000 FCFA (10,03 + 2,25 + 8 = 20,28).

CAMU (universal health insurance) employer contribution (4,55 %, up to 600 000 F a month) (Loi n° 47-2024 (LF 2025) art. 9 (rate); ceiling 600 000 FCFA a month from CLEISS (2023)): LF 2025 art. 9: 'pour la caisse d'assurance maladie universelle : cotisations patronales : 4,55 % ; cotisations de l'employé : 2,27 %'. CLEISS: RAMU 4,55 % / 2,27 % up to 600 000 FCFA a month.

CNSS pensions, employer share (8 %, up to 1 200 000 F a month) (Loi n° 47-2024 (LF 2025) art. 9; ceiling from CLEISS 'Les cotisations au Congo' (2023)): See the CNSS family/work-accident entry: pensions 8 % employer / 4 % employee, monthly ceiling 1 200 000 FCFA (CLEISS); the LF 2025 total of 20,28 % includes this 8 %.

Fonds national de construction 2 % and ACPE/FONEA 0,5 % (employer, up to 1 200 000 F a month) (CLEISS 'Les cotisations au Congo' (1 Jan 2023); the instruments (CGI tome 1, ACPE texts) not read [text version: CLEISS edition 'au 1er janvier 2023', the latest edition held (no 2025 edition reached: flag)]): CLEISS: 'Fonds National de construction 2 % ... 1 200 000 FCFA'; 'Agence Congolaise pour l'Emploi (ACPE) et Fonds National d'Appui à l'Employabilité et l'Apprentissage (FONEA) (y compris la taxe d'apprentissage de 1 % retenue par les contributions directes) 0,5 % ... 1 200 000 FCFA'. -/

namespace CgGlobal
open TaxKernel TaxKernel.Global

def cnssPfAt : Family :=
  R4.payrollCapFamily .sscEmployer "CNSS family benefits 10,03 % and work accidents 2,25 % (employer, up to 600 000 F a month)" 1228 (7200000) "Loi n° 47-2024 (LF 2025) art. 9 (CNSS employer total 20,28 %, read); branch split and ceilings from CLEISS 'Les cotisations au Congo' (1 Jan 2023)" (level := .social)

def cnssPfAtT : CanonGlobal := { id := "c", entity := .company, household := { id := "c" }, company := { payroll := 14400000, employees := 1 } }
#guard ((cnssPfAt.run [] cnssPfAtT []).map (·.due)) == [884160]

/-- OD-CG-1 (owner decision 29 Nov 2026): the CAMU employer contribution has NO ceiling. Décret n° 2024-133 du 27 mars 2024 art. 2:
employers pay « 4,55% de la masse salariale brute »; Loi n° 47-2024 (LF 2025) art. 9: CAMU employer 4,55 %, no ceiling stated.
The earlier 600 000 F a month ceiling (CLEISS 2023) is not in the decree. The name of the family is kept unchanged (the 2026 model
matches families by it). -/
def camu : Family :=
  R4.payrollCapFamily .sscEmployer "CAMU (universal health insurance) employer contribution (4,55 %, up to 600 000 F a month)" 455 (-1) "Décret n° 2024-133 art. 2 (4,55 % de la masse salariale brute, no ceiling); Loi n° 47-2024 (LF 2025) art. 9 (rate)" (level := .social)

def camuT : CanonGlobal := { id := "c", entity := .company, household := { id := "c" }, company := { payroll := 14400000, employees := 1 } }
#guard ((camu.run [] camuT []).map (·.due)) == [655200]

def cnssPension : Family :=
  R4.payrollCapFamily .sscEmployer "CNSS pensions, employer share (8 %, up to 1 200 000 F a month)" 800 (14400000) "Loi n° 47-2024 (LF 2025) art. 9; ceiling from CLEISS 'Les cotisations au Congo' (2023)" (level := .social)

def cnssPensionT : CanonGlobal := { id := "c", entity := .company, household := { id := "c" }, company := { payroll := 28800000, employees := 1 } }
#guard ((cnssPension.run [] cnssPensionT []).map (·.due)) == [1152000]

def fncAcpe : Family :=
  R4.payrollCapFamily .payroll "Fonds national de construction 2 % and ACPE/FONEA 0,5 % (employer, up to 1 200 000 F a month)" 250 (14400000) "CLEISS 'Les cotisations au Congo' (1 Jan 2023); the instruments (CGI tome 1, ACPE texts) not read [text version: CLEISS edition 'au 1er janvier 2023', the latest edition held (no 2025 edition reached: flag)]" (level := .central)

def fncAcpeT : CanonGlobal := { id := "c", entity := .company, household := { id := "c" }, company := { payroll := 28800000, employees := 1 } }
#guard ((fncAcpe.run [] fncAcpeT []).map (·.due)) == [360000]

/-- 2025 fix CG 2025-FIX-1 ('CG | pit, 2, 9' (b)): the employer levy charged as FNC 2 % and
ACPE/FONEA 0,5 % (CLEISS 2023) is the taxe unique sur les salaires (TUS) of Loi 36-2011 (LF 2012), whose proceeds LF 2024
(Loi 39-2023 point 14) and LF 2025 (Loi 47-2024 point 26) split among the State and the funds; its general rate (art. 6 of
the TUS provisions) was not read (only the reduced rates: petroleum companies 2,5 %, petroleum contractors 1,75 %), so
the 2,5 % charged is not checked against the TUS text: listed for every company line with a payroll. -/
def socialNotes (g : CanonGlobal) : List String :=
  if g.entity == .company && g.company.payroll > 0 then
    ["Fonds national de construction 2 % and ACPE/FONEA 0,5 % (CLEISS 2023) stand for the taxe unique sur les salaires (TUS, Loi 36-2011; proceeds split among the State, FIGA, FONEA, ACPE, FNH, ADPME, ACPCE, the university and ANIRSJ by LF 2024 and LF 2025): its general rate was not read, so the 2,5 % charged is CLEISS's figure, not checked (2025 fix CG 2025-FIX-1)"]
  else []

#guard (socialNotes cnssPensionT).length == 1
#guard socialNotes { cnssPensionT with company := { payroll := 0 } } == []

end CgGlobal
