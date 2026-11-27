import R4Common

/-! # MR 2025: Social (P3-P7; generated from specs/pkgs/mr.json)

Taxe d'apprentissage (0,60 % of wages) (CGI 2023 art. 152-153): art. 152: base = all salaries, wages, allowances and remuneration paid; art. 153: rate 0,60 %.

Cotisations patronales CNSS et ONMT (Décret 2021-186 arts. 1-3 (15 000 MRU par mois), Décret 2020-039 arts. 1-2 (ONMT 2 %, plafond CNSS); répartition CNSS employeur/salarié conservée): Décret 2021-186 art. 1 : « quinze mille (15.000) MRU par mois » ; art. 2 : « calculée au taux de 14% » ; art. 3 : « à compter du 1er janvier 2021 ». Décret 2020-039 arts. 1 et 2 : « taux de 2% » et plafond « fixé sur la base de l’assiette des cotisations à la Caisse Nationale de Sécurité Sociale ». La répartition CNSS de 13 % employeur et 1 % salarié est conservée.

CNAM health insurance, employer contribution (5 %, whole wage) (CLEISS 'Les cotisations en Mauritanie' (1 Jan 2025)): CLEISS: 'Maladie 5 % (part patronale), 4 % (part salariale), totalité du salaire'. -/

namespace MrGlobal
open TaxKernel TaxKernel.Global

def ta : Family :=
  R4.payrollFamily .payroll "Taxe d'apprentissage (0,60 % of wages)" 60 "CGI 2023 art. 152-153" (level := .central)

def taT : CanonGlobal := { id := "c", entity := .company, household := { id := "c" }, company := { payroll := 1000000 } }
#guard ((ta.run [] taT []).map (·.due)) == [6000]

def cnss : Family :=
  R4.payrollCapFamily .sscEmployer "Cotisations patronales CNSS et ONMT" 1500 (180000) "Décret 2021-186 arts. 1-3 (15 000 MRU par mois), Décret 2020-039 arts. 1-2 (ONMT 2 %, plafond CNSS); répartition CNSS employeur/salarié conservée" (level := .social)

def cnssT : CanonGlobal := { id := "c", entity := .company, household := { id := "c" }, company := { payroll := 360000, employees := 1 } }
#guard ((cnss.run [] cnssT []).map (·.due)) == [27000]

def cnam : Family :=
  R4.payrollCapFamily .sscEmployer "CNAM health insurance, employer contribution (5 %, whole wage)" 500 (-1) "CLEISS 'Les cotisations en Mauritanie' (1 Jan 2025)" (level := .social)

def cnamT : CanonGlobal := { id := "c", entity := .company, household := { id := "c" }, company := { payroll := 1000000, employees := 1 } }
#guard ((cnam.run [] cnamT []).map (·.due)) == [50000]

def socialNotes (g : CanonGlobal) : List String :=
  []

end MrGlobal
