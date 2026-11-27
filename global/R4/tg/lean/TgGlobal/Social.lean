import R4Common

/-! # TG 2025: Social (P3-P7; generated from specs/pkgs/tg.json)

CNSS employer contributions (Décret n° 2012-038/PR art. 2 (17,5 % employer)): Journal officiel du 21 septembre 2012, Décret n° 2012-038/PR, art. 2: "La part patronale de ces cotisations assises sur l'ensemble des rémunérations versées par l'employeur aux salariés est fixée à 17,5 %". Loi n° 2011-006 art. 12 governs the contribution base.

Assurance maladie obligatoire (employer share) (Décret n° 2023-096 art. 12 (10 %, at least half by the employer)): Décret 2023-096 art. 12: "Le taux de cotisation dû par les travailleurs salariés au titre du régime d'assurance maladie obligatoire est fixé à 10 % des rémunérations mensuelles soumises à cotisation, dont 50% au moins à la charge de l'employeur et le reste à la charge du travailleur." The statutory minimum employer share (5 %) is applied. -/

namespace TgGlobal
open TaxKernel TaxKernel.Global

def cnss : Family :=
  R4.payrollCapFamily .sscEmployer "CNSS employer contributions" 1750 (-1) "Décret n° 2012-038/PR art. 2 (17,5 % employer)" (level := .social)

def cnssT : CanonGlobal := { id := "c", entity := .company, household := { id := "c" }, company := { payroll := 1000000, employees := 1 } }
#guard ((cnss.run [] cnssT []).map (·.due)) == [175000]

def amu : Family :=
  R4.payrollCapFamily .sscEmployer "Assurance maladie obligatoire (employer share)" 500 (-1) "Décret n° 2023-096 art. 12 (10 %, at least half by the employer)" (level := .social)

def amuT : CanonGlobal := { id := "c", entity := .company, household := { id := "c" }, company := { payroll := 1000000, employees := 1 } }
#guard ((amu.run [] amuT []).map (·.due)) == [50000]

def socialNotes (g : CanonGlobal) : List String :=
  (if (g.entity == .company || g.household.adults.any (·.wages > 0)) then ["CNSS: remuneration floor and exclusions (Loi n° 2011-006 art. 12) not applied"] else []) ++ (if (g.entity == .company || g.household.adults.any (·.wages > 0)) then ["AMU: employer share taken at the statutory minimum (half of 10 %)"] else [])

end TgGlobal
