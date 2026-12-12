import BoGlobal.Pit
import BoGlobal.Y2026.Pit.Basic
import TaxKernel.WellFormed

/-!
# Bolivia 2025: employer contributions (2200) and the housing contribution (3000)

Sources: Ley 065 de Pensiones (APS "texto actualizado a noviembre de 2019", held by the 1.x builder
`world/B12-latin-america/bo/law/w5/aps_ley_065_pensiones_2019.pdf`) and D.S. 778 (Reglamento de contribuciones, same
folder):
* **Ley 065 art. 94 II**: "El Empleador tiene la obligación de realizar el Aporte Patronal Solidario correspondiente al
  tres por ciento (3%) sobre el Total Ganado de sus Asegurados Dependientes".
* **Ley 065 art. 83 a)**: "Prima por Riesgo Profesional, a cargo del Empleador, calculada sobre el Total Ganado"; rate
  1,71 % in the D.S. 778 annex table ("Prima por Riesgo Profesional 1,71 % APLICA" for dependants under 65).
Pass 6 (texts from lexivox.org, `bo/law/`, ARCHIVE_INDEX.tsv):
* **Ley 924 of 15 Apr 1987 art. 3**: "El régimen de enfermedad, maternidad y riesgo profesionales a corto plazo será
  financiado en su totalidad con el aporte patronal del diez por ciento (10%) del total ganado de sus asegurados" (D.S.
  26908 of 2002 repeats it). Booked as 2200 (Caja Nacional de Salud).
* **D.S. 0986 of 21 Sep 2011 arts. 11 a)/12 I**: "dos por ciento (2%) del aporte patronal público y privado
  para vivienda"; transitory third II directs receipts to AEVIVIENDA from fiscal 2012. Its derogatory provision
  repeals DS 28794 arts. 3/5, including the former source citation. Official AEVIVIENDA copy and full
  source/period/base limits in owners/BO/HOUSING_CITATION_LAW.md. Booked as 3000. Rate retained on both
  2025/2026 keys; this financing provision does not freshly establish the payroll base or exemptions.
Long-term contributions use the 60-SMN Total Ganado ceiling where individual pay is known.
The annual convention assumes equal monthly pay; aggregate company distributions remain unresolved.
Workers aged 65 and over (no risk premium) not distinguished; no new age rule is introduced.
-/

namespace BoGlobal.Social
open TaxKernel TaxKernel.Global AmerCommon BoGlobal

/-- 2025 fix (builder B5, 2026-11-23, reviewer R5 bo 16): Ley 1582 (1.10.2024) art. 2 II amends Ley 065 art. 87 c): the
Aporte Patronal Solidario is 3,5 % of the Total Ganado from gestion 2024 (Disposicion final segunda); D.S. 5280
(20.11.2024) annex lists 3.50 % (Lexivox copies; grade B). Was 3 % (Ley 065 art. 94 II as printed in 2019). -/
def aps : Contribution := { name := "Aporte Patronal Solidario", sched := Schedule.flat 350 }

-- provenance: property (well-formedness of the parameter record)
theorem aps_valid : TaxKernel.Contribution.wf aps = true := by decide
def rp : Contribution := { name := "Prima por Riesgo Profesional", sched := Schedule.flat 171 }

-- provenance: property (well-formedness of the parameter record)
theorem rp_valid : TaxKernel.Contribution.wf rp = true := by decide
/-- Ley 065 art. 4 and Glossary Total Ganado: monthly 60-SMN contribution base.
The annual conversion retains equal monthly pay. Both supported year constants
are the existing PIT SMN values (DS 5383 art. 7; DS 5516 art. 23). -/
def pensionWageCap (year : Nat) : Int :=
  12 * 60 * (if year == 2026 then BoTax26.smn else BoTax.smn)

def pensionBase (year : Nat) (w : Int) : Int := min (pos w) (pensionWageCap year)

def pensionStatute : String :=
  "Ley 065 arts. 4/83 a)/87 c), Glossary Total Ganado; DS 778 art. 6 I/III; Ley 1582 art. 2 II (APS 3.5%); 60 SMN monthly cap, equal-month annual conversion; professional-risk rate retained from DS 778 annex"

def fam1 : Family :=
  { name := "2200 employer pension contributions (Ley 065)", covers := [.sscEmployer],
    run := fun args g hh =>
      if g.entity == .company then
        if g.company.employees == 1 then
          [aps, rp].map fun c => charge .sscEmployer c.name g.company.payroll
            (pensionBase g.year) c.amount (event := "payroll")
            (level := .social) (bearer := .entity) (statute := pensionStatute)
        else
          (employerFamily "2200 employer pension contributions (Ley 065)" [aps, rp]
            pensionStatute (inBp := 10000) (oecd := .sscEmployer) (level := .social)).run args g hh
      else
        (g.household.adults.zipIdx.filter fun (a, _) => a.wages > 0).flatMap fun (a, i) =>
          [aps, rp].map fun c => charge .sscEmployer c.name a.wages
            (pensionBase g.year) c.amount (event := s!"adult {i + 1}")
            (level := .social) (bearer := .employer) (statute := pensionStatute) }
def cns : Contribution := { name := "Caja Nacional de Salud (aporte patronal)", sched := Schedule.flat 1000 }

-- provenance: property (well-formedness of the parameter record)
theorem cns_valid : TaxKernel.Contribution.wf cns = true := by decide
def fam2 : Family := employerFamily "2200 employer health contribution (Ley 924)" [cns] "Ley 924 de 1987 art. 3: aporte patronal 10 % del total ganado" (inBp := 10000) (oecd := .sscEmployer) (level := .social)
def viv : Contribution := { name := "Aporte patronal para vivienda", sched := Schedule.flat 200 }

-- provenance: property (well-formedness of the parameter record)
theorem viv_valid : TaxKernel.Contribution.wf viv = true := by decide
def fam3 : Family := employerFamily "3000 employer housing contribution (D.S. 28794)" [viv] "DS 0986 de 21.09.2011 arts. 11 a)/12 I: dos por ciento (2%) del aporte patronal público y privado para vivienda; transitoria tercera II from fiscal2012; DS28794arts3/5 repealed. Official AEVIVIENDA copy, HOUSING_CITATION_LAW.md; rate retained, whole-wage base/exemptions not verified by this financing text" (inBp := 10000) (oecd := .payroll) (level := .central)

def families : List Family := [fam1, fam2, fam3]

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  when (g.household.adults.any (·.wages > 0) || g.entity == .company) "employer pension base capped at 60 monthly SMN for household adults and one-worker companies under equal monthly pay; rates 3.5% and 1.71% retained; workers 65+ and pensioner elections not distinguished; health 10% and housing 2% retained on whole wage"

  ++ when (g.entity == .company && g.company.employees != 1 && g.company.payroll > pensionWageCap g.year) "employer pension cap: individual wages unknown for aggregate company payroll; prior aggregate amount retained, no single-worker or equal-pay assumption introduced"

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard aps.amount 1000000 == 35000
#guard rp.amount 1000000 == 17100
#guard cns.amount 1000000 == 100000
#guard viv.amount 1000000 == 20000

end BoGlobal.Social
