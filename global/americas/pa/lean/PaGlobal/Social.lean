import PaGlobal.Pit

/-!
# Panama 2025: employer CSS quota (2200)

Source: Ley 462 de 18 de marzo de 2025 (Gaceta Oficial Digital 30238, page 51 held, OCR
) **art. 84**, replacing **Ley 51 de 2005 art. 101**:
"2. La cuota pagada por los empleadores, la cual será: a. A partir de la entrada en vigencia de la presente Ley y hasta
el 28 de febrero de 2027, el equivalente a 13.25 % de los sueldos que paguen a sus empleados" (14.25 % from 1 March
2027, 15.25 % from 1 March 2029). The employee quota of the same article, 9.75 %, is the 1.x model's.
Applied to the whole annual wage for the whole of 2025. the vigencia article of Ley 462 and the employer rate
in force before it (January to mid-March 2025) were not read; the "contribución especial" of 10.75 % on the thirteenth
month (same article, para. 4) and the riesgos profesionales premium (by risk class) are not separately modelled here.
Seguro Educativo is handled by a separate family for households; company payroll remains uncomputed.

**Revision of 2026-11-21:** Ley 462 art. 244 (whole G.O. 30238 OCR'd): "Esta Ley comenzará a regir desde su promulgación" (18 Mar 2025). The employer rate before it was not read: 13.25 % still applied to the whole year (B).

**Revision of 2026-11-21: 2025 split at 18 March.** The text in force from 1 January to 17 March 2025 is Ley 51 de 2005
art. 101 (2) (d) as consolidated by the CSS ("Edición actualizada y comentada a febrero de 2024", copy of 2026-02-02,
): "d. A partir del 1 de enero de 2013, el equivalente a doce punto veinticinco
(12.25%) de los sueldos que paguen a sus empleados". Amendment check: the CSS Texto Único (G.O. 30284-B of 22 May 2025,
) lists the reforming laws as Ley 2 de 2007, Ley 70 de 2011, Ley 45 de 2017,
Ley 419 de 2024 (1 Feb 2024, already in the February 2024 edition) and Ley 462 de 2025: no law changed art. 101 between the
2024 edition and Ley 462. Ley 462 art. 84 (now art. 96 (2) (a) of the Texto Único: 13.25 % "a partir de la entrada en
vigencia de la presente Ley") applies from promulgation, 18 March 2025 (art. 244). The annual wage is split by days:
1 Jan-17 Mar = 76 days at 12.25 %, 18 Mar-31 Dec = 289 days at 13.25 % (an undated annual wage; the quota is due on the
salaries paid in each month).
-/

namespace PaGlobal.Social
open TaxKernel TaxKernel.Global AmerCommon PaGlobal

def css : Contribution := { name := "CSS cuota patronal", sched := Schedule.flat 1325 }
def cssOld : Contribution := { name := "CSS cuota patronal (1 Jan-17 Mar 2025, 12.25 %)", sched := Schedule.flat 1225 }
def cssNew : Contribution := { name := "CSS cuota patronal (18 Mar-31 Dec 2025, 13.25 %)", sched := Schedule.flat 1325 }

/-- The part of a 2025 annual wage earned in a window of `d` days (76 + 289 = 365). -/
def dayPart (d w : Int) : Int := divR .down (pos w * d) 365

/-- `employerFamily` with one day window per contribution. -/
def splitFamily (fname statute : String) (parts : List (Contribution × Int)) : Family :=
  { name := fname, covers := [.sscEmployer],
    run := fun _ g _ =>
      let parts := if g.year == 2026 then [(css, 365)] else parts
      let statute := if g.year == 2026 then
        "Ley 51 de 2005 art. 101 (2) (a), as replaced by Ley 462 de 2025 art. 84 (Texto Único art. 96 (2) (a)): 13.25 % of ordinary salaries in 2026; thirteenth-month special contribution not modelled"
        else statute
      if g.entity == .company then
        parts.map fun (c, d) => charge .sscEmployer c.name g.company.payroll id
          (fun _ => payrollAmount (fun w => c.amount (dayPart d w)) g.company)
          (event := "payroll") (level := .social) (bearer := .entity) (statute := statute)
      else
        (g.household.adults.zipIdx.filter fun (a, _) => a.wages > 0).flatMap fun (a, i) =>
          parts.map fun (c, d) => charge .sscEmployer c.name a.wages (dayPart d) (fun b => c.amount b)
            (event := s!"adult {i + 1}") (level := .social) (bearer := .employer) (statute := statute) }

def fam1 : Family := splitFamily "2200 CSS employer quota"
  "Ley 51 de 2005 art. 101 (2) (d): 12.25 % of salaries to 17 Mar 2025; art. 101 (2) (a) as replaced by Ley 462 de 2025 art. 84 (in force 18 Mar 2025, art. 244): 13.25 %; annual wage split by days 76/289"
  [(cssOld, 76), (cssNew, 289)]

/-- National CSS pensioner quota, unchanged throughout 2025 and 2026.
Texto Único Ley 51, G.O.30284-B, 22 May 2025, PDF page80 (printed67), art.96(6):
"La cuota pagada por los pensionados por Invalidez, Vejez y Muerte y de los pensionados del Programa de Riesgos
Profesionales por Incapacidad Permanente Parcial o Permanente Absoluta o por Sobreviviente, que será igual a
6.75 % del monto mensual de la pensión." Art.96(11): state and special retirement-fund pensions,
"equivalente a 6.75 % del monto bruto mensual de sus pensiones o jubilaciones".
Official URL: https://www.css.gob.pa/wp-content/uploads/2025/05/TEXTO-UNICO-DE-LA-LEY-51-DE-2005-CSS-GACETA-OFICIAL-22-5-25.pdf
Held
SHA256 cb27772bf99fcd56b1f19b5dbe8a266e8cf0f00351ea085ddc81cc05de47fe04.
The earlier official February2024 consolidation, art.101(6),(11), has the same unindexed continuing rate:
"seis punto setenta y cinco por ciento (6.75%) del monto mensual de la pensión".
URL: https://www.css.gob.pa/wp-content/uploads/2024/02/LEY-51-de-2005-versio%CC%81n-2024.pdf
Held
SHA256 7cd5713d0f8333a0a2370345bb219ee47dea8e537ec4b6d7a18b6d6f48ac1ada.
The input is annual gross pension: the monthly linear quota is summed over the year, then rounded once
to the interface's whole balboa. In this PA interface pension denotes an ordinary statutory pension covered by
art.96(6),(11); paCssPensionCovered1/2=false identifies private or other uncovered payments.
paCssPensionBase1/2 supplies the covered annual component
of a mixed pension payment. No PIT exemption or deduction is inferred from this social contribution. -/
def pensionQuota (annualBase : Int) : Int := divR .halfUp (675 * pos annualBase) BP

def pensionBase (g : CanonGlobal) : Int :=
  if !(g.year == 2025 || g.year == 2026) then 0
  else sumInts (g.household.adults.zipIdx.map fun (a, i) =>
    let c := g.household
    let covered := (c.bool? (if i == 0 then "paCssPensionCovered1" else "paCssPensionCovered2")).getD (a.pension > 0) -- Ley51 art.96(6),(11): ordinary statutory pension; private payments override coverage
    let base := (c.int? (if i == 0 then "paCssPensionBase1" else "paCssPensionBase2")).getD (pos a.pension)
    if covered then clamp 0 (pos a.pension) base else 0)

def pensionFamily : Family :=
  { name := "2300 CSS pensioner quota", covers := [.sscSelf],
    run := fun _ g _ =>
      let base := pensionBase g
      if base > 0 then
        [charge .sscSelf "CSS pensioner quota" base id pensionQuota
          (event := "pension") (level := .social) (bearer := .entity)
          (statute := "Ley51 art.101(6),(11), continuing in Texto Único G.O.30284-B of22May2025 art.96(6),(11): 6.75% of monthly statutory pensions; annual sum, whole-balboa final rounding; 2025 and2026")]
      else [] }

def pensionNotes (g : CanonGlobal) : List String :=
  when (g.household.adults.any (·.pension > 0))
    "CSS pensioner quota: the pension field denotes an ordinary CSS, state or special retirement-fund pension under Ley51 art.96(6),(11); paCssPensionCovered1/2=false identifies private or other uncovered payments. paCssPensionBase1/2 supplies the covered gross annual component. Monthly linear amounts are summed and rounded once to whole balboas; pension PIT treatment and independent-worker contribution bases remain uncomputed."

def families : List Family := [fam1, pensionFamily]

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  when (g.household.adults.any (·.wages > 0) || g.entity == .company) "CSS employer quota: the annual wage is split by days (76 at 12.25 %, 289 at 13.25 %), not by the salaries actually paid in each month; thirteenth-month employee and employer contributions and riesgos profesionales not separately computed" ++ pensionNotes g

#guard css.amount 1000000 == 132500
#guard dayPart 76 36500000 == 7600000
#guard dayPart 289 36500000 == 28900000
#guard cssOld.amount 7600000 == 931000
#guard cssNew.amount 28900000 == 3829250

end PaGlobal.Social
