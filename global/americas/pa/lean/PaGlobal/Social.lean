import PaGlobal.Pit
import TaxKernel.WellFormed

/-!
# Panama 2025: employer CSS quota (2200)

Source: Ley 462 de 18 de marzo de 2025 (Gaceta Oficial Digital 30238, page 51 held by the 1.x builder, OCR
`world/B12-latin-america/pa/law/w5/gaceta_30238_p51_art84_ocr.txt`) **art. 84**, replacing **Ley 51 de 2005 art. 101**:
"2. La cuota pagada por los empleadores, la cual será: a. A partir de la entrada en vigencia de la presente Ley y hasta
el 28 de febrero de 2027, el equivalente a 13.25 % de los sueldos que paguen a sus empleados" (14.25 % from 1 March
2027, 15.25 % from 1 March 2029). The employee quota of the same article, 9.75 %, is the 1.x model's.
Applied to the whole annual wage for the whole of 2025. Grade B: the vigencia article of Ley 462 and the employer rate
in force before it (January to mid-March 2025) were not read; the "contribución especial" of 10.75 % on the thirteenth
month (same article, para. 4) and the riesgos profesionales premium (by risk class) are not separately modelled here.
Seguro Educativo is handled by a separate family for households; company payroll remains uncomputed.

**Pass 9 (2026-11-21):** Ley 462 art. 244 (whole G.O. 30238 OCR'd, `p9/work/pa/ley462_gaceta30238.ocr.txt`): "Esta Ley comenzará a regir desde su promulgación" (18 Mar 2025). The employer rate before it was not read: 13.25 % still applied to the whole year (B).

**Pass 13 (2026-11-21): 2025 split at 18 March.** The text in force from 1 January to 17 March 2025 is Ley 51 de 2005
art. 101 (2) (d) as consolidated by the CSS ("Edición actualizada y comentada a febrero de 2024", an archived copy 2026-02-02,
`pa/law/ley51_2005_css_version_2024.*`): "d. A partir del 1 de enero de 2013, el equivalente a doce punto veinticinco
(12.25%) de los sueldos que paguen a sus empleados". Amendment check: the CSS Texto Único (G.O. 30284-B of 22 May 2025,
`pa/law/ley51_2005_texto_unico_go_2025-05-22.*`) lists the reforming laws as Ley 2 de 2007, Ley 70 de 2011, Ley 45 de 2017,
Ley 419 de 2024 (1 Feb 2024, already in the February 2024 edition) and Ley 462 de 2025: no law changed art. 101 between the
2024 edition and Ley 462. Ley 462 art. 84 (now art. 96 (2) (a) of the Texto Único: 13.25 % "a partir de la entrada en
vigencia de la presente Ley") applies from promulgation, 18 March 2025 (art. 244). The annual wage is split by days:
1 Jan-17 Mar = 76 days at 12.25 %, 18 Mar-31 Dec = 289 days at 13.25 % (an undated annual wage; the quota is due on the
salaries paid in each month).
-/

namespace PaGlobal.Social
open TaxKernel TaxKernel.Global AmerCommon PaGlobal

def css : Contribution := { name := "CSS cuota patronal", sched := Schedule.flat 1325 }

-- provenance: property (well-formedness of the parameter record)
theorem css_valid : TaxKernel.Contribution.wf css = true := by decide
def cssOld : Contribution := { name := "CSS cuota patronal (1 Jan-17 Mar 2025, 12.25 %)", sched := Schedule.flat 1225 }

-- provenance: property (well-formedness of the parameter record)
theorem cssOld_valid : TaxKernel.Contribution.wf cssOld = true := by decide
def cssNew : Contribution := { name := "CSS cuota patronal (18 Mar-31 Dec 2025, 13.25 %)", sched := Schedule.flat 1325 }

-- provenance: property (well-formedness of the parameter record)
theorem cssNew_valid : TaxKernel.Contribution.wf cssNew = true := by decide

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
Held: global/americas/pa/law/ley51_2005_texto_unico_go_2025-05-22.pdf
SHA256 cb27772bf99fcd56b1f19b5dbe8a266e8cf0f00351ea085ddc81cc05de47fe04.
The earlier official February2024 consolidation, art.101(6),(11), has the same unindexed continuing rate:
"seis punto setenta y cinco por ciento (6.75%) del monto mensual de la pensión".
URL: https://www.css.gob.pa/wp-content/uploads/2024/02/LEY-51-de-2005-versio%CC%81n-2024.pdf
Held: global/americas/pa/law/ley51_2005_css_version_2024.pdf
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
    "CSS pensioner quota: the pension field denotes an ordinary CSS, state or special retirement-fund pension under Ley51 art.96(6),(11); paCssPensionCovered1/2=false identifies private or other uncovered payments. paCssPensionBase1/2 supplies the covered gross annual component. Monthly linear amounts are summed and rounded once to whole balboas; pension PIT treatment remains uncomputed; independent-worker contributions require their own declared CSS bases."

-- Texto Único Ley51 art.76 (2026 in force): independent IVM quota 9.36 %, basis points.
def independentRateBp : Int := 936

/-- National independent-worker IVM quota under the reform, continuing in 2026.
Texto Único Ley51, G.O.30284-B of22May2025, art.1(23), PDFp16 (printed3):
"Ingreso cotizable del trabajador independiente. Ingreso que declare el trabajador independiente a la
Caja de Seguro Social para el pago de la cuota del Riesgo de Invalidez, Vejez y Muerte y del Riesgo de
Enfermedad y Maternidad." Art.71, PDFp68, requires affiliation for services in Panama, and independent
workers' mandatory coverage is IVM; health coverage is voluntary. Art.76, PDFp70 (printed57):
"A partir de la entrada en vigencia de la presente reforma"; "se considerará como base para la cotización
obligatoria al Riesgo de Invalidez, Vejez y Muerte, el 9.36 % del ingreso cotizable del trabajador independiente."
Art.96(3), PDFp79 (printed66): "equivalente al 9.36 % del ingreso cotizable para cubrir las prestaciones
del Riesgo de Invalidez, Vejez y Muerte"; the separately voluntary health quota is not implemented here.
Official URL: https://www.css.gob.pa/wp-content/uploads/2025/05/TEXTO-UNICO-DE-LA-LEY-51-DE-2005-CSS-GACETA-OFICIAL-22-5-25.pdf
Held: global/americas/pa/law/ley51_2005_texto_unico_go_2025-05-22.pdf
SHA256 cb27772bf99fcd56b1f19b5dbe8a266e8cf0f00351ea085ddc81cc05de47fe04.
paCssIndependentIvmBase1/2 supplies the annual sum of CSS-declared income for the periods subject to this rule;
fees or PIT net income do not supply a missing base. paCssIndependentCovered1/2 identifies genuine independent
services in Panama; an explicit declared independent base supplies that classification when no override is given.
All 2026 periods are under the reform. In 2025 paCssIndependentPostReform1/2=true identifies a base for periods
under the reform; undated full-year and earlier-regime contributions are not inferred. No indexed amount,
health contribution or PIT deduction is introduced. -/
def independentQuota (declaredBase : Int) : Int := divR .halfUp (independentRateBp * pos declaredBase) BP

/-- Ley462/2025 art.244: "Esta Ley comenzará a regir desde su promulgación, salvo aquellas
    disposiciones en las que se haya previsto una vigencia diferente."
    Official Gaceta30238,18March2025, printedp123; publisher https://www.gacetaoficial.gob.pa/ .
    Held official OCR: global/americas/pa/law/ley462_gaceta30238.ocr.txt
    SHA256 c1f0e6e9a497c6c042468ffa600f1a4d17f654817676ff3c55ade73978339df1.
    Art.76 of TextoUnico begins the independent9.36% rule with the reform.
    paCssIndependentUniformAnnual1/2=true identifies a declared full-calendar-year base accrued
    uniformly; the2025 period18March-31December is289 of365days. A separately declared post-reform
    base takes precedence. All2026days use the current rate. Earlier-regime quotas remain uncomputed.
    Keep the day-weighted numerator until final quota rounding. -/
def independentWeightedBase (g : CanonGlobal) : Int :=
  if !(g.year == 2025 || g.year == 2026) then 0
  else sumInts (g.household.adults.zipIdx.map fun (_, i) =>
    let c := g.household
    let declared := c.int? (if i == 0 then "paCssIndependentIvmBase1" else "paCssIndependentIvmBase2")
    let covered := (c.bool? (if i == 0 then "paCssIndependentCovered1" else "paCssIndependentCovered2")).getD declared.isSome
    let post := (c.bool? (if i == 0 then "paCssIndependentPostReform1" else "paCssIndependentPostReform2")).getD false
    let uniform := (c.bool? (if i == 0 then "paCssIndependentUniformAnnual1" else "paCssIndependentUniformAnnual2")).getD false
    let days : Int := if g.year == 2026 || post then 365 else if uniform then 289 else 0
    if covered then days * pos (declared.getD 0) else 0)

def independentBase (g : CanonGlobal) : Int := divR .down (independentWeightedBase g) 365

def independentFamily : Family :=
  { name := "2300 CSS independent IVM quota", covers := [.sscSelf],
    run := fun _ g _ =>
      let base := independentBase g
      if base > 0 then
        [charge .sscSelf "CSS independent IVM quota" base id (fun _ => divR .halfUp (independentRateBp * independentWeightedBase g) (BP * 365))
          (event := "independent services") (level := .social) (bearer := .entity)
          (statute := "Texto Único Ley51, G.O.30284-B22May2025, arts.1(23),71,76,96(3): 9.36% of explicitly declared CSS independent income for periods under the reform; voluntary health and earlier-regime contributions not computed")]
      else [] }

def independentNotes (g : CanonGlobal) : List String :=
  let c := g.household
  when (c.adults.any (·.selfEmployment != 0) || (c.int? "paCssIndependentIvmBase1").isSome || (c.int? "paCssIndependentIvmBase2").isSome)
    "CSS independent IVM: paCssIndependentIvmBase1/2 supplies declared CSS income, independent of fees or PIT net income; paCssIndependentCovered1/2 identifies genuine independent services in Panama. For 2025 paCssIndependentPostReform1/2=true identifies an already restricted base; paCssIndependentUniformAnnual1/2=true identifies a uniformly accrued annual declared base, allocated from18March2025 under Ley462art244. Undated full-year and earlier-regime contributions remain uncomputed. Voluntary health and PIT contribution deductions are not computed; Seguro Educativo uses its separate declared annual income subject to PIT."

/-- National Seguro Educativo on declared annual independent income subject to income tax.
Decreto de Gabinete168/1971 Artículo Primero numeral3, text replaced by Ley13/1987 art.1,
G.O.20858 of5August1987, PDFp1: "Del 2.75% de los ingresos anuales, sujetos al impuesto sobre la
renta, declarados por los trabajadores independientes". Continuing unindexed rate in 2025 and2026.
Official URL: https://s3-legispan.asamblea.gob.pa/legispan/NORMAS/1980/1987/LEY/Administrador%20Legispan_20858_1987_8_5_ASAMBLEA%20LEGISLATIVA_13/law.pdf
Held: jobs/ownpa/ley13_1987.pdf
SHA256 9530ec87a9c7cf2a604a6dd94e343c7a772708fcb2f205fb7f3de29963e721a8.
The selfEmployment field supplies net domestic independent income subject to PIT, after legally deductible
business costs. paEducationIndependentBase1/2 can supply its declared taxable amount separately;
paEducationIndependentCovered1/2 identifies the independent-income scope. Wages, pensions, capital gains
and exempt disposals do not supply this base. A CSS-declared IVM base is a different declaration.
The levy finances education and is booked alongside the existing employer education levy under3000;
it does not introduce a CSS quota or a deduction from PIT. Annual final whole-balboa rounding is used. -/
def independentEducationQuota (declaredIncome : Int) : Int :=
  divR .halfUp (275 * pos declaredIncome) BP

def independentEducationBase (g : CanonGlobal) : Int :=
  if !(g.year == 2025 || g.year == 2026) then 0
  else sumInts (g.household.adults.zipIdx.map fun (a, i) =>
    let c := g.household
    let declared := c.int? (if i == 0 then "paEducationIndependentBase1" else "paEducationIndependentBase2")
    let covered := (c.bool? (if i == 0 then "paEducationIndependentCovered1" else "paEducationIndependentCovered2")).getD (declared.isSome || a.selfEmployment > 0)
    if covered then pos (declared.getD (pos a.selfEmployment)) else 0)

def independentEducationFamily : Family :=
  { name := "3000 Seguro Educativo (independent)", covers := [.payroll],
    run := fun _ g _ =>
      let base := independentEducationBase g
      if base > 0 then
        [charge .payroll "Seguro Educativo (independent)" base id independentEducationQuota
          (event := "independent declared income") (level := .central) (bearer := .entity)
          (statute := "DG168/1971 Artículo Primero numeral3 as replaced by Ley13/1987 art1, G.O.20858: 2.75% of declared annual independent income subject to PIT, 2025 and2026; distinct from the CSS-declared base")]
      else [] }

def independentEducationNotes (g : CanonGlobal) : List String :=
  let c := g.household
  when (c.adults.any (·.selfEmployment != 0) || (c.int? "paEducationIndependentBase1").isSome || (c.int? "paEducationIndependentBase2").isSome)
    "Seguro Educativo independent: selfEmployment supplies net domestic independent income subject to PIT; paEducationIndependentBase1/2 supplies its declared taxable amount separately and paEducationIndependentCovered1/2 overrides scope. CSS-declared income, wages, pensions and capital gains are not this base. Declaration/cost eligibility and PIT contribution deductions are not independently computed."

def families : List Family := [fam1, pensionFamily, independentFamily, independentEducationFamily]

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  when (g.household.adults.any (·.wages > 0) || g.entity == .company) "CSS employer quota: the annual wage is split by days (76 at 12.25 %, 289 at 13.25 %), not by the salaries actually paid in each month; thirteenth-month employee and employer contributions and riesgos profesionales not separately computed" ++ pensionNotes g ++ independentNotes g ++ independentEducationNotes g

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard css.amount 1000000 == 132500
#guard dayPart 76 36500000 == 7600000
#guard dayPart 289 36500000 == 28900000
#guard cssOld.amount 7600000 == 931000
#guard cssNew.amount 28900000 == 3829250

-- provenance: statute (law/ley51_2005_texto_unico_go_2025-05-22.txt art.76, 9.36 % independent IVM quota): rate pinned at 936 bp; 2026 day-weighted quota on a declared base 123,457 over 365 days = 123457*365*936/(10000*365) = 11555.575 -> half-up 11,556
#guard independentRateBp == 936
#guard divR .halfUp (independentRateBp * (365 * 123457)) (BP * 365) == 11556

end PaGlobal.Social

-- B3 social statute tests: begin (expected values: arithmetic on the rates printed in the saved official text, found by the build tools and reviewed by B3; not the model's output)
-- provenance: statute (law/ley462_gaceta30238.ocr.txt: "La cuota pagada por los empleadores, la cual sera: a. A partir de la entrada en vigencia de la presente Ley y hasta el 28 de febrero de 2027, el equivalente a 13.25 % de los sueldos que paguen a sus", quoted; employer 13.25 %): earnings 10,000 and 50,000, below any ceiling, bear 1,325 and 6,625
#guard PaGlobal.Social.css.amount 10000 == 1325
#guard PaGlobal.Social.css.amount 50000 == 6625
-- provenance: statute (law/ley51_2005_css_version_2024.txt: "el equivalente a doce por ciento (12%) de los sueldos que paguen a sus empleados. d. A partir del 1 de enero de 2013, el equivalente a doce punto veinticinco (12.25%) de los sueldos que paguen a sus", quoted; employer 12.25 %): earnings 10,000 and 50,000, below any ceiling, bear 1,225 and 6,125
#guard PaGlobal.Social.cssOld.amount 10000 == 1225
#guard PaGlobal.Social.cssOld.amount 50000 == 6125
-- provenance: statute (law/ley462_gaceta30238.ocr.txt: "La cuota pagada por los empleadores, la cual sera: a. A partir de la entrada en vigencia de la presente Ley y hasta el 28 de febrero de 2027, el equivalente a 13.25 % de los sueldos que paguen a sus", quoted; employer 13.25 %): earnings 10,000 and 50,000, below any ceiling, bear 1,325 and 6,625
#guard PaGlobal.Social.cssNew.amount 10000 == 1325
#guard PaGlobal.Social.cssNew.amount 50000 == 6625
-- B3 social statute tests: end
