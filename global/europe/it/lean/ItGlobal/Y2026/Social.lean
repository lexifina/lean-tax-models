import ItGlobal.Social
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-! # Italy 2026: 2200/3000 employer contributions

* IVS FPLD employer share 23,81 % (IVS 33 %, employee 9,19 %: INPS page, no amending act; RESEARCH_ERRATA 2026-11-22,
  grade B) on pay up to the massimale 122.295 € for 2026 (L. 335/1995 art. 2 c. 18; INPS circolare n. 6 del 30.1.2026
  § 6; errata, A). 2025: 120.607 €.
* CIGS 0,60 %, CIGO 2,00 % (> 50; 1,70 % <= 50), NASpI 1,31 % + 0,30 %, maternità 0,46 %, malattia 2,22 %,
  ex CUAF 0,68 %, Fondo di garanzia TFR 0,20 % (total industrial operaio > 50 = 31,58 %): all underlying statutory
  texts read in force 2026 (Normattiva vig=2026-07-01 / 2026-11-26) and total 31,58 % confirmed by Ministero del Lavoro
  DD 94 del 26.10.2026 (L. 199/2025 read, no rate amendment). -/

namespace ItGlobal.Y2026.Social
open TaxKernel TaxKernel.Global

def c0 : Contribution := Contribution.withContribId ( { ItGlobal.Social.c0 with ceiling := 122295 }) ⟨"ItGlobal.Social.c0"⟩

-- provenance: property (well-formedness of the parameter record)
theorem c0_valid : TaxKernel.Contribution.wf c0 = true := by decide

def ev26 : String := "; 2026: massimale 122.295 (INPS circ. 6/2026 § 6), rates unchanged (Normattiva vig 2026; Ministero del Lavoro DD 94/2026)"

def contribs : List (Contribution × Oecd × String) :=
  ItGlobal.Social.contribs.map fun (c, o, st) =>
    ((if c.isContrib ItGlobal.Social.c0 then c0 else c), o, st ++ ev26)

/-- D.Lgs. 148/2015 art. 13(1)-(2), unchanged text effective 24 September 2015,
held official versions for 1 July 2025 and 26 November 2026:
https://www.normattiva.it/uri-res/N2Ls?urn:nir:stato:decreto.legislativo:2015-09-14;148~art13!vig=2026-11-26
"1,70 per cento ... fino a 50 dipendenti"; "2,00 per cento ... oltre 50";
"4,70 per cento ... operai ... edile"; "3,30 per cento ... operai ... lapidei".
The declared category supplies final article 10 scope and worker grade, uniform
for represented workers. The headcount is the statutory previous-year mean in
thousandths ("numero medio di dipendenti in forza nell'anno precedente"). -/
def declaredCigoRate (g : CanonGlobal) : Option Int :=
  if g.year != 2026 then none else
  let cls := (g.raw.getObjValAs? String "itCigoWorkerClass").toOption.getD ""
  let mean := (g.raw.getObjValAs? Int "itCigoPriorYearMeanMilliEmployees").toOption.getD (-1)
  if cls == "constructionManual" then some 470
  else if cls == "stoneManual" then some 330
  else if ["industrial", "constructionOffice", "stoneOffice"].contains cls && mean >= 0 then
    some (if mean > 50000 then 200 else 170)
  else none

def declaredCigoStatute : String :=
  "D.Lgs.148/2015 art.13(1)-(2), in force 2026: declared final covered industry and worker grade; previous-year mean headcount in thousandths; ordinary employer CIGO on assessable remuneration. New-company first-month and changing annual classifications are not inferred."

/-- D.Lgs. 148/2015 art. 23 c. 1: «0,90 per cento ... di cui 0,60 per cento a carico dell'impresa»; basis points. -/
def cigsEmployerRateBp : Int := 60
/-- D.Lgs. 148/2015 art. 20 c. 1: «mediamente più di quindici dipendenti»; thousandths of an employee. -/
def cigsMinMeanMilli : Int := 15000
/-- D.Lgs. 148/2015 art. 20(3-bis)-(3-ter), version effective 1 January 2025,
and art. 23(1)-(1-bis), version effective 1 January 2022, read in both 2025 and
2026 official Normattiva texts. Article 23: "0,90 per cento ... di cui lo 0,30
per cento è a carico del lavoratore", leaving 0,60 per cento on the employer.
Article 20: "non coperti dai fondi di cui agli articoli 26, 27 e 40" and
"nel semestre precedente ... mediamente più di quindici dipendenti";
paragraph 3-ter: "a prescindere dal numero dei dipendenti".
The existing scope flag supplies final scheme eligibility; solidarityFund excludes
the paragraph 3-ter exception. The preceding six-month mean is in thousandths.
https://www.normattiva.it/uri-res/N2Ls?urn:nir:stato:decreto.legislativo:2015-09-14;148~art20!vig=2026-07-01
https://www.normattiva.it/uri-res/N2Ls?urn:nir:stato:decreto.legislativo:2015-09-14;148~art23!vig=2026-07-01 -/
def declaredSchemeRate (g : CanonGlobal) (c : Contribution) : Option Int :=
  if c.isContrib ItGlobal.Social.c2 then declaredCigoRate g
  else if !c.isContrib ItGlobal.Social.c1 || g.year != 2026 then none
  else
    let scope := (g.raw.getObjValAs? String "itCigsScope").toOption.getD ""
    let mean := (g.raw.getObjValAs? Int "itCigsPriorSixMonthMeanMilliEmployees").toOption.getD (-1)
    if scope == "article20_3ter" then some cigsEmployerRateBp
    else if scope == "solidarityFund" then some 0
    else if scope == "ordinary" && mean >= 0 then some (if mean > cigsMinMeanMilli then cigsEmployerRateBp else 0)
    else none

def declaredSchemeStatute (c : Contribution) : String :=
  if c.isContrib ItGlobal.Social.c2 then declaredCigoStatute
  else "D.Lgs.148/2015 arts.20(3-bis)-(3-ter),23(1)-(1-bis), in force 2026: declared final CIGS scope; prior-six-month mean in thousandths; ordinary employer share 0.60% on assessable remuneration. Scope transitions and additional contributions are not inferred."

/-- Decreto-legge 30 aprile 2026, n. 62 (hirings from 1 January to 31 December 2026): «l'esonero dal versamento dei
complessivi contributi previdenziali a carico dei datori di lavoro, nella misura del 100 per cento, con esclusione dei
premi e contributi dovuti all'INAIL, nel limite massimo di importo pari a ... euro su base mensile per ciascun
lavoratore». Art. 1: women, 650 (c. 1), 800 if resident in the ZES regions (c. 2); art. 2: under 35, 500 (c. 1), 650
for a workplace in the ZES regions (c. 3); art. 3: Bonus ZES, 650; art. 4: stabilisation of a fixed-term contract,
500. The key itHiringRelief2026 (adult or household: women | womenZes | youth | youthZes | zes | stabilisation), or
itBonusZes2026 true, states that the worker is covered for the twelve months of the year; the conditions of each
article (unemployment, net increase in employment, employer size, spending limit) are the caller's. The pension
accrual rate is unchanged («Resta ferma l'aliquota di computo delle prestazioni pensionistiche»). The monthly limit is
taken as twelve times a year and set against the contribution heads in their order. -/
def reliefCap26 (g : CanonGlobal) (i : Nat) : Int :=
  let a := (TaxKernel.K.«adults».arr g.household.raw)[i]?.getD Lean.Json.null
  let k := if TaxKernel.K.«itHiringRelief2026».str a != "" then TaxKernel.K.«itHiringRelief2026».str a
    else if TaxKernel.K.«itHiringRelief2026».str g.household.raw != "" then TaxKernel.K.«itHiringRelief2026».str g.household.raw
    else TaxKernel.K.«itHiringRelief2026».str g.raw
  if k == "womenZes" then 800
  else if k == "zes" || k == "youthZes" || k == "women" then 650
  else if k == "youth" || k == "stabilisation" then 500
  else if TaxKernel.K.«itBonusZes2026».bool g.raw || TaxKernel.K.«itBonusZes2026».bool g.household.raw then 650
  else 0

def applyRelief26 (cap : Int) (cs : List Charge) : List Charge :=
  if cap ≤ 0 then cs else
  (cs.foldl (fun (acc : Int × List Charge) ch =>
    let cut := min acc.1 (if ch.due > 0 then ch.due else 0)
    (acc.1 - cut, acc.2 ++ [if cut == 0 then ch else
      { ch with gross := ch.gross - cut, due := ch.due - cut,
                statute := ch.statute ++ "; D.L. 62/2026 artt. 1-4: esonero del 100 % dei contributi a carico del datore di lavoro entro il limite mensile" }]))
    (cap * 12, [])).2

def householdCharges (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else
  (g.household.adults.zipIdx.filter (fun (a, _) => 0 < a.wages)).flatMap fun (a, i) =>
    applyRelief26 (reliefCap26 g i) <| contribs.map fun (c, o, st) =>
      match declaredSchemeRate g c with
      | some rate => charge o (if c.isContrib ItGlobal.Social.c2 then "Contributo ordinario CIGO (categoria dichiarata)" else c.name) a.wages pos
          (fun x => divR .down (rate * x) BP) (event := s!"adult {i + 1}")
          (level := .social) (bearer := .employer) (statute := declaredSchemeStatute c)
      | none => ItGlobal.Social.wageComponent g i a.wages c o st

def companyCharges (g : CanonGlobal) : List Charge :=
  if g.entity != .company || g.company.payroll ≤ 0 then [] else
  let n : Int := max 1 (g.company.employees : Int)
  contribs.map fun (c, o, st) =>
    match declaredSchemeRate g c with
    | some rate => charge o (if c.isContrib ItGlobal.Social.c2 then "Contributo ordinario CIGO (categoria dichiarata)" else c.name) g.company.payroll pos
        (fun x => divR .down (rate * x) BP) (event := "payroll") (level := .social)
        (statute := declaredSchemeStatute c)
    | none => if c.isContrib ItGlobal.Social.c2 then
        charge o (if n > 50 then "Contributo ordinario CIGO (imprese industriali oltre 50 dipendenti)" else "Contributo ordinario CIGO (imprese industriali fino a 50 dipendenti)")
          g.company.payroll pos (fun bill => divR .down (bill * (if n > 50 then 200 else 170)) BP)
          (event := "payroll") (level := .social)
          (statute := "D.Lgs148/2015 art13(1)(a),(b), current2026 text: 1,70% fino a50 dipendenti; 2,00% oltre50; art13(2): company.employees supplies declared prior-year mean. Official Normattiva vig2026-11-26 fetched26Nov2026")
      else ItGlobal.Social.payrollComponent g n (g.company.payroll / n) c o st

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "2200/3000 employer contributions", covers := [.sscEmployer],
     run := fun args g prev => householdCharges g ++ companyCharges g }]

-- the massimale: 23,81 % x 122.295 = 29.118,44 (2025: x 120.607 = 28.716,53)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard c0.amount 200000 == ItGlobal.Social.c0.amount 200000 + (2381 * (122295 - 120607) + 5000) / 10000
#guard c0.amount 100000 == ItGlobal.Social.c0.amount 100000

end ItGlobal.Y2026.Social
