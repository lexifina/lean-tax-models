import ClGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# CL 2025: Social family: employer contributions (2200), 2025 fix (builder 5, research c2025/cl.json entry 18)

* Seguro de cesantía (employer), SIS, Ley 21.735 employer contribution (Ley 19.728 art. 5; DL 3.500 art. 59; Ley 21.735): tried LeyChile reachable but not read in this pass; would unlock: LeyChile versions of Ley 19.728 and Ley 21.735 (from 1.8.2025).
-/

namespace ClGlobal.Social
open TaxKernel TaxKernel.Global AmerCommon ClGlobal

/-! 2025 fix (builder 5, c2025/cl.json entry 18; LeyChile versions read by research): three employer contributions
on each month of the wage (the year in equal instalments, `ClTax.monthOf`), capped at the tope of the month in UF at
the UF of the last day of the month before (`ClTax.ufPrev`, as the 1.x model), half-up to the peso per month:
* Ley 19.728 art. 5 b): seguro de cesantia "Un 2,4% de las remuneraciones imponibles" (indefinite contract; 3 % for
  fixed-term contracts, not distinguished: indefinite assumed), up to the cesantia tope (131,8 / 131,9 UF, art. 6);
* DL 3.500 art. 59: SIS at the rate of the tender, Superintendencia de Pensiones: 1,38 % to March 2025, 1,78 % from
  April 2025, 1,49 % from October 2025 (B: SP page captures), up to the AFP tope (87,8 UF);
* Ley 21.735 (D.O. 26.3.2025) art. 1 and art. cuarto transitorio a): employer contribution 1,0 % from 1.8.2025, on the
  same base as the pension contribution (AFP tope). -/
/-- rate (bp) of month `i` (0 = January) from `[(first month, bp)]`: the last entry starting at or before `i` -/
def rateAt (t : List (Nat × Int)) (i : Nat) : Int := (t.filter (fun p => p.1 ≤ i)).foldl (fun _ p => p.2) 0
/-- (capped base, contribution) of a year of wages: per month, `min (monthOf annual i) (cap i)` times the month's rate -/
def yearContrib (annual : Int) (cap : Nat → Int) (t : List (Nat × Int)) : Int × Int :=
  (List.range 12).foldl (fun acc i =>
    let w := min (ClTax.monthOf annual i) (cap i)
    (acc.1 + w, acc.2 + divR .halfUp (w * rateAt t i) 10000)) (0, 0)
/-- L057 (reviewer D13 2026-12-12): the typed identity of an employer contribution that a later rule picks (the 2025
cesantia rates, the AFC / SIS exemptions); `other`: no rule picks it. The record sets it; `name` stays the printed tax. -/
inductive EmpContribKey where
  | afc
  | sis
  | other
  deriving Repr, DecidableEq, BEq, Inhabited

structure EmpContrib where
  name : String
  key : EmpContribKey := .other
  cap : Nat → Int
  rates : List (Nat × Int)
  statute : String
/-- Ley19728arts2,5(b),6, official2025text:
https://www.bcn.cl/leychile/navegar?idNorma=184979&idVersion=2025-07-01 .
Final declared classification/exemption applies uniformly for12months.
The article2 pensioner exceptions must already be resolved by the supplied fact. -/
def afcRates2025 (g : CanonGlobal) (c : EmpContrib) : List (Nat × Int) :=
  if g.year != 2025 || c.key != .afc then c.rates else
  if (g.raw.getObjValAs? Bool "clAfcExempt").toOption.getD false then [(0, 0)] else
  let k := (g.raw.getObjValAs? String "clAfcEmploymentKind").toOption.getD ""
  if k == "fixed" || k == "domestic" then [(0, 300)] else c.rates

def empCharges (cs : List EmpContrib) (g : CanonGlobal) : List Charge :=
  if g.entity == .company then
    if g.year != 2025 || g.company.employees <= 0 || g.company.payroll <= 0 then [] else
    let n := g.company.employees
    let q := g.company.payroll / n
    let r := g.company.payroll % n
    (cs.filter fun c => c.key == .afc).map fun c =>
      let lo := yearContrib q c.cap (afcRates2025 g c)
      let hi := yearContrib (q + 1) c.cap (afcRates2025 g c)
      charge .sscEmployer c.name g.company.payroll (fun _ => (n-r)*lo.1+r*hi.1)
        (fun _ => (n-r)*lo.2+r*hi.2) (event := "payroll") (bearer := .entity)
        (statute := "Ley19728arts2,5b,6; employer2.4%indefinite/3%fixedordomestic,finaldeclaredexemption; equalannualwages distributedinwholepesos,12monthlyperiods")
  else
  ((g.household.adults.zipIdx.filter fun (a, _) => 0 < a.wages).map fun (a, i) =>
    let prof := ClTax.pensionPayroll g.household.raw i a.pension
    -- DL 3.500 art. 69 inc. 1: «Asimismo, el empleador estará exento de pagar la cotización destinada al financiamiento del seguro a que se refiere el artículo 59.»
    -- Ley 19.728 art. 2 inc. 2: «Lo dispuesto en esta ley no regirá respecto de ... los pensionados, salvo que, en el caso de estos últimos, la pensión se hubiere otorgado por invalidez parcial o se trate de trabajadores de casa particular.»
    (cs.filter fun c =>
      !(c.key == .sis && prof.oldAge) &&
      !(c.key == .afc && prof.afcExempt)).map fun c =>
      let r := yearContrib a.wages c.cap (afcRates2025 g c)
      charge .sscEmployer c.name a.wages (fun _ => r.1) (fun _ => r.2) (event := s!"adult {i + 1} wages")
        (bearer := .employer) (statute := if g.year == 2025 && afcRates2025 g c != c.rates then "Ley19728arts2,5b,6: declaredfixed/domestic3% or finalstatutoryexemption; constantyearclassification" else c.statute)).flatten
def afpCap25 (i : Nat) : Int := ClTax.ufCap ClTax.topeUFTenths (ClTax.at! ClTax.ufPrev i)
def afcCap25 (i : Nat) : Int := ClTax.ufCap (ClTax.topeAFCOfMonth i) (ClTax.at! ClTax.ufPrev i)
def afcName : String := "Seguro de cesantia (aporte del empleador)"
def sisName : String := "Seguro de invalidez y sobrevivencia (SIS, empleador)"
def l21735Name : String := "Cotizacion del empleador (Ley 21.735)"
def contribs25 : List EmpContrib :=
  [{ name := afcName, key := .afc, cap := afcCap25, rates := [(0, 240)],
     statute := "Ley 19.728 art. 5 b) (2,4 % of the remuneracion imponible, indefinite contract), art. 6 tope 131,8 UF (January) / 131,9 UF (Res. ex. SP 47 de 2025 and February re-set)" },
   { name := sisName, key := .sis, cap := afpCap25, rates := [(0, 138), (3, 178), (9, 149)],
     statute := "DL 3.500 art. 59 (SIS at the tender rate): 1,38 % to March, 1,78 % from April, 1,49 % from October 2025 (Superintendencia de Pensiones); tope 87,8 UF (Res. ex. SP 48 de 2025)" },
   { name := l21735Name, cap := afpCap25, rates := [(7, 100)],
     statute := "Ley 21.735 (D.O. 26.3.2025) art. 1, art. cuarto transitorio a): 1,0 % from 1.8.2025; tope 87,8 UF" }]
def empF (cs : List EmpContrib) : Family :=
  { name := "2200 cesantia, SIS, Ley 21.735 (employer)", covers := [.sscEmployer], run := fun _ g _ => empCharges cs g }

def independentHealthBaseCents25 (fees : Int) (partialCoverage : Bool) : Int :=
  if fees < 2645000 then 0 else -- DL 3.500 art. 90; SII Operación Renta 2026: «honorarios inferiores a $2.645.000 durante 2025».
  let covered := min (fees * 80) (41857379 * 100) -- Art. 90: «80% del conjunto de rentas brutas»; SII: «tope anual … $41.857.379».
  if partialCoverage then covered * 80 / 100 else covered -- SII 2026 filing: «sobre el 80% de tu Renta Imponible» for the election.

def soleIndependentProfile25 (adult : Adult) : Bool :=
  adult.wages == 0 && adult.pension == 0 && adult.age < 57

def independentHealth25 : Family :=
  { name := "2300 cotizaciones de trabajadores independientes (honorarios)", covers := [.sscSelf], run := fun args g _ =>
      if g.entity != .household || g.year != 2025 then [] else
      let records := TaxKernel.K.«adults».arr g.household.raw
      g.household.adults.zipIdx.flatMap fun (adult, index) =>
        let record := records.getD index .null
        if !soleIndependentProfile25 adult || TaxKernel.K.«clIndependentLegacyRegime».bool record false then [] else
        let basis := independentHealthBaseCents25 adult.selfEmployment (TaxKernel.K.«clIndependentPartial».bool record false)
        if basis == 0 then [] else
        let event := s!"adult {index + 1}"
        let base := divR .halfUp basis 100
        let health := flatCharge .sscSelf "Cotizacion legal de salud (honorarios)" (divR .halfUp (basis * 7) 10000) -- DL 3.500 art. 92: «un siete por ciento […] destinado a financiar prestaciones de salud».
          (event := event) (level := .social) (base := base)
          (statute := "DL 3.500 arts. 89, 90, 92 and 92 I; SII Operacion Renta 2026 (2025 honorarios); full coverage unless partial elected")
        -- 2 Dec 2026: DL 3.500 arts. 90, 92, 92 F and Ley 21.133 (transitorios): with full
        -- coverage the contributions are paid out of the year's retention on gross honorarios (14,5 % for 2025) in the order
        -- SIS, ATEP (Ley 16.744, 0,90 %) and Ley SANNA (0,03 %), health, pension; what the retention does not cover of
        -- the pension contribution is not owed. So beyond health 7 % and pension 10 % the worker bears the SIS, ATEP and
        -- SANNA contributions (1,49 % + 0,93 % of the base) up to the retention, never more than the retention in all.
        let rest : Int := if TaxKernel.K.«clIndependentPartial».bool record false then 0 else
          pos (min (divR .halfUp (pos adult.selfEmployment * 1450) 10000 - divR .halfUp (basis * 7) 10000 - divR .halfUp (basis * 10) 10000)
            (divR .halfUp (basis * 242) 1000000))
        [health] ++ (if args.contains "--oecd" then [] else
          [flatCharge .sscSelf "Cotizacion obligatoria a cuenta individual AFP (honorarios)" (divR .halfUp (basis * 10) 10000) -- DL 3.500 art. 17 inc. 1: «en su cuenta de capitalización individual el 10 por ciento de sus remuneraciones y rentas imponibles».
            (event := event) (level := .social) (base := base)
            (statute := "DL 3.500 arts. 17, 89, 90 and 92; SII Operacion Renta 2026 (2025 honorarios); basic individual AFP contribution, excluding commissions and insurance")]) ++
          (if rest == 0 || args.contains "--oecd" then [] else
            [flatCharge .sscSelf "Cotizaciones SIS, ATEP y Ley SANNA con cargo a la retencion (honorarios)" rest
              (event := event) (level := .social) (base := base)
              (statute := "DL 3.500 arts. 90, 92, 92 F; Ley 21.133 arts. transitorios (retencion 14,5 % de los honorarios brutos); Ley 16.744; Ley 21.063")]) }

def independentHealthNotes25 (g : CanonGlobal) : List String :=
  when (g.entity == .household && g.household.adults.any fun adult => adult.selfEmployment > 0)
    "2025 honorarios: legal health and basic AFP are separate lines for ordinary independent workers under age 57 with no wages or pension. The AFP amount is excluded in --oecd mode. Adult clIndependentPartial selects partial coverage; clIndependentLegacyRegime excludes legacy schemes. Mixed wages, older workers or pensions, AFP commissions, SIS and other insurance, and remittance are not computed here."

def empNotes (g : CanonGlobal) : List String :=
  when (g.household.adults.any fun a => 0 < a.wages) "employer contributions (2200): indefinite contract assumed (seguro de cesantia 2,4 %; fixed-term 3 % and casa particular not distinguished); SIS at the Superintendencia de Pensiones rate (B); accident insurance (Ley 16.744) not computed"
  ++ when (g.entity == .company && g.year != 2025) "employer contributions (2200) on a company's payroll not computed (grade C)"
  ++ when (g.entity == .company && g.year == 2025) "Company unemployment insurance: equalannualworkerpay,12monthlyperiods, uniformfinalcontract/exemptionfacts. SIS, Law21735retirement and accidentinsurance notcomputed on companypayroll. Zeroheadcount unsupported."
  ++ when (g.year == 2025 && ((g.raw.getObjValAs? Bool "clAfcExempt").toOption.getD false || ((g.raw.getObjValAs? String "clAfcEmploymentKind").toOption.getD "") != "")) "2025unemployment contribution profile uses declaredfinalclassification andart2exemption. Contractchanges,automaticage/pensionereligibility and employeePITadjustments notcomputed."

def families : List Family := [empF contribs25]

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  empNotes g


-- 2025 fix guards (builder 5): 1 000 000 a month (below every tope): cesantia 12 x 24 000; SIS 3 x 13 800 + 6 x 17 800
-- + 3 x 14 900 = 192 900; Ley 21.735 5 x 10 000 (August-December). 5 000 000 a month (above the topes): values of the
-- per-month formula (checked by build/b5/cl18_patch.py, which recomputes them from ClTax.ufPrev)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (yearContrib 12000000 afcCap25 [(0, 240)]).2 == 288000
#guard (yearContrib 12000000 afpCap25 [(0, 138), (3, 178), (9, 149)]).2 == 192900
#guard (yearContrib 12000000 afpCap25 [(7, 100)]).2 == 50000
#guard (yearContrib 60000000 afcCap25 [(0, 240)]).2 == 1440000
#guard (yearContrib 60000000 afpCap25 [(0, 138), (3, 178), (9, 149)]).2 == 662452
#guard (yearContrib 60000000 afpCap25 [(7, 100)]).2 == 173219
#guard afpCap25 0 == 3372985

end ClGlobal.Social
