import PeGlobal.Pit

/-!
# Peru 2025: ESSALUD employer contribution (2200)

Source: Ley 26790, Ley de Modernización de la Seguridad Social en Salud (El Peruano 17 May 1997; leyes.congreso.gob.pe
PDF, OCR `pe/law/ley26790.ocr.txt`). **art. 6 a)**: "El aporte de los trabajadores en actividad ... equivale al 9% de
la remuneración o ingreso. Es de cargo de la entidad empleadora". Grade B (the 1997 text; the later floor of the base at
the minimum wage (RMV) is not applied).
-/

namespace PeGlobal.Social
open TaxKernel TaxKernel.Global AmerCommon PeGlobal

def essalud (w : Int) : Int := divR .down (900 * pos w) BP
def sscF : Family := employerFamily "2200 ESSALUD (employer)" [{ name := "ESSALUD", sched := Schedule.flat 900 }] "Ley 26790 art. 6 a): 9 % of the remuneration, de cargo de la entidad empleadora"

/-- Final coverage facts: regular private-sector insured employees throughout
2025 or 2026, constant finally assessable monthly remuneration, no EPS credit, subsidised
absence or special regime. Companies declare equally paid workers. -/
def regularFullYear2025 (g : CanonGlobal) : Bool :=
  (g.year == 2025 || g.year == 2026) && (g.raw.getObjValAs? Bool "peEssaludRegularFullYear").toOption.getD false

/-- Law 28791 art.1 replaces Law26790 art.6(a): 9%, monthly base at least RMV.
https://www.leyes.congreso.gob.pe/Documentos/Leyes/28791.pdf
DS006-2024-TR art.1: "la Remuneración Mínima Vital asciende a S/ 1,130.00";
"El incremento tiene eficacia a partir del 1 de enero de 2025." No annual expiry.
Current MTPE RMV publication, read26November2026, still supplies1130.
Both years and source URL/version/hash/conditions: owners/PE/social2026/LAW.json.
https://www.gob.pe/476-valor-remuneracion-minima-vital
https://www.gob.pe/institucion/mtpe/normas-legales/6335262-006-2024-tr
This is the annual assessed liability in whole PEN, before payment settlement
rounding; sub-sol precision and monthly declaration rounding are unresolved. -/
def regularCharge2025 (w : Int) (n : Nat) (event : String) (bearer : Bearer) : List Charge :=
  if w <= 0 || n == 0 then [] else
  [charge .sscEmployer "ESSALUD regular employees (employer)" w
    (fun b => max (pos b) (13560 * (n : Int)))
    (fun b => divR .down (900 * b) BP)
    (event := event) (level := .social) (bearer := bearer)
    (statute := "Ley26790 art6(a), amended byLey28791 art1; DS006-2024-TR art1: 9%, monthly minimum1130")]

def regularF : Family :=
  { name := "2200 ESSALUD (employer)", covers := [.sscEmployer],
    run := fun args g ts =>
      if regularFullYear2025 g then
        if g.entity == .company then
          regularCharge2025 g.company.payroll g.company.employees "company workforce" .entity
        else
          g.household.adults.zipIdx.flatMap fun (a, i) =>
            regularCharge2025 a.wages 1 s!"adult {i + 1}" .employer
      else sscF.run args g ts }

def families : List Family := [regularF]

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  if regularFullYear2025 g then
    ["Regular full-year private-sector EsSalud: 9% with1130monthly minimum per active worker; company payroll is equally distributed. Finally assessable remuneration supplied, no EPS credit or special regime. Whole-PEN annual liability; payment rounding and subsidised absence are not resolved."]
  else
    when (g.household.adults.any (·.wages > 0) || g.entity == .company) "ESSALUD 9 % on the wage (no minimum base); SCTR and the employer's EPS credit not modelled"

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard essalud 100000 == 9000

end PeGlobal.Social
