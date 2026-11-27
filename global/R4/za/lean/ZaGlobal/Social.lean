import R4Common
import TaxKernel.Global2

/-! # ZA 2025: Social (P3-P7; generated from specs/pkgs/za.json)

Unemployment Insurance Fund, employer contribution (1 % up to R17 712 a month) (Unemployment Insurance Contributions Act 4 of 2002 s. 6; earnings ceiling from 1 June 2021 (SARS page 'Unemployment Insurance Fund', fetched 2026-11-21)): SARS 'Unemployment Insurance Fund' page (facts, paraphrased): 2 % in all, 1 % from the employee and 1 % from the employer; earnings ceiling R17 712 a month (R212 544 a year) since 1 June 2021.

Skills Development Levy (1 % of remuneration) (Skills Development Levies Act 9 of 1999 s. 3, 4 (SARS page 'Skills Development Levy', fetched 2026-11-21)): SARS 'Skills Development Levy' page (facts, paraphrased): 1 % of total salaries; exempt: employers expecting remuneration of at most R500 000 in the coming 12 months, public service employers, some public entities, religious/charitable bodies. the R500 000 exemption is applied through kernel 2.6.0 employer facts (companies := true): payroll above R500 000 -> 1 %; R500 000 or less -> nothing; no payroll given -> presumed above (as before). Worked cases (hand): wages R300 000 with an employer payroll of R2 000 000 -> R3 000; payroll R500 000 -> nothing; not given -> R3 000; company payroll R1 000 000 -> R10 000; R450 000 -> nothing. -/

-- Exemption-year and hours validation: owners/ZA/work/render_social.py
-- Input: owners/ZA/social_exemptions.json; law: owners/ZA/SOCIAL_LAW.md.
namespace ZaGlobal
open TaxKernel TaxKernel.Global

def uifLegacy : Family :=
  R4.payrollCapFamily .sscEmployer "Unemployment Insurance Fund, employer contribution (1 % up to R17 712 a month)" 100 (212544) "Unemployment Insurance Contributions Act 4 of 2002 s. 6; earnings ceiling from 1 June 2021 (SARS page 'Unemployment Insurance Fund', fetched 2026-11-21)" (level := .social)

/-- Final legal employer/worker facts for the 2025 and 2026 keys. The common flags apply to
every represented employee; mixed eligibility and changing monthly hours are
outside this profile. False/missing flags preserve the existing computation. -/
def flagSocial (g : CanonGlobal) (k : String) : Bool :=
  (g.year == 2025 || g.year == 2026) && (g.raw.getObjValAs? Bool k).toOption.getD false

/-- UICAct4/2002 section4(1)(a),(c); paragraph(c) as amended by
Act45/2003 section208: national/provincial PublicServiceAct1(1) officers and
employees only. Less than24hours/month is exempt;24 is included.
https://www.gov.za/sites/default/files/gcis_document/201409/a4-02.pdf
https://www.gov.za/sites/default/files/gcis_document/201409/a45-03.pdf -/
def uifExempt (g : CanonGlobal) : Bool :=
  flagSocial g "zaPublicServiceEmployment" ||
    (flagSocial g "zaUifMonthlyHoursKnown" &&
      match (g.raw.getObjValAs? Int "zaUifMonthlyHours").toOption with
      | some hours => decide (0 ≤ hours ∧ hours < 24)
      | none => false)

def uif : Family :=
  { uifLegacy with
    run := fun args g prev =>
      if (uifExempt g) then [] else uifLegacy.run args g prev }

def uifT : CanonGlobal := { id := "c", entity := .company, household := { id := "c" }, company := { payroll := 425088, employees := 1 } }
#guard ((uif.run [] uifT []).map (·.due)) == [2125]


def sdlLevy : EmployerLevy := { name := "Skills Development Levy (1 % of remuneration)", level := .central, companies := true, rules := [{ rateBp := 100, tests := [.payrollAtLeast 500001], ifUnknown := .presume, statute := "Skills Development Levies Act 9 of 1999 ss. 3(1)(b), 3(4), 4(b), as amended by Act 9 of 2005 s. 24: 1 % of remuneration; an employer whose remuneration over the next 12 months will not exceed R500 000 is exempt (tested on annual payroll including at least the wages represented; model presumption when payroll is not given: above the threshold)" }] }

/-- SDLAct9/1999 section4(a),(d); section4(c) as amended by
Act45/2003 section196. PBO flag requires income-tax exemption and solely the
specified educational/welfare/humanitarian/health/religious activities or
funding those qualifying bodies. Public entity requires national/provincial
status and at least80% expenditure funded directly/indirectly by Parliament.
https://www.gov.za/sites/default/files/gcis_document/201409/a9-99.pdf
https://www.gov.za/sites/default/files/gcis_document/201409/a45-03.pdf -/
def sdlExempt (g : CanonGlobal) : Bool :=
  flagSocial g "zaPublicServiceEmployment" ||
  flagSocial g "zaSdlPboExempt" ||
  (flagSocial g "zaSdlNationalProvincialEntity" &&
    (g.raw.getObjValAs? Int "zaSdlVotedExpenditureBp").toOption.getD 0 >= 8000)

def sdl : Family :=
  let base := sdlLevy.family
  { base with
    run := fun args g prev =>
      if sdlExempt g then [] else
        (sdlLevy.lines g).filterMap fun (facts, wages, event) =>
          -- Skills Development Levies Act s. 4(b): remuneration paid or payable by that employer to all its employees.
          let payroll := if facts.payroll < 0 then facts.payroll else max facts.payroll wages
          sdlLevy.chargeOf { facts with payroll := payroll } wages event }

def sdlT0 : CanonGlobal :=
  match Lean.Json.parse "{\"id\": \"t0\", \"schema\": \"global/2.0\", \"household\": {\"id\": \"t0\", \"year\": 2025, \"adults\": [{\"age\": 40, \"wages\": 300000, \"employerPayroll\": 2000000}]}}" with
  | .ok j => (match parseGlobal j with | .ok g => g | .error _ => default)
  | .error _ => default
#guard ((sdl.run [] sdlT0 []).map (·.due)) == [3000]
def sdlT1 : CanonGlobal :=
  match Lean.Json.parse "{\"id\": \"t1\", \"schema\": \"global/2.0\", \"household\": {\"id\": \"t1\", \"year\": 2025, \"adults\": [{\"age\": 40, \"wages\": 300000, \"employerPayroll\": 500000}]}}" with
  | .ok j => (match parseGlobal j with | .ok g => g | .error _ => default)
  | .error _ => default
#guard ((sdl.run [] sdlT1 []).map (·.due)) == []
def sdlT2 : CanonGlobal :=
  match Lean.Json.parse "{\"id\": \"t2\", \"schema\": \"global/2.0\", \"household\": {\"id\": \"t2\", \"year\": 2025, \"adults\": [{\"age\": 40, \"wages\": 300000}]}}" with
  | .ok j => (match parseGlobal j with | .ok g => g | .error _ => default)
  | .error _ => default
#guard ((sdl.run [] sdlT2 []).map (·.due)) == [3000]
def sdlT3 : CanonGlobal :=
  match Lean.Json.parse "{\"id\": \"c3\", \"schema\": \"global/2.0\", \"entity\": \"company\", \"company\": {\"payroll\": 1000000, \"employees\": 12}}" with
  | .ok j => (match parseGlobal j with | .ok g => g | .error _ => default)
  | .error _ => default
#guard ((sdl.run [] sdlT3 []).map (·.due)) == [10000]
def sdlT4 : CanonGlobal :=
  match Lean.Json.parse "{\"id\": \"c4\", \"schema\": \"global/2.0\", \"entity\": \"company\", \"company\": {\"payroll\": 450000, \"employees\": 3}}" with
  | .ok j => (match parseGlobal j with | .ok g => g | .error _ => default)
  | .error _ => default
#guard ((sdl.run [] sdlT4 []).map (·.due)) == []

def socialNotes (g : CanonGlobal) : List String :=
  if g.year == 2025 || g.year == 2026 then ["UIF/SDL final exemptions: zaPublicServiceEmployment means national/provincial PublicServiceAct officers/employees; zaUifMonthlyHoursKnown enables constant monthly hours, exempt below24. zaSdlNationalProvincialEntity and zaSdlVotedExpenditureBp>=8000 gives SDL4(d); zaSdlPboExempt requires final SDL4(c)qualified PBO status. Facts apply to all represented workers/employer; mixed profiles, changing hours, municipal exemptions and employee UIF inside PIT are not changed. SDL500000threshold continues to use existing employer-payroll facts as a proxy for expected next12months."] else []

end ZaGlobal
