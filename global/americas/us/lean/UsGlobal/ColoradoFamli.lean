import UsGlobal.Pit
import UsGlobal.PayrollParams26
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Colorado paid family and medical leave insurance (FAMLI) premiums, calendar year 2026 (C.R.S. § 8-13.3-507)


The payroll parameter engine leaves FAMLI out (`PayrollParams26.pCO` not_modelled: the 2026 rate could not be read).
This module charges it for wage earners of a Colorado household while `pCO` has no leave contribution of its own.

Official text read (read 4 Dec 2026 in the laptop browser):
- Colorado Department of Labor and Employment press release, October 6, 2026 (cdle.colorado.gov): "the premium rate
  will drop from 0.88% in 2026 to 0.86% starting in 2027"; "The initial premium rate was set by the ballot measure and
  began at 0.9% of wages with employers contributing half, and workers contributing half through payroll deductions.
  The rate was reduced by legislation (SB 25-144) to 0.88% at the start of 2026".
- FAMLI Division, Employers page (famli.colorado.gov/employers): "Employers and their employees both fund the program
  and may split the cost 50/50"; "Businesses with nine or fewer employees should submit wage reports and send in 0.44%
  of their employees wages each quarter"; "Premiums are paid on wages up to the Federal Social Security Wage Cap";
  "employees are never required to pay more than 50% of the total premium".
- 7 CCR 1107-1 (sos.state.co.us, rule version 12341, sha256 5dc59f3532606ae6) 1.5.2: if the employer does not report its
  size "the Division may presume that the employer has ten or more employees"; 1.4.10: no premiums on wages above the
  limit of C.R.S. § 8-13.3-507(6).
- Social Security Administration, Contribution and Benefit Base (ssa.gov/oact/cola/cbb.html): 2026 "184,500".

Inputs: adults' `wages` (Colorado wages; an adult with `wageState` other than "CO" is left out) and optional adult
`employerEmployees` (fewer than 10: no employer share). Two lines per earner: the worker's 0.44 % and the employer's
0.44 %, on wages up to $184,500.
-/
namespace UsGlobal.ColoradoFamli
open TaxKernel TaxKernel.Global AmerCommon UsGlobal Lean

def has (j : Json) (k : String) : Bool :=
  match j.getObjVal? k with
  | .ok .null => false
  | .ok _ => true
  | .error _ => false

def arr (j : Json) : List Json := match j with | .arr a => a.toList | _ => []

/-- True while the payroll parameter record for Colorado carries no leave contribution of its own. L057 (reviewer D16
2026-12-12): checked at build time (the `#guard` below), no longer read by `charges` at run time: a leave contribution
added to the engine record fails the build instead of switching this family off by its name text. -/
def engineHasNone : Bool :=
  !(PayrollParams26.pCO.contribs.any (fun c => (c.name.splitOn "leave").length > 1 || (c.name.splitOn "FAMLI").length > 1))

-- provenance: property (L057 reviewer D16: the Colorado payroll engine record carries no leave / FAMLI contribution, so this family is the only one booking the FAMLI premium)
#guard engineHasNone

/-- One share (0.44 %) of the 2026 premium on wages up to the 2026 Social Security wage base, in cents. -/
def shareCents (wages : Int) : Int := divR .halfUp (min (pos wages) 184500 * 44) 100

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard shareCents 60000 == 26400
#guard shareCents 200000 == 81180

def charges (g : CanonGlobal) : List Charge :=
  let h := g.household.raw
  if g.entity == .company || g.year != 2026 || TaxKernel.K.«usState».str h != "CO" then [] else
  let raws := arr (h.getObjValD TaxKernel.K.«adults».name)
  (g.household.adults.zipIdx).flatMap fun (a, i) =>
    if a.wages ≤ 0 then [] else
    let j := (raws[i]?).getD Json.null
    let ws := TaxKernel.K.«wageState».str j
    if ws != "" && ws != "CO" then [] else
    let small := TaxKernel.K.«employerEmployees».has j && TaxKernel.K.«employerEmployees».int j < 10
    let cents := shareCents a.wages
    let subject := min (pos a.wages) 184500
    [flatCharge .sscEmployee "Colorado FAMLI premium (worker share)" (divR .halfUp cents 100) (level := .state)
      (event := s!"adult {i + 1}") (base := subject)
      (statute := s!"C.R.S. § 8-13.3-507; CDLE 6 Oct 2026 (0.88 % in 2026, half paid by workers); FAMLI Employers page (wages up to the Social Security wage cap, $184,500 in 2026): 0.44 % of {subject}")] ++
    (if small then [] else
    [flatCharge .sscEmployer "Colorado FAMLI premium (employer share)" (divR .halfUp cents 100) (level := .state)
      (bearer := .employer) (event := s!"adult {i + 1}") (base := subject)
      (statute := s!"C.R.S. § 8-13.3-507; CDLE 6 Oct 2026 (0.88 % in 2026, half paid by employers); FAMLI Employers page (businesses with nine or fewer employees send only the 0.44 % worker share; 7 CCR 1107-1 1.5.2 presumes ten or more): 0.44 % of {subject}")])

def family : Family :=
  { name := "1327 Colorado FAMLI premiums 2026",
    covers := [],
    run := fun _ g _ => charges g }

def families : List Family := [family]

end UsGlobal.ColoradoFamli
