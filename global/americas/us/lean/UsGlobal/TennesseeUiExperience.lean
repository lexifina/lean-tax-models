import UsGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Tennessee experience-rated unemployment insurance premium, calendar year 2026 

The payroll parameter engine (`PayrollParams26.pTN`) charges the 2.7 % new-employer premium on the first $7,000 of each
adult's wages unless the adult gives the assigned rate (`stateUiRatePct`). An experience-rated employer's rate comes from
its reserve ratio through the premium rate table in effect; this module reads that table for an adult who gives the
reserve ratio (`tnReserveRatioPct`, percent, e.g. 12.5) and no assigned rate, and adds the difference from the engine's
2.7 % line as one line.

Official text read (tn.gov, Department of Labor and Workforce Development, read 4 Dec 2026 from the laptop route):
- UI Tax Rates page (tn.gov/workforce/employers/tax-and-insurance-redirect/unemployment-insurance-tax/ui-tax-rates.html,
  sha256 130d513ef7887...): taxable wage base "2026 $7,000"; "Tennessee is one of 31 states that use the reserve-ratio
  formula ... The employer Premium Rate Chart is then used to convert the reserve-ratio to a premium rate"; "The premium
  rate charts and fund trigger dates are provided under T.C.A. 50-7-403"; rate table in effect "July 1, 2026 6
  January 1, 2026 6".
- Premium Rate Chart for Nongovernmental Employers (tn.gov/content/dam/tn/workforce/documents/employers/
  Premium_Rate_Chart.pdf, sha256 8eb93e32c5a8fa03...), Premium Table 6 ("Trust Fund $850 million and over"): reserve
  ratio 20.0 and over 0.01; 18.0-20.0 0.05; 16.0-18.0 0.10; 14.0-16.0 0.17; 12.0-14.0 0.25; 11.0-12.0 0.30; 9.5-11.0
  0.50; 8.0-9.5 0.70; 7.0-8.0 1.00; 6.0-7.0 1.30; 5.0-6.0 1.60; 2.7-5.0 1.90; 0.0-2.7 2.30; less than 0.0 and more than
  -2.0 5.00, then 0.50 more for each further 2.0 down to 9.50 (-18.0 to -20.0); -20.0 and under 10.00 (percent).
- "How is my premium rate determined?" (lwdsupport.tn.gov, updated February 26, 2026, sha256 c24babf9debdb9d6): "An
  experience-rated employer's premium rate is determined by two factors: the employer's reserve ratio and the level of
  the Unemployment Insurance Trust Fund."
-/
namespace UsGlobal.TennesseeUiExperience
open TaxKernel TaxKernel.Global AmerCommon UsGlobal Lean

def has (j : Json) (k : String) : Bool :=
  match j.getObjVal? k with
  | .ok .null => false
  | .ok _ => true
  | .error _ => false

def arr (j : Json) : List Json := match j with | .arr a => a.toList | _ => []

/-- A JSON number scaled by 100 (hundredths), half up. -/
def hundredths (j : Json) (k : String) : Int :=
  match (j.getObjVal? k).toOption with
  | some (.num n) =>
    if n.exponent ≤ 2 then n.mantissa * ((10 : Int) ^ (2 - n.exponent))
    else divR .halfUp n.mantissa ((10 : Int) ^ (n.exponent - 2))
  | _ => 0

/-- Premium Table 6: rate in 1e-8 for a reserve ratio given in hundredths of a percent. -/
def table6E8 (rr : Int) : Int :=
  if rr ≥ 2000 then 10000 else if rr ≥ 1800 then 50000 else if rr ≥ 1600 then 100000
  else if rr ≥ 1400 then 170000 else if rr ≥ 1200 then 250000 else if rr ≥ 1100 then 300000
  else if rr ≥ 950 then 500000 else if rr ≥ 800 then 700000 else if rr ≥ 700 then 1000000
  else if rr ≥ 600 then 1300000 else if rr ≥ 500 then 1600000 else if rr ≥ 270 then 1900000
  else if rr ≥ 0 then 2300000
  else if rr ≤ -2000 then 10000000
  else
    -- less than 0.0 and more than -2.0: 5.00; each further band of 2.0 (lower bound included): 0.50 more
    let band := (0 - rr) / 200
    5000000 + 500000 * band

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard table6E8 1200 == 250000
#guard table6E8 2500 == 10000
#guard table6E8 0 == 2300000
#guard table6E8 (-100) == 5000000
#guard table6E8 (-200) == 5500000
#guard table6E8 (-500) == 6000000
#guard table6E8 (-1999) == 9500000
#guard table6E8 (-2000) == 10000000

def charges (g : CanonGlobal) : List Charge :=
  let h := g.household.raw
  if g.entity == .company || g.year != 2026 || TaxKernel.K.«usState».str h != "TN" then [] else
  let raws := arr (h.getObjValD TaxKernel.K.«adults».name)
  (g.household.adults.zipIdx).filterMap fun (a, i) =>
    match raws[i]? with
    | none => none
    | some j =>
      if !TaxKernel.K.«tnReserveRatioPct».has j || TaxKernel.K.«stateUiRatePct».has j || a.wages ≤ 0 then none else
      let ws := TaxKernel.K.«wageState».str j
      if ws != "" && ws != "TN" then none else
      let rr := hundredths j "tnReserveRatioPct"
      let subject := min (pos a.wages) 7000
      let rate := table6E8 rr
      let amt := divR .halfUp (subject * rate) 100000000
      let eng := divR .halfUp (subject * 2700000) 100000000
      if amt == eng then none else
      some (flatCharge .sscEmployer "Tennessee unemployment insurance (employer, experience rate from Premium Table 6)" (amt - eng)
        (level := .state) (bearer := .employer) (base := subject)
        (statute := s!"T.C.A. § 50-7-403; TDLWD UI Tax Rates (Table 6 in effect January 1 and July 1, 2026) and Premium Rate Chart: reserve ratio {rr} hundredths of a percent -> rate {rate} x 1e-8 on wages {subject} (2026 base $7,000) = {amt}; the payroll engine's 2.7 % new-employer line {eng} is replaced"))

def family : Family :=
  { name := "1324 Tennessee experience-rated UI premium",
    covers := [],
    run := fun _ g _ => charges g }

def families : List Family := [family]

end UsGlobal.TennesseeUiExperience
