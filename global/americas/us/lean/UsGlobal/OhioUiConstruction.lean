import UsGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Ohio new-employer unemployment contribution rate in the construction industry, 2026 (Ohio Rev. Code § 4141.25(A))


The payroll parameter engine (`PayrollParams26.pOH`) charges every new employer 2.7 % of the first $9,000 of wages
(adult `stateUiRatePct` replaces the rate). § 4141.25(A) gives a new employer in the construction industry the average
construction industry rate when it is higher than 2.7 %. This module charges that rate for an adult whose employer is a
new construction-industry employer (`ohNewEmployerConstruction`: true) and who gives no assigned rate, as the difference
from the engine's 2.7 % line.

Official text read: Ohio Department of Job and Family Services, "2026 Rates" (Contribution Rates page, jfs.ohio.gov,
dam.assets.ohio.gov/image/upload/jfs.ohio.gov/ouio/uctax/2026RateDetails.pdf, sha256 ae61d0a526e87159, read 4 Dec 2026
from the laptop route): line 41 "NB Rate" total experience rate 2.7 %, line 42 "NB Construction Rate" 5.7 % (with the
flat 0.15 % Technology & Customer Service surcharge of § 4141.251 each, giving UI tax rates 2.85 % and 5.85 %); "Taxable
Wage Base $9,000"; "Rate Year 2026". The § 4141.251 surcharge is a separate flat charge on every employer and is not
added here (the engine's line does not carry it either).
-/
namespace UsGlobal.OhioUiConstruction
open TaxKernel TaxKernel.Global AmerCommon UsGlobal Lean

def has (j : Json) (k : String) : Bool :=
  match j.getObjVal? k with
  | .ok .null => false
  | .ok _ => true
  | .error _ => false

def arr (j : Json) : List Json := match j with | .arr a => a.toList | _ => []

def charges (g : CanonGlobal) : List Charge :=
  let h := g.household.raw
  if g.entity == .company || g.year != 2026 || TaxKernel.K.«usState».str h != "OH" then [] else
  let raws := arr (h.getObjValD TaxKernel.K.«adults».name)
  (g.household.adults.zipIdx).filterMap fun (a, i) =>
    match raws[i]? with
    | none => none
    | some j =>
      if !TaxKernel.K.«ohNewEmployerConstruction».bool j false || TaxKernel.K.«stateUiRatePct».has j || a.wages ≤ 0 then none else
      let ws := TaxKernel.K.«wageState».str j
      if ws != "" && ws != "OH" then none else
      let subject := min (pos a.wages) 9000
      let amt := divR .halfUp (subject * 5700000) 100000000
      let eng := divR .halfUp (subject * 2700000) 100000000
      some (flatCharge .sscEmployer "Ohio unemployment insurance (employer, construction new-employer rate)" (amt - eng)
        (level := .state) (bearer := .employer) (base := subject)
        (statute := s!"Ohio Rev. Code § 4141.25(A); ODJFS 2026 Rate Details line 42 (NB construction rate 5.7 % on the 2026 base $9,000): {amt} on wages {subject}; the payroll engine's 2.7 % line {eng} is replaced"))

def family : Family :=
  { name := "1329 Ohio construction new-employer UI rate 2026",
    covers := [],
    run := fun _ g _ => charges g }

def families : List Family := [family]

end UsGlobal.OhioUiConstruction
