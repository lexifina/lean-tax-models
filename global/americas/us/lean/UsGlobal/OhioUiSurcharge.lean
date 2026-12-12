import UsGlobal.PayrollEngine26
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Ohio unemployment insurance: flat surcharge of Ohio Rev. Code § 4141.251, rate year 2026 

The payroll parameter engine (`PayrollParams26.pOH`) charges the employer's UI contribution at the new-employer rate
2.7 % on the first $9,000 (and `OhioUiConstruction` lifts a construction new employer to 5.7 %). ODJFS adds a flat
0.15 % surcharge to every rate, so the UI tax rates actually charged are 2.85 % and 5.85 %. This module adds that
0.15 % for an employee whose UI rate is the default; a stated `stateUiRatePct` is taken as the employer's full ODJFS
UI tax rate (column H of the table, surcharge included), and then nothing is added.

Official text read: Ohio Department of Job and Family Services, "2026 Rate Details" (dam.assets.ohio.gov/image/upload/
jfs.ohio.gov/ouio/uctax/2026RateDetails.pdf, sha256 ae61d0a526e8715f, read 4 Dec 2026 from the laptop route;
codes.ohio.gov times out): line 41 "Rate 2.7% 0.15% 2.85% 0.15% 2.70% NB Rate"; line 42 "NB Construction Rate 5.7%
0.15% 5.85% 0.15% 5.70%"; "Rate Year 2026 ... Taxable Wage Base $9,000"; column explanations "F Flat mutualized rate
per 4141.25 (B)(5) G Flat surcharge rate per 4141.251 H Columns E + F + G" (H is the UI tax rate).
-/
namespace UsGlobal.OhioUiSurcharge
open TaxKernel TaxKernel.Global AmerCommon UsGlobal Lean

def has (j : Json) (k : String) : Bool :=
  match j.getObjVal? k with
  | .ok .null => false
  | .ok _ => true
  | .error _ => false

def arr (j : Json) : List Json := match j with | .arr a => a.toList | _ => []

/-- 0.15 % of the wages up to $9,000, whole dollars half up. -/
def surcharge (wages : Int) : Int := divR .halfUp (min (pos wages) 9000 * 15) 10000

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard surcharge 50000 == 14
#guard surcharge 6000 == 9
#guard surcharge 0 == 0

def charges (g : CanonGlobal) : List Charge :=
  if g.entity == .company || g.year != 2026 then [] else
  let h := g.household.raw
  let raws := arr (h.getObjValD TaxKernel.K.«adults».name)
  (g.household.adults.zipIdx).filterMap fun (a, i) =>
    match raws[i]? with
    | none => none
    | some j =>
      if a.wages ≤ 0 || TaxKernel.K.«stateUiRatePct».has j || PayrollEngine26.wageStateOf h j != "OH" then none else
      let subject := min (pos a.wages) 9000
      some (flatCharge .sscEmployer "Ohio unemployment insurance (employer, § 4141.251 flat surcharge)" (surcharge a.wages)
        (event := s!"adult {i+1}") (level := .state) (bearer := .employer) (base := subject)
        (statute := s!"Ohio Rev. Code § 4141.251; ODJFS 2026 Rate Details lines 41-42 and column G: flat surcharge 0.15 % on the 2026 taxable wage base $9,000 (UI tax rates 2.85 % new employer, 5.85 % construction): wages {subject}"))

def family : Family :=
  { name := "1346 Ohio UI § 4141.251 flat surcharge 2026",
    covers := [],
    run := fun _ g _ => charges g }

def families : List Family := [family]

end UsGlobal.OhioUiSurcharge
