import GaGlobal.Model
import TaxKernel.Keys

/-! # Gabon 2026: the IRPP line with the employee CNSS pension contribution of décret 0487 (builder B9)

Reviewer R8 (research/ga.json pit, errata 'GA | pit, 1, 15, 16, 19' (c)): the IRPP scale, the 20 % frais (art. 94), the
TCS and the RCM 20 % are not amended by LF 2026 (Loi 041/2025) or LFR 2026 (Loi 002/2026). Décret n° 0487/PR/MASI du
18.12.2025 (JO 96 bis; abrogates décret 197 of 1989) sets the employee pension contribution at 5 % up to the ceiling
of 1 500 000 F a month (art. 2, art. 4). The 1.x model (GaTax) takes that contribution only as the optional input
`cnssEmployee` (rate not reached in 2025); for 2026 it is computed when the line does not give it, and deducted from
the IRPP base as art. 92 says (the 1.x shares a household total among the adults in proportion to wages). The 1.x is
called unchanged on the line with the computed field (an object line only: a line without a household passes through,
the kernel 2.13.3 at2026 rule). -/

namespace GaGlobal.Y2026.Pit
open TaxKernel

def cnssEmpRate : Int := 500
def cnssCapMonth : Int := 1500000

/-- Décret 0487 art. 2 and 4: 5 % of each month's pay up to 1 500 000 F (pay spread evenly over 12 months). -/
def cnssEmp26 (w : Int) : Int := perPeriod 12 (fun m => GaTax.pct cnssEmpRate (min m cnssCapMonth)) (pos w)

def withCnss (c : HouseholdLine) : HouseholdLine :=
  match c.int? "cnssEmployee" with
  | some _ => c
  | none =>
    match c.raw with
    | .obj _ => { c with raw := c.raw.setObjVal! TaxKernel.K.«cnssEmployee».name (Lean.toJson (sumInts (c.adults.map fun a => cnssEmp26 a.wages))) }
    | _ => c

def out26 (c : HouseholdLine) : Out :=
  let o := GaTax.out (withCnss c)
  { o with
    unsupported := (o.unsupported.filter fun s => !s.startsWith "employee CNSS pension contribution not modelled") ++
      ["2026: employee CNSS pension contribution 5 % up to 1 500 000 F a month (décret n° 0487/PR/MASI du 18.12.2025, arts. 2 and 4) deducted (art. 92) unless the line gives cnssEmployee; a household total is shared among the adults in proportion to wages (1.x rule)"] }

def k26 : Country :=
  { GaTax.country with
    year := "2026"
    compute := out26
    computeWith := fun _ c => out26 c }

/- Guards. Single, wages 6 000 000 (500 000 a month): CNSS 25 000 x 12 = 300 000, CNAMGS 120 000; the IRPP equals the
   1.x with cnssEmployee 300 000 given; 2025 (nothing given) 422 000. -/
def h6 : HouseholdLine := { id := "g", adults := [{ wages := 6000000 }], raw := Lean.Json.mkObj [] }
def h6x : HouseholdLine := { h6 with raw := Lean.Json.mkObj [("cnssEmployee", Lean.toJson (300000 : Int))] }
def h6y : HouseholdLine := { h6 with raw := Lean.Json.mkObj [("cnssEmployee", Lean.toJson (1000 : Int))] }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard cnssEmp26 6000000 == 300000 ∧ cnssEmp26 24000000 == 900000 ∧ cnssEmp26 0 == 0
#guard (out26 h6).employeeSocial == 420000
#guard (out26 h6).incomeTax == (GaTax.out h6x).incomeTax
#guard (GaTax.out h6).incomeTax == 422000 ∧ (out26 h6).incomeTax < 422000
#guard (out26 h6y).employeeSocial == 121000
#guard (out26 { id := "c" }).incomeTax == (GaTax.out { id := "c" }).incomeTax

end GaGlobal.Y2026.Pit
