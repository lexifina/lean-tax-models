import LcGlobal.Pit
import TaxKernel.WellFormed

/-!
# Saint Lucia 2025: employer National Insurance (2200)

Source: National Insurance Corporation Act Cap. 16.01 (Revised Laws, the 1.x builder's copy `world/B13-caribbean/lc/law/
nic/`): s. 28 (2), Schedule 2: "the employer's and employee's contribution shall each be 5% of the total salary or
wages"; s. 29, Schedule 3 para. 1: earnings "in excess of $60,000 per annum ... are exempted in respect of that portion
in excess of $60,000". Section 26(1): an insured worker "shall remain so insured until he or she satisfies the
conditions for retirement"; S.I. 102/2002 s. 2, "From 1st January 2015 and thereafter 65 years" (2025 and 2026).
Company payroll does not provide employee ages; the aggregate model uses ordinary insured employment.
-/

namespace LcGlobal.Social
open TaxKernel TaxKernel.Global AmerCommon LcGlobal

def nic : Contribution := Contribution.flatCapped "National Insurance (employer)" 500 60000

-- provenance: property (well-formedness of the parameter record)
theorem nic_valid : TaxKernel.Contribution.wf nic = true := by decide
def sscF : Family :=
  let family := employerFamily "2200 National Insurance employer" [nic] "NIC Act Cap. 16.01 s. 28 (2), Sched. 2: 5 %; Sched. 3 para. 1: earnings above $60,000 a year exempt"
  let run := fun args (canonical : CanonGlobal) pit =>
    let adults := canonical.household.adults.map fun adult =>
      if LcTax.nicEligibleAge adult.age then adult else { adult with wages := 0 }
    let household := { canonical.household with adults := adults }
    family.run args { canonical with household := household } pit
  { family with run := run }

def families : List Family := [sscF]

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  when (g.household.adults.any (fun adult => adult.wages > 0 && !LcTax.nicEligibleAge adult.age))
    "employer NIC: special insurance outside the ordinary contribution age range is not modelled (Act s. 27)"

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard nic.amount 40000 == 2000
#guard nic.amount 100000 == 3000

-- provenance: statute (NIC Act Cap. 16.01 Sched. 2 "each be 5% of the total salary or wages", Sched. 3 para. 1 "in excess of $60,000 per annum ... exempted": 5 % x min(61,234, 60,000) = 3,000; 5 % x 47,890 = 2,394.5 -> 2,394 or 2,395 by rounding, so the ceiling input is used)
#guard nic.amount 61234 == 3000

end LcGlobal.Social
