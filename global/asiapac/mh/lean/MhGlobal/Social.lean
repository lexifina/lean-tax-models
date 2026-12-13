import MhGlobal.RetirementWages

/-!
# Marshall Islands 2025: employer social security contributions (2200)

Social Security Act of 1990 (49 MIRC Ch. 1, `world/B14-pacific/mh/law/1990-0075_6.txt`):
* **§ 130 (d)**: every employer contributes out of his own funds "from March 6, 2017, and thereafter 8%" of the worker's
  covered earnings (P.L. 2016-26, 2017-29, 2017-30); § 129 (1) (d): workers 8 % (in the PIT line).
* **§ 103 (k)**: "ten thousand dollars (US$10,000)". MISSA, Taxable Earnings (https://www.rmissa.net/taxable-earnings/):
  "8% for wages paid from March 6, 2017 to present, based on a maximum of $10,000 quarterly taxable wages";
  "Every employer is required to contribute an amount equal to that contributed by employees." Both years use the
  household model's existing convention of one job and wages paid evenly over the year.
-/

namespace MhGlobal.Social
open TaxKernel TaxKernel.Global

/-- L057 (reviewer D16 2026-12-12): the typed identity of `fam0` (WageIncome.wrap picks it by this, not by its name) -/
def fam0Id : FamilyId := ⟨"MhGlobal.Social.fam0"⟩

def fam0 : Family :=
  { name := "2200 employer social contributions", id := some fam0Id, covers := [.sscEmployer],
    run := fun _ g _ => if g.entity == .company then [] else
      g.household.adults.zipIdx.filterMap fun (worker, index) => RetirementWages.employer g worker index }

def families : List Family := [fam0]

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (_ : CanonGlobal) : List String := []

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (fam0.run [] { id := "t", household := { id := "t", adults := [{ wages := 20000 }] } } []).map (·.due) == [1600]

end MhGlobal.Social
