import FmGlobal.Pit

/-!
# Micronesia (FSM) 2025: employer social security tax (2200)

FSM Code Title 53 ch. 9 (2014 codification, `world/B14-pacific/fm/law/T53_Ch09_2014.txt`, ch. 6 definitions
`T53_Ch06_2014.txt`):
* **§ 902 (7)**: "with respect to wages paid on and after January 1, 2013, the rate shall be seven point five (7.5) percent"
  (an excise tax on every employer); § 901 (1) (g): employees 7.5 % (in the PIT line).
* **§ 603 (15) (a)**: wages exclude the part of remuneration "in excess of $9,000 beginning on January 1, 2023 ... paid in a
  quarterly reporting period by one employer": a ceiling of $36,000 a year (four quarters of $9,000).
* **§ 904**: "No refund, however, shall be granted to the employer or employers of such employee of taxes paid by such
  employers on account of wages paid by them to the employee." Employee final liability includes the annual refund.
  Both 2025 and 2026 use the scheduled 2023-2027 ceiling; ordinary `fmEmployers` applies to both contribution sides.
  Country generator input: `asiapac/tools/specs/FM_social.py`. Source URLs, hashes and conditions: owners/FM/SOCIAL_REVIEW.md.

* Section603(10),(12),(15)(f) excludes family employment unless the Board determines it is covered.
  Adult fmFamilyEmployment and fmFamilyEmploymentBoardCovered attest the exact exception facts for all supplied
  annual wages; ordinary wages need no flag. Actual employer relationship, not family share ownership, controls.
  Conditions, original words and source versions: owners/FM/FAMILY_EMPLOYMENT_REVIEW.md.

* 53FSMC603(15) includes cash value of noncash remuneration. Existing employerHousingValue supplies annual rental
  value additional to cash wages;603(15)(d) exception uses fmHousingNonCashExcluded. Housing remains excluded from
  wage tax by54FSMC112(13)(c), PL21-250. Bothyear sources/conditions: owners/FM/HOUSING_REVIEW.md.
-/

namespace FmGlobal.Social
open TaxKernel TaxKernel.Global

def fam0 : Family :=
  { name := "2200 employer social contributions", covers := [.sscEmployer],
    run := fun _ g _ => if g.entity == .company then [] else
      let n := (g.household.int? "fmEmployers").getD 1
      ((g.household.adults.zipIdx.filter fun (a, k) => FmTax.ssRemuneration g.household k a > 0).map fun (a, k) =>
        charge .sscEmployer "FSM Social Security employer tax (7.5 %)" (FmTax.ssRemuneration g.household k a) (fun w => if FmTax.ssCovered g.household k then FmTax.ssAssessable n w else 0) (fun b => divR .down (750 * b) BP) (event := s!"adult {k + 1}") (level := .social) (bearer := .employer) (statute := "FSMC 53 § 902 (7), § 603 (10), (12), (15), including (a),(d),(f), § 904")) }

def families : List Family := [fam0]

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  (if true then ["the $9,000 ceiling applies per quarter and per employer: annual wages are taken as paid evenly across quarters and employers (fmEmployers, default 1); section 904 grants no employer refund"] else [])
  ++ (if true then ["adult fmFamilyEmployment states that all annual wages are section603(12) family employment; employee and employer contributions are excluded unless fmFamilyEmploymentBoardCovered states an affirmative Board determination; mixed family/ordinary wage streams need separate classification"] else [])
  ++ (if true then ["employerHousingValue is additional annual noncash rental value: excluded from wage tax but included in Social Security remuneration; fmHousingNonCashExcluded states section603(15)(d) nonbusiness/private-home domestic-service facts; gross/net retain cash-income convention and do not add noncash housing as a cash benefit"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (fam0.run [] { id := "t", household := { id := "t", adults := [{ wages := 20000 }] } } []).map (·.due) == [1500]
#guard (fam0.run [] { id := "t", household := { id := "t", adults := [{ wages := 50000 }] } } []).map (·.due) == [2700]

end FmGlobal.Social
