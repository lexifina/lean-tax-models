import KhGlobal.Pit
import KhGlobal.FamilyIds

/-!
# Cambodia 2025: employer contributions to the National Social Security Fund (2200)
Occupational-risk and health contributions below retain their earlier secondary-source implementation.
Pension independently read: official MLVT SD32/2021 art.8 (equal 2% shares), SD144/2021 art.4 (floor/cap),
Prakas170/2022 cl.2 (commencement); source hashes, Khmer quotes and scope in owners/KH/LAW_NOTES.md.
Both years 2025/2026 fall in the first five-year stage. Other contributions previously sourced from:
PwC Worldwide Tax Summaries, Cambodia, Individual - Other taxes, last reviewed 8 September 2025 (an archived copy 2025-12-15, asiapac/kh/law/pwc_kh_indother_wb20251215.txt); Deloitte Cambodia Highlights 2025 (updated August 2025), 'Social security contributions' (asiapac/kh/law/deloitte_kh_2025.txt).
* Occupational risks 0.8 % of the average monthly wage (employer only).
* Health care 2.6 % (the employer has borne the whole 1.3 % + 1.3 % since 1 January 2018).
* Old-age pension, first five-year stage from October 2022 (so all of 2025): 4 % of the contributory wage, 2 % from the employer.
* Ceiling: Deloitte gives a contributory wage cap of KHR 1.2 million a month for the pension and gives monthly maxima of
  USD 7.80 (health) and USD 2.40 (occupational risks) for the other two, i.e. the same base of about USD 300: modelled as one base of KHR 1,200,000 a month
  (KHR 14,400,000 a year) for all three parts.
Pension now applies the statutory monthly minimum (KHR 400,000) and ceiling (KHR 1,200,000).
Not modelled: the size threshold of the occupational-risk
registration (eight employees, PwC), public-sector employees (separate guidance).
-/

namespace KhGlobal.Social
open TaxKernel TaxKernel.Global

/-- SD144/2021 art4: monthly ceiling «១ ២០០ ០០០(មួយលានពីរសែន)រៀល», twelve months. -/
def nssfCapAnnual : Int := 12 * 1200000

def fam0 : Family :=
  { name := "2200 employer social contributions", id := some KhGlobal.FamilyIds.fam2200EmployerSocialContributions, covers := [.sscEmployer],
    run := fun _ g _ => if g.entity == .company then [] else
      ((g.household.adults.zipIdx.filter fun (a, _) => a.wages > 0).map fun (a, k) =>
        charge .sscEmployer "NSSF occupational risks (employer 0.8 %)" a.wages (fun w => min (pos w) nssfCapAnnual) (fun b => divR .down (80 * b) BP) (event := s!"adult {k + 1}") (level := .social) (bearer := .employer) (statute := "NSSF occupational risk scheme (not read); PwC Worldwide Tax Summaries, Cambodia, Individual - Other taxes, last reviewed 8 September 2025 (an archived copy 2025-12-15, asiapac/kh/law/pwc_kh_indother_wb20251215.txt); Deloitte Cambodia Highlights 2025 (updated August 2025), 'Social security contributions' (asiapac/kh/law/deloitte_kh_2025.txt)"))
      ++ ((g.household.adults.zipIdx.filter fun (a, _) => a.wages > 0).map fun (a, k) =>
        charge .sscEmployer "NSSF health care (employer 2.6 %)" a.wages (fun w => min (pos w) nssfCapAnnual) (fun b => divR .down (260 * b) BP) (event := s!"adult {k + 1}") (level := .social) (bearer := .employer) (statute := "NSSF health care scheme (not read); PwC Worldwide Tax Summaries, Cambodia, Individual - Other taxes, last reviewed 8 September 2025 (an archived copy 2025-12-15, asiapac/kh/law/pwc_kh_indother_wb20251215.txt); Deloitte Cambodia Highlights 2025 (updated August 2025), 'Social security contributions' (asiapac/kh/law/deloitte_kh_2025.txt)"))
      ++ ((g.household.adults.zipIdx.filter fun (a, k) => a.wages > 0 && KhTax.nssfPensionCovered g.household k).map fun (a, k) =>
        charge .sscEmployer "NSSF old-age pension (employer 2 %, first stage)" a.wages KhTax.nssfPensionBase (fun b => perPeriod 12 (fun m => divR .down (200 * m) BP) b) (event := s!"adult {k + 1}") (level := .social) (bearer := .employer) (statute := "Official MLVT Sub-Decree 32 (4 March 2021) arts.2-3,5,8-9,33-34; Sub-Decree 144 (19 August 2021) art.4; Prakas 170 (5 July 2022) cl.2. Covered Labour Law employees, monthly 2% on KHR400000-1200000 base; both 2025/2026 in first five-year stage; owners/KH/LAW_NOTES.md has official URLs, hashes and Khmer quotations")) }

def families : List Family := [fam0]

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (_ : CanonGlobal) : List String := []

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (fam0.run [] { id := "t", household := { id := "t", adults := [{ age := 40, wages := 12000000 }] } } []).map (·.due) == [96000, 312000, 240000]
#guard (fam0.run [] { id := "t", household := { id := "t", adults := [{ age := 40, wages := 30000000 }] } } []).map (·.due) == [115200, 374400, 288000]

end KhGlobal.Social
