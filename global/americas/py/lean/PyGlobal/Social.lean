import PyGlobal.Pit
import TaxKernel.WellFormed

/-!
# Paraguay: ordinary employer contributions, national2025/2026

Fixed primary provisions read for both years.
Ley98/1992 art2/replacedDL1860/1950 art17(b): "La cuota mensual de los empleadores,
será del14% (catorce por ciento) calculado sobre los salarios de sus trabajadores".
Held official BACN HTML SHA25679d04aaa57c9bbd129c989f69da2b16b7566733a91d83165453ed5cec6a43767.
Ley7446/2024 (30December2024), art7/new17(bis): "El aporte adicional del empleador
del2,5% (dos coma cinco por ciento)". Art9 changes allocation of the same levy, not its total.
Art12: "a partir del día siguiente de su publicación en la Gaceta Oficial".
Official Gazette269,30December2024, effective31December2024:
https://www.csj.gov.py/cache/lederes/G-269-3012024-L-7446.pdf
SHA2560fe8e9bea32f05a077a900002ab5de40709167014df46923bea5b0943b774781.
Ordinary total14%+2.5%=16.5%, bothyears. Full Ley98 official URL and source conditions:
owners/PY/EMPLOYER_REVIEW.md and SOCIAL_CITES_REVIEW.md.
Existing wage/payroll and whole-guarani rounding conventions remain. Aguinaldo split,
monthly minimum bases, months, special schemes and budget allocation are not computed here.
-/

namespace PyGlobal.Social
open TaxKernel TaxKernel.Global AmerCommon PyGlobal

def ips : Contribution := { name := "IPS aporte patronal", sched := Schedule.flat 1650 }

-- provenance: property (well-formedness of the parameter record)
theorem ips_valid : TaxKernel.Contribution.wf ips = true := by decide
def fam1 : Family := employerFamily "2200 IPS employer contribution" [ips] "Ley98/1992 art2/replacedDL1860art17(b): employer14%; Ley7446/2024 arts7,9,12/new17(bis): additional2.5%; total16.5%, national ordinary private-sector insured wages, fixed2025/2026." (inBp := 10000) (oecd := .sscEmployer) (level := .social)

def families : List Family := [fam1]

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  when (g.household.adults.any (·.wages > 0) || g.entity == .company) "Ordinary employer contributions16.5%: Ley98/1992 art2/replacedDL1860art17(b),14%, plus Ley7446/2024 arts7,9,12/new17(bis),2.5%; primary provisions read for2025/2026. Aguinaldo split, monthly minimum contribution base and special schemes are not modelled; internal budget allocation does not change the total levy."

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ips.amount 1000000 == 165000

section O5BPins
private def o5bT (s : String) : CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => match parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default
-- provenance: statute (Ley 98/1992 art. 2 b) employer 14 % + Ley 7446/2024 additional 2,5 % on the whole wage:
-- 12 345 600 x 16,5 % = 2 037 024 exactly)
#guard (fam1.run [] (o5bT "{\"id\":\"h\",\"year\":2026,\"household\":{\"id\":\"h\",\"adults\":[{\"age\":40,\"wages\":12345600}]}}") []).map (·.due) == [2037024]
end O5BPins
end PyGlobal.Social
