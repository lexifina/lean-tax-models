import CoGlobal.Social
import CoGlobal.FamilyIds
import CoGlobal.ChargeIds

/-!
# CO 2026: employer pension and health contributions (2200), builder 5, errata reviewer L2 co 19

* Ley 100 de 1993 arts. 18, 20 (employer 12 %, base 1-25 SMMLV), art. 204 (8.5 %), ET art. 114-1 (exoneration below
  10 SMMLV): no 2025-26 amendment note in the DIAN compilation served 2026-11 (research co 19, A).
* SMMLV 2026 = $1.750.905: Decreto 1469 de 2025 art. 1 (D.O. 53.350, 29.12.2025; normograma Colpensiones): "Fijar a
  partir del primero (1o) de enero de 2026 como Salario Mínimo Legal Mensual, la suma de UN MILLÓN SETECIENTOS
  CINCUENTA MIL NOVECIENTOS CINCO PESOS ($1.750.905)". Suspended by the Consejo de Estado on 12.2.2026, the same amount
  was fixed transitorily by Decreto 0159 de 2026 and the suspension was later lifted (secondary reports): the amount is
  the same all year.
* ARL (risk class I, Decreto 1772/1994 art. 13 = Decreto 1072 de 2015 art. 2.2.4.3.5): table unmodified in the Funcion
  Publica compilation captured 23.10.2026 (reviewer R2 co 20, A): class I valor inicial 0.522 % on the 2026 IBC (builder B2).
-/

namespace CoGlobal.Y2026.Social
open TaxKernel TaxKernel.Global AmerCommon CoGlobal CoGlobal.Social

/-- SMMLV 2026 (Decreto 1469 de 2025 art. 1). -/
def smmlv26 : Int := 1750905

def ibc26 (w : Int) : Int := if w ≤ 0 then 0 else max smmlv26 (min (pos w / 12) (25 * smmlv26))
def pensionEmp26 (w : Int) : Int := divR .down (12 * 1200 * ibc26 w) 10000
def healthEmp26 (w : Int) : Int := if pos w / 12 ≥ 10 * smmlv26 then divR .down (850 * 12 * ibc26 w) 10000 else 0

/-- ARL 2026: class I valor inicial 0.522 % of the 2026 IBC, a year (Decreto 1072 de 2015 art. 2.2.4.3.5 unmodified; reviewer R2 co 20). -/
def arlEmp26 (w : Int) : Int := divR .down (12 * 522 * ibc26 w) 100000

def st26 : String := "; 2026: SMMLV $1.750.905 (Decreto 1469 de 2025 art. 1); Ley 100 and ET art. 114-1 unchanged (DIAN compilation 2026-11, errata reviewer L2 co 19, A)"

def sscF26 : Family := Family.withFamilyId (
  { name := sscF.name, covers := [.sscEmployer],
    run := fun _ g _ =>
      if g.entity == .company then
        [charge .sscEmployer "Pension and health (employer)" (chargeId := some CoGlobal.ChargeIds.PensionAndHealthEmployer) g.company.payroll id (fun _ => payrollAmount (fun w => pensionEmp26 w + healthEmp26 w + arlEmp26 w) g.company)
          (event := "payroll") (level := .social) (bearer := .entity) (statute := "Ley 100 arts. 18, 20, 204; ET art. 114-1; Decreto 1772/1994 art. 13 (ARL class I; 2026: Decreto 1072 de 2015 art. 2.2.4.3.5 unmodified, reviewer R2 co 20, A)" ++ st26)]
      else
        (g.household.adults.zipIdx.filter fun (a, index) => hasPayrollEvent g a index).flatMap fun (a, i) =>
          [charge .sscEmployer "Pension contribution (employer)" (chargeId := some CoGlobal.ChargeIds.PensionContributionEmployer) a.wages id pensionEmp26 (event := s!"adult {i + 1}") (level := .social)
             (bearer := .employer) (statute := "Ley 100 art. 20 (75 % of 16 %), art. 18 (1-25 SMMLV)" ++ st26),
           charge .sscEmployer "Health contribution (employer)" (chargeId := some CoGlobal.ChargeIds.HealthContributionEmployer) a.wages id healthEmp26 (event := s!"adult {i + 1}") (level := .social)
             (bearer := .employer) (statute := "Ley 100 art. 204 (8.5 %); ET art. 114-1 (exonerated below 10 SMMLV)" ++ st26),
           charge .sscEmployer "ARL premium (employer, class I)" (chargeId := some CoGlobal.ChargeIds.ARLPremiumEmployerClassI) a.wages id arlEmp26 (event := s!"adult {i + 1}") (level := .social)
             (bearer := .employer) (statute := "Decreto 1772 de 1994 art. 13 (Decreto 1072 de 2015 art. 2.2.4.3.5): class I valor inicial 0.522 %; 2026: table unmodified in the Funcion Publica compilation captured 23.10.2026 (reviewer R2 co 20, A)" ++ st26)] }) CoGlobal.FamilyIds.fam2200EmployerPensionAndHealthContribut

def unsupported (g : CanonGlobal) : List String :=
  when (g.household.adults.any (·.wages > 0) || g.entity == .company) "ARL at risk class I (0.522 %, valor inicial): the employer's risk class is not an input"
  ++ when (g.household.adults.any (·.wages > 0) || g.entity == .company) "employer read as an income-tax-declaring company (ET art. 114-1 exoneration below 10 SMMLV); pension total 16 % per Decreto 4982/2007 (not read)"

-- SMMLV floor: 1 000 000 a month -> base 1 SMMLV: 2026 2 521 303 (2025: 2 049 840)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard pensionEmp26 12000000 == 2521303
#guard pensionEmp 12000000 == 2049840
-- 25 SMMLV ceiling: 50 000 000 a month -> 43 772 625 in 2026 (2025: 35 587 500)
#guard pensionEmp26 600000000 == 63032580
#guard pensionEmp 600000000 == 51246000
-- 10 SMMLV health threshold: 15 000 000 a month is exonerated in 2026 (below 17 509 050), not in 2025
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard healthEmp26 180000000 == 0
#guard healthEmp 180000000 == 15300000
#guard healthEmp26 240000000 == 20400000
#guard smmlv26 == 1750905 && smmlv == 1423500

-- ARL class I 0.522 %: SMMLV floor (moves with the 2026 SMMLV), a middle wage (equal in both years), the 25 SMMLV ceiling
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard arlEmp26 12000000 == 109676
#guard arlEmp 12000000 == 89168
#guard arlEmp26 24000000 == 125280
#guard arlEmp 24000000 == 125280
#guard arlEmp26 600000000 == 2741917
#guard arlEmp 600000000 == 2229201

end CoGlobal.Y2026.Social
