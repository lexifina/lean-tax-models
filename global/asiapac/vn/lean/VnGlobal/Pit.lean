import VnTax.Legacy
import TaxKernel.Global

namespace VnGlobal
open TaxKernel TaxKernel.Global Lean

/-! 2025 fix (2026-11-22, found by the 2026 work, FIXES_2025.md vn). The 1.x model applies the family deductions printed in
PIT Law art. 19 (1) (9 / 3,6 million VND a month, Law 26/2012) unless `vnSelfDeductionMonthly` /
`vnDependantDeductionMonthly` are given. Art. 19 (1) lets the Standing Committee adjust them, and Nghị quyết
954/2020/UBTVQH14 (2.6.2020) art. 1 did: "Mức giảm trừ đối với đối tượng nộp thuế là 11 triệu đồng/tháng (132 triệu
đồng/năm)", "mỗi người phụ thuộc là 4,4 triệu đồng/tháng", applied from tax period 2020 (art. 2) and in force for 2025
(Law 109/2025 replaces them from tax period 2026). The vendored 1.x code is not edited: the 2025 global model gives the 1.x
the 954 amounts as its own override inputs when the line gives none, and replaces the 1.x note on the printed amounts.
HH1: the underlying 1.x program now defaults to the same 11 / 4.4 million amounts, confirmed by the
Ministry of Finance on 17 October 2025. Legacy and global modes therefore agree without explicit overrides. -/

/-- `j` with `k` set to `v` unless `k` is present. -/
def setIfAbsent (j : Json) (k : String) (v : Int) : Json :=
  match j.getObjVal? k with
  | .ok _ => j
  | .error _ => match j with
    | .obj _ => j.setObjVal! k (toJson v)
    | _ => Json.mkObj [(k, toJson v)]

/-- The canon with the Nghị quyết 954/2020/UBTVQH14 deductions as the 1.x override inputs (unless given). -/
def with954 (c : HouseholdLine) : HouseholdLine :=
  { c with raw := setIfAbsent (setIfAbsent c.raw "vnSelfDeductionMonthly" 11000000) "vnDependantDeductionMonthly" 4400000 }

/-- A final nonnegative applicable monthly UI ceiling. Household-specific facts
precede the global default. EmploymentLaw38/2013 arts58(1)-(2) in2025;
EmploymentLaw74/2025 art34(2) in2026. Wage-period and insurance eligibility
remain the ordinary full-year input assumptions; the supplied ceiling resolves
its workplace/pay-regime classification. -/
def explicitUiCapMonthly (g : CanonGlobal) : Option Int :=
  let valid := fun (x : Option Int) => x.bind (fun n => if n >= 0 then some n else none)
  match valid (g.household.int? "vnUiBaseCapMonthly") with
  | some cap => some cap
  | none => valid (g.raw.getObjValAs? Int "vnUiBaseCapMonthly").toOption

def note954 : String :=
  "family deductions: 11 / 4.4 million VND a month (Nghị quyết 954/2020/UBTVQH14, from tax period 2020) unless vnSelfDeductionMonthly / vnDependantDeductionMonthly are given"

/-- The 1.x note on the printed 9 / 3,6 million replaced by the 954 one. -/
def fixOut (o : Out) : Out :=
  { o with unsupported := o.unsupported.map fun u => if u.startsWith "family deductions: the Standing Committee" then note954 else u }

/-- The 1.x country with the 954 deductions (2025 fix). -/
def country25 : Country :=
  { VnTax.country with
    compute := fun c => fixOut (VnTax.country.compute (with954 c)),
    computeWith := fun args c => fixOut (VnTax.country.computeWith args (with954 c)) }

/-- The 1.x model with the 954 deductions (`ofCountry`; 2025 fix 2026-11-22). -/
def base : GlobalModel := GlobalModel.ofCountry country25

-- The underlying and global defaults agree; a dependant reduces tax; explicit overrides are kept.
def g954a : HouseholdLine := { id := "g", adults := [{ age := 40, wages := 240000000 }] }
def g954b : HouseholdLine := { id := "g", adults := [{ age := 40, wages := 240000000 }], children := [{ age := 5 }] }
def g954c : HouseholdLine := { g954b with raw := Json.mkObj [("vnSelfDeductionMonthly", toJson (9000000 : Int)), ("vnDependantDeductionMonthly", toJson (3600000 : Int))] }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (country25.compute g954a).incomeTax == (VnTax.country.compute g954a).incomeTax
#guard (country25.compute g954b).incomeTax == (VnTax.country.compute g954b).incomeTax
#guard (country25.compute g954b).incomeTax < (country25.compute g954a).incomeTax
#guard (country25.compute g954c).incomeTax == (VnTax.country.compute g954c).incomeTax
#guard (with954 g954a).int? "vnSelfDeductionMonthly" == some 11000000
#guard (with954 g954a).int? "vnDependantDeductionMonthly" == some 4400000
#guard (with954 g954c).int? "vnSelfDeductionMonthly" == some 9000000
#guard !(country25.compute g954a).unsupported.contains note954

/-- The 1.x income tax (income tax + surtaxes + local income tax) of a household: for stacking (`stackedTax`). -/
def pitOf (args : List String) (c : HouseholdLine) : Int := jsonIncomeTax (base.pit args c)

end VnGlobal
