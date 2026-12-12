import TaxKernel
import TaxKernel.Keys
import TaxKernel.KeyRead

/-! Ordinary supplementary pension contribution capacity, 2025 and 2026.
D.Lgs.252/2005 art.8(4): "I contributi versati dal lavoratore e dal datore
di lavoro o committente ... per un importo non superiore ad euro 5.164,57";
"A decorrere dal periodo d'imposta 2026 ... innalzato a euro 5.300".
Official versions effective 1Jan2018-31Dec2025 and from1Jan2026:
https://www.normattiva.it/uri-res/N2Ls?urn:nir:stato:decreto.legislativo:2005-12-05;252~art8!vig=2025-07-01
https://www.normattiva.it/uri-res/N2Ls?urn:nir:stato:decreto.legislativo:2005-12-05;252~art8!vig=2026-07-01
The caller supplies its ordinary year ceiling in cents. Employer contributions
are already excluded from the input wage by the existing concept convention;
only the remaining capacity for the employee's contribution is computed here.
No wage, social contribution or employer excess charge is reconstructed.
Paragraphs5/6 dependent and first-employment additions, art105 fund accruals and
other special contributions need separate facts and remain outside this profile.
-/
namespace ITTax.PensionCoord
open TaxKernel Lean

/-- D.Lgs. 252/2005 art. 8(4); TUIR art. 51(1),(2)(h): ordinary employer contributions
above the shared payroll exclusion are employment income, not additional employee IVS pay. -/
def employerExcessCents (year : Nat) (contribution : Int) : Int :=
  if year == 2025 then pos (100 * contribution - 516457)
  else if year == 2026 then pos (100 * contribution - 530000) else 0

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard employerExcessCents 2025 103500 == 9833543
#guard employerExcessCents 2026 103500 == 9820000

def includedEmployerExcess (year : Nat) (household : Json) (index : Nat) : Int :=
  let adult := (TaxKernel.K.«adults».arr household).toList.getD index Json.null
  if TaxKernel.K.«itPayrollPensionInEmploymentBase».bool adult then
    employerExcessCents year (TaxKernel.K.«employerPensionContribution».int adult) else 0

def employeeCapacity (year : Nat) (household : Json) (adult : Nat)
    (employeeCents ordinaryCapCents : Int) : Int :=
  if year != 2025 && year != 2026 then employeeCents else
  let employer := intField ((TaxKernel.K.«adults».arr household).toList.getD adult Json.null) "employerPensionContribution"
  if employer <= 0 then employeeCents else
  min (pos employeeCents) (pos (ordinaryCapCents - 100 * employer))

def notes (year : Nat) (household : Json) : List String :=
  if (year == 2025 || year == 2026) && TaxKernel.K.«pensionContributions».int household > 0 &&
      (TaxKernel.K.«adults».arr household).any (fun a => TaxKernel.K.«employerPensionContribution».int a > 0) then
    ["Supplementary pension deduction: ordinary qualified employee and employer contributions share each adult's art8(4) ceiling. Household employee contributions retain the equal-allocation contract convention; employer contributions belong to the stated adult. Dependent-person allocations, first-employment additional capacity and art105 fund accruals are not represented. Employer excess-income treatment remains in the existing concept layer."]
  else []

end ITTax.PensionCoord
