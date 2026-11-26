import TaxKernel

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

def employeeCapacity (year : Nat) (household : Json) (adult : Nat)
    (employeeCents ordinaryCapCents : Int) : Int :=
  if year != 2025 && year != 2026 then employeeCents else
  let employer := intField ((arrField household "adults").toList.getD adult Json.null) "employerPensionContribution"
  if employer <= 0 then employeeCents else
  min (pos employeeCents) (pos (ordinaryCapCents - 100 * employer))

def notes (year : Nat) (household : Json) : List String :=
  if (year == 2025 || year == 2026) && intField household "pensionContributions" > 0 &&
      (arrField household "adults").any (fun a => intField a "employerPensionContribution" > 0) then
    ["Supplementary pension deduction: ordinary qualified employee and employer contributions share each adult's art8(4) ceiling. Household employee contributions retain the equal-allocation contract convention; employer contributions belong to the stated adult. Dependent-person allocations, first-employment additional capacity and art105 fund accruals are not represented. Employer excess-income treatment remains in the existing concept layer."]
  else []

end ITTax.PensionCoord
