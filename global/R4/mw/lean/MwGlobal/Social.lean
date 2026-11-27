import R4Common
import MwTax.PensionBase

/-! # MW 2025: Social (P3-P7; generated from specs/pkgs/mw.json)

No family modelled: the notes list what is not modelled and why. -/

namespace MwGlobal
open TaxKernel TaxKernel.Global


def socialNotes (g : CanonGlobal) : List String :=
  (if g.entity == .household then MwTax.PensionBase.employmentScopeNotes g.household else []) ++
  (if g.entity == .household && (arrField g.household.raw "adults").any (fun adult => intField adult "terminationPayment" > 0) then
    ["Employment termination payment: the separately reported amount is not included in gross income, net income or taxes. Its tax treatment has not been assessed."] else []) ++
  (if g.entity == .household then g.incomes.zipIdx.filterMap (fun (receipt, index) =>
    if receipt.kind == .pension && receipt.amount != 0 then
      some s!"Personal income tax: pension receipt on incomes line {index + 1} is counted in gross income but not added to the adult pension used to calculate income tax. This item's tax treatment is unassessed; do not report the same receipt twice."
    else none) else []) ++
  (if g.companyOnly then [] else MwTax.FarmIncome.notes g.household) ++
  (if (g.entity == .company || g.household.adults.any (·.wages > 0) ||
      (arrField g.household.raw "adults").any (fun adult => intField adult "socialContributionAssessmentBase" > 0)) then ["2200 Employer social security contributions (public fund): not modelled (incomplete: The mandatory occupational scheme comprises the National Pension Fund and other registered funds. An employer's obligation to contribute does not identify the receiving fund or establish that the payment is general-government revenue.)"] else [])

end MwGlobal
