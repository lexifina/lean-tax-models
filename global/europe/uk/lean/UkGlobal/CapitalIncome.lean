import UkGlobal.Pit

/-!
# United Kingdom 2025-26: income tax on `incomes[]` records (dividend, interest, rent), stacked on the 1.x model

The 1.x household model taxes dividends, interest and rental income when they are given as household aggregates
(`household.dividends`, `household.interest`, `household.rentalIncome`).  When those same income items are supplied
as global `incomes[]` records (e.g. `{"kind": "dividend", "amount": 11104}`), `MF.lean` folds them into the
household aggregates but the resulting tax is booked under the `1.x model` statute tag, which the `capital_income`
family selector excludes.  This family re-books the incremental income tax on each `incomes[]` record as its own
named charge, stacked on the 1.x model (the technique is identical to `UkGlobal.Capital`).

Statutes (legislation.gov.uk at 2025-07-01, text in force for 2025-26):
* **ITA 2007 s. 19**: "Dividend income is charged to income tax under ... Chapter 3 of Part 4 of ITTOIA 2005."
* **ITA 2007 s. 18**: "Savings income is charged to income tax ..."
* **ITTOIA 2005 Part 3** (ss. 263-364): property income.
* **ITA 2007 s. 13**: the dividend ordinary rate (8.75%), upper rate (33.75%), additional rate (39.35%) and dividend
  allowance (£500 from 2024-25) determine the extra tax on dividend income above the allowance; the allowance and
  rates are those of the 1.x model (parameters of `UkTax.Params`, `UkTax.Params.p2025`).
-/

namespace UkGlobal.CapitalIncome
open TaxKernel TaxKernel.Global Lean

/-- The income tax increment of one `incomes[]` record of kind `dividend`, `interest`, or `rent`, stacked on the
1.x household model (identical technique to `UkGlobal.Capital.charges`). -/
def chargesOf (args : List String) (g : CanonGlobal) : List Charge :=
  if g.entity == .company || g.incomes.isEmpty then [] else
  let divs := isum ((g.incomes.filter (fun i => i.kind == .dividend)).map (·.amount))
  let ints := isum ((g.incomes.filter (fun i => i.kind == .interest)).map (·.amount))
  let rent := isum ((g.incomes.filter (fun i => i.kind == .rent)).map (·.amount))
  let mk (name statute : String) (add : HouseholdAdd) (base : Int) : Option Charge :=
    if base ≤ 0 then none
    else some (flatCharge .pit name (stackedTax (pitOf args) g.household add) (base := base)
                 (statute := statute))
  (mk "Income tax on dividend income (stacked on the 1.x model)"
      "ITA 2007 s. 19; ITTOIA 2005 Part 4 Ch. 3 (dividend income); rates and dividend allowance of the 1.x model"
      { dividends := divs } divs).toList ++
  (mk "Income tax on savings income (interest, stacked on the 1.x model)"
      "ITA 2007 s. 18; ITTOIA 2005 Part 4 Ch. 2 (savings income); rates and personal savings allowance of the 1.x model"
      { interest := ints } ints).toList ++
  (mk "Income tax on property income (stacked on the 1.x model)"
      "ITTOIA 2005 Part 3 (property income); rates of the 1.x model"
      { rentalIncome := rent } rent).toList

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "1100 capital income (incomes[] records, stacked on the 1.x model)", covers := [],
     run := fun args g _ => chargesOf args g }]

def absent : List Absent := []

def notes : List String := ["UK 1100: capital income (incomes[] dividend/interest/rent records, stacked on the 1.x model)"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String := []

end UkGlobal.CapitalIncome
