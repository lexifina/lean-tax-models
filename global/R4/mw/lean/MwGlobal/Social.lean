import R4Common
import MwTax.PensionBase

/-! # MW 2025: Social (P3-P7; generated from specs/pkgs/mw.json)

Pension Act No. 6 of 2023 (published 10 February 2023; gazette text as hosted by businessmalawi.com,
), s. 12 (1): "contributions relating to pensionable emoluments for an employee shall,
under the mandatory occupational pension scheme, be made in the following manner__ (a) a minimum of
ten per cent by the employer; and (b) a minimum of five per cent by the employee"; s. 2 "pensionable
emoluments" means "any guaranteed wages and other earnings, but does not include personal investment
income or capital gains or provision from an employer in the form of a house or a motor vehicle".
No ceiling or floor in the Act. The employee 5 % is modelled in MwTax.Basic (pensionActEmployee);
modelled here: employer minimum 10 % of pensionable emoluments (wages, no ceiling). -/

namespace MwGlobal
open TaxKernel TaxKernel.Global

def pensionEmployer : Family :=
  R4.payrollCapFamily .sscEmployer "Pension Act 2023 employer contribution (10 % of pensionable emoluments)" 1000 (-1)
    "Pension Act No. 6 of 2023 s. 12 (1) (a) (gazette text, businessmalawi.com): \"contributions relating to pensionable emoluments for an employee shall, under the mandatory occupational pension scheme, be made in the following manner__ (a) a minimum of ten per cent by the employer\"; s. 2: \"pensionable emoluments\" means \"any guaranteed wages and other earnings, but does not include personal investment income or capital gains or provision from an employer in the form of a house or a motor vehicle\"; no ceiling. In force: Pension Act No. 6 of 2023 (published 10 Feb 2023, effective from commencement). No amendment to s. 12 rate identified for 2025 or 2026."
    (level := .social)

def pensionEmployerT : CanonGlobal := { id := "c", entity := .company, household := { id := "c" }, company := { payroll := 10000000, employees := 1 } }
#guard ((pensionEmployer.run [] pensionEmployerT []).map (·.due)) == [1000000]

def socialNotes (g : CanonGlobal) : List String :=
  (if g.entity == .household then MwTax.PensionBase.employmentScopeNotes g.household else []) ++
  (if g.entity == .household && (arrField g.household.raw "adults").any (fun adult => intField adult "terminationPayment" > 0) then
    ["Employment termination payment: the separately reported amount is not included in gross income, net income or taxes. Its tax treatment has not been assessed."] else []) ++
  (if g.entity == .household then g.incomes.zipIdx.filterMap (fun (receipt, index) =>
    if receipt.kind == .pension && receipt.amount != 0 then
      some s!"Personal income tax: pension receipt on incomes line {index + 1} is counted in gross income but not added to the adult pension used to calculate income tax. This item's tax treatment is unassessed; do not report the same receipt twice."
    else none) else []) ++
  (if g.companyOnly then [] else MwTax.FarmIncome.notes g.household)

end MwGlobal
