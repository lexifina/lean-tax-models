import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

namespace MkGlobal.EmployerBenefits
open Lean TaxKernel TaxKernel.Global

private def stated (adult : Json) (key : String) : Bool :=
  match propVal adult key with
  | none => false
  | some (.num amount) => amount.mantissa != 0
  | some _ => true

private def notes (g : CanonGlobal) : List String :=
  if g.entity != .household || !([2025, 2026].contains g.year) then [] else
    let adults := (TaxKernel.K.«adults».arr g.household.raw).toList
    adults.zipIdx.flatMap fun (adult, index) =>
      let person := s!"MK employer benefits, adult {index + 1}: "
      (if stated adult "employerHousingValue" then
        [person ++ "housing not separately computed; PIT Act arts. 15(1)(2-а), 16(1)(2-а) distinguish comparable local rent from rent paid by the employer"] else []) ++
      (if stated adult "companyCarListPrice" then
        [person ++ "vehicle not separately computed; list price does not establish the monthly value under PIT Act arts. 15(1)(2-б), 16(1)(2-б–2-в)"] else []) ++
      (if stated adult "employeeShareBenefit" then
        [person ++ "equity benefit not separately computed; PIT Act arts. 15(1)(2-в), 16(1)(2-г) use acquisition-day market value less the employee's price"] else [])

def dated (model : DatedModel) : DatedModel :=
  let wrap := fun (yearModel : GlobalModel) =>
    { yearModel with unsupported := fun args g => yearModel.unsupported args g ++ notes g }
  { model with base := wrap model.base, years := model.years.map wrap }

end MkGlobal.EmployerBenefits
