import MhGlobal.WageStatus
import TaxKernel.Global2.Employer
import TaxKernel.Keys
import TaxKernel.KeyRead

namespace MhGlobal.Housing
open Lean TaxKernel TaxKernel.Global

def wageChange (record : Json) (worker : Adult) : Except String Int := do
  let hasValue := (record.getObjVal? TaxKernel.K.«employerHousingValue».name).isOk
  let overlap := record.getObjVal? TaxKernel.K.«housingInReportedWages».name
  if !hasValue && !overlap.isOk then return 0
  let counted ← match overlap with
    | .error _ => pure 0
    | .ok value => value.getInt?
  if !hasValue && counted == 0 then return 0
  let rent ← (← record.getObjVal? TaxKernel.K.«employerHousingValue».name).getInt?
  if rent < 0 || counted < 0 || counted > rent || counted > max 0 worker.wages || (rent > 0 && worker.wages < 0) then
    throw "nonnegative annual rental value and a consistent housing amount already counted in wages are required"
  if rent == 0 then return 0
  let excluded ← match record.getObjVal? TaxKernel.K.«mhHousingSeparatelyExempt».name with
    | .error _ => pure false
    | .ok value => value.getBool?
  if excluded then return -counted
  return max 0 (rent - 9000) - counted

def wageLine (model : GlobalModel) (args : List String) (household : HouseholdLine) : Json := Id.run do
  let prior := model.pit args household
  let common := (household.bool? "mhUSContractor").getD false
  let later := model.year == 2026
  let workers := household.adults.zip (TaxKernel.K.«adults».arr household.raw).toList
  let changes := workers.foldl (fun (acc : Int × Int) (worker, record) =>
    let change := (wageChange record worker).toOption.getD 0
    if change == 0 then acc else
      let status := (WageStatus.personalStatus record).getD common
      let wageTax := fun person => WageStatus.taxFor later household person status
      (acc.1 + change, acc.2 + wageTax { worker with wages := max 0 worker.wages + change } - wageTax worker)) (0, 0)
  if changes == (0, 0) || !(prior.getObjVal? TaxKernel.K.«incomeTax».name).isOk then return prior
  let detail := prior.getObjValD TaxKernel.K.«detail».name
  let detail := (detail.setObjVal! TaxKernel.K.«taxableIncome».name (toJson (TaxKernel.K.«taxableIncome».int detail + changes.1))).setObjVal! TaxKernel.K.«furnishedHousing».name
    (.str "48 MIRC ch. 1 §§102(h), 103: except for independently exempt pay, only the excess of each employee's annual furnished home rental value over $9,000 is wages; amounts already in reported pay counted only once.")
  return (prior.setObjVal! TaxKernel.K.«incomeTax».name (toJson (TaxKernel.K.«incomeTax».int prior + changes.2))).setObjVal! TaxKernel.K.«detail».name detail

def notes (g : CanonGlobal) := if g.entity != .household then [] else
  g.household.adults.zipIdx.filterMap fun (worker, index) => Id.run do
    let record := adultJson g index
    match wageChange record worker with
    | .error _ => return some s!"Housing, adult {index + 1}: rental value, overlap, pay or separate exemption status is missing, invalid or inconsistent. Wage-tax adjustment not computed."
    | .ok _ =>
      if TaxKernel.K.«employerHousingValue».int record <= 0 then return none
      return some s!"Housing, adult {index + 1}: wage tax uses the annual furnished-home valuation. Retirement and Health Fund amounts continue to use reported contribution earnings; any separate housing adjustment requires the fund-specific quarterly payroll and is not computed."

def wrap (model : GlobalModel) : GlobalModel :=
  { model with pit := wageLine model, unsupported := fun args g => model.unsupported args g ++ notes g }

def dated (models : DatedModel) : DatedModel := { base := wrap models.base, years := models.years.map wrap }

end MhGlobal.Housing
