import MhGlobal.Pit
import MhGlobal.HealthFund
import TaxKernel.Global2.Employer
import TaxKernel.Global2.MultiYear
import TaxKernel.Keys
import TaxKernel.KeyRead

namespace MhGlobal.RetirementWages
open Lean TaxKernel TaxKernel.Global

def key := "retirementFundQuarterlyEarnings"

def wageBasisKey := "_mhRoutedRetirementWageBasis"

def reportedPay (record : Json) (wages : Int) : Int :=
  if wages == 0 then intField record wageBasisKey else wages

def coveredPay (year : Nat) (original : Json) (wages : Int) : Except String Int := do
  let wages := reportedPay original wages
  let record := (HealthFund.casualProjection year original wages true).1
  let .ok quarters := record.getObjVal? key | return min (pos wages) (4 * MhTax.ssQuarterCap)
  let amounts ← ["q1", "q2", "q3", "q4"].mapM fun label => do
    let value ← (← quarters.getObjVal? label).getInt?
    if value < 0 then throw "negative retirement earnings" else pure value
  if sumInts amounts > wages then throw "quarterly retirement earnings exceed reported wages"
  return sumInts (amounts.map (min MhTax.ssQuarterCap))

def share (earnings : Int) := divR .down (MhTax.ssRate * earnings) BP

def employer (g : CanonGlobal) (worker : Adult) (index : Nat) : Option Charge := do
  let record := adultJson g index
  let wages := reportedPay record worker.wages
  if wages <= 0 then none else
    let base ← (coveredPay g.year record wages).toOption
    return charge .sscEmployer "MISSA employer contribution (8 %)" wages (fun _ => base) share
      (event := s!"adult {index + 1}") (level := .social) (bearer := .employer)
      (statute := "Social Security Act 1990 (49 MIRC Ch. 1) § 130 (d), § 103 (k)")

def employeeLine (model : GlobalModel) (args : List String) (household : HouseholdLine) : Json := Id.run do
  let corrected := if household.str? "mhSSCap" == some "none" then
    { household with raw := household.raw.setObjVal! TaxKernel.K.«mhSSCap».name (.str "quarter") } else household
  let previous := model.pit args corrected
  let records := TaxKernel.K.«adults».arr household.raw
  if !records.any (fun record => (record.getObjVal? key).isOk || HealthFund.casualPresent record) then return previous
  let result := sumInts (household.adults.zipIdx.map fun (worker, index) =>
    share ((coveredPay ((some model.year).getD 0) (records[index]?.getD Json.null) worker.wages).toOption.getD 0))
  if !(previous.getObjVal? TaxKernel.K.«employeeSocial».name).isOk || result == TaxKernel.K.«employeeSocial».int previous then return previous
  let detail := (previous.getObjValD TaxKernel.K.«detail».name).setObjVal! TaxKernel.K.«socialSecurityEmployee».name (toJson result)
  return (previous.setObjVal! TaxKernel.K.«employeeSocial».name (toJson result)).setObjVal! TaxKernel.K.«detail».name detail

def notes (g : CanonGlobal) : List String := if g.entity != .household then [] else
  g.household.adults.zipIdx.filterMap fun (worker, index) => Id.run do
    let record := adultJson g index
    if !(record.getObjVal? key).isOk then return none
    if (coveredPay g.year record worker.wages).isOk then
      return some s!"Retirement fund, adult {index + 1}: the four quarters refer only to retirement-eligible wages. This record does not establish monthly wage-tax timing or quarterly Health Fund earnings."
    return some s!"Retirement fund, adult {index + 1}: four nonnegative quarterly eligible wage amounts within the reported wages are required; neither retirement share for this worker is computed."

def wrap (model : GlobalModel) : GlobalModel :=
  { model with pit := employeeLine model, unsupported := fun args g => model.unsupported args g ++ notes g ++ HealthFund.casualScope g }

def dated (models : DatedModel) : DatedModel := { base := wrap models.base, years := models.years.map wrap }

end MhGlobal.RetirementWages
