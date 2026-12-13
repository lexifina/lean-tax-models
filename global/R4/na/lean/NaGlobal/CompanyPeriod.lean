import NaGlobal.Corporate
import TaxKernel.Keys
import NaGlobal.FamilyIds

namespace NaGlobal.CompanyPeriod
open Lean TaxKernel TaxKernel.Global

def periodDate (record : Json) (key : String) : Except String (Nat × Nat × Nat) := do
  let date := strField record key
  if (date.splitOn "-").map String.length != [4, 2, 2] then throw "start and end of the actual company assessment period must be ISO dates"
  let some result := isoYmd? date | throw "invalid calendar date in the company assessment period"
  return result

def transitional (input : CanonGlobal) : Except String Bool := do
  if input.entity != .company || (NaGlobal.citSec.outsideOf input).isSome then return false
  let record := input.raw.getObjValD TaxKernel.K.«company».name
  if !(record.getObjVal? TaxKernel.K.«assessmentPeriodStart».name).isOk && !(record.getObjVal? TaxKernel.K.«assessmentPeriodEnd».name).isOk then return false
  if (NaGlobal.citSec.pick input).isNone then return false
  if NaGlobal.citSec.pickId input != some NaGlobal.citGeneralId then return false
  let (firstYear, firstMonth, firstDay) ← periodDate record "assessmentPeriodStart"
  let (lastYear, lastMonth, lastDay) ← periodDate record "assessmentPeriodEnd"
  if dayOrd firstYear firstMonth firstDay > dayOrd lastYear lastMonth lastDay then throw "company assessment period ends before it starts"
  if lastYear != input.year then throw "company assessment period does not end in the selected reporting year"
  if firstYear < 2024 then throw "company assessment period begins before the verified rate schedule"
  return firstYear == 2024

def family (original : Family) : Family :=
  if (original.id != some NaGlobal.FamilyIds.fam1200NormalTaxOnCompanies) then original else
  { original with run := fun args input previous => Id.run do
      let lines := original.run args input previous
      let general := fun (line : Charge) => line.oecd == .cit && line.bearer == .entity && line.tax == NaGlobal.citR.name && line.isId NaGlobal.citGeneralId
      match transitional input with
      | .ok false => return lines
      | .error _ => return lines.filter fun line => !(general line)
      | .ok true => return lines.map fun line =>
          if !(general line) then line else
          let gross := (Schedule.flat 3100).tax NaGlobal.citR.round line.relieved
          let citation := "ITA Schedule 4 para. 3(1)(a)(i); Act 4 of 2024 ss. 6(b), 7(b): 31 cents per N$ of taxable income from a source other than mining for the company assessment period commencing in 2024"
          { line with gross := gross, due := pos (gross - line.credit), statute := line.statute.replace NaGlobal.citSec.statute citation } }

def notes (input : CanonGlobal) : List String :=
  match transitional input with
  | .error reason => ["1200 Normal tax on companies: " ++ reason ++ "; normal tax on non-mining income not computed (ITA ss. 1, 56(13), Schedule 4 para. 3(1)(a); Act 4/2024 ss. 6(b), 7(b))"]
  | .ok _ => []

end NaGlobal.CompanyPeriod
