import MkGlobal.F2Gains0
import TaxKernel.Keys
import TaxKernel.KeyRead
import MkGlobal.FamilyIds

namespace MkGlobal.Residence
open Lean TaxKernel TaxKernel.Global

def dateParts (record : Json) (key : String) : Except String (Nat × Nat × Nat) := do
  let text ← (record.getObjVal? key >>= Json.getStr?).mapError (fun _ => key ++ " is required")
  if (text.splitOn "-").map String.length != [4, 2, 2] then throw (key ++ " must be YYYY-MM-DD")
  let some (year, month, day) := ymd? text | throw (key ++ " is not a valid date")
  let leap := isLeapYear year
  let limit := (if month == 12 then daysInYear year else daysBeforeMonth leap (month + 1)) -
    daysBeforeMonth leap month
  if year == 0 || day > limit then throw (key ++ " is not a valid date")
  return (year, month, day)

private def normalize (year : Nat) (disposal : Disposal) (record : Json) :
    Except String Disposal := do
  if disposal.kind != .home then return disposal
  let some duration := TaxKernel.K.«livedMonthsBeforeSale».propVal record | return disposal
  let lived ← duration.getNat?.mapError (fun _ => "livedMonthsBeforeSale must be a nonnegative integer")
  match TaxKernel.K.«acquisitionMethod».readText record with
  | .absent | .text "purchase" => pure ()
  | _ => throw "only ordinary purchases are classified by this input"
  let hasCosts := (TaxKernel.K.«costs».propVal record).any fun value => value.getNat?.toOption != some 0
  if hasCosts || (TaxKernel.K.«actualInvestmentExpenses».propVal record).isSome then
    throw "expenses and elections are not classified by this input"
  let proceeds ← (record.getObjVal? TaxKernel.K.«proceeds».name >>= Json.getNat?).mapError (fun _ => "sale value is required")
  let cost ← (record.getObjVal? TaxKernel.K.«cost».name >>= Json.getNat?).mapError (fun _ => "acquisition value is required")
  if proceeds == 0 || cost == 0 then throw "both sale and acquisition values must be positive"
  let (acquiredYear, acquiredMonth, acquiredDay) ← dateParts record "acquired"
  let (soldYear, soldMonth, soldDay) ← dateParts record "date"
  if soldYear != year then throw "sale date must fall inside the rule year"
  if acquiredMonth == 2 && acquiredDay == 29 then throw "leap-day anniversary is not classified"
  let acquired := acquiredYear * 10000 + acquiredMonth * 100 + acquiredDay
  let sold := soldYear * 10000 + soldMonth * 100 + soldDay
  if sold < acquired then throw "sale date precedes acquisition"
  let completeMonths := soldYear * 12 + soldMonth - (acquiredYear * 12 + acquiredMonth) -
    (if soldDay < acquiredDay then 1 else 0)
  if lived > completeMonths then throw "residence duration exceeds the holding period"
  let heldMonths := if sold > acquired + 5 * 10000 then 5 * 12 + 1
    else if sold > acquired + 3 * 10000 then 3 * 12 + 1 else 3 * 12
  return { disposal with mainHome := decide (lived ≥ 12), heldMonths }

private def read (g : CanonGlobal) : List (Except String Disposal) :=
  let records := (TaxKernel.K.«disposals».arr g.raw).toList
  if g.entity != .household || g.disposals.length != records.length then [] else
    (g.disposals.zip records).map fun (disposal, record) => normalize g.year disposal record

private def wrap (model : GlobalModel) : GlobalModel :=
  { model with
    families := model.families.map fun family =>
      if (family.id != some MkGlobal.FamilyIds.fam1100AgentF2) then family else
      { family with run := fun args g previous =>
          let parsed := read g
          let adjusted := if parsed.isEmpty then g else
            { g with disposals := parsed.filterMap Except.toOption }
          family.run args adjusted previous },
    unsupported := fun args g => model.unsupported args g ++
      ((read g).zipIdx.filterMap fun (result, index) =>
        match result with
        | .ok _ => none
        | .error why => some s!"MK home disposal {index + 1}: {why}; tax not computed for this disposal") }

def dated (model : DatedModel) : DatedModel :=
  { model with base := wrap model.base, years := model.years.map wrap }

end MkGlobal.Residence
