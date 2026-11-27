import MhGlobal.Social
import TaxKernel.Global2.MultiYear

namespace MhGlobal.WageIncome
open Lean TaxKernel TaxKernel.Global

def recipient (line : Json) : Option Nat :=
  match line.getObjVal? "person" with
  | .error _ => some 0
  | .ok person => person.getNat?.toOption

def annual (foreignSource : Bool) (line : Json) : Bool := Id.run do
  let .ok fields := line.getObj? | return false
  if !fields.toList.all (fun (key, _) => ["kind", "amount", "person", "foreign", "withheld", "sourceCountry", "date", "id", "payer", "payerResident"].contains key) then return false
  if let .ok payer := line.getObjVal? "payer" then
    if payer != .null && !payer.getStr?.toOption.any payerKinds.contains then return false
  if let .ok resident := line.getObjVal? "payerResident" then
    if resident != .null && resident.getBool?.isOk == false then return false
  if let .ok foreign := line.getObjVal? "foreign" then
    if foreign.getBool?.toOption != some foreignSource then return false
  if let .ok withheld := line.getObjVal? "withheld" then
    let .ok collected := withheld.getInt? | return false
    if collected < 0 || collected > intField line "amount" then return false
  if let .ok country := line.getObjVal? "sourceCountry" then
    let .ok text := country.getStr? | return false
    let code := text.toUpper
    if foreignSource then
      if code == "MH" || code.length != 2 || !code.toList.all Char.isAlpha then return false
    else if code != "MH" then return false
  else if foreignSource then return false
  if let .ok date := line.getObjVal? "date" then
    if date.getStr?.toOption != some "" then return false
  return true

def wageLines (g : CanonGlobal) : List Json :=
  if g.entity != .household then [] else (arrField g.raw "incomes").toList.filter fun line =>
    strField line "kind" == "wages" && (line.getObjVal? "amount").isOk && (line.getObjVal? "amount" >>= Json.getInt?).toOption != some 0

def annualAmount (foreignSource : Bool) (lines : List Json) (g : CanonGlobal) (index : Nat) : Option Int := do
  let [line] := lines.filter (fun row => recipient row == some index) | none
  let amount ← (line.getObjVal? "amount" >>= Json.getInt?).toOption
  let worker ← g.household.adults[index]?
  let record ← (arrField g.household.raw "adults")[index]?
  if let .ok supplied := record.getObjVal? "wages" then
    if supplied.getInt?.toOption != some 0 then none else pure ()
  if amount <= 0 || worker.wages != 0 || !annual foreignSource line then none else some amount

def amountFor := annualAmount false

def fundAmount (g : CanonGlobal) (index : Nat) : Option Int := do
  if g.entity != .household || !(g.raw.getObjVal? "household").isOk then none else pure ()
  let record := adultJson g index
  let ledger ← (record.getObjVal? RetirementWages.key).toOption
  let quarters ← (HealthFund.quarterValues ledger).toOption
  if (strField record "nationality").toUpper != "MH" || HealthFund.casualPresent record then none else pure ()
  if let .ok national := record.getObjVal? "national" then
    if national.getBool?.toOption != some true then none else pure ()
  let lines := (arrField g.raw "incomes").toList.filter fun line =>
    strField line "kind" == "wages" && (line.getObjVal? "amount" >>= Json.getInt?).toOption != some 0
  if lines.any (fun line => !(recipient line).any (· < g.household.adults.length)) then none else pure ()
  let amount ← annualAmount true lines g index
  if sumInts quarters > amount then none else some amount

def view (g : CanonGlobal) : CanonGlobal := Id.run do
  let lines := wageLines g
  let records := arrField g.household.raw "adults"
  let tagged := records.any fun record => (record.getObjVal? RetirementWages.wageBasisKey).isOk
  if lines.isEmpty && !tagged then return g
  let people := g.household.adults.zipIdx.map fun (worker, index) =>
    (worker, amountFor lines g index, fundAmount g index)
  if !tagged && !people.any (fun (_, wages, fund) => wages.isSome || fund.isSome) then return g
  let adults := people.map fun (worker, wages, _) => { worker with wages := wages.getD worker.wages }
  let rawAdults := records.mapIdx fun index original => Id.run do
    let record := if tagged then
      match original with
      | .obj fields => Json.obj (fields.erase RetirementWages.wageBasisKey)
      | _ => original
      else original
    let some (_, wages, fund) := people[index]? | return record
    if let some amount := wages then return record.setObjVal! "wages" (toJson amount)
    if let some amount := fund then return record.setObjVal! RetirementWages.wageBasisKey (toJson amount)
    return record
  return { g with household := { g.household with adults, raw := g.household.raw.setObjVal! "adults" (.arr rawAdults) } }

def scope (g : CanonGlobal) : List String := Id.run do
  let lines := wageLines g
  let collected := lines.any fun line => intField line "withheld" > 0 && (recipient line >>= amountFor lines g).isSome
  let filing := lines.any fun line =>
    (strField line "payer" == "government" || (line.getObjVal? "payerResident" >>= Json.getBool?).toOption == some false) &&
    (recipient line >>= amountFor lines g).isSome
  return (lines.filterMap fun line =>
    if (recipient line >>= amountFor lines g).isSome then none else
    if (recipient line >>= fundAmount g).isSome then
      some "Retirement fund (§§103–104,129–130): the separately reported covered earnings of this employee are included in the retirement shares only. Wage tax, Health Fund coverage and foreign social insurance on this pay are not determined."
    else some "Wage income (§§102(h),103–104): this record does not establish a single ordinary domestic annual wage for an identified employee separate from other pay. Its wage tax and fund contributions are not computed; existing payroll remains assessed.").eraseDups ++
    (if collected then ["Wage tax (§§103–106): gross liability on the represented pay is included once. Reported withholding is not additional tax. Any balance payable, amount remitted, credit or refund is not computed."] else []) ++
    (if filing then ["Wage tax (§108): payer type or residence alone does not establish who must file, who withheld the tax, or whether an international agreement applies. No individual filing or payment balance is computed."] else [])

def wrap (model : GlobalModel) : GlobalModel :=
  { model with
    route := fun g => model.route (view g)
    families := model.families.map fun family =>
      if [Social.fam0.name, HealthFund.name].contains family.name then
        { family with run := fun args g prior => family.run args (view g) prior }
      else family
    unsupported := fun args g => model.unsupported args (view g) ++ scope g }

def dated (models : DatedModel) : DatedModel := { base := wrap models.base, years := models.years.map wrap }

end MhGlobal.WageIncome
