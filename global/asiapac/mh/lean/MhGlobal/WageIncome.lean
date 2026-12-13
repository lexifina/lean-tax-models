import MhGlobal.Social
import TaxKernel.Global2.MultiYear
import TaxKernel.Keys
import TaxKernel.KeyRead

namespace MhGlobal.WageIncome
open Lean TaxKernel TaxKernel.Global

def recipient (line : Json) : Option Nat :=
  match line.getObjVal? TaxKernel.K.«person».name with
  | .error _ => some 0
  | .ok person => person.getNat?.toOption

def annual (foreignSource : Bool) (line : Json) : Bool := Id.run do
  let .ok fields := line.getObj? | return false
  if !fields.toList.all (fun (key, _) => ["kind", "amount", "person", "foreign", "withheld", "sourceCountry", "date", "id", "payer", "payerResident"].contains key) then return false
  if let .ok payer := line.getObjVal? TaxKernel.K.«payer».name then
    if payer != .null && !payer.getStr?.toOption.any payerKinds.contains then return false
  if let .ok resident := line.getObjVal? TaxKernel.K.«payerResident».name then
    if resident != .null && resident.getBool?.isOk == false then return false
  if let .ok foreign := line.getObjVal? TaxKernel.K.«foreign».name then
    if foreign.getBool?.toOption != some foreignSource then return false
  if let .ok withheld := line.getObjVal? TaxKernel.K.«withheld».name then
    let .ok collected := withheld.getInt? | return false
    if collected < 0 || collected > TaxKernel.K.«amount».int line then return false
  if let .ok country := line.getObjVal? TaxKernel.K.«sourceCountry».name then
    let .ok text := country.getStr? | return false
    let code := text.toUpper
    if foreignSource then
      if code == "MH" || code.length != 2 || !code.toList.all Char.isAlpha then return false
    else if code != "MH" then return false
  else if foreignSource then return false
  if let .ok date := line.getObjVal? TaxKernel.K.«date».name then
    if date.getStr?.toOption != some "" then return false
  return true

def wageLines (g : CanonGlobal) : List Json :=
  if g.entity != .household then [] else (TaxKernel.K.«incomes».arr g.raw).toList.filter fun line =>
    TaxKernel.K.«kind».str line == "wages" && (line.getObjVal? TaxKernel.K.«amount».name).isOk && (line.getObjVal? TaxKernel.K.«amount».name >>= Json.getInt?).toOption != some 0

def annualAmount (foreignSource : Bool) (lines : List Json) (g : CanonGlobal) (index : Nat) : Option Int := do
  let [line] := lines.filter (fun row => recipient row == some index) | none
  let amount ← (line.getObjVal? TaxKernel.K.«amount».name >>= Json.getInt?).toOption
  let worker ← g.household.adults[index]?
  let record ← (TaxKernel.K.«adults».arr g.household.raw)[index]?
  if let .ok supplied := record.getObjVal? TaxKernel.K.«wages».name then
    if supplied.getInt?.toOption != some 0 then none else pure ()
  if amount <= 0 || worker.wages != 0 || !annual foreignSource line then none else some amount

def amountFor := annualAmount false

def fundAmount (g : CanonGlobal) (index : Nat) : Option Int := do
  if g.entity != .household || !(g.raw.getObjVal? TaxKernel.K.«household».name).isOk then none else pure ()
  let record := adultJson g index
  let ledger ← (record.getObjVal? RetirementWages.key).toOption
  let quarters ← (HealthFund.quarterValues ledger).toOption
  if (TaxKernel.K.«nationality».str record).toUpper != "MH" || HealthFund.casualPresent record then none else pure ()
  if let .ok national := record.getObjVal? TaxKernel.K.«national».name then
    if national.getBool?.toOption != some true then none else pure ()
  let lines := (TaxKernel.K.«incomes».arr g.raw).toList.filter fun line =>
    TaxKernel.K.«kind».str line == "wages" && (line.getObjVal? TaxKernel.K.«amount».name >>= Json.getInt?).toOption != some 0
  if lines.any (fun line => !(recipient line).any (· < g.household.adults.length)) then none else pure ()
  let amount ← annualAmount true lines g index
  if sumInts quarters > amount then none else some amount

def view (g : CanonGlobal) : CanonGlobal := Id.run do
  let lines := wageLines g
  let records := TaxKernel.K.«adults».arr g.household.raw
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
    if let some amount := wages then return record.setObjVal! TaxKernel.K.«wages».name (toJson amount)
    if let some amount := fund then return record.setObjVal! RetirementWages.wageBasisKey (toJson amount)
    return record
  return { g with household := { g.household with adults, raw := g.household.raw.setObjVal! TaxKernel.K.«adults».name (.arr rawAdults) } }

def scope (g : CanonGlobal) : List String := Id.run do
  let lines := wageLines g
  let collected := lines.any fun line => TaxKernel.K.«withheld».int line > 0 && (recipient line >>= amountFor lines g).isSome
  let filing := lines.any fun line =>
    (TaxKernel.K.«payer».str line == "government" || (line.getObjVal? TaxKernel.K.«payerResident».name >>= Json.getBool?).toOption == some false) &&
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
      if family.isFamily Social.fam0 || family.isFamily HealthFund.family25 then
        { family with run := fun args g prior => family.run args (view g) prior }
      else family
    unsupported := fun args g => model.unsupported args (view g) ++ scope g }

def dated (models : DatedModel) : DatedModel := { base := wrap models.base, years := models.years.map wrap }

end MhGlobal.WageIncome
