import MhGlobal.G2Vat2
import TaxKernel.Keys
import TaxKernel.KeyRead

namespace MhGlobal.Y2026.OccupancyVat
open Lean TaxKernel TaxKernel.Global

inductive Treatment where
  | keep | standard | exempt | incomplete (reason : String)

def months (facts : Json) (key : String) : Option Int := do
  let value ← (facts.getObjVal? key).toOption
  let number ← value.getInt?.toOption
  if number < 0 then none else some number

def treatment (good : Good) (line : Json) (exported : Bool := false) : Treatment := Id.run do
  let category := TaxKernel.K.«supplyCategory».str line
  let sub := TaxKernel.K.«sub».str line
  let residential := category == "residentialLease" || sub == "residentialLease"
  let commercial := category == "commercialLease" || sub == "commercialLease"
  let hotel := good == .hotels || sub == "tenantAccommodation"
  let bare := sub == "unimprovedLand"
  if !residential && !commercial && !hotel && !bare && good != .rent && category != "accommodation" then return .keep
  let raw := line.getObjVal? TaxKernel.K.«premisesOccupancy».name
  let facts := raw.toOption.getD (Json.mkObj [])
  if !facts.getObj?.isOk then return .incomplete "rental occupancy facts are malformed"
  if exported || TaxKernel.K.«export».bool line || ((facts.getObjVal? TaxKernel.K.«situs».name).isOk && (TaxKernel.K.«situs».str facts).toUpper != "MH") then
    return .incomplete "the place of supply or a claimed cross-border treatment requires separate facts"
  if ![Good.rent, .hotels, .other].contains good || (residential && commercial) ||
      ((residential || commercial) && hotel) || (bare && (hotel || residential)) ||
      !(category.isEmpty || ["residentialLease", "commercialLease", "accommodation"].contains category) ||
      (category == "accommodation" && (residential || commercial || bare)) then
    return .incomplete "residential, commercial and hotel classifications conflict"
  if bare then return .exempt
  if residential then
    let some duration := months facts "leaseMonths" | return .incomplete "the term of the residential lease is missing or invalid"
    if duration == 0 then return .incomplete "an exact positive lease term in months is required"
    if duration < 2 then return .standard
    if duration <= 600 then return .exempt
    match jsonBool? facts "newResidential" with
    | some true => return .standard
    | some false => return .exempt
    | none => return .incomplete "a residential lease over 50 years requires the new-premises classification"
  if commercial then return .standard
  if !hotel then return .incomplete "the type of rental or premises is not identified"
  if sub != "tenantAccommodation" && !["individualResides", "tenantTerms", "continuousMonths"].any
      (fun key => (facts.getObjVal? key).isOk) then return .keep
  let individual := jsonBool? facts "individualResides"
  let tenant := jsonBool? facts "tenantTerms"
  if individual == some false || tenant == some false then return .standard
  let some duration := months facts "continuousMonths" | return .incomplete "continuous residence, not booking length, is required for the hotel tenancy"
  if duration < 2 then return .standard
  if individual == some true && tenant == some true then return .exempt
  return .incomplete "the individual occupant and landlord-and-tenant terms are not established"

def outputGood (original : Good) : Treatment → Good
  | .keep => original
  | .standard => .other
  | .exempt | .incomplete _ => .insurance

def unresolved : Treatment → Bool
  | .incomplete _ => true
  | _ => false

def classified (g : CanonGlobal) : CanonGlobal := Id.run do
  let basket := g.consumption.zipWith (fun spend line =>
    { spend with good := outputGood spend.good (treatment spend.good line) }) (TaxKernel.K.«consumption».arr g.raw).toList
  let company := g.raw.getObjValD TaxKernel.K.«company».name
  let pairs := g.company.sales.zip (TaxKernel.K.«sales».arr company).toList
  let uncertain := pairs.any fun (item, line) => item.net != 0 && unresolved (treatment item.good line item.exported)
  let sales := pairs.map fun (item, line) =>
    let result := treatment item.good line item.exported
    { item with good := outputGood item.good result, exported := item.exported && !unresolved result }
  let inputs := if uncertain then [] else g.company.inputs.zipWith (fun item line =>
    match treatment item.good line with
    | .keep => item
    | _ => { item with good := .insurance }) (TaxKernel.K.«inputs».arr company).toList
  return { g with consumption := basket, company := { g.company with sales, inputs } }

def active (year : Nat) (date : String) := (dayOfYear? year date).all (fun day => G2Vat2.dv26.periodAt year day != 0)

def changed : Treatment → Bool
  | .keep => false
  | _ => true

def scopeNotes (g : CanonGlobal) (prior : List String) : List String :=
  let date := (g.str? "date").getD ""
  let basket := (g.consumption.zip (TaxKernel.K.«consumption».arr g.raw).toList).any fun (item, line) =>
    active g.year (TaxKernel.K.«date».str line date) && changed (treatment item.good line)
  let company := g.raw.getObjValD TaxKernel.K.«company».name
  let supplies := active g.year date && (g.company.sales.zip (TaxKernel.K.«sales».arr company).toList).any fun (item, line) =>
    changed (treatment item.good line item.exported)
  prior.map fun note =>
    if basket && note.startsWith "5111 Consumption tax (12 %): every basket line" then
      "Consumption tax, premises basket (§§7,910,959): only taxable lines include tax. The rate starts October 1, 2026; undated purchases use the existing share-of-year estimate. An unclassified line is not an exemption determination."
    else if supplies && note.startsWith "5111 Consumption tax (12 %): supplies are taxed" then
      "Consumption tax, premises sales (§§7,910,912–914,930): taxable, exempt and unresolved supplies are distinct. Turnover remains an annual registration proxy; without a date the existing year-end period is used."
    else note

def notes (g : CanonGlobal) : List String := Id.run do
  let date := (g.str? "date").getD ""
  let basket := (g.consumption.zip (TaxKernel.K.«consumption».arr g.raw).toList).zipIdx.filterMap fun ((item, line), index) => do
    if !active g.year (TaxKernel.K.«date».str line date) || item.amount == 0 then none else
      let .incomplete reason := treatment item.good line | none
      return s!"Consumption tax, rental purchase {index + 1} (§910, Second Schedule): {reason}; tax on this line is not computed."
  if g.entity != .company || !active g.year date || g.company.sales.isEmpty ||
      (g.company.turnover < 300000 && !TaxKernel.K.«consumptionTaxRegistered».bool (g.raw.getObjValD TaxKernel.K.«company».name)) then return basket
  let company := g.raw.getObjValD TaxKernel.K.«company».name
  let sales := (g.company.sales.zip (TaxKernel.K.«sales».arr company).toList).zipIdx.filterMap fun ((item, line), index) => do
    let .incomplete reason := treatment item.good line item.exported | none
    if item.net == 0 then none else return s!"Consumption tax, rental sale {index + 1} (§910, Second Schedule): {reason}; output tax on this sale is not computed."
  if !sales.isEmpty && g.company.inputs.any (fun item => item.net != 0) then
    return basket ++ sales ++ ["Consumption tax (§§930–931): the rental output mix is unresolved; input credit is not computed rather than assuming an allocation."]
  let inputs := (g.company.inputs.zip (TaxKernel.K.«inputs».arr company).toList).zipIdx.filterMap fun ((item, line), index) => Id.run do
    if item.net == 0 then return none
    match treatment item.good line with
    | .standard | .incomplete _ => return some s!"Consumption tax, rental input {index + 1} (§§930–931): credit is not computed without a determined taxable acquisition, tax paid, creditable use and supporting documentation."
    | _ => return none
  return basket ++ sales ++ inputs

end MhGlobal.Y2026.OccupancyVat
