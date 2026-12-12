import MhGlobal.Y2026.OccupancyVat
import MhGlobal.FoodEntry
import TaxKernel.Keys
import TaxKernel.KeyRead

namespace MhGlobal.Y2026.FinancialVat
open Lean TaxKernel TaxKernel.Global

def serviceGood (good : Good) (line : Json) : Good :=
  if good == .financial && ["debtCollectionFee", "factoringServiceFee", "securitiesCustodyFee"].contains (TaxKernel.K.«sub».str line) then .other else good

def scheduledProduct (good : Good) (line : Json) : Bool :=
  good == .other && TaxKernel.K.«good».str line == "other" &&
    ["cigar", "mixedDrink", "publicTransportVehicle"].contains (TaxKernel.K.«sub».str line)

def productOpen (good : Good) (line : Json) : Bool :=
  scheduledProduct good line && (TaxKernel.K.«exciseExempt».bool line || TaxKernel.K.«exciseTravellerPersonalUse».bool line ||
    !["", TaxKernel.K.«sub».str line].contains (TaxKernel.K.«exciseGood».str line) || !(TaxKernel.K.«reliefClaim».str line).isEmpty ||
    !(TaxKernel.K.«consumptionTaxTreatment».str line).isEmpty || (line.getObjVal? TaxKernel.K.«consumptionTaxBase».name).isOk ||
    !["", "exportedGoods"].contains (TaxKernel.K.«supplyCategory».str line))

def productGood (good : Good) (line : Json) : Good :=
  if scheduledProduct good line then .insurance else good

def basketLine (line : Json) : Json :=
  let selected := TaxKernel.K.«exciseGood».str line
  if !selected.isEmpty && (TaxKernel.K.«sub».str line).isEmpty then line.setObjVal! TaxKernel.K.«sub».name (.str selected) else line

inductive ReturnClass where
  | keep | goods | uncertain (reason : String) | special (reason : String) | service

def specialSale (g : CanonGlobal) (item : Supply) (line : Json) : Option String := Id.run do
  if item.net <= 0 || g.year != 2026 then return none
  if item.exported && jsonBool? line "goodsReimported" != some true then return none
  let sub := TaxKernel.K.«sub».str line
  if !((item.good == .clothing && sub.isEmpty) || (item.good == .food && ["sugar", "sugarConfectionery"].contains sub)) then return none
  let period := (g.str? "date").getD ""
  let date := FoodEntry.fieldOr line "date" period
  if FoodEntry.validDate g.year period && period < "2026-10-01" && FoodEntry.validDate g.year date && date < "2026-10-01" then return none
  if TaxKernel.K.«goingConcern».bool line then
    return some "a reported enterprise transfer needs the parties' registration, continuity, intended use, written agreement and approved notification; a transferred part must operate separately"
  if TaxKernel.K.«toConnectedPerson».bool line then
    return some "a reported connection alone establishes neither association under §1003 of the Tax Administration Act nor the delivery-date fair market value required between associates"
  return none


def returnClass (g : CanonGlobal) (item : Supply) (line : Json) : ReturnClass := Id.run do
  if let some reason := specialSale g item line then return .special reason
  if !item.exported || item.net == 0 || g.year != 2026 then return .keep
  let some value := (line.getObjVal? TaxKernel.K.«goodsReimported».name).toOption | return .keep
  if value == Json.bool false then return .keep
  let period := (g.str? "date").getD ""
  let date := FoodEntry.fieldOr line "date" period
  if FoodEntry.validDate g.year period && period < "2026-10-01" &&
      FoodEntry.validDate g.year date && date < "2026-10-01" then return .keep
  if value != Json.bool true then return .uncertain "same-goods re-import status is not a boolean"
  if !FoodEntry.validDate g.year date || (!period.isEmpty && (!FoodEntry.validDate g.year period || period.take 7 != date.take 7)) then
    return .uncertain "a valid date of supply in the represented CT period is needed"
  if date < "2026-10-01" then return .uncertain "the stated sale predates consumption tax and is not a sale in a post-commencement return"
  if [Good.financial, .insurance, .health, .education, .communication, .transport, .hotels, .rent, .restaurants].contains item.good then return .service
  if ["situs", "placeOfSupply", "dispatchCountry"].any (fun key => (line.getObjVal? key).isOk && (FoodEntry.fieldOr line key "").toUpper != "MH") then
    return .uncertain "the declared place or start of transport is not established as the Republic"
  if item.net < 0 || TaxKernel.K.«goingConcern».bool line || !["", "standard"].contains (FoodEntry.fieldOr line "consumptionTaxTreatment" "") ||
      (line.getObjVal? TaxKernel.K.«consumptionTaxBase».name).isOk || !(FoodEntry.fieldOr line "reliefClaim" "").isEmpty ||
      !["", "exportedGoods"].contains (FoodEntry.fieldOr line "supplyCategory" "") then
    return .uncertain "the declared value, category or separate treatment needs its own statutory basis"
  let sub := FoodEntry.fieldOr line "sub" ""
  if (item.good == .clothing && sub.isEmpty) || (item.good == .food && ["sugar", "sugarConfectionery"].contains sub) then return .goods
  if scheduledProduct item.good line && !productOpen item.good line then return .goods
  if [Good.cigarettes, .beer].contains item.good && sub.isEmpty && (FoodEntry.fieldOr line "consumptionTaxTreatment" "").isEmpty then return .goods
  return .uncertain "the ordinary or independently relieved classification of the returned goods is not established"

def returnView (g : CanonGlobal) (projected : List Supply) (pairs : List (Supply × Json)) : List Supply × Bool :=
  let results := projected.zip (pairs.map fun (item, line) => returnClass g item line)
  let sales := results.map fun (item, result) => match result with
    | .goods => { item with exported := false }
    | .uncertain _ | .special _ => { item with exported := false, good := .insurance }
    | _ => item
  (sales, results.any fun (_, result) => match result with | .uncertain _ | .special _ => true | _ => false)

def returnNotes (g : CanonGlobal) : List String := Id.run do
  let company := g.raw.getObjValD TaxKernel.K.«company».name
  if g.entity != .company || (g.company.turnover < G2Vat2.vat26_1.threshold && !TaxKernel.K.«consumptionTaxRegistered».bool company) then return []
  let pairs := g.company.sales.zip (TaxKernel.K.«sales».arr company).toList
  let notes := pairs.zipIdx.filterMap fun ((item, line), index) => Id.run do
    match returnClass g item line with
    | .keep => return none
    | .special reason => return some s!"Consumption tax, special sale {index+1} (§§905,920,926; Third Schedule II): {reason}; no output amount is determined on this line."
    | .goods => return some s!"Consumption tax, outward sale {index+1} (Third Schedule I(2)): re-import of the same goods removes the export basis only. The separate return import and any refund are not assessed on this sale."
    | .service => return some s!"Consumption tax, outward sale {index+1} (Third Schedule I(2)): the same-goods exception does not determine the treatment of a service or premises."
    | .uncertain reason => return some s!"Consumption tax, outward sale {index+1} (Third Schedule I(2)): {reason}; output tax on this sale is not computed."
  if OccupancyVat.active g.year ((g.str? "date").getD "") && (returnView g g.company.sales pairs).2 && g.company.inputs.any (fun item => item.net != 0) then
    if pairs.any (fun (item, line) => (specialSale g item line).isSome) then
      return notes ++ ["Consumption tax (§930): the special sale has an unresolved treatment or value; the credit on the represented inputs is not computed."]
    return notes ++ ["Consumption tax (§930): the supply mix for the returned-goods sale is unresolved; the credit on the represented inputs is not computed."]
  return notes


def membershipCredit (item : Supply) (line : Json) : Option String := do
  let sub := TaxKernel.K.«sub».str line
  if item.net == 0 || !["sportingClubMembership", "socialClubMembership", "recreationalClubMembership", "clubMembership"].contains sub then none else
    if item.net < 0 then some "a negative membership amount does not establish a credit note, its tax or the period of receipt (§936); no adjustment is computed"
    else if sub == "clubMembership" || !["", "other", "recreation"].contains (TaxKernel.K.«good».str line) || !(TaxKernel.K.«supplyCategory».str line).isEmpty then
      some "the supplied classification does not establish the organisation’s nature or identifies a different supply; no input credit is computed"
    else some "input tax on this sporting, social or recreational membership is not creditable, whether acquired for the registrant or another person"

def membershipNotes (g : CanonGlobal) : List String := Id.run do
  let company := g.raw.getObjValD TaxKernel.K.«company».name
  if g.entity != .company || g.company.sales.isEmpty || !OccupancyVat.active g.year ((g.str? "date").getD "") ||
      (g.company.turnover < G2Vat2.vat26_1.threshold && !TaxKernel.K.«consumptionTaxRegistered».bool company) then return []
  return (g.company.inputs.zip (TaxKernel.K.«inputs».arr company).toList).zipIdx.filterMap fun ((item, line), index) => do
    let reason ← membershipCredit item line
    return s!"Consumption tax, membership input {index+1} (§932(1)(b)): {reason}."

def classified (original : CanonGlobal) : CanonGlobal :=
  let g := OccupancyVat.classified original
  let basket := g.consumption.zipWith (fun spend line => { spend with good := productGood (serviceGood spend.good line) (basketLine line) })
    (TaxKernel.K.«consumption».arr g.raw).toList
  let company := (g.raw.getObjVal? TaxKernel.K.«company».name).toOption.getD Json.null
  let pairs := g.company.sales.zip (TaxKernel.K.«sales».arr company).toList
  let pending := pairs.any fun (item, line) => item.net != 0 && productOpen item.good line
  let sales := pairs.map fun (item, line) =>
    { item with good := productGood (serviceGood item.good line) line, exported := item.exported && !productOpen item.good line }
  let inputs := g.company.inputs.zipWith (fun item line =>
    if (membershipCredit item line).isSome then { item with net := 0 } else { item with good := productGood item.good line })
    (TaxKernel.K.«inputs».arr company).toList
  let (sales, uncertain) := returnView original sales (original.company.sales.zip (TaxKernel.K.«sales».arr company).toList)
  { g with consumption := basket, company := { g.company with sales, inputs := if uncertain || pending then [] else inputs } }

def family26 : Family :=
  { G2Vat2.family26 with run := fun args g prior => G2Vat2.family26.run args (classified g) prior }

def productNotes (g : CanonGlobal) : List String := Id.run do
  let date := (g.str? "date").getD ""
  let note := fun (kind : String) (index : Nat) => s!"Consumption tax, {kind} {index+1} (§910, Second Schedule (1)(h)): the separate relief or conflicting classification does not establish whether these goods were subject to excise; no CT amount is determined on this line."
  let basket := (g.consumption.zip (TaxKernel.K.«consumption».arr g.raw).toList).zipIdx.filterMap fun ((item, line), index) =>
    if item.amount != 0 && OccupancyVat.active g.year (TaxKernel.K.«date».str line) && productOpen item.good (basketLine line) then some (note "purchase" index) else none
  let company := g.raw.getObjValD TaxKernel.K.«company».name
  if g.entity != .company || !OccupancyVat.active g.year date || g.company.sales.isEmpty ||
      (g.company.turnover < G2Vat2.vat26_1.threshold && !TaxKernel.K.«consumptionTaxRegistered».bool company) then return basket
  let pending := fun (key : String) (items : List Supply) (kind : String) =>
    (items.zip (arrField company key).toList).zipIdx.filterMap fun ((item, line), index) =>
      if item.net != 0 && productOpen item.good line then some (note kind index) else none
  let sales := pending "sales" g.company.sales "sale"
  let inputs := pending "inputs" g.company.inputs "input"
  if !sales.isEmpty && g.company.inputs.any (fun item => item.net != 0) then
    return basket ++ sales ++ inputs ++ ["Consumption tax (§930): the excise status of a sale is unresolved; the allocation of credit on the represented inputs is not computed."]
  return basket ++ sales ++ inputs

def inputNotes (g : CanonGlobal) : List String :=
  let company := (g.raw.getObjVal? TaxKernel.K.«company».name).toOption.getD Json.null
  let active := ((g.str? "date").bind (dayOfYear? g.year)).all (fun day => G2Vat2.dv26.periodAt g.year day != 0)
  OccupancyVat.notes g ++ productNotes g ++ returnNotes g ++ membershipNotes g ++ (if active && g.entity == .company && (g.company.inputs.zip (TaxKernel.K.«inputs».arr company).toList).any
      (fun (item, line) => item.good != serviceGood item.good line) then
    ["Consumption tax (§§930–931): input credit on identified financial-service fees not computed without the payment, creditable use and invoice for the CT period"]
  else [])

end MhGlobal.Y2026.FinancialVat
