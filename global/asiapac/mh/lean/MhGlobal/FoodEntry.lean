import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

namespace MhGlobal.FoodEntry
open Lean TaxKernel TaxKernel.Global

def items (entry : Json) := (TaxKernel.K.«items».arr entry).toList

def sugar (line : Json) := TaxKernel.K.«good».str line == "food" &&
  ["sugar", "sugarConfectionery"].contains (TaxKernel.K.«sub».str line)

def amount (record : Json) (key : String) : Option Int := do
  let value ← (record.getObjVal? key).toOption
  let number ← value.getInt?.toOption
  if number ≥ 0 then some number else none

def fieldOr (record : Json) (key fallback : String) :=
  match record.getObjVal? key with
  | .error _ => fallback
  | .ok value => value.getStr?.toOption.getD "?"

def staple (line : Json) : Bool :=
  TaxKernel.K.«good».str line == "food" && ["rice", "flour"].contains (TaxKernel.K.«sub».str line) &&
    ["reliefClaim", "exciseGood", "consumptionTaxTreatment", "supplyCategory"].all (fun key => (fieldOr line key "").isEmpty)

structure Values where
  total : Int
  dutiable : Int

def entryValues (lines : List Json) : Option Values := do
  let values ← lines.mapM fun line => do
    let value ← amount line "customsValue"
    return (value, if sugar line then value else 0)
  return ⟨(values.map Prod.fst).sum, (values.map Prod.snd).sum⟩

inductive Decision where
  | unrelated | clear (base : Values) (low : Bool) | unresolved (message : String)

def validDate (year : Nat) (date : String) : Bool := Id.run do
  let [yy, mm, dd] := date.splitOn "-" | return false
  let some month := mm.toNat? | return false
  let some day := dd.toNat? | return false
  let lengths := [31, if isLeapYear year then 29 else 28,31,30,31,30,31,31,30,31,30,31]
  return yy == toString year && mm.length == 2 && dd.length == 2 && 0 < month && month ≤ 12 &&
    0 < day && day ≤ lengths.getD (month-1) 0

def decideEntry (year : Nat) (defaultDate : String) (entry : Json) : Decision := Id.run do
  if !entry.getObj?.isOk then return .unresolved "the customs entry is not an object"
  let mode := fieldOr entry "procedure" "homeConsumption"
  if mode == "retailPurchase" then return .unrelated
  let date := fieldOr entry "date" defaultDate
  if date != "" && !validDate year date then return .unresolved "the customs entry date is outside the model year or invalid"
  if mode != "homeConsumption" || fieldOr entry "reliefClaim" "" != "" then
    return .unresolved "the declared customs procedure or special relief requires a separate assessment"
  let lines := items entry
  if lines.isEmpty || !lines.all (fun line => sugar line || staple line) then
    return .unresolved "the complete consignment includes unclassified goods or has no identified items"
  let some base := entryValues lines | do
    if lines.all staple then
      return .unresolved "Schedule 1 (2)(b) exempts the identified rice or flour from import duty; the customs value is missing or invalid, so no valued assessment is shown"
    return .unresolved "declared nonnegative customs values for all items are required; a retail price is not a customs value"
  let cents := base.dutiable * 5
  if cents > 2000 || cents == 0 then return .clear base false
  let reported := amount entry "otherLiableTaxesCents"
  if year == 2026 && date.isEmpty then
    if reported.any (fun other => cents + other > 2000 && other ≥ ((base.total * 100 + cents) * 12 / 100)) then return .clear base false
    return .unresolved "the entry date is required to decide which taxes enter the small-consignment test in 2026"
  if year == 2026 && date ≥ "2026-10-01" then
    let costs := amount entry "additionalImportCostsCents"
    let minimumValue := base.total * 100 + costs.getD 0
    if cents + minimumValue * 12 / 100 > 2000 then return .clear base false
    if costs.any (fun extra => cents + extra + ((minimumValue + cents) * 12 + 99) / 100 ≤ 2000) then
      if reported.any (fun other => cents + other > 2000) then return .unresolved "the declared valuation and reported other taxes give incompatible consignment totals"
      return .clear base true
    let some other := reported | return .unresolved "the statutory lower and upper bounds do not settle the $20 consignment test; the other legally liable taxes are needed"
    let low := cents + other ≤ 2000
    let duty := if low then 0 else cents
    if other < (minimumValue + duty) * 12 / 100 then
      return .unresolved "reported other taxes are below the ordinary import consumption tax lower bound; no small-consignment exemption or net duty determined"
    if costs.any (fun extra => other > extra + ((minimumValue + duty) * 12 + 99) / 100) then
      return .unresolved "reported other taxes exceed the taxes possible on the declared complete import value; reconcile the consignment"
    return .clear base low
  let some other := reported | return .unresolved "the total other duties or taxes liable on the same consignment is missing; no low-value relief or net duty determined"
  return .clear base (cents + other ≤ 2000)

def entryList (g : CanonGlobal) := (TaxKernel.K.«customsEntries».arr g.raw).toList

def statutory := "48 MIRC ch. 2 §§204, 206(1)(c), 212; Schedule 1 General Note (4)–(5), item 1, definition (2)(a): ordinary sugar consignment; 5% of declared customs value (CIF; aircraft FOB). Whole-dollar presentation after the consignment test."

def charges (g : CanonGlobal) : List Charge := (entryList g).zipIdx.filterMap fun (entry, index) =>
  match decideEntry g.year ((g.str? "date").getD "") entry with
  | .clear base low => some (charge .goodsOther "Import duty on foodstuffs" base.total
      (fun _ => if low then 0 else base.dutiable) (fun value => value * 5 / 100)
      (event := s!"customs entry {index + 1}") (bearer := .entity) (statute := if (items entry).any staple then
        "48 MIRC ch. 2 §§204, 206(1)(c), 212; Schedule 1 (4)–(5), item 1 and (2)(a)–(b): rice and flour exempt from import duties; 5% only on ordinary dutiable foodstuffs before consignment relief."
        else statutory))
  | _ => none

def overlappingBasket (g : CanonGlobal) (entry : Json) (date : String) : Bool :=
  (g.consumption.zip (TaxKernel.K.«consumption».arr g.raw).toList).any fun (spend, line) =>
    let day := fieldOr line "date" ((g.str? "date").getD "")
    let sub := fieldOr line "sub" ""
    let possible := sub.isEmpty || ((items entry).any sugar && sugar line) ||
      (items entry).any (fun item => staple item && TaxKernel.K.«sub».str item == sub)
    spend.good == .food && spend.amount > 0 && possible &&
      jsonBool? line "imported" != some false && (day == date || day.isEmpty || !validDate g.year day)

def valueBeforeCosts (base : Values) (low : Bool) := base.total * 100 + (if low then 0 else base.dutiable * 5)

def inconsistentOther (entry : Json) (minimum : Int) (costs : Option Int) : Bool :=
  let total := minimum + costs.getD 0
  (amount entry "otherLiableTaxesCents").any fun other => other < total * 12 / 100 ||
    costs.any (fun extra => other > extra + (total * 12 + 99) / 100)

def borderCharges (g : CanonGlobal) : List Charge := (entryList g).zipIdx.filterMap fun (entry, index) => do
  let date := fieldOr entry "date" ((g.str? "date").getD "")
  if g.year != 2026 || date < "2026-10-01" || overlappingBasket g entry date then none else
    let .clear base low := decideEntry g.year ((g.str? "date").getD "") entry | none
    let costs ← amount entry "additionalImportCostsCents"
    if inconsistentOther entry (valueBeforeCosts base low) (some costs) then none else
      let totalCents := valueBeforeCosts base low + costs
      if totalCents == 0 then none else
        return charge .vat "Consumption tax on import of foodstuffs" (totalCents / 100) id (fun _ => totalCents * 12 / 10000)
          (event := s!"customs entry {index + 1}") (bearer := .entity)
          (statute := s!"48 MIRC ch. 9 §§7, 908(3), 909, 919(3), 928–929, 946(3), 947, 959(2): 12% on the import value of {totalCents} US cents, shown in whole dollars. Gross amount payable by importer, not proof of payment or an input credit.")

def borderNotesFor (g : CanonGlobal) (entry : Json) (index : Nat) (date : String) (base : Values) (low : Bool) : List String := Id.run do
  let start := s!"Consumption tax, customs entry {index + 1}: "
  let minimum := valueBeforeCosts base low
  let costs := amount entry "additionalImportCostsCents"
  let total := minimum + costs.getD 0
  if inconsistentOther entry minimum costs then
    let label := if (items entry).any staple then "food" else "sugar"
    return [start ++ s!"reported other taxes and the statutory import valuation are inconsistent; the independently determined {label} duty is shown, but no exact consumption tax is booked."]
  let some _ := costs | return [start ++ s!"§929: import value is at least {minimum} US cents; the complete additional freight, insurance, ancillary costs and fiscal charges are not established, so no exact border tax is booked."]
  if overlappingBasket g entry date then return [start ++ s!"§929: import value {total} US cents. A possibly identical food purchase is already in the retail basket; no second tax booked pending separation of the events."]
  if total == 0 then return []
  if g.entity == .company then return [start ++ "the gross border assessment does not establish payment, creditable use, the bill of entry or the applicable CT period (§§930–931); no input credit is inferred from the entry."]
  return []

def notes (g : CanonGlobal) : List String := Id.run do
  let raw := g.raw.getObjVal? TaxKernel.K.«customsEntries».name
  if raw.isOk && !raw.toOption.any (fun value => value.getArr?.isOk) then
    return ["Import duty, customs entries: expected a list of complete consignments; duty not computed."]
  let entries := (entryList g).zipIdx.flatMap fun (entry, index) => Id.run do
    let prefix_ := s!"Import duty, customs entry {index + 1}: "
    match decideEntry g.year ((g.str? "date").getD "") entry with
    | .unrelated => return []
    | .unresolved reason => return [prefix_ ++ reason ++ "."]
    | .clear base low =>
      let date := fieldOr entry "date" ((g.str? "date").getD "")
      if g.year == 2026 && date ≥ "2026-10-01" then return borderNotesFor g entry index date base low
      if g.year == 2026 && date.isEmpty then
        return [prefix_ ++ "separate consumption tax on a taxable import from October 1, 2026 is not computed from this duty entry (§§7, 909, 928–929, 959); a retail basket charge is not the border assessment."]
      return []
  let basket := (g.consumption.zip (TaxKernel.K.«consumption».arr g.raw).toList).zipIdx.filterMap fun ((_, line), index) => Id.run do
    if !sugar line || jsonBool? line "imported" != some true then return none
    let some base := amount line "customsValue" | return none
    return some s!"Import duty, sugar basket line {index + 1}: ordinary Schedule 1 tariff before relief is {base * 5} US cents on the declared value. The retail basket does not establish a separate liability of this buyer as consignee."
  return entries ++ basket

end MhGlobal.FoodEntry
