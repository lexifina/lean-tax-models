import TaxKernel.Global2.Basket
import TaxKernel.Global.Consumption
import TaxKernel.Keys
import TaxKernel.KeyRead

namespace PgGlobal.EssentialGoods
open Lean TaxKernel TaxKernel.Global

def listed (good : Good) (sub : String) : Bool :=
  let food := ["biscuit", "cookingOil", "flour", "chicken", "noodle", "rice", "tinnedFish", "tinnedMeat"].contains sub
  let drink := ["tea", "coffee"].contains sub
  let hygiene := ["babyDiaper", "soap", "sanitaryPad", "tampon"].contains sub
  match good with
  | .food => food || drink
  | .nonAlcoholic => drink
  | .other => food || drink || hygiene
  | _ => false

def validDate (year : Nat) (date : String) : Bool :=
  match date.splitOn "-" with
  | [ys, ms, ds] =>
    match ys.toNat?, ms.toNat?, ds.toNat? with
    | some actual, some month, some day =>
      let last := [31, if isLeapYear actual then 29 else 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31].getD (month - 1) 0
      ys.length == 4 && ms.length == 2 && ds.length == 2 && actual == year && month >= 1 && month <= 12 && day >= 1 && day <= last
    | _, _, _ => false
  | _ => false

def taxablePart (year : Nat) (date : String) (amount : Int) : Int :=
  if date.isEmpty then
    if year == 2026 then 0 else if year == 2025 then
      scaleDays amount (daysBeforeMonth false 6) (daysInYear year) else amount
  else match parseIsoDate date with
    | some (actual, day) =>
      if validDate year date && actual == year && (year == 2026 || (year == 2025 && day >= daysBeforeMonth false 6)) then 0 else amount
    | none => amount

def citation := "Goods and Services Tax Act 2003 s.25(8), inserted by 2025 Budget Act s.2; 2026 Budget Act s.2 extends through 31 December 2026"

def basket (vat : Vat) (g : CanonGlobal) (statute : String) : Charge :=
  let items := consumptionX g
  if !(items.any fun (item, extra) => listed item.good extra.sub) then vat.basketCharge g.consumption statute else
    let due := isum (items.map fun (item, extra) => vat.embedded (if listed item.good extra.sub then
      { item with amount := taxablePart g.year extra.date.text item.amount } else item))
    charge .vat vat.name (isum (g.consumption.map (·.amount))) id (fun _ => due)
      (eventTag := some .basket) (bearer := .consumer) (statute := statute ++ "; " ++ citation)

def supplyLines (g : CanonGlobal) (key : String) (supplies : List Supply) : List (Supply × String × String) :=
  let raw := arrField ((g.raw.getObjVal? TaxKernel.K.«company».name).toOption.getD Json.null) key
  let fallback := (g.str? "date").getD ""
  supplies.zipIdx.map fun (item, index) =>
    let entry := raw[index]?.getD Json.null
    (item, TaxKernel.K.«sub».str entry, TaxKernel.K.«date».str entry fallback)

def supplies (vat : Vat) (g : CanonGlobal) (statute : String) : Charge :=
  let sales := supplyLines g "sales" g.company.sales
  let inputs := supplyLines g "inputs" g.company.inputs
  if !((sales ++ inputs).any fun (item, sub, _) => listed item.good sub) then vat.businessCharge g.company statute else
    let adjusted := fun (lines : List (Supply × String × String)) => lines.map fun (item, sub, date) =>
      if listed item.good sub then { item with net := taxablePart g.year date item.net } else item
    let due := if g.company.turnover <= vat.threshold then 0 else
      vat.outputTax (adjusted sales) - divR .down (vat.inputTax (adjusted inputs) * vat.proRataBp g.company.sales) BP
    charge .vat vat.name (isum (g.company.sales.map (·.net))) id (fun _ => due)
      (eventTag := some .supplies) (bearer := .consumer) (statute := statute ++ "; " ++ citation)

def notes (g : CanonGlobal) : List String :=
  let items := (consumptionX g).map fun (item, extra) => (item.good, extra.sub, extra.date.text)
  let items := items ++ ((supplyLines g "sales" g.company.sales ++ supplyLines g "inputs" g.company.inputs).map
    fun (item, sub, date) => (item.good, sub, date))
  (if items.any (fun (good, sub, date) => good == .food && sub.isEmpty && taxablePart g.year date 365 < 365) then
    ["GST s.25(8): food without a product sub-category is charged at the ordinary rate as an upper bound."] else []) ++
  (if g.year == 2025 && items.any (fun (good, sub, date) => listed good sub && date.isEmpty) then
    ["GST s.25(8): undated 2025 annual amounts of identified goods are spread over the year by days; the actual amount depends on supply dates."] else []) ++
  (if items.any (fun (good, sub, date) => listed good sub && !date.isEmpty && !(validDate g.year date)) then
    ["GST s.25(8): invalid or out-of-year supply date; ordinary rate is an upper bound."] else [])

end PgGlobal.EssentialGoods
