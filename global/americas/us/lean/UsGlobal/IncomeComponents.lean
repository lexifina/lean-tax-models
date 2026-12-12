import UsGlobal.MF
import UsGlobal.IncomePaymentFacts
import TaxKernel.Keys
import TaxKernel.KeyRead

/-! Explicit income-tax payment facts for an ordinary domestic corporation using
cash accounting. IRC 11(b), 164(a)(3); FTB 2025 Form 100, lines 2 and 3.
Book profit includes expenseInBookProfit. Each component starts from that same
book profit. Amounts and expenses are whole USD, dates are actual payment dates.
This bounded reader does not assess elections, owner credits or accrual timing. -/
namespace UsGlobal.IncomeComponents
open Lean TaxKernel TaxKernel.Global SharedFacts

structure Projection where
  federalAdjustment : Int
  stateAdjustment : Int
  deriving Repr

def paymentShape : Shape :=
  .object [
    ("eventId", .string []), ("jurisdiction", .string ["US-CA"]),
    ("taxYear", .integer (some 1) (some 9999)), ("paidDate", .date),
    ("amount", .integer (some 0) none),
    ("expenseInBookProfit", .integer (some 0) none)]
    ["eventId", "jurisdiction", "taxYear", "paidDate", "amount", "expenseInBookProfit"]
    [("expenseInBookProfit", "amount")] [] false

def coJson (g : CanonGlobal) : Json := g.raw.getObjValD TaxKernel.K.«company».name

def ordinaryKeys : List String :=
  ["profit", "turnover", "employees", "payroll", "assets", "equity",
   "incomeTaxPayments", "accountingMethod", "salesEverywhere", "salesCalifornia", "sector"]

def projection (g : CanonGlobal) : Except String (Option Projection) := do
  let co := coJson g
  let js := co.getObjValD TaxKernel.K.«incomeTaxPayments».name
  if js == .null || js == .arr #[] then return none
  let valid := validateRecord (.array paymentShape 0 10000 (some "eventId")) js (Int.ofNat g.year)
    "company.incomeTaxPayments"
  if !valid.issues.isEmpty then
    throw (String.intercalate "; " (valid.issues.map fun i => i.kind ++ " " ++ i.path ++ ": " ++ i.message))
  let method := validateRecord (.string ["cash", "accrual"]) (co.getObjValD TaxKernel.K.«accountingMethod».name)
    (Int.ofNat g.year) "company.accountingMethod"
  if !method.present then throw "unknown company.accountingMethod: required with payment facts"
  if !method.issues.isEmpty then throw "invalid company.accountingMethod"
  if co.getObjValD TaxKernel.K.«accountingMethod».name != .str "cash" then
    throw "accrual payment timing is not supported"
  if g.entity != .company || g.raw.getObjValD TaxKernel.K.«entityKind».name != .str "company" ||
      g.raw.getObjValD TaxKernel.K.«incorporatedIn».name != .str "US" then
    throw "explicit ordinary domestic corporation facts are required (entityKind company, incorporatedIn US)"
  let formed := TaxKernel.K.«incorporated».str g.raw
  if !SharedFacts.validDate formed || !decide (formed < toString g.year ++ "-01-01") then
    throw "a corporation formed before the tax year is required; first-year minimum-tax exceptions are outside scope"
  if co.getObjValD TaxKernel.K.«sector».name != .str "services" || TaxKernel.K.«salesEverywhere».int co <= 0 ||
      TaxKernel.K.«salesCalifornia».int co != TaxKernel.K.«salesEverywhere».int co ||
      ((g.raw.getObjValD TaxKernel.K.«presence».name).getObjValD TaxKernel.K.«US-CA».name).getObjValD TaxKernel.K.«fixedPlace».name != .bool true then
    throw "an ordinary service business with a California fixed place and all sales in California is required"
  match co with
  | .obj fields =>
    if fields.toList.any (fun (key, _) => !ordinaryKeys.contains key) then
      throw "additional company adjustments require a supported component interaction"
  | _ => throw "invalid company record"
  let integerFields := ["profit", "turnover", "employees", "payroll", "assets", "equity",
    "salesEverywhere", "salesCalifornia"]
  if !(SharedFacts.getInteger (co.getObjValD TaxKernel.K.«profit».name)).isSome then
    throw "unknown or invalid company.profit: explicit whole USD book profit is required"
  if integerFields.any (fun key => SharedFacts.fieldPresent co key &&
      !(SharedFacts.getInteger (co.getObjValD key)).isSome) then
    throw "invalid company amount or count: whole units are required"
  if !g.disposals.isEmpty || !g.incomes.isEmpty then
    throw "company asset and income events require a supported component interaction"
  if Compare.Extra.lawYear g.raw != 0 then throw "historical law selection is outside the payment scope"
  let payments := (TaxKernel.K.«incomeTaxPayments@list».arr co).toList
  if payments.any (fun p => TaxKernel.K.«taxYear».int p != Int.ofNat g.year ||
      ((TaxKernel.K.«paidDate».str p).splitOn "-").head! != toString g.year) then
    throw "payment and tax years outside the current annual scope"
  let paid := payments.foldl (fun n p => n + TaxKernel.K.«amount».int p) 0
  let expense := payments.foldl (fun n p => n + TaxKernel.K.«expenseInBookProfit».int p) 0
  let stateCompany := { g.company with profit := g.company.profit + expense }
  if paid > (UsGlobal.Corporate.caRegime stateCompany).citTax stateCompany then
    throw "income-tax overpayments and refunds require settlement history"
  if paid == 0 && expense == 0 then return none
  return some { federalAdjustment := expense - paid, stateAdjustment := expense }

def adjusted (g : CanonGlobal) (delta : Int) : CanonGlobal :=
  let co := (coJson g).setObjVal! TaxKernel.K.«profit».name (toJson (g.company.profit + delta))
  { g with
    company := { g.company with profit := g.company.profit + delta }
    raw := g.raw.setObjVal! TaxKernel.K.«company».name co }

def federalFamily : String := "1200 Federal corporate income tax"
def stateFamily : String := "1200 California corporation franchise tax"

def wrapFamily (f : Family) : Family :=
  if f.name != federalFamily && f.name != stateFamily then f else
  { f with run := fun args g prev =>
      match projection g with
      | .ok none => f.run args g prev
      | .error _ => []
      | .ok (some p) =>
        let state := f.name == stateFamily
        let charges := f.run args (adjusted g (if state then p.stateAdjustment else p.federalAdjustment)) prev
        charges.map fun c =>
          if c.oecd == .cit && c.bearer == .entity then
            { c with
              level := if state then .state else c.level
              statute := c.statute ++ (if state then "; FTB 2025 Form 100 lines 2-3: income-tax book expense added back"
                else "; IRC 164(a)(3): current-year state income tax paid, book expense reconciled") }
          else c }

def wrap (m : GlobalModel) : GlobalModel :=
  { m with
    families := m.families.map wrapFamily
    unsupported := fun args g =>
      match projection g with
      | .ok none => m.unsupported args g
      | .error message => m.unsupported args g ++ ["1200 income-tax payment facts not modelled (grade C): " ++ message]
      | .ok (some _) =>
        (m.unsupported args g).filter (fun s => !s.startsWith "California franchise tax: all business") }

def dated (d : DatedModel) : DatedModel :=
  { d with base := wrap d.base, years := d.years.map wrap }

end UsGlobal.IncomeComponents

