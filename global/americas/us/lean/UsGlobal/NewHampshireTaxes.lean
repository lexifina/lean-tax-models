import UsGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# New Hampshire: business profits tax, business enterprise tax, meals and rooms (rentals) tax, real estate transfer
tax, tax year 2026 

Official text read: New Hampshire Department of Revenue Administration, Taxes at a Glance pages (revenue.nh.gov, read on
4 Dec 2026 in the laptop browser; the build server and plain requests get HTTP 403 and gc.nh.gov, the RSA host, blocks every route):
- Business Taxes (RSA 77-A, 77-E): BET "assessed on the taxable enterprise value tax base, which is the sum of all
  compensation paid or accrued, interest paid or accrued, and dividends paid by the business enterprise at the rate of
  .55% for taxable periods ending on or after December 31, 2022. For taxable periods beginning on or after January 1,
  2025, every business enterprise with more than $298,000 of gross receipts from all activities, or an enterprise value
  tax base of more than $298,000, must file a BET return"; "The BET paid may be used as a credit against the Business
  Profits Tax (BPT)"; BPT "assessed on the taxable business profits of business organizations conducting business
  activity within the state. The tax rate is ... 7.5% for taxable periods ending on or after December 31, 2023 ... For
  taxable periods ending on or after December 31, 2022, income is apportioned using single sales factor ... For taxable
  periods beginning on or after January 1, 2025, every business organization with gross business income from all
  business activities of more than $109,000 must file a BPT return" (thresholds adjusted biennially: 2025-2026).
- Meals & Rooms (Rentals) Tax (RSA 78-A): "assessed upon patrons of hotels (or any facility with sleeping
  accommodations) and restaurants, as well as on motor vehicle rentals ... The tax rate is 8.5% for taxable periods
  beginning October 1, 2021."
- Real Estate Transfer Tax (RSA 78-B): "The tax is imposed on both the buyer and the seller at the rate of $.75 per $100
  of the price or consideration for the sale, granting, and transfer."

Optional inputs; a line without them is unchanged. Amounts are the stated (apportioned) New Hampshire figures.

| Key | Provision |
|---|---|
| company or household `nhBusinessTaxes` {`grossBusinessIncome`, `taxableBusinessProfits`, `grossReceipts`, `enterpriseValueTaxBase` or `compensationPaid` + `interestPaid` + `dividendsPaid`} | RSA 77-A (BPT 7.5 %, $109,000), RSA 77-E (BET 0.55 %, $298,000, credit against BPT) |
| household, line or company `nhMealsRooms` {`meals`, `rooms`, `motorVehicleRentals`} | RSA 78-A (8.5 %) |
| household, line or company `nhRealEstateTransfer` {`price`, `party`: buyer, seller or both (default both)} | RSA 78-B ($0.75 per $100 on each of buyer and seller) |
-/
namespace UsGlobal.NewHampshireTaxes
open TaxKernel TaxKernel.Global AmerCommon UsGlobal Lean

def has (j : Json) (k : String) : Bool :=
  match j.getObjVal? k with
  | .ok .null => false
  | .ok _ => true
  | .error _ => false

/-- The object under `k`: household first, then the line's top level, then the company record. -/
def inputByName (g : CanonGlobal) (k : String) : Option Json :=
  if has g.household.raw k then some (g.household.raw.getObjValD k)
  else if has g.raw k then some (g.raw.getObjValD k)
  else
    let c := g.raw.getObjValD TaxKernel.K.«company».name
    if has c k then some (c.getObjValD k) else none

/-- `inputByName` on a declared key of kind `object` (kind-checked; `inputByName` is for keys computed at run time). -/
def input (g : CanonGlobal) (key : TaxKernel.InputKey) (_h : key.kind ∈ TaxKernel.objKinds := by decide) :
    Option Json :=
  inputByName g key.name

/-- BET and BPT (after the BET credit) in whole dollars: (bet, bptGross, bptDue). -/
def business (gbi profits receipts evtb : Int) : Int × Int × Int :=
  let bet := if receipts > 298000 || evtb > 298000 then divR .halfUp (pos evtb * 55) 10000 else 0
  let bpt := if gbi > 109000 then divR .halfUp (pos profits * 75) 1000 else 0
  (bet, bpt, pos (bpt - bet))

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard business 500000 150000 500000 0 == (0, 11250, 11250)
#guard business 0 0 400000 400000 == (2200, 0, 0)
#guard business 500000 150000 500000 400000 == (2200, 11250, 9050)
#guard business 100000 90000 100000 0 == (0, 0, 0)

def businessCharges (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«nhBusinessTaxes» with
  | none => []
  | some o =>
    if g.year != 2026 then [] else
    let gbi0 := pos (TaxKernel.K.«grossBusinessIncome».int o)
    let rec0 := pos (TaxKernel.K.«grossReceipts».int o)
    let gbi := if TaxKernel.K.«grossBusinessIncome».has o then gbi0 else rec0
    let receipts := if TaxKernel.K.«grossReceipts».has o then rec0 else gbi0
    let evtb := if TaxKernel.K.«enterpriseValueTaxBase».has o then pos (TaxKernel.K.«enterpriseValueTaxBase».int o)
      else pos (TaxKernel.K.«compensationPaid».int o) + pos (TaxKernel.K.«interestPaid@amount».int o) + pos (TaxKernel.K.«dividendsPaid».int o)
    let profits := pos (TaxKernel.K.«taxableBusinessProfits».int o)
    let (bet, bpt, _) := business gbi profits receipts evtb
    (if bet == 0 then [] else
      [charge .cit "New Hampshire business enterprise tax" evtb id (fun _ => bet) (level := .state)
        (statute := s!"RSA 77-E (DRA Business Taxes page): 0.55 % of the enterprise value tax base {evtb} (compensation, interest and dividends paid); return and tax when gross receipts {receipts} or the base exceed $298,000 (periods beginning from 1 January 2025); tax year 2026")]) ++
    (if bpt == 0 then [] else
      [charge .cit "New Hampshire business profits tax" profits id (fun _ => bpt) (credit := bet) (level := .state)
        (statute := s!"RSA 77-A (DRA Business Taxes page): 7.5 % of taxable business profits {profits} (single sales factor apportionment, stated), gross business income {gbi} over $109,000; less the business enterprise tax paid {bet} as a credit; tax year 2026")])

def mealsRoomsCharges (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«nhMealsRooms» with
  | none => []
  | some o =>
    if g.year != 2026 then [] else
    let b := pos (TaxKernel.K.«meals».int o) + pos (TaxKernel.K.«rooms».int o) + pos (TaxKernel.K.«motorVehicleRentals».int o)
    if b == 0 then [] else
    [charge .salesTax "New Hampshire meals and rooms (rentals) tax" b id (fun x => divR .halfUp (x * 85) 1000) (level := .state)
      (statute := s!"RSA 78-A (DRA Meals & Rooms (Rentals) Tax page): 8.5 % on taxable meals, room rentals and motor vehicle rentals {b} (rate from 1 October 2021); tax year 2026")]

def transferCharges (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«nhRealEstateTransfer» with
  | none => []
  | some o =>
    if g.year != 2026 then [] else
    let price := pos (TaxKernel.K.«price».int o)
    if price == 0 then [] else
    let party := (TaxKernel.K.«party».str o).toLower
    let sides : Int := if party == "buyer" || party == "seller" then 1 else 2
    let each := divR .halfUp (price * 75) 10000
    [charge .transactions s!"New Hampshire real estate transfer tax ({if sides == 1 then party else "buyer and seller"})" price id (fun _ => each * sides) (level := .state)
      (statute := s!"RSA 78-B (DRA Real Estate Transfer Tax page): $0.75 per $100 of the price {price} on each of the buyer and the seller = {each} each; tax year 2026")]

def family : Family :=
  { name := "1322 New Hampshire business profits and enterprise taxes, meals and rooms, real estate transfer",
    covers := [],
    run := fun _ g _ => businessCharges g ++ mealsRoomsCharges g ++ transferCharges g }

def families : List Family := [family]

end UsGlobal.NewHampshireTaxes
