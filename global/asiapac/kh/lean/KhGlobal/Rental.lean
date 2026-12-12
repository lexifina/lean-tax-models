import KhGlobal.BankInterest
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Cambodia: private rental income, 2025 and 2026
National Law on Taxation 2023 arts 25,27,139–146; Prakas 169/2024
arts 2–6,9,11 (20 March 2024); Prakas 578/2024 arts 43,44(2),46,47,67.
«អត្រា ១០ (ដប់) ភាគរយ» (10% gross rental tax/withholding).
Prakas169 art6(7): «សរុបប្រាក់ឈ្នួលប្រចាំខែក្រោម ៥០០ ០០០ (ប្រាំសែន) រៀល»:
aggregate monthly immovable rent below 500000 KHR is exempt from rental tax.
This exemption is not a threshold for withholding under Law art25.
Private-tenant rent requires all domestic immovable leases and twelve monthly
amounts per lease. Business-tenant rent is supported only when the supplied
withholding establishes the full liability and the art143(5) exemption.
Annual liability is booked once; payment arrears/credits are outside this scope.
Official URLs/hashes, original-language conditions: owners/KH/RENTAL_LAW.md.
-/
namespace KhGlobal.Rental
open TaxKernel TaxKernel.Global Lean

def rawIncome (g : CanonGlobal) (k : Nat) : Json :=
  (TaxKernel.K.«incomes».arr g.raw).toList.getD k Json.null

def refundable (g : CanonGlobal) (k : Nat) : Bool :=
  TaxKernel.K.«refundableSecurityDeposit».bool (rawIncome g k)

def monthly (g : CanonGlobal) (i : Income) (k : Nat) : Except String (List Int) := do
  let a := TaxKernel.K.«monthlyGross».arr (rawIncome g k)
  if a.size != 12 then throw "monthlyGross must contain twelve monthly gross amounts for every domestic immovable lease"
  let xs ← a.toList.mapM fun j => do
    match j with
    | .num n =>
      let d : Int := (10 : Int) ^ n.exponent
      if n.mantissa < 0 || n.mantissa % d != 0 then
        throw "monthlyGross requires nonnegative whole KHR"
      pure (n.mantissa / d)
    | _ => throw "monthlyGross requires numeric whole KHR"
  if xs.foldl (· + ·) 0 != i.amount then throw "monthlyGross does not sum to the annual rent amount"
  return xs

def totals (g : CanonGlobal) (person : Nat) : Except String (List Int) := do
  let leases ← g.incomes.zipIdx.mapM fun (i,k) => do
    if i.kind != .rent || i.amount == 0 || i.person != person || i.foreign || refundable g k then
      return List.replicate 12 (0 : Int)
    let asset := TaxKernel.K.«rentalAsset».str (rawIncome g k)
    if asset == "movable" then return List.replicate 12 (0 : Int)
    if asset != "immovable" then throw "all domestic rents need an asset classification for the monthly aggregate"
    monthly g i k
  return leases.foldl (fun a b => List.zipWith (· + ·) a b) (List.replicate 12 0)

def applicable (g : CanonGlobal) (i : Income) : Bool :=
  g.entity != .company && i.kind == .rent && i.amount != 0

def amount (g : CanonGlobal) (i : Income) (k : Nat) : Except String Int := do
  if i.person ≥ g.household.adults.length then throw "recipient index has no household adult"
  let adult := g.household.adults.getD i.person {}
  let aj := (TaxKernel.K.«adults».arr g.household.raw).toList.getD i.person Json.null
  if !TaxKernel.K.«taxResident».bool aj true then throw "nonresident rental income and treaty treatment are not computed"
  if TaxKernel.K.«selfAssessmentTaxpayer».bool aj false || adult.selfEmployment != 0 then
    throw "self-assessment/business rental income requires annual tax and credit treatment"
  if i.foreign then throw "foreign-property rental income is not computed"
  if i.amount < 0 then throw "negative gross rent is outside the input contract"
  if refundable g k then return 0
  let raw := rawIncome g k
  let asset := TaxKernel.K.«rentalAsset».str raw
  if asset != "immovable" && asset != "movable" then throw "rentalAsset immovable/movable is required"
  let payer := TaxKernel.K.«payer».str raw
  if payer == "residentSelfAssessment" then
    if i.amount % 10 != 0 then throw "fractional KHR rental withholding: rounding precision has not been established"
    let tax := i.amount / 10
    if i.withheld != tax then
      throw "business-tenant rent requires the full recorded withholding; partial/unpaid withholding and separate rental-tax interaction are not computed"
    return tax
  if payer != "privateHousehold" then throw "rental payer classification is absent or outside this branch"
  if asset != "immovable" then throw "private-tenant movable rent is not computed"
  if i.withheld != 0 then throw "private-tenant rent contradicts the recorded withholding classification"
  let xs ← monthly g i k
  let sums ← totals g i.person
  let taxes ← (xs.zip sums).mapM fun (x,total) => do
    if total < 500000 then return (0 : Int)
    if x % 10 != 0 then throw "fractional KHR monthly rental tax: rounding precision has not been established"
    return x / 10
  return taxes.foldl (· + ·) 0

def family : Family :=
  { name := "1100 private rental income", covers := [.pit],
    run := fun _ g _ => g.incomes.zipIdx.flatMap fun (i,k) =>
      if !applicable g i then [] else
      match amount g i k with
      | .error _ => []
      | .ok tax =>
        if tax == 0 then [] else
        let withheld := TaxKernel.K.«payer».str (rawIncome g k) == "residentSelfAssessment"
        let label := if withheld then "Final tax on rental income" else "Tax on immovable-property rent"
        let citation := if withheld then
          "Law on Taxation 2023 arts 25(1)(b),27,143(5); Prakas 578/2024 arts 43,44(2),46,47,67; Prakas 169/2024 arts 6(5),9(2); 10% gross final withholding, recorded in full; no second immovable rental charge"
          else "Law on Taxation 2023 arts 139-143; Prakas 169/2024 arts 2-6,11; 10% gross domestic immovable rent; aggregate monthly rent below 500000 KHR exempt; private resident owner outside self-assessment"
        [charge .pit label i.amount id (fun _ => tax)
          (event := s!"income {k + 1}") (statute := citation)] }

/-- Aggregate rent does not identify leases, monthly receipts or withholding facts.
Keep the limitation visible after both dated plans; no zero liability is implied. -/
def aggregateUnsupported (g : CanonGlobal) : List String :=
  if g.entity != .company && g.household.rentalIncome != 0 then
    ["aggregate rental income not computed: lease-level asset, payer, source, recipient, monthly receipts and withholding facts are required; supply classified incomes records"]
  else []

def unsupported (g : CanonGlobal) : List String :=
  aggregateUnsupported g ++ g.incomes.zipIdx.flatMap fun (i,k) =>
    if !applicable g i then [] else
    match amount g i k with
    | .ok _ => []
    | .error why => [s!"rental income {k + 1} not computed: " ++ why]

def wrapModel (m : GlobalModel) : GlobalModel :=
  { m with
    families := m.families ++ [family],
    unsupported := fun args g => m.unsupported args g ++ unsupported g }
def wrap (d : DatedModel) : DatedModel :=
  { d with base := wrapModel d.base, years := d.years.map wrapModel }
end KhGlobal.Rental
