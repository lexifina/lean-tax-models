import KhGlobal.Rental
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Cambodia: resident private royalty and service receipts, 2025 and 2026
National Law on Taxation 2023 arts25,27; Prakas578/2024 arts43–47,67,
effective1January2025. Art44(1): «អត្រា ១៥ (ដប់ប្រាំ) ភាគរយ» (15%).
Art46(1)(ង): «ការផ្គត់ផ្គង់សេវាណាមួយដែលមានតម្លៃក្រោម ៥០ ០០០ ... រៀល»:
service supplies valued below50000KHR exempt. The threshold uses full supply
value, not instalment size; at50000 ordinary15% remains active. Royalties have
no such threshold. Final liability under Law27 is booked once on gross receipts.
See owners/KH/PRIVATE_RECEIPTS_LAW.md for URLs/hashes, year and condition mapping.
-/
namespace KhGlobal.PrivateReceipts
open TaxKernel TaxKernel.Global Lean

def rawIncome (g : CanonGlobal) (k : Nat) : Json :=
  (TaxKernel.K.«incomes».arr g.raw).toList.getD k Json.null

def whole (j : Json) (key : String) : Except String Int := do
  match j.getObjVal? key with
  | .ok (.num n) =>
    let d : Int := (10 : Int) ^ n.exponent
    if n.mantissa < 0 || n.mantissa % d != 0 then
      throw (key ++ " requires nonnegative whole KHR")
    return n.mantissa / d
  | _ => throw (key ++ " requires a numeric amount")

def flatTax (amount : Int) : Except String Int := do
  if amount % 20 != 0 then throw "fractional KHR final withholding: rounding precision has not been established"
  return amount * 3 / 20

def serviceTax (j : Json) (amount : Int) : Except String Int := do
  let xs := TaxKernel.K.«serviceSupplies».arr j
  if xs.isEmpty then throw "serviceSupplies with full grossValue and recognizedAmount are required"
  let records ← xs.toList.mapM fun x => do
    let recognized ← whole x "recognizedAmount"
    if recognized == 0 then return (0, 0)
    let value ← whole x "grossValue"
    if recognized > value then throw "recognizedAmount exceeds the full service-supply grossValue"
    let tax ← if value < 50000 then pure 0 else flatTax recognized
    return (recognized, tax)
  if records.foldl (fun total r => total + r.1) 0 != amount then
    throw "serviceSupplies recognized amounts do not sum to annual service income"
  return records.foldl (fun total r => total + r.2) 0

def applicable (g : CanonGlobal) (i : Income) : Bool :=
  g.entity != .company && (i.kind == .royalty || i.kind == .services) && i.amount != 0

def amount (g : CanonGlobal) (i : Income) (k : Nat) : Except String Int := do
  if i.person ≥ g.household.adults.length then throw "recipient index has no household adult"
  let adult := g.household.adults.getD i.person {}
  let aj := (TaxKernel.K.«adults».arr g.household.raw).toList.getD i.person Json.null
  if !TaxKernel.K.«taxResident».bool aj true then throw "nonresident receipts and treaty treatment are not computed"
  if TaxKernel.K.«selfAssessmentTaxpayer».bool aj false || adult.selfEmployment != 0 then
    throw "self-assessment/business receipts require annual income-tax and credit treatment"
  if i.foreign then throw "foreign-source receipts are not computed"
  if i.amount < 0 then throw "negative gross receipts are outside the input contract"
  let raw := rawIncome g k
  if TaxKernel.K.«payer».str raw != "residentSelfAssessment" then
    throw "resident self-assessment business payer classification is required"
  if i.kind == .royalty then flatTax i.amount else serviceTax raw i.amount

def family : Family :=
  { name := "1100 final tax on private royalties and services", covers := [.pit],
    run := fun _ g _ => g.incomes.zipIdx.flatMap fun (i,k) =>
      if !applicable g i then [] else
      match amount g i k with
      | .error _ => []
      | .ok tax =>
        if tax == 0 then [] else
        let label := if i.kind == .royalty then "Final tax on royalties" else "Final tax on service receipts"
        [charge .pit label i.amount id (fun _ => tax) (event := s!"income {k + 1}")
          (statute := "Law on Taxation 2023 arts25,27; Prakas578/2024 arts43,44(1)(a)-(b),46,47,67; 15% gross final private-resident royalty/service receipts; service supplies valued below50000KHR exempt; full supply value determines exemption, not instalment size; supplied withholding is not credited again")] }

def unsupported (g : CanonGlobal) : List String :=
  g.incomes.zipIdx.flatMap fun (i,k) =>
    if !applicable g i then [] else
    match amount g i k with
    | .ok _ => []
    | .error why => [s!"private receipt income {k + 1} not computed: " ++ why]

def wrapModel (m : GlobalModel) : GlobalModel :=
  { m with
    families := m.families ++ [family],
    unsupported := fun args g => m.unsupported args g ++ unsupported g }
def wrap (d : DatedModel) : DatedModel :=
  { d with base := wrapModel d.base, years := d.years.map wrapModel }
end KhGlobal.PrivateReceipts
