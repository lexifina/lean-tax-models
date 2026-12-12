import KhGlobal.Minimum
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Cambodia: resident private interest, 2025 and 2026

National rules: Law on Taxation 2023 arts 25,27; Prakas 578/2024
arts 3(10),43,44(1)(c),44(3)–(4),46,47,67, effective 1 January 2025.
Art44: «អត្រា ៦ (ប្រាំមួយ) ភាគរយ ... គណនីបញ្ញើមានកាលកំណត់» (6%, fixed);
«អត្រា ៤ (បួន) ភាគរយ ... គណនីបញ្ញើគ្មានកាលកំណត់» (4%, non-fixed).
Art44(1)(c): «អត្រា ១៥ (ដប់ប្រាំ) ភាគរយ» (15%, resident self-assessment
non-bank payer). Only ordinary private loans are supported in this branch;
securities and their separate incentives are outside it.
Law art27 makes art25 withholding final for resident persons outside
self-assessment. Bank means the statutory banking/financial institution class,
including qualifying microfinance institutions, operating domestically.

Each income amount is gross before withholding. This books final recipient
liability once, not cash still payable after the declared income.withheld amount.
No business-income credit or nonresident/treaty computation is attempted.
Versions, official URLs/hashes, Khmer conditions and scope: owners/KH/BANK_INTEREST_LAW.md and NONBANK_INTEREST_LAW.md.
-/

namespace KhGlobal.BankInterest
open TaxKernel TaxKernel.Global Lean

def applicable (g : CanonGlobal) (i : Income) : Bool :=
  g.entity != .company && i.kind == .interest && i.amount > 0

def amount (g : CanonGlobal) (i : Income) (k : Nat) : Except String Int := do
  if i.person ≥ g.household.adults.length then throw "recipient index has no household adult"
  let adult := (g.household.adults.getD i.person {})
  let aj := (TaxKernel.K.«adults».arr g.household.raw).toList.getD i.person Json.null
  if !TaxKernel.K.«taxResident».bool aj true then throw "nonresident interest and treaty treatment are not computed"
  if TaxKernel.K.«selfAssessmentTaxpayer».bool aj false || adult.selfEmployment != 0 then
    throw "self-assessment/business interest needs annual income-tax and credit treatment"
  if i.foreign then throw "foreign-source interest is outside the domestic-bank branch"
  let raw := (TaxKernel.K.«incomes».arr g.raw).toList.getD k Json.null
  let bp ← if TaxKernel.K.«payer».str raw == "residentSelfAssessmentNonBank" then do
      if TaxKernel.K.«interestInstrument».str raw != "privateLoan" then
        throw "interestInstrument privateLoan is required; securities and their incentives are not computed"
      pure (1500 : Int)
    else if TaxKernel.K.«payer».str raw == "domesticBank" then
      match TaxKernel.K.«depositTerm».str raw with
      | "fixed" => pure (600 : Int)
      | "nonFixed" => pure 400
      | _ => throw "depositTerm fixed/nonFixed is required"
    else throw "domestic-bank payer classification is absent or outside this branch"
  if (i.amount * bp) % BP != 0 then
    throw "fractional KHR withholding: rounding precision has not been established"
  return i.amount * bp / BP

def statute : String :=
  "Law on Taxation 2023 arts 25,27; Prakas 578/2024 arts 3(10),43,44(3)-(4),46,47,67; final withholding on gross domestic-bank interest of a resident outside self-assessment; fixed term 6%, non-fixed 4%; declared withholding is not deducted a second time"

def family : Family :=
  { name := "1100 final tax on private bank-deposit interest", covers := [.pit],
    run := fun _ g _ => g.incomes.zipIdx.flatMap fun (i,k) =>
      if !applicable g i then [] else
      match amount g i k with
      | .error _ => []
      | .ok tax =>
        let raw := (TaxKernel.K.«incomes».arr g.raw).toList.getD k Json.null
        let nonbank := TaxKernel.K.«payer».str raw == "residentSelfAssessmentNonBank"
        let label := if nonbank then "Final tax on non-bank loan interest" else "Final tax on bank-deposit interest"
        let citation := if nonbank then
          "Law on Taxation 2023 arts 25(1)(a),27; Prakas 578/2024 arts 43,44(1)(c),46,47,67; 15% final withholding on gross private-loan interest from a resident self-assessment non-bank business to a resident outside self-assessment; declared withholding is not deducted a second time"
          else statute
        [charge .pit label i.amount id
          (fun _ => tax) (event := s!"income {k + 1}") (statute := citation)] }

/-- A household aggregate lacks the receipt facts required by the sourced rules.
Keep this limitation visible after both dated plans; no zero liability is implied. -/
def aggregateUnsupported (g : CanonGlobal) : List String :=
  if g.entity != .company && g.household.interest != 0 then
    ["aggregate interest not computed: receipt-level payer, instrument, source and recipient facts are required; supply classified incomes records"]
  else []

def unsupported (g : CanonGlobal) : List String :=
  aggregateUnsupported g ++ g.incomes.zipIdx.flatMap fun (i,k) =>
    if !applicable g i then [] else
    match amount g i k with
    | .ok _ => []
    | .error why => [s!"interest income {k + 1} not computed: " ++ why]

def wrapModel (m : GlobalModel) : GlobalModel :=
  { m with
    families := m.families ++ [family],
    unsupported := fun args g => m.unsupported args g ++ unsupported g }
def wrap (d : DatedModel) : DatedModel :=
  { d with base := wrapModel d.base, years := d.years.map wrapModel }

end KhGlobal.BankInterest
