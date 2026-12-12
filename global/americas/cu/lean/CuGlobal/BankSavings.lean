import CuGlobal.Pit
import CuGlobal.VehicleSales
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
Cuba: personal savings-account interest in Cuban banks, 2025 and 2026.
Ley113art18(i): "No están gravados ... los intereses bancarios por los depósitos en cuentas
 de ahorro en bancos de la República de Cuba". Art19 includes natural persons; no company rule.
Annual continuation: Ley174art61 (2025), Ley181art45 (2026).
The supplied savings/bank/source facts establish this exclusion, not generic interest or loans.
Official source versions, hashes, quotations and scope: owners/CU/FIXES.md CU-15; SOURCES.json.
-/
namespace CuGlobal.BankSavings
open TaxKernel TaxKernel.Global AmerCommon Lean

def rawIncome (g : CanonGlobal) (n : Nat) : Json :=
  ((TaxKernel.K.«incomes».arr g.raw)[n]?).getD Json.null

def candidate (i : Income) (j : Json) : Bool :=
  i.kind == .interest && !(TaxKernel.K.«cuInterestSource».str j).isEmpty

def active (i : Income) (j : Json) : Bool :=
  i.amount != 0 || i.withheld != 0 || TaxKernel.K.«foreignTaxPaid».int j != 0

def issue (g : CanonGlobal) (i : Income) (j : Json) : Option String :=
  if TaxKernel.K.«cuInterestSource».str j != "bankSavings" || !(["savings", "bankSavings"].contains (TaxKernel.K.«cuAccountType».str j "savings")) then
    some "savings-account interest classification not established"
  else if (TaxKernel.K.«cuBankCountry».str j).toUpper != "CU" || (TaxKernel.K.«sourceCountry».str j).toUpper != "CU" || i.foreign then
    some "domestic Cuban-bank and account-source facts absent or inconsistent"
  else if TaxKernel.K.«currency».str j "CUP" != "CUP" then some "amount outside CUP input scope"
  else if i.withheld != 0 || TaxKernel.K.«foreignTaxPaid».int j != 0 then
    some "savings-interest withholding or tax-credit treatment not modelled"
  else if (VehicleSales.wholeCount j "person" (some 0)).isNone || i.person >= g.household.adults.length then
    some "recipient person index invalid"
  else if i.amount < 0 then some "negative savings-interest amount"
  else if !VehicleSales.validDate g j then some "income date invalid or outside the rule year"
  else none

def statute (g : CanonGlobal) : String :=
  "Ley113 arts18(i),19; " ++
  (if g.year == 2026 then "Ley181 (2026) art45" else "Ley174 (2025) art61") ++
  "; supplied domestic savings account in a Cuban bank: personal interest not subject to income tax"

def charges (g : CanonGlobal) : List Charge :=
  if g.entity != .household then [] else
  g.incomes.zipIdx.flatMap fun (i,n) =>
    let j := rawIncome g n
    if !candidate i j || !active i j || (issue g i j).isSome then []
    else [charge .pit "Impuesto sobre Ingresos Personales (intereses de ahorro bancario no gravados)"
      i.amount (fun _ => 0) id (event := s!"income {n + 1}") (statute := statute g)]

def unsupportedIncome (g : CanonGlobal) (i : Income) (n : Nat) : List String :=
  if !active i (rawIncome g n) then [] else
  match issue g i (rawIncome g n) with
    | none => []
    | some why => [s!"1100 income {n + 1} (bank interest): {why}; not computed"]

end CuGlobal.BankSavings
