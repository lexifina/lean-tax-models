import CuGlobal.Pit
import CuGlobal.VehicleSales
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
Cuba: occasional personal cash prizes, 2025 and 2026.
Ley113art42: "premios en efectivo ... cuatro por ciento (4 %), sin deducción alguna".
Art41 excludes systematic economic activity. DL93art36(c)/46.1 separates annual declaration
and payment within "treinta (30) días naturales ... recibir los premios en efectivo".
Annual continuation: Ley174art61 (2025), Ley181art45 (2026).
Sources, hashes, original quotations and scope: owners/CU/FIXES.md CU-14; SOURCES.json.
-/
namespace CuGlobal.CashPrizes
open TaxKernel TaxKernel.Global AmerCommon Lean

def rawIncome (g : CanonGlobal) (n : Nat) : Json :=
  ((TaxKernel.K.«incomes».arr g.raw)[n]?).getD Json.null

def isCashPrize (i : Income) (j : Json) : Bool :=
  i.kind == .other && (TaxKernel.K.«kind».str j == "cashPrize" ||
    (TaxKernel.K.«kind».str j == "other" && TaxKernel.K.«cuIncomeSource».str j == "cashPrize"))

def active (i : Income) (j : Json) : Bool := i.amount != 0 || i.withheld != 0 || TaxKernel.K.«foreignTaxPaid».int j != 0

def ordinaryResident (g : CanonGlobal) (i : Income) (j : Json) : Bool :=
  let adult := ((TaxKernel.K.«adults».arr g.household.raw)[i.person]?).getD Json.null
  [g.raw, g.household.raw, adult, j].all fun x =>
    !TaxKernel.K.«nonResident».bool x && ["", "permanentResident"].contains (TaxKernel.K.«cuRecipientResidence».str x)

def issue (g : CanonGlobal) (i : Income) (j : Json) : Option String :=
  if TaxKernel.K.«cuIncomeSource».str j "cashPrize" != "cashPrize" ||
      TaxKernel.K.«cuIncomeActivity».str j "occasional" != "occasional" ||
      TaxKernel.K.«cuPrizeContext».str j "independent" != "independent" ||
      TaxKernel.K.«cuPrizeForm».str j "cash" != "cash" then
    some "income class outside occasional independent cash prizes"
  else if !ordinaryResident g i j then
    some "recipient residence outside ordinary resident personal-income scope"
  else if i.foreign || (!(TaxKernel.K.«sourceCountry».str j).isEmpty && (TaxKernel.K.«sourceCountry».str j).toUpper != "CU") ||
      TaxKernel.K.«currency».str j "CUP" != "CUP" then
    some "foreign prize or amount outside CUP input scope"
  else if i.withheld != 0 || TaxKernel.K.«foreignTaxPaid».int j != 0 then
    some "prize withholding or tax-credit treatment not modelled"
  else if (VehicleSales.wholeCount j "person" (some 0)).isNone || i.person >= g.household.adults.length then
    some "recipient person index invalid"
  else if i.amount < 0 then some "negative cash-prize receipt"
  else if !VehicleSales.validDate g j then some "receipt date invalid or outside the rule year"
  else none

def statute (g : CanonGlobal) : String :=
  "Ley113 arts19,41-42; DL93/2024 arts36(c),46.1; " ++
  (if g.year == 2026 then "Ley181 (2026) art45" else "Ley174 (2025) art61") ++
  "; occasional resident cash prize:4% of gross receipt, no deduction or repeated-prize rate increase"

def charges (g : CanonGlobal) : List Charge :=
  if g.entity != .household then [] else
  g.incomes.zipIdx.flatMap fun (i,n) =>
    let j := rawIncome g n
    if !isCashPrize i j || !active i j || (issue g i j).isSome then []
    else [charge .pit "Impuesto sobre Ingresos Personales (premio eventual en efectivo)" i.amount id
      (fun b => divR .down (400 * b) BP) (event := s!"income {n + 1}") (statute := statute g)]

def unsupportedIncome (g : CanonGlobal) (i : Income) (n : Nat) : List String :=
  if !active i (rawIncome g n) then [] else
  match issue g i (rawIncome g n) with
    | none => []
    | some why => [s!"1100 income {n + 1} (cash prize): {why}; not computed"]

end CuGlobal.CashPrizes
