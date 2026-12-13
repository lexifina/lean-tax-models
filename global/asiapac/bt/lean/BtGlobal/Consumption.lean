import BtGlobal.Pit
import TaxKernel.Global2

/-!
# Bhutan 2025: consumption taxes (P1, first pass)

First pass (R3, 2026-11-21): Sales tax (to 31 Dec 2025) (grade C); Excise and green tax (grade C). Statutes, what was tried and what would unlock each are in results/taxes/Consumption.json.
-/

namespace BtGlobal.Consumption
open TaxKernel TaxKernel.Global

/-! ## Excise and green tax, 2025 (5121; 2025 fix, builder 6, research K bt 2, grade B)
Tax Act of Bhutan 2022 Schedule (BTC code, unit, CD, ST, GT; in force 8.11.2022): 2402.20.00 cigarettes containing tobacco
customs duty 10 %, sales tax 100 %, green tax 0 %. The sales tax on these lines is ad valorem on the assessable value
(import value and customs duty), which the input does not hold: computed on the price before the tax (grade B). Cigars and
other tobacco (also 100 %), aerated sweetened waters (50 %), passenger cars (by row) and the alcohol and fuel rows of the
Bhutan Trade Classification and Tariff Schedule 2022 (not read): listed. Repealed from 1.1.2026 by the Excise Tax Act of
Bhutan 2025 s. 5 (BtGlobal/Y2026/Consumption.lean). -/
def exciseRules : List ExciseRule :=
  [{ good := .cigarettes, name := "Excise tax (cigarettes: sales tax 100 %, Tax Act 2022)", adValoremBp := 10000,
     valueBase := .beforeTax, validTo := some (TaxKernel.Global.CalDay.ymd 2026 1 1),
     statute := "Tax Act of Bhutan 2022 Schedule, 2402.20.00 cigarettes: ST 100 %, GT 0 % (on the price before the tax; the assessable value is not in the input)" }]

def families : List Family :=
  [{ exciseRuleFamily "Excise and green tax" exciseRules with run := fun _ g _ => (exciseRuleCharges exciseRules g).filter (0 < ·.base) }]

def absent : List Absent :=
  []

def notes : List String := ["BT 5121: sales tax 100 % on cigarettes (Tax Act 2022 Schedule) on the price before the tax (B); other excisable lines listed; the general sales tax not modelled"]

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  (if g.consumption.isEmpty && g.company.sales.isEmpty then [] else ["5112 Sales tax: the general sales tax of Bhutan not modelled (see results/taxes/Consumption.json)"])
  ++ (if g.consumption.any (fun s => s.good == .tobaccoOther || s.good == .nonAlcoholic || s.good == .beer || s.good == .wine || s.good == .spirits || s.good == .petrol || s.good == .diesel) then ["5121 Excise and green tax: sales and green tax on cigars and other tobacco (100 %), aerated sweetened waters (50 %), alcohol and fuel not computed (grade C)"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard absent.length == 0
def dx (y : Nat) (s : Spend) (x : SpendX) : List Int := (exciseRules.filter (·.appliesTo y s x)).map (·.duty y s x)
-- 20 cigarettes at Nu 200: sales tax 100 % of the price before the tax = 100; none from 1.1.2026; beer not computed
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard dx 2025 { good := .cigarettes, amount := 200, quantity := 20000 } { date := (TaxKernel.Global.DateIn.day (TaxKernel.Global.CalDay.ymd 2025 12 31)) } == [100]
#guard dx 2025 { good := .cigarettes, amount := 200, quantity := 20000 } { date := (TaxKernel.Global.DateIn.day (TaxKernel.Global.CalDay.ymd 2026 1 1)) } == []
#guard dx 2025 { good := .beer, amount := 200, quantity := 10000, abvBp := 500 } { date := (TaxKernel.Global.DateIn.day (TaxKernel.Global.CalDay.ymd 2025 9 1)) } == []

end BtGlobal.Consumption
