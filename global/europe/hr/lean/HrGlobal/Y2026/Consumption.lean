import HrGlobal.Consumption
import TaxKernel.WellFormed

/-!
# HR 2026: PDV (5111), trošarine (5121) (builder 2, y2026 S3)

* **PDV** (research `y2026/research/hr.json` entry 1, B): TEDB VAT 2026: 25 / 13 / 5 % unchanged; the temporary 5 % on
  heating, natural gas and wood fuels (čl. 38 st. 4-5) extended from 31. 3. 2026 to 31. 3. 2027: the 2025 VAT (gas at
  5 %) holds all 2026.
* **Cigarettes** (research entry 3, B; TEDB HR 4044 situation 1. 7. 2026, `y2026/research/src/tedb/HR`): from
  1. 1. 2026 59,10 EUR per 1 000 + 34,0 %, at least 130,60 EUR per 1 000 (2025 H2: 56,10 / 124,20). The minimum's date
  is read as the specific rate's (TEDB gives the 1. 7. 2026 value only).
* **Beer, wine, spirits**: TEDB HR 4042 on 1. 7. 2026 as on 1. 7. 2025 (5,31 EUR per hl and % vol, 0, 796,34 EUR per hl
  of pure alcohol; secondary, B): the 2025 rates are reused.
* **Fuels**: the research gives only TEDB's 1. 7. 2026 value (petrol 442,31, gas oil 380,00 EUR / 1 000 l); the rates
  are set by government decrees that change during the year: not modelled for 2026 (grade C).
-/

namespace HrGlobal.Y2026.Consumption
open TaxKernel TaxKernel.Global HrGlobal.Consumption

def cig26 : ExciseRule :=
  { good := .cigarettes, name := "Trošarina na cigarete", perUnitNum := 5910, perUnitDen := 100000, adValoremBp := 3400,
    minNum := 13060, minDen := 100000, validFrom := some (TaxKernel.Global.CalDay.ymd 2026 1 1),
    statute := "Zakon o trošarinama čl. 87 st. 1, 3, 7, čl. 89 st. 1 (NN 106/18); Uredba o visini trošarine na duhanske prerađevine i duhanske proizvode čl. 3, 4, 8 (NN 158/2025, od 1.1.2026.): 59,10 EUR / 1 000 + 34 % maloprodajne cijene, min. 130,60 EUR / 1 000" }

def excise26 : Excise :=
  { rates := excise.rates.filter (fun r => r.good == .beer || r.good == .wine || r.good == .spirits) }

-- provenance: property (well-formedness of the parameter record)
theorem excise26_valid : TaxKernel.Global.Excise.wf excise26 = true := by decide

def vatStatute26 : String := vatStatute ++ "; 2026: 25 / 13 / 5 % unchanged, st. 4-5 extended to 31. 3. 2027 (TEDB VAT 2026, B)"

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "5111 Porez na dodanu vrijednost", covers := [.vat, .excise, .excise],
     run := fun args g prev =>
       (if g.consumption.isEmpty then [] else [vat.basketCharge g.consumption vatStatute26])
       ++ (if g.entity == .company && !g.company.sales.isEmpty then [vat.businessCharge g.company vatStatute26] else [])
       ++ excise26.charges g.consumption
       ++ cigaretteChargesWith [cig26] g "; exact component sum before whole-EUR reporting; https://narodne-novine.nn.hr/eli/sluzbeni/2025/158/2389" }]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if g.consumption.any (fun s => s.good == .petrol || s.good == .diesel || s.good == .heatingOil) then ["5121 HR fuel excise: carried forward, 2026 unverified (grade C; rates set by government decrees during the year)"] else [])
  ++ (if g.consumption.any (fun s => s.good == .electricity || s.good == .tobaccoOther) then ["5121 HR: excise on electricity and tobacco other than cigarettes not modelled"] else [])

-- 1 000 cigarettes at 300 EUR: 59,10 + 102,00 = 161,10 (2025 H2: 56,10 + 102,00 = 158,10); at 150 EUR: minimum 130,60 (124,20)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard cig26.dutyOn { good := .cigarettes, amount := 300, quantity := 1000000 } {} == 161
#guard gxDated1.dutyOn { good := .cigarettes, amount := 300, quantity := 1000000 } {} == 158
#guard cig26.dutyOn { good := .cigarettes, amount := 150, quantity := 1000000 } {} == 130
#guard gxDated1.dutyOn { good := .cigarettes, amount := 150, quantity := 1000000 } {} == 124
#guard excise26.duty { good := .beer, amount := 300, quantity := 100000, abvBp := 500 } == 26
#guard excise26.duty { good := .petrol, amount := 1700, quantity := 1000000 } == 0
#guard vat.embedded { good := .gas, amount := 105 } == 5

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard cigaretteDue2025 cig26 { good := .cigarettes, amount := 161, quantity := 600000 } == 90
#guard cigaretteDue2025 gxDated1 { good := .cigarettes, amount := 161, quantity := 600000 } == 88

end HrGlobal.Y2026.Consumption
