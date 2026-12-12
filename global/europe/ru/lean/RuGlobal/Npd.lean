import RuGlobal.HouseholdConcepts
import TaxKernel.Keys
import TaxKernel.KeyRead

/-! NPD rates and remaining lifetime deduction; 422-FZ arts.10,12.
Official: http://kremlin.ru/acts/bank/43826/print, consolidated through04.08.2026.
Hash and all conditions: owners/RU/NPD_SOURCE.md. Both2025/2026.
The existing RU simplifiedRegime selection declares NPD eligibility; this module
adds no eligibility inference. Both customer receipts and opening balance are facts. -/
namespace RuGlobal.Npd
open TaxKernel TaxKernel.Global Lean
open RuGlobal.HouseholdConcepts

def mentioned (a : Json) : Bool :=
  TaxKernel.K.«ruNpdBusinessReceipts».int a != 0 || TaxKernel.K.«ruNpdDeductionRemaining».int a != 0

def valid (a : Json) : Bool :=
  (a.getObjValAs? Int "businessRevenue").toOption.isSome &&
  (a.getObjValAs? Int "ruNpdBusinessReceipts").toOption.isSome &&
  (a.getObjValAs? Int "ruNpdDeductionRemaining").toOption.isSome &&
  0 ≤ TaxKernel.K.«businessRevenue».int a &&
  0 ≤ TaxKernel.K.«ruNpdBusinessReceipts».int a && TaxKernel.K.«ruNpdBusinessReceipts».int a ≤ TaxKernel.K.«businessRevenue».int a &&
  0 ≤ TaxKernel.K.«ruNpdDeductionRemaining».int a && TaxKernel.K.«ruNpdDeductionRemaining».int a ≤ 10000

def tax (receipts business remaining : Int) : Int :=
  -- art.10: "4 процента" / "6 процентов"; art.12: "1 процента" / "2 процентов".
  let privateReceipts := receipts - business
  let gross := (privateReceipts * 400 + business * 600) / 10000
  let deduction := min remaining ((privateReceipts * 100 + business * 200) / 10000)
  gross - deduction

def inYear (g : CanonGlobal) : Bool := g.year == 2025 || g.year == 2026

def charges (g : CanonGlobal) : List Charge :=
  if g.entity == .company || !inYear g then [] else
  ((TaxKernel.K.«adults».arr (hhJ g)).toList).zipIdx.filterMap fun (a, i) =>
    if !mentioned a || !valid a || !npd a then none else
    let receipts := TaxKernel.K.«businessRevenue».int a
    let due := tax receipts (TaxKernel.K.«ruNpdBusinessReceipts».int a) (TaxKernel.K.«ruNpdDeductionRemaining».int a)
    let delta := due - receipts * 400 / 10000
    if delta == 0 then none else
    some (flatCharge .pit "НПД: расчет по категориям покупателей и остаток вычета" delta
      (event := s!"adult {i + 1}")
      (statute := "422-ФЗ ст.10(1)-(2),12(1)-(3):4%/6%;1%/2% deduction accrual limited to unused lifetime balance; adjustment to existing4% line;2025/2026")
      (base := receipts))

def family : Family :=
  { name := "1100 НПД: категории покупателей и остаток вычета",
    covers := [.pit], run := fun _ g _ => charges g }

def notes (g : CanonGlobal) : List String :=
  let people := ((TaxKernel.K.«adults».arr (hhJ g)).toList).filter mentioned
  if people.isEmpty then [] else
  if !inYear g || people.any (fun a => !valid a || !npd a) then
    ["1100 NPD detail requires the existing eligible NPD election, supported year, and both valid adult ruNpdBusinessReceipts and ruNpdDeductionRemaining amounts; ordinary tax treatment retained where NPD is inapplicable (grade C)"]
  else
    ["1100 NPD detail uses declared eligible cash receipts/customer mix and opening unused deduction balance; annual whole-RUB aggregation, not monthly receipt/refund reconstruction; registration, territorial eligibility and excluded incomes are not inferred"]

def model (m : GlobalModel) : GlobalModel :=
  { m with
    families := m.families ++ [family]
    unsupported := fun args g => m.unsupported args g ++ notes g }

def dated (d : DatedModel) : DatedModel :=
  { d with base := model d.base, years := d.years.map model }

end RuGlobal.Npd
