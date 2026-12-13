import ArGlobal.Consumption

/-! # Argentina 2026: impuesto interno sobre seguros (builder 5, research I2 c2025/ar.json entry 11)

Ley 27.802 art. 195 repeals Ley 24.674 Tít. II Cap. V (seguros); art. 217: in force on publication (6.3.2026), the
repeal effective for premiums from 1.4.2026 (research: "repealed (0) from 2026-04-01; Jan-Mar 2026 the 2025 rates").
So the 2025 rules apply to purchases dated before 1.4.2026 (validTo exclusive), none after. -/

namespace ArGlobal.Y2026.Consumption
open TaxKernel TaxKernel.Global ArGlobal.Consumption

def segRules26 : List ExciseRule := segRules (some (TaxKernel.Global.CalDay.ymd 2026 4 1))
def segF26 : Family := segFor segRules26

def segDue (y : Nat) (s : Spend) (x : SpendX) : List Int :=
  ((segRules26.filter (·.appliesTo y s x)).take 1).map (·.dutyOn s x)

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard segDue 2026 { good := .insurance, amount := 10010 } { date := (TaxKernel.Global.DateIn.day (TaxKernel.Global.CalDay.ymd 2026 3 31)) } == [10]
#guard segDue 2026 { good := .insurance, amount := 10010 } { date := (TaxKernel.Global.DateIn.day (TaxKernel.Global.CalDay.ymd 2026 4 1)) } == []
#guard segDue 2026 { good := .insurance, amount := 12300 } { date := (TaxKernel.Global.DateIn.day (TaxKernel.Global.CalDay.ymd 2026 2 1)), imported := true } == [2300]

end ArGlobal.Y2026.Consumption
