import VuGlobal.Consumption
import VuGlobal.ConsumptionTaxConcepts

/-! Exact-value pins for the VAT registration step (VAT Act Cap 247 s.12(1)(a), "has exceeded four million vatu",
saved as `law/vu_vat_cap247_s012.md`). The country's `main` passes `VuGlobal.Consumption.vat.threshold` (anchored at
4 000 000) to `ConsumptionTaxConcepts.dated`. -/
namespace VuGlobal.Pins
open TaxKernel TaxKernel.Global Lean

def co (j : Json) : CanonGlobal := { id := "c", entity := .company, household := { id := "c" }, raw := json% {"company": $j} }

-- provenance: statute (VAT Act Cap 247 s.12(1)(a): turnover 4 000 001 > 4 000 000 -> liable to register; the model
-- hands the VAT family the sentinel turnover 10^15 so its own threshold test (4 000 000) charges the supplier)
#guard (VuGlobal.ConsumptionTaxConcepts.adjusted VuGlobal.Consumption.vat.threshold true (co (json% {"consumptionTaxThresholdTurnover": 4000001}))).company.turnover == 1000000000000000
-- provenance: statute (s.12(1)(a): exactly 4 000 000 has not "exceeded" four million vatu -> turnover 0, not registered)
#guard (VuGlobal.ConsumptionTaxConcepts.adjusted VuGlobal.Consumption.vat.threshold true (co (json% {"consumptionTaxThresholdTurnover": 4000000}))).company.turnover == 0
-- provenance: statute (VAT Act Cap 247 s.12 voluntary registration flag: a registered supplier is charged regardless
-- of turnover; sentinel 10^15)
#guard (VuGlobal.ConsumptionTaxConcepts.adjusted 4000000 true (co (json% {"consumptionTaxRegistered": true}))).company.turnover == 1000000000000000
-- provenance: property (registration flag ignored when the country does not allow it)
#guard (VuGlobal.ConsumptionTaxConcepts.adjusted 4000000 false (co (json% {"consumptionTaxRegistered": true}))).company.turnover == 0
-- provenance: statute (the sentinel exceeds the threshold: VAT on a 1 000 000 sale at 15 % = 150 000 once registered)
#guard VuGlobal.Consumption.vat.net { turnover := 1000000000000000, sales := [{ good := .other, net := 1000000 }] } == 150000
-- provenance: statute (s.12(1)(a) threshold used by main = 4 000 000)
#guard VuGlobal.Consumption.vat.threshold == 4000000

end VuGlobal.Pins
