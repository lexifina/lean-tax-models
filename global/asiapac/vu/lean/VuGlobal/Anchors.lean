import VuGlobal.Consumption
import VuGlobal.ConsumptionTaxConcepts

/-!
# VuGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/vu_vat_cap247_s011.md (sha256 ce94768d18060b9e, offset 21), in force: VAT Act Cap 247 s.11(1), current consolidated text (vanuatu-law mirror, laws/cap-247-value-added-tax/s-011.md @46a4aa6), in force 2026: 15 %; 11500 incl. VAT -> 1500: "The rate of value added tax will be 15 % of –". Reviewed.C. -/
theorem anchor_VuGlobal_Consumption_vat : VuGlobal.Consumption.vat.embedded { good := .other, amount := 11500 } = 1500 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/vu_vat_cap247_s012.md (sha256 7f5376746eb5b6ef, offset 395), in force: VAT Act Cap 247 s.12(1)(a), current consolidated text (mirror s-012.md @46a4aa6), in force 2026: registration threshold VT 4 000 000: "has exceeded four million vatu". Reviewed.C. -/
theorem anchor_VuGlobal_Consumption_vat_threshold : VuGlobal.Consumption.vat.threshold = 4000000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/vu_excise_act_cap290_consolidated_2015.txt (sha256 6ecb809b24d59148, offset 60378), in force: Excise Act Cap 290 Consolidated Edition 2015 Schedule items 80-84, 92-93 (beer 140/300, wine 300, spirits 420/1 200 VT/lt); no later change to these rows in Act 34/2021; in force 2026: 10 l beer at 9.99 % -> 1400: "2203.00.10 - - - Less than 10% by volume of 140 VT/lt". Reviewed.C. -/
theorem anchor_VuGlobal_Consumption_exciseRules : VuGlobal.Consumption.dx 2026 { good := .beer, amount := 0, quantity := 10000, abvBp := 999 } { date := (TaxKernel.Global.DateIn.day (TaxKernel.Global.CalDay.ymd 2026 3 1)) } = [1400] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/vu_excise_amendment_act_34_2021_ocr.txt (sha256 cfcc233aae19598c, offset 2593), in force: Excise (Amendment) Act No. 34 of 2021 s.(b) (in force 1.1.2022, no later amendment found), in force 2026: cigarettes 25 VT per stick; 20 sticks -> 500: "2402.20.00 and 2402.90.00, substitute “25 VT/stk”". Reviewed.C. -/
theorem anchor_VuGlobal_Consumption_exciseRules_cig : VuGlobal.Consumption.dx 2026 { good := .cigarettes, amount := 0, quantity := 20000 } { date := (TaxKernel.Global.DateIn.day (TaxKernel.Global.CalDay.ymd 2026 3 1)) } = [500] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/vu_vat_cap247_s012.md (sha256 7f5376746eb5b6ef, offset 395), in force: VAT Act Cap 247 s.12(1)(a) in force 2026: turnover above VT 4 000 000 makes the supplier liable to register (the model passes a sentinel turnover to the VAT family); 4000001 -> registered: "has exceeded four million vatu". Reviewed.C. -/
theorem anchor_VuGlobal_ConsumptionTaxConcepts_adjusted : (VuGlobal.ConsumptionTaxConcepts.adjusted 4000000 false { id := "c", entity := .company, household := { id := "c" }, raw := json% {"company": {"consumptionTaxThresholdTurnover": 4000001}} }).company.turnover = 1000000000000000 := by decide
