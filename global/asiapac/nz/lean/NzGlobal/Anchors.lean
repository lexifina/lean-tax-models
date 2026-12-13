import NzGlobal.Consumption
import NzGlobal.Corporate
import NzGlobal.HouseholdConcepts

/-!
# NzGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x100, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/nz_ita2007_sch_wb20260719.txt (sha256 d8d88dccfe9e39c8, offset 451328), in force: Income Tax Act 2007 (NZ) Schedule 1, legislation.govt.nz version via an archived copy 19.7.2026 (in force 2026): Part A cl. 2: "2 Taxable income: companies To the extent to which a company does not have a basic rate under clauses 3 to 9 , the basic rate of income tax for the company on each dollar of the company’s taxable income is 0.28 .". Reviewed. -/
theorem anchor_NzGlobal_Corporate_cit : NzGlobal.Corporate.cit.sched = TaxKernel.Schedule.flat (28 * 100) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/nz_ita2007_sch_wb20260719.txt (sha256 d8d88dccfe9e39c8, offset 462308), in force: Income Tax Act 2007 Schedule 1 Part D cl. 1 table 1 (legislation.govt.nz, an archived copy of 19.7.2026, law/nz_ita2007_sch_wb20260719.txt, A18): ESCT rate on each dollar of the employer contribution by the ESCT rate threshold amount: 0.105 to $18,720, 0.175 to $64,200, 0.300 to $93,720, 0.330 to $216,000, 0.390 above (threshold = wages + contribution; result in cents): "Part D Basic rates for withholding Basic rates for ESCT 1 Amount of tax for section RD 67 (a) For the purposes of section RD 67(a) , the amount of tax is determined by applying the relevant rate given by table 1 to each dollar of an employer’s superannuation contribution. Table 1 Row ESCT rate threshold amount Tax rate 1 $0 – $18,720 0.105 2 $18,721 – $64,200 0.175 3 $64,201 – $93,720 0.300 4 $93,". Reviewed. -/
theorem anchor_NzGlobal_HouseholdConcepts_nzEsctCents_a24 : NzGlobal.HouseholdConcepts.nzEsctCents (Lean.Json.mkObj [(TaxKernel.K.«wages».name, Lean.toJson (17720 : Int)), (TaxKernel.K.«employerPensionContribution».name, Lean.toJson (1000 : Int))]) = 1000 * 105 / 10 ∧ NzGlobal.HouseholdConcepts.nzEsctCents (Lean.Json.mkObj [(TaxKernel.K.«wages».name, Lean.toJson (17720 : Int)), (TaxKernel.K.«employerPensionContribution».name, Lean.toJson (1001 : Int))]) = 1001 * 175 / 10 ∧ NzGlobal.HouseholdConcepts.nzEsctCents (Lean.Json.mkObj [(TaxKernel.K.«wages».name, Lean.toJson (63200 : Int)), (TaxKernel.K.«employerPensionContribution».name, Lean.toJson (1000 : Int))]) = 1000 * 175 / 10 ∧ NzGlobal.HouseholdConcepts.nzEsctCents (Lean.Json.mkObj [(TaxKernel.K.«wages».name, Lean.toJson (63200 : Int)), (TaxKernel.K.«employerPensionContribution».name, Lean.toJson (1001 : Int))]) = 1001 * 300 / 10 ∧ NzGlobal.HouseholdConcepts.nzEsctCents (Lean.Json.mkObj [(TaxKernel.K.«wages».name, Lean.toJson (92720 : Int)), (TaxKernel.K.«employerPensionContribution».name, Lean.toJson (1000 : Int))]) = 1000 * 300 / 10 ∧ NzGlobal.HouseholdConcepts.nzEsctCents (Lean.Json.mkObj [(TaxKernel.K.«wages».name, Lean.toJson (92720 : Int)), (TaxKernel.K.«employerPensionContribution».name, Lean.toJson (1001 : Int))]) = 1001 * 330 / 10 ∧ NzGlobal.HouseholdConcepts.nzEsctCents (Lean.Json.mkObj [(TaxKernel.K.«wages».name, Lean.toJson (215000 : Int)), (TaxKernel.K.«employerPensionContribution».name, Lean.toJson (1000 : Int))]) = 1000 * 330 / 10 ∧ NzGlobal.HouseholdConcepts.nzEsctCents (Lean.Json.mkObj [(TaxKernel.K.«wages».name, Lean.toJson (215000 : Int)), (TaxKernel.K.«employerPensionContribution».name, Lean.toJson (1001 : Int))]) = 1001 * 390 / 10 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/gst1985_s008_mirror.md (sha256 9ae33dfb7c08610d, offset 200), in force: Goods and Services Tax Act 1985, PCO consolidation via lexifina/new-zealand-law@386dbc93; s 8(1) rate unchanged since 1 October 2010, s 51(1)(a) threshold; in force 2026. Conditions: registration threshold modelled as a turnover threshold; Order in Council larger amount: none.: "at the rate of 15% on the supply". Reviewed. -/
-- provenance: statute (GST Act 1985 s 8(1) 'at the rate of 15%' = 1500 bp)
theorem anchor_NzGlobal_Consumption_vat_rate_o6 : NzGlobal.Consumption.vat.standard = 1500 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/gst1985_s051_mirror.md (sha256 652f5b8544d79ffa, offset 455), in force: Goods and Services Tax Act 1985, PCO consolidation via lexifina/new-zealand-law@386dbc93; s 8(1) rate unchanged since 1 October 2010, s 51(1)(a) threshold; in force 2026. Conditions: registration threshold modelled as a turnover threshold; Order in Council larger amount: none.: "has exceeded $60,000". Reviewed. -/
-- provenance: statute (GST Act 1985 s 51(1)(a) 'has exceeded $60,000', dollars)
theorem anchor_NzGlobal_Consumption_vat_threshold_o6 : NzGlobal.Consumption.vat.threshold = 60000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ita2007_di05_mirror.md (sha256 ae8973b514b27ad4, offset 230), in force: Income Tax Act 2007 s DI 5(1), inserted with effect 22 May 2025 by the Taxation (Budget Measures) Act 2025 s 5, amended 30 March 2026 (2026 No 8 s 45); lexifina/new-zealand-law@386dbc93; in force 2026. Conditions: new investment asset: input (nzInvestmentBoostCost); contribution deduction (DI 5(2)(b)): not modelled; exclusions DI 2: input.: "0.2 × (expenditure − contribution)". Reviewed. -/
-- provenance: statute (ITA 2007 s DI 5(1) '0.2 × (expenditure − contribution)' = 20 %)
theorem anchor_NzGlobal_Corporate_investmentBoostPct_o6 : NzGlobal.Corporate.investmentBoostPct = 20 := by decide
