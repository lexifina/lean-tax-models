import MmGlobal.Consumption
import MmGlobal.Corporate
import MmGlobal.Qualified2026
import MmGlobal.Y2026.Consumption
import MmGlobal.Y3Income5

/-!
# MmGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mm_utl2026_ndsc18_2026.txt (sha256 463000e0cc15d0a3, offset 5465), in force: Union Taxation Law 2026 (NDSC Law 18/2026, 15.3.2026), in force 1.4.2026 (FY 2026-27); official IRD PDF, pdftotext layer (Burmese legacy-font garbling; digits legible). s.11 table item 1 cigarettes (a) 15 kyat per stick up to 1000 kyat/pack of 20, (b) 28 kyat 1001-2000, (c) 31 kyat from 2001; item 2 liquor (a) 287 kyat/litre for value 700-2500. Conditions: price band by pack value: modelled; per-litre value bands: modelled.: "ပရ င််းပစ ်း ၁၅ ြ် ၁၀၀၀ ြ်အ အဆင် ပဖစ်လျှ". Reviewed.B. -/
-- provenance: statute (UTL 2026 s.11 items 1(a)-(c) ၁၅/၂၈/၃၁ kyat per stick, item 2(a) ၂၈၇ kyat per litre)
theorem anchor_MmGlobal_Y2026_Consumption_mmSgt26_o5b : (MmGlobal.Y2026.Consumption.mmSgt26.map (·.perUnitNum)).take 3 = [15, 28, 31] ∧ ((MmGlobal.Y2026.Consumption.mmSgt26.drop 3).map (·.perUnitNum)).take 1 = [287] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mm_utl2026_ndsc18_2026.txt (sha256 463000e0cc15d0a3, offset 20878), in force: Union Taxation Law 2026 (NDSC Law 18/2026, 15.3.2026), in force 1.4.2026 (FY 2026-27); official IRD PDF, pdftotext layer (Burmese legacy-font garbling; digits legible). s.14(b)-(c) commercial tax 5 %; s.14(g)-(h) 3 % (reduced); s.15(b) registration threshold 500 lakh (50,000,000) kyat sales/services a year. Conditions: goods/services classes: modelled coarsely.: "ပ င််း ၅ ရ ခုငန ် ှုန််းပဖင် ုန်သွယ်လုြ်ငန််းခွန် ". Reviewed.B. -/
-- provenance: statute (UTL 2026 s.14(b) ၅ ရာခိုင်နှုန်း, s.14(g) ၃ ရာခိုင်နှုန်း, s.15(b) ကျပ်သိန်း ၅၀၀)
theorem anchor_MmGlobal_Consumption_vat_o5b : MmGlobal.Consumption.vat.threshold = 500 * 100000 ∧ MmGlobal.Consumption.vat.standard = 5 * 100 ∧ MmGlobal.Consumption.vat.reduced = 3 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mm_utl2026_ndsc18_2026.txt (sha256 463000e0cc15d0a3, offset 9697), in force: Union Taxation Law 2026 (NDSC Law 18/2026, 15.3.2026), in force 1.4.2026 (FY 2026-27); official IRD PDF, pdftotext layer (Burmese legacy-font garbling; digits legible). s.11 table item 13: petrol, diesel, jet fuel 5 % of the specified price. Conditions: fuel kind: modelled.: "၁၃ ပရနဆီ၊ ဓ တ်ဆီ၊ ေီဇယ် ၅ ရ ခုငန ် ှုန််း ဆီ၊". Reviewed.B. -/
-- provenance: statute (UTL 2026 s.11 item 13 ၅ ရာခိုင်နှုန်း = 500 bp)
theorem anchor_MmGlobal_Consumption_adminBaseRules_o5b : (MmGlobal.Consumption.adminBaseRules.drop MmGlobal.Consumption.mmSgt25.length).map (·.adValoremBp) = [5 * 100, 5 * 100] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mm_utl2026_ndsc18_2026.txt (sha256 463000e0cc15d0a3, offset 20878), in force: Union Taxation Law 2026 (NDSC Law 18/2026, 15.3.2026), in force 1.4.2026 (FY 2026-27); official IRD PDF, pdftotext layer (Burmese legacy-font garbling; digits legible). s.14(b): ordinary domestic goods/services 5 %. Conditions: category mapping: modelled.: "ပ င််း ၅ ရ ခုငန ် ှုန််းပဖင် ုန်သွယ်လုြ်ငန််းခွန် ". Reviewed.B. -/
-- provenance: statute (UTL 2026 s.14(b) ၅ ရာခိုင်နှုန်း = 500 bp)
theorem anchor_MmGlobal_Consumption_mmRate_o5b : MmGlobal.Consumption.mmRate .other "mmOrdinaryDomestic" = some (5 * 100) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mm_utl2026_ndsc18_2026.txt (sha256 463000e0cc15d0a3, offset 28434), in force: Union Taxation Law 2026 (NDSC Law 18/2026, 15.3.2026), in force 1.4.2026 (FY 2026-27); official IRD PDF, pdftotext layer (Burmese legacy-font garbling; digits legible). s.15(b)(1)-(2): commercial tax not due below 500 lakh (50,000,000) kyat a year of sales/services. Conditions: annual turnover: modelled; tax stays on above the limit (vat.threshold).: "ုတ်လုြ်ပရ င််းရပငွ စုစုပြေါင်း် ြ်သန််း ၅၀၀ တ". Reviewed.B. -/
-- provenance: statute (UTL 2026 s.15(b) ကျပ်သိန်း ၅၀၀ = 500 x 100,000)
theorem anchor_MmGlobal_Consumption_mmExemptStatus_o5b : MmGlobal.Consumption.vat.threshold = 500 * 100000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mm_utl2026_ndsc18_2026.txt (sha256 463000e0cc15d0a3, offset 35495), in force: Union Taxation Law 2026 (NDSC Law 18/2026, 15.3.2026), in force 1.4.2026 (FY 2026-27); official IRD PDF, pdftotext layer (Burmese legacy-font garbling; digits legible). s.23(a): companies 22 % of total net profit without s.6 reliefs. Conditions: Myanmar companies / foreign branches: modelled as one flat rate.: "အသ ်းတင် အပမတ်ဝင်ပငွအပြေါ် ၂၂ ရ ခုငန ် ှုန််းပဖင် ဝင်ပငွခွန်". Reviewed.B. -/
-- provenance: statute (UTL 2026 s.23(a) ၂၂ ရာခိုင်နှုန်း = 2200 bp)
theorem anchor_MmGlobal_Corporate_cit_o5b : MmGlobal.Corporate.cit.sched = TaxKernel.Schedule.flat (22 * 100) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mm_utl2026_ndsc18_2026.txt (sha256 463000e0cc15d0a3, offset 36302), in force: Union Taxation Law 2026 (NDSC Law 18/2026, 15.3.2026), in force 1.4.2026 (FY 2026-27); official IRD PDF, pdftotext layer (Burmese legacy-font garbling; digits legible). s.23(c): companies listed on the Yangon Stock Exchange 17 %; s.24(a): oil and gas sector 25 % (citOilGasBp). Conditions: listing and oil-gas status: input flags.: "အခပေါ် ၁၇ ရာခ င်နှု န်ုံး ခဖင ် ဝင်ခ ငွေ". Reviewed.B. -/
-- provenance: statute (UTL 2026 s.23(c) ၁၇ ရာခိုင်နှုန်း and s.24(a) ၂၅ ရာခိုင်နှုန်း)
theorem anchor_MmGlobal_Corporate_citChargeFor_o5b : MmGlobal.Corporate.citYsxBp = 17 * 100 ∧ MmGlobal.Corporate.citOilGasBp = 25 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mm_utl2026_ndsc18_2026.txt (sha256 463000e0cc15d0a3, offset 26287), in force: Union Taxation Law 2026 (NDSC Law 18/2026, 15.3.2026), in force 1.4.2026 (FY 2026-27); official IRD PDF, pdftotext layer (Burmese legacy-font garbling; digits legible). s.14(f)(2): internet services 15 %; s.14(b): ordinary 5 %. Conditions: internet-service category: input key.: "(၂) အင်တ န ်ဝန်ပဆ င်မှုလုြ်ငန််းမှရပငွအပြေါ် ၁၅ ရ ခုငန ် ှုန််းပဖင် ုန". Reviewed.B. -/
-- provenance: statute (UTL 2026 s.14(f)(2) ၁၅ ရာခိုင်နှုန်း; s.14(b) ၅ ရာခိုင်နှုန်း)
theorem anchor_MmGlobal_Qualified2026_rate_o5b : MmGlobal.Qualified2026.rate .communication "mmInternetService" = some (15 * 100) ∧ MmGlobal.Qualified2026.rate .other "mmOrdinaryDomestic" = some (5 * 100) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mm_utl2026_ndsc18_2026.txt (sha256 463000e0cc15d0a3, offset 40404), in force: Union Taxation Law 2026 (NDSC Law 18/2026, 15.3.2026), in force 1.4.2026 (FY 2026-27); official IRD PDF, pdftotext layer (Burmese legacy-font garbling; digits legible). s.27(b): individual capital gains 10 %; s.28: exempt when assets disposed in the year total under 100 lakh (10,000,000) kyat. Conditions: individual: modelled; asset total: modelled as the 'above' amount.: "နုငင ် ပခ ်းပငွအပြေါ် ၁၀ ရ ခုငန ် ှုန််းပဖင် ". Reviewed.B. -/
-- provenance: statute (UTL 2026 s.27(b) ၁၀ ရာခိုင်နှုန်း, s.28 ကျပ်သိန်း ၁၀၀)
theorem anchor_MmGlobal_Y3Income5_levies26_o5b : MmGlobal.Y3Income5.levies26.map (fun l => (l.rateNum, l.rateDen, l.above)) = [(1, 10, 100 * 100000)] := by decide
