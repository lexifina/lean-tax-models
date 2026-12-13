import MmTax.Basic

/-!
# MmTax: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mm_utl2026_ndsc18_2026.txt (sha256 463000e0cc15d0a3, offset 32294), in force: Union Taxation Law 2026 (NDSC Law 18/2026, 15.3.2026), in force 1.4.2026 (FY 2026-27); official IRD PDF, pdftotext layer (Burmese legacy-font garbling; digits legible). s.19(c) schedule: 0-2,000,000 0 %; 2,000,001-10,000,000 5 %; 10,000,001-30,000,000 10 %; 30,000,001-50,000,000 15 %; 50,000,001-70,000,000 20 %; above 25 %. Conditions: resident individual salary income: modelled.: "၁ ၁ ၂,၀၀၀,၀၀၀ ၀ ရ ခုငန ် ှုန််း ၂ ၂,၀၀၀,၀၀၁ ၁၀,၀၀၀,၀၀၀ ၅ ရ ခုငန ် ှုန််း ၃ ၁၀,၀၀၀,၀၀၁ ၃၀,၀၀၀,၀၀၀ ၁၀ ရ ခုငန ် ှုန််း ၄ ၃၀,၀၀၀,၀၀၁ ၅၀,၀၀၀,၀၀၀ ၁၅ ရ ခုငန ် ှုန််း ၅ ၅၀,၀၀၀,၀၀၁ ၇၀,၀၀၀,၀၀၀ ၂၀ ရ ခုငန ် ှုန််". Reviewed.B. -/
-- provenance: statute (UTL 2026 s.19(c) table: ၂,၀၀၀,၀၀၀ / ၁၀,၀၀၀,၀၀၀ / ၃၀,၀၀၀,၀၀၀ ... at 0/5/10/15/20/25 %)
theorem anchor_MmTax_sched_o5b : MmTax.sched = TaxKernel.Schedule.ofList [(0, 0), (2000000, 500), (10000000, 1000), (30000000, 1500), (50000000, 2000), (70000000, 2500)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mm_utl2026_ndsc18_2026.txt (sha256 463000e0cc15d0a3, offset 31182), in force: Union Taxation Law 2026 (NDSC Law 18/2026, 15.3.2026), in force 1.4.2026 (FY 2026-27); official IRD PDF, pdftotext layer (Burmese legacy-font garbling; digits legible). s.19(a): no income tax where annual salary is up to 48 lakh (4,800,000) kyat. Conditions: salary head only: modelled.: "လစ မှ နှစ်တစ်နှစ်အတွင်း် ဝင်ပငွ ြ် ၄၈ သန််းအ ရရှသူပဖစ်လျှင် ". Reviewed.B. -/
-- provenance: statute (UTL 2026 s.19(a) ကျပ် ၄၈ သိန်း = 48 x 100,000 kyat)
theorem anchor_MmTax_salaryExempt_o5b : MmTax.salaryExempt = 48 * 100000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mm_utl2026_ndsc18_2026.txt (sha256 463000e0cc15d0a3, offset 33712), in force: Union Taxation Law 2026 (NDSC Law 18/2026, 15.3.2026), in force 1.4.2026 (FY 2026-27); official IRD PDF, pdftotext layer (Burmese legacy-font garbling; digits legible). s.20: basic allowance 20 % of each income class, maximum 100 lakh (10,000,000) kyat per year. Conditions: per income class: modelled for salary.: "ဝင်ပငွအမ ြုံ်းအစ ်းတစ်ခုစီ၏ ၂၀ ရ ခုငန ် ှုန််းနှင် ညီမျှပသ ပငွ ပဖစ်ရမည်။ သရ ုေ့ တွင် နှစ်တစ်နှစ်အတွ ် အပပခခသ ်သ ခွင် ခွင်ပြြုံပငွစုစုပြေါင််းသည် ြ်သန််း ၁၀၀ ်မြုပစရ။ ၂၁။ ဝင်ပငွခွန်ဥြပေ ြုေမ ် ၆ ြုေမ ် ခွ ( ) ြုေမ ် ခွငယ် (၂) အရ သ ်သ ခွင် ခွင်ပြြုံပငွမှ ပအ ်ြေါ". Reviewed.B. -/
-- provenance: statute (UTL 2026 s.20: ၂၀ ရာခိုင်နှုန်း, cap ကျပ်သိန်း ၁၀၀; worked: 20 % x 40,000,000 = 8,000,000; 20 % x 100,000,000 = 20,000,000 > cap 10,000,000)
theorem anchor_MmTax_basicRelief_o5b : MmTax.basicRelief 100000000 = 100 * 100000 ∧ MmTax.basicRelief 40000000 = 8000000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mm_utl2026_ndsc18_2026.txt (sha256 463000e0cc15d0a3, offset 34028), in force: Union Taxation Law 2026 (NDSC Law 18/2026, 15.3.2026), in force 1.4.2026 (FY 2026-27); official IRD PDF, pdftotext layer (Burmese legacy-font garbling; digits legible). s.21(b): spouse allowance 10 lakh (1,000,000) kyat. Conditions: spouse living together: input flag.: "(ခ) အမ်ပ င်ဖ ်တစ်ဦ်းအတွ ်သ လျှင် ြ် ၁၀ သန််း၊ (ဂ) ". Reviewed.B. -/
-- provenance: statute (UTL 2026 s.21(b) ကျပ် ၁၀ သိန်း = 10 x 100,000)
theorem anchor_MmTax_spouseRelief_o5b : MmTax.spouseRelief = 10 * 100000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mm_utl2026_ndsc18_2026.txt (sha256 463000e0cc15d0a3, offset 34074), in force: Union Taxation Law 2026 (NDSC Law 18/2026, 15.3.2026), in force 1.4.2026 (FY 2026-27); official IRD PDF, pdftotext layer (Burmese legacy-font garbling; digits legible). s.21(c): 5 lakh (500,000) kyat per child. Conditions: child per s.21 definitions: input (children list).: "(ဂ) သ ်းသမီ်းတစ်ဦ်းလျှင် ြ် ၅ သန််းစီ။ ၂". Reviewed.B. -/
-- provenance: statute (UTL 2026 s.21(c) ကျပ် ၅ သိန်းစီ = 5 x 100,000)
theorem anchor_MmTax_childRelief_o5b : MmTax.childRelief = 5 * 100000 := by decide
