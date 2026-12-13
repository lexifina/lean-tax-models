import MvTax.Basic

/-!
# MvTax: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mv_ita_25-2019_from20260831.md (sha256 691622676cc4c14c, offset 3784), in force: Income Tax Act (Law 25/2019), official consolidation in force from 2026-08-31 (mvlaw.gov.mv/en/legislations/294, law/mv_ita_25-2019_from20260831.md) s. 7 (ހ) table: « - /720,000 ... ނުވަތަ އެއަށްވުރެ ކުޑަ » 0 %; to 1,200,000 5.5 %; to 1,800,000 8 %; to 2,400,000 12 %; above 15 %. In force 2026 (table not changed by Law 11/2026). Conditions: resident individuals: modelled.: "- /720,000 (ހަތް ލައްކަ ވިހި ހާސް) ރުފިޔާ ނުވަތަ އެއަށްވުރެ ކުޑަ". Reviewed.b. -/
-- provenance: statute (ITA s. 7 (ހ) table: 0 / 5.5 / 8 / 12 / 15 % at 720,000 / 1,200,000 / 1,800,000 / 2,400,000)
theorem anchor_MvTax_sched_o6b : MvTax.sched = TaxKernel.Schedule.ofList [(0, 0), (720000, 550), (1200000, 800), (1800000, 1200), (2400000, 1500)] := rfl

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mv_ita_25-2019_from20260831.md (sha256 691622676cc4c14c, offset 84000), in force: Income Tax Act (Law 25/2019), official consolidation in force from 2026-08-31 (mvlaw.gov.mv/en/legislations/294, law/mv_ita_25-2019_from20260831.md) s. 54 (ހ) monthly table: 60,000 0 %; to 100,000 5.5 %; to 150,000 8 %; to 200,000 12 %; above 15 %. In force 2026.: "- /60,000 (ފަސްދޮޅަސް ހާސް) ރުފިޔާ ނުވަތަ އެއަށްވުރެ ކުޑަ". Reviewed.b. -/
-- provenance: statute (ITA s. 54 (ހ) monthly table 60,000 / 100,000 / 150,000 / 200,000)
theorem anchor_MvTax_monthly_o6b : MvTax.monthly = TaxKernel.Schedule.ofList [(0, 0), (60000, 550), (100000, 800), (150000, 1200), (200000, 1500)] := rfl

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mv_ita_25-2019_from20260831.md (sha256 691622676cc4c14c, offset 14144), in force: Income Tax Act (Law 25/2019), official consolidation in force from 2026-08-31 (mvlaw.gov.mv/en/legislations/294, law/mv_ita_25-2019_from20260831.md) s. 12: interest exempt « ޖުމްލަ - /5,000 (ފަސް ހާސް) ރުފިޔާއާ ހަމައަށް » (up to 5,000). In force 2026. Conditions: other interest kinds listed in s. 12: not modelled.: "ޖުމްލަ - /5,000 (ފަސް ހާސް) ރުފިޔާއާ ހަމައަށް". Reviewed.b. -/
-- provenance: statute (ITA s. 12: 5,000)
theorem anchor_MvTax_interestExempt_o6b : MvTax.interestExempt = 5000 := rfl

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mv_pension_8-2009_from20260521.md (sha256 b626ac92c5e2fe4b, offset 37662), in force: Pension Act (Law 8/2009), official consolidation in force from 2026-05-21 (Law 4/2026; law/mv_pension_8-2009_from20260521.md) s. 14 (ހ): employee « މަދުވެގެން %7 » (at least 7 % = 700 bp) of pensionable wage, ages 16 to 65. In force 2026. Conditions: pensionable wage read as wages: modelled (approximation); age 16-65: modelled.: "ޕެންޝަނަބަލް ވޭޖްގެ) މަދުވެގެން %7 އެމުވައްޒަފަކު". Reviewed.b. -/
-- provenance: statute (Pension Act s. 14 (ހ): 7 % = 700 bp)
theorem anchor_MvTax_pensionRate_o6b : MvTax.pensionRate = 700 := rfl
