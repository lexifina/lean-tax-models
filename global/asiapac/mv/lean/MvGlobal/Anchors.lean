import MvGlobal.Corporate
import MvGlobal.Y2026.Model

/-!
# MvGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mv_ita_25-2019_from20260831.md (sha256 691622676cc4c14c, offset 5873), in force: Income Tax Act (Law 25/2019), official consolidation in force from 2026-08-31 (mvlaw.gov.mv/en/legislations/294, law/mv_ita_25-2019_from20260831.md) company table: first 500,000 0 %, « - /500,000 (ފަސް ލައްކަ) ރުފިޔާއަށްވުރެ މަތި » 15 %. In force 2026. Conditions: banks (25 %, separate private bankCit, flat 2500 bp, text « %25 (ފަންސަވީސް އިންސައްތަ) » read, not pinned from Anchors because the def is private): modelled by sector flag.: "- /500,000 (ފަސް ލައްކަ) ރުފިޔާއަށްވުރެ މަތި". Reviewed.b. -/
-- provenance: statute (ITA company table: 0 % to 500,000, 15 % above)
theorem anchor_MvGlobal_Corporate_cit_o6b : MvGlobal.Corporate.cit.sched = TaxKernel.Schedule.ofList [(0, 0), (500000, 1500)] := rfl

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mv_ita_25-2019_from20260831.md (sha256 691622676cc4c14c, offset 87926), in force: Income Tax Act (Law 25/2019), official consolidation in force from 2026-08-31 (mvlaw.gov.mv/en/legislations/294, law/mv_ita_25-2019_from20260831.md) s. 55 (ށ): non-resident contractor withholding « %10 (ދިހައެއް އިންސައްތަ) » from 2026-08-31 (Law 11/2026). The 5 % rate before 31.8.2026 is from the earlier consolidation, not saved: that branch is not pinned here. Conditions: payer carrying on business in the Maldives: not modelled (company entity assumed); contractor kind: modelled; date split: modelled.: "ކޮންޓްރެކްޓަރަކަށް ފައިސާއެއް ދައްކާނަމަ، ދިވެހިރާއްޖޭގައި ވަޒަންވެރިވެފައިނުވާ ފަރާތްތަކުގެ ވިތުހޯލްޑިންގ ޓެކުހުގެ ގޮތުގައި އެ ފައިސާގެ ޖުމްލައިން %10 (ދިހައެއް އިންސައްތަ) އުނިކުރަންވާނެއެވެ". Reviewed.b. -/
theorem anchor_MvGlobal_Y2026_contractorFamily26_o6b_doc : True := trivial
-- provenance: statute (ITA s. 55 (ށ) from 31.8.2026: 1,234,567 x 10 % = 123,456.7 -> 123,456 (integer division); undated record uses the end-2026 rate)
#guard ((MvGlobal.Y2026.contractorFamily26.run [] (match Lean.Json.parse "{\"id\": \"c\", \"schema\": \"global/2.0\", \"year\": 2026, \"entity\": \"company\", \"company\": {\"profit\": 0, \"paymentsAbroad\": [{\"kind\": \"contractor\", \"amount\": 1234567, \"date\": \"2026-09-15\"}]}}" with | .ok j => (match TaxKernel.Global.parseGlobal j with | .ok g => g | .error _ => default) | .error _ => default) []).map (·.due)) == [123456] && ((MvGlobal.Y2026.contractorFamily26.run [] (match Lean.Json.parse "{\"id\": \"c\", \"schema\": \"global/2.0\", \"year\": 2026, \"entity\": \"company\", \"company\": {\"profit\": 0, \"paymentsAbroad\": [{\"kind\": \"contractor\", \"amount\": 1234567}]}}" with | .ok j => (match TaxKernel.Global.parseGlobal j with | .ok g => g | .error _ => default) | .error _ => default) []).map (·.due)) == [123456]

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mv_pension_8-2009_from20260521.md (sha256 b626ac92c5e2fe4b, offset 37718), in force: Pension Act (Law 8/2009), official consolidation in force from 2026-05-21 (Law 4/2026; law/mv_pension_8-2009_from20260521.md) s. 14 (ހ): employer « ޕެންޝަނަބަލް ވޭޖްގެ މަދުވެގެން %7 » for employees aged 16 to 65. In force 2026. Conditions: age 16-65: modelled; pensionable wage = wages: modelled (approximation); s. 33 basic-wage rules, foreign employees: not modelled.: "ޕެންޝަނަބަލް ވޭޖްގެ މަދުވެގެން %7 އެމުވައްޒަފަކަށް ވަޒީފާދީފައިވާ ފަރާތުން". Reviewed.b. -/
theorem anchor_MvGlobal_Y2026_employerPensionFamily26_o6b_doc : True := trivial
-- provenance: statute (Pension Act s. 14 (ހ): age 30, wages 1,234,567 x 7 % = 86,419.69 -> 86,420 half-up; age 65: none)
#guard ((MvGlobal.Y2026.employerPensionFamily26.run [] (match Lean.Json.parse "{\"id\": \"h\", \"schema\": \"global/2.0\", \"year\": 2026, \"entity\": \"household\", \"household\": {\"adults\": [{\"age\": 30, \"wages\": 1234567}]}}" with | .ok j => (match TaxKernel.Global.parseGlobal j with | .ok g => g | .error _ => default) | .error _ => default) []).map (·.due)) == [86420] && ((MvGlobal.Y2026.employerPensionFamily26.run [] (match Lean.Json.parse "{\"id\": \"h\", \"schema\": \"global/2.0\", \"year\": 2026, \"entity\": \"household\", \"household\": {\"adults\": [{\"age\": 65, \"wages\": 1234567}]}}" with | .ok j => (match TaxKernel.Global.parseGlobal j with | .ok g => g | .error _ => default) | .error _ => default) []).map (·.due)) == []

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mv_ita_25-2019_from20260831.md (sha256 691622676cc4c14c, offset 4999), in force: Income Tax Act (Law 25/2019), official consolidation in force from 2026-08-31 (mvlaw.gov.mv/en/legislations/294, law/mv_ita_25-2019_from20260831.md): bank income tax « %25 (ފަންސަވީސް އިންސައްތަ) » (2500 bp, flat). In force 2026. Conditions: bank licensed under Law 24/2010: input flag (sector maldivesLicensedBank).: "ބޭންކެއްގެ ޓެކްސް ބިނާކުރެވޭ އާމްދަނީގެ %25 (ފަންސަވީސް އިންސައްތަ) ގެ ރޭޓުގައެވެ". Reviewed.b. -/
-- provenance: statute (ITA: banks 25 % flat = 2500 bp)
theorem anchor_MvGlobal_Corporate_bankCit_o6b : MvGlobal.Corporate.bankCit.sched = TaxKernel.Schedule.flat 2500 := rfl
