import XkGlobal.Consumption
import XkGlobal.Corporate
import XkGlobal.Social
import XkGlobal.Y2026.Req40GoldVat
import XkGlobal.Y2026.Req86SmallCit

/-!
# XkGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x100, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/xk_05-l-037_neni-026_gl.md (sha256 5bef97116046bdf8, offset 43), in force: Ligji Nr. 05/L-037 për TVSH (in force 2015-09-01; listed "in force" 2026; amended only by Ligji 08/L-276 of 2024-12-27, arts. 48-49, which touch arts. 52 and 61, not arts. 6 or 26; lexifina/kosovo-law @c49f9c3c (official gzk.rks-gov.net text layer)); 18 % = 1800 bp: "1. TVSH ngarkohet me normën standarde prej tetëmbëdhjetë përqind (18%).". Reviewed. -/
theorem anchor_XkGlobal_Y2026_Req40GoldVat_standardRateBp_o8 : XkGlobal.Y2026.Req40GoldVat.standardRateBp = 1800 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/xk_05-l-037_neni-006_gl.md (sha256 a50fd5eebbdb866a, offset 313), in force: Ligji Nr. 05/L-037 për TVSH (in force 2015-09-01; listed "in force" 2026; amended only by Ligji 08/L-276 of 2024-12-27, arts. 48-49, which touch arts. 52 and 61, not arts. 6 or 26; lexifina/kosovo-law @c49f9c3c (official gzk.rks-gov.net text layer)); neni 6 registration threshold EUR 30 000: "tejkalon qarkullimin prej tridhjetëmijë euro (30.000€)". Reviewed. -/
theorem anchor_XkGlobal_Y2026_Req40GoldVat_registrationThreshold_o8 : XkGlobal.Y2026.Req40GoldVat.registrationThreshold = 30000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/xk_06-l-105_neni-038_gl.md (sha256 9e175313c6a3de5d, offset 400), in force: Ligji Nr. 06/L-105 për tatimin në të ardhurat e korporatave (in force 2019-08-03, "in force" without amendment in the mirror index for 2026; lexifina/kosovo-law @c49f9c3c (official gzk.rks-gov.net text layer)); neni 38(2.1) EUR 30 000: "2.1. tatimpaguesi me të ardhura bruto vjetore deri më tridhjetë mijë euro (30,000.00€)". Reviewed. -/
theorem anchor_XkGlobal_Y2026_Req86SmallCit_grossThresholdEur_o8 : XkGlobal.Y2026.Req86SmallCit.grossThresholdEur = 30000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/xk_06-l-105_neni-038_gl.md (sha256 9e175313c6a3de5d, offset 851), in force: Ligji Nr. 06/L-105 për tatimin në të ardhurat e korporatave (in force 2019-08-03, "in force" without amendment in the mirror index for 2026; lexifina/kosovo-law @c49f9c3c (official gzk.rks-gov.net text layer)); neni 38(2.1.1)/(2.1.2) EUR 37.5 per quarter, model unit milli-euro: 37.5 x 1000 = 37500: "por jo më pak se tridhjetë e shtatë pikë pesë (37.5) Euro për tremujor; 2.1.2". Reviewed. -/
theorem anchor_XkGlobal_Y2026_Req86SmallCit_floorMilliAuth_o8 : XkGlobal.Y2026.Req86SmallCit.floorMilliAuth = 37500 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/xk_06-l-105_neni-038_gl.md (sha256 9e175313c6a3de5d, offset 923), in force: Ligji Nr. 06/L-105 për tatimin në të ardhurat e korporatave (in force 2019-08-03, "in force" without amendment in the mirror index for 2026; lexifina/kosovo-law @c49f9c3c (official gzk.rks-gov.net text layer)); neni 38(2.1.2) 9 % = 90 per mille: "2.1.2 nëntë përqind (9%) të të ardhurave bruto të pranuara, nga shërbimet". Reviewed. -/
theorem anchor_XkGlobal_Y2026_Req86SmallCit_serviceRateMilli_o8 : XkGlobal.Y2026.Req86SmallCit.serviceRateMilli = 90 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/xk_05-l-037_neni-026_gl.md (sha256 5bef97116046bdf8, offset 43), in force: Ligji Nr. 05/L-037 për TVSH (in force 2015-09-01; listed "in force" 2026; amended only by Ligji 08/L-276 of 2024-12-27, arts. 48-49, which touch arts. 52 and 61, not arts. 6 or 26; lexifina/kosovo-law @c49f9c3c (official gzk.rks-gov.net text layer)); neni 26(1) 18 % = 1800 bp, neni 26(2) "prej tetë përqind (8%)" = 800 bp; threshold anchored separately (neni 6: 30 000 EUR): "1. TVSH ngarkohet me normën standarde prej tetëmbëdhjetë përqind (18%).". Reviewed. -/
theorem anchor_XkGlobal_Consumption_vat_o8 : XkGlobal.Consumption.vat.standard = 1800 ∧ XkGlobal.Consumption.vat.reduced = 800 ∧ XkGlobal.Consumption.vat.threshold = 30000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/xk_06-l-105_neni-033_gl.md (sha256 3d2055cd939dda23, offset 980), in force: Ligji Nr. 06/L-105 për tatimin në të ardhurat e korporatave (in force 2019-08-03, "in force" without amendment in the mirror index for 2026; lexifina/kosovo-law @c49f9c3c (official gzk.rks-gov.net text layer)); neni 33(3) non-resident services 5 % = 500 bp; dividends 0 bp from neni 8(1.8) "dividenta e paguar apo pranuar për personin rezident dhe jorezident" (exempt income; law/xk_06-l-105_neni-008_gl.md): "shuma e mbajtjes në burim sipas paragrafit 1 dhe 2 të këtij neni, është pesë (5%) e kompensimit bruto.". Reviewed. -/
theorem anchor_XkGlobal_Corporate_p8wht2_o8 : XkGlobal.Corporate.p8wht2.rules.map (·.rateBp) = [0, 500] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/xk_04-l-101_neni-006_gl.md (sha256 9c2731ca5608522e, offset 526), in force: Ligji Nr. 04/L-101 për fondet pensionale (in force 2012; amended by 04/L-115, 04/L-168 (art. 6 para 12 only), 05/L-116; neni 6(1)(a) employer 5 % unchanged; lexifina/kosovo-law @c49f9c3c (official gzk.rks-gov.net text layer)); 5 % = 500 bp: "(a). çdo punëdhënës paguan një shumë që është baras me pesë përqind (5%)". Reviewed. -/
theorem anchor_XkGlobal_Social_gxc0_o8 : XkGlobal.Social.gxc0.sched = TaxKernel.Schedule.flat 500 := by decide
