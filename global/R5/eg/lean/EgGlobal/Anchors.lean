import EgGlobal.Y2026.Pit
import EgGlobal.Y2026.Social

/-!
# EgGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/nosi_notice_20251130_20261211.txt (sha256 aa3e8cb6fbae7b8e, offset 4553), in force: National Organization for Social Insurance (nosi.gov.eg) notice of 30.11.2025: insurable wage from January 2026 between 2 700 and 16 700 EGP a month (Law 148/2019 art. 1 (8) bounds); the 11 % rate (art. 70) is not anchored here: the theorem checks only the floor and the cap: "أن الحد الأدنى لأجر الاشتراك التأميني سيرتفع من 2300 جنيه إلى 2700 جنيه، بينما يرتفع الحد الأقصى من 14500 جنيه إلى 16700 جنيه.". Reviewed. -/
theorem anchor_EgGlobal_Y2026_Pit_siMonth26 : EgGlobal.Y2026.Pit.siMonth26 100000 = EgGlobal.Y2026.Pit.siMonth26 16700 ∧ EgGlobal.Y2026.Pit.siMonth26 16701 = EgGlobal.Y2026.Pit.siMonth26 16700 ∧ EgGlobal.Y2026.Pit.siMonth26 1000 = EgGlobal.Y2026.Pit.siMonth26 2700 ∧ EgGlobal.Y2026.Pit.siMonth26 2699 = EgGlobal.Y2026.Pit.siMonth26 2700 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/nosi_notice_20251130_20261211.txt (sha256 aa3e8cb6fbae7b8e, offset 4553), in force: NOSI notice of 30.11.2025: monthly cap 16 700 EGP from January 2026: "أن الحد الأدنى لأجر الاشتراك التأميني سيرتفع من 2300 جنيه إلى 2700 جنيه، بينما يرتفع الحد الأقصى من 14500 جنيه إلى 16700 جنيه.". Reviewed. -/
theorem anchor_EgGlobal_Y2026_egCap26 : EgGlobal.Y2026.egCap26 = 16700 * 12 := by decide
