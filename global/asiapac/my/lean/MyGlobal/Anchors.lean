import MyGlobal.Corporate
import MyGlobal.CxxConcepts

/-!
# MyGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/my_ita1967_reprint_20231101_wb.txt (sha256 cafadc446c8a973a, offset 644965), in force: Income Tax Act 1967 (Act 53), Laws of Malaysia reprint as at 1 November 2023 (AGC, an archived copy; .txt derived); no later amendment of the provision held; Schedule 1 Part I para 2 (1): 24 per cent from YA 2016: "2. (1) Subject to paragraph 3, income tax shall be charged for a year of assessment on the chargeable income of— (a) a company other than a company to which paragraph 2A applies; (b) (Deleted by Act 578). 416 Laws of Malaysia ACT 53 (c) a trust body; (d) an executor of an estate of a deceased individual who was domiciled outside Malaysia at the time of his death; (e) a receiver with respect to who". Reviewed. -/
theorem anchor_MyGlobal_Corporate_cit : MyGlobal.Corporate.cit.sched = TaxKernel.Schedule.flat (24 * 100) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/my_ita1967_reprint_20231101_wb.txt (sha256 cafadc446c8a973a, offset 644673), in force: Income Tax Act 1967 reprint as at 1.11.2023, Schedule 1 Part I para 1A: non-resident individuals 30 per cent (no later amendment held): "1A. Except where paragraph 2 provides otherwise, income tax shall be charged for a year of assessment on the chargeable income of a person (other than a company) not resident for the basis year for that year of assessment at the rate of 30 per cent on every ringgit of the chargeable income.". Reviewed. -/
theorem anchor_MyGlobal_CxxConcepts_nr : (match (MyGlobal.CxxConcepts.nr "2026").kind with | .flat r => decide (r = 30 * 100) | _ => false) = true := by decide
