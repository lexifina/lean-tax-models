import IdGlobal.Corporate

/-!
# IdGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/uu7_2021_hpp_pasal3_gl_20211029.txt (sha256 dfbd924785e154b8, offset 31019), in force: UU 7/2021 (HPP) Pasal 3 replacing UU PPh Pasal 7 / 17 (in force 29.10.2021; OCR text of the JDIH Setneg PDF in lexifina/indonesia-law@8a01046; no later amendment of these points held): Pasal 17 (1) b: 22 % from tax year 2022: "b. Wajib Pajak badan dalam negeri dan bentuk usaha tetap sebesar 22o/o (dua puluh dua persen) yang mulai berlaku pada tahun pajak 2022.". Reviewed. -/
theorem anchor_IdGlobal_Corporate_cit : IdGlobal.Corporate.cit.sched = TaxKernel.Schedule.flat (22 * 100) := by decide
