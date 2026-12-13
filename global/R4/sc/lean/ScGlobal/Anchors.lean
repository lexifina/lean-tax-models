import ScGlobal.Corporate

/-!
# ScGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sc_si108_2021_s-002_gl_7e91f2ed.md (sha256 b6a96edc34c6cb29, offset 392), in force: Business Tax Act 2009 First Schedule item 1(a) as substituted by S.I. 108/2021 reg 2 (in force 1.1.2022; lexifina/seychelles-law @cd2363cf); Act 17/2024 s.7 amends item 3 only; in force 2026; 15 % = 1500 bp up to SCR 1,000,000, 25 % = 2500 bp above: "(i) 15% on the first SCR 1,000,000 of taxable income; and (ii) 25% on the remainder.". Reviewed. -/
theorem anchor_ScGlobal_citR_o8 : ScGlobal.citR.sched = TaxKernel.Schedule.ofUpper [(1000000, 1500)] 2500 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sc_act17_2024_s-007_gl_5bdd11df.md (sha256 ecad40c2a2d92420, offset 179), in force: Business Tax Act 2009 First Schedule item 3(c) as substituted by Act 17/2024 s.7 (in force 1.1.2025; lexifina/seychelles-law @cd2363cf); in force 2026; 15 % = 1500 bp (services rule; dividend/royalty item 3(a) text is image-only S.I. 27/2010, not anchored here): "(c) in the case of technical fees, other than managerial fees payable to a non-resident by a financial institution operating in Seychelles or fees relating to software development payable to a non-resident, is 15%;". Reviewed. -/
theorem anchor_ScGlobal_whtR_services_o8 : (ScGlobal.whtR.rules.filter (fun r => r.kind == .services)).map (·.rateBp) = [1500] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sc_si107_2024_s-002_gl_19560bb2.md (sha256 dbaafd22e1b20209, offset 280), in force: Business Tax Act 2009 First Schedule item 3(e) table as substituted by S.I. 107/2024 reg 2 (in force 1.1.2025; lexifina/seychelles-law @cd2363cf); in force 2026; Current account / Call deposit 5 % = 500 bp; Fixed deposit "5% otherwise" = 500 bp: "Current account 5%". Reviewed. -/
theorem anchor_ScGlobal_depositTreatment_o8 : ScGlobal.depositCurrentBp = 500 ∧ ScGlobal.depositFixedOtherBp = 500 := by decide
