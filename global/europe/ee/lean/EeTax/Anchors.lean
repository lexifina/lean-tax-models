import EeTax.Params

/-!
# EeTax: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x100, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/rt_sms_121112026038.txt (sha256 6eb66a65d84a6b67, offset 34026), in force: Sotsiaalmaksuseadus § 7 (1), Riigi Teataja redaktsioon RT I 21.11.2026, 38 (kehtiv 1.12.2026-31.12.2026; same wording in the 2026 versions from 1.1.2026): "Sotsiaalmaksu määr on 33 protsenti maksustatavalt summalt.". Reviewed. -/
theorem anchor_EeTax_socialTax : EeTax.socialTax = 33 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/rt_tums_118122025017.txt (sha256 f72f24b9a262d6e3, offset 17118), in force: Tulumaksuseadus § 4 lg 1 (22 %) and lg 1^1 (tax objects of § 1 lg 3, i.e. distributed profit, §§ 49-52: base divided by 0,78), Riigi Teataja terviktekst 118122025017 in force 1.1.2026: "§ 4. Maksumäärad balance history link (1) Tulumaksu määr, välja arvatud lõigetes 2 ja 5 ning § 43 lõikes 4 nimetatud juhtudel, on 22%. [ RT I, 30.06.2023, 107 - jõust. 01.01.2025] balance history link (1 1 ) Paragrahvi 1 lõigetes 2, 3, 4 ja 6‒8 nimetatud maksuobjekti puhul jagatakse maksustatav summa enne maksumääraga korrutamist arvuga 0,78,". Reviewed. -/
theorem anchor_EeTax_cit : EeTax.rate = 22 * 100 ∧ EeTax.citNum = 22 ∧ EeTax.citDen = 78 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/rt_tums_118122025017.txt (sha256 f72f24b9a262d6e3, offset 106246), in force: TuMS § 23 lg 1, terviktekst 118122025017 in force 1.1.2026 (lg 2-5 kehtetu from 1.1.2026): "§ 23. Maksuvaba tulu balance history link (1) Residendist füüsilise isiku maksustamisperioodi tulust arvatakse maha maksuvaba tulu 8400 eurot.". Reviewed. -/
theorem anchor_EeTax_exemption2026 : EeTax.exemption2026 = 8400 * 100 := by decide
