import SyGlobal.Social

/-!
# SyGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mohamah_57626.txt (sha256 b90fc8828319cee4, offset 21409), in force: Social Insurance Law (LD 92/1959) as amended to LD 78/2001, mohamah.net reprint saved in sy/law (not an official gazette copy; no later amendment saved): art. 56 (1) employer 14 %: "المادة 56 تتكون أموال هذا التامين من: 1- الاشتراكات الشهرية التي يؤديها صاحب العمل بواقع 14% من أجور عماله.". Reviewed. -/
theorem anchor_SyGlobal_erPensionRateBp2026 : SyGlobal.erPensionRateBp2026 = 14 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mohamah_57626.txt (sha256 b90fc8828319cee4, offset 10841), in force: Social Insurance Law (LD 92/1959) as amended to LD 78/2001, mohamah.net reprint saved in sy/law (not an official gazette copy; no later amendment saved): art. 21 (a) employer 3 % (work injuries): "المادة 21 تتكون أموال هذا التأمين مما يأتي: ‌أ- الاشتراكات الشهرية التي يؤديها صاحب العمل بواقع 3% من أجور عماله.". Reviewed. -/
theorem anchor_SyGlobal_erInjuryRateBp2026 : SyGlobal.erInjuryRateBp2026 = 3 * 100 := by decide
