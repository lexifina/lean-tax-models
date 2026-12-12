import SkTax.Params

/-!
# SkTax: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x100, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/z461_2003_20260101.txt (sha256 916647b7f4198a3a, offset 327090), in force: zákon 461/2003 Z. z. § 128 ods. 1, § 131 ods. 1, znenie od 1. 1. 2026 (A3: the vendored SkTax holds the same rates): "Sadzba poistného na nemocenské poistenie je pre a) zamestnanca 1,4 % z vymeriavacieho základu, b) zamestnávateľa 1,4 % z vymeriavacieho základu, c) povinne nemocensky poistenú samostatne zárobkovo činnú osobu 4,4 % z vymeriavacieho základu, d) dobrovoľne nemocensky poistenú osobu 4,4 % z vymeriavacieho základu. § 131 Sadzba poistného na starobné poistenie (1) Sadzba poistného na starobné poistenie". Reviewed. -/
theorem anchor_SkTax_eeRates : SkTax.sickEE = 140 ∧ SkTax.oldEE = 4 * 100 ∧ SkTax.sickSE = 440 ∧ SkTax.oldSE = 18 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/z461_2003_20260101.txt (sha256 916647b7f4198a3a, offset 329356), in force: zákon 461/2003 Z. z. § 133 ods. 1, znenie od 1. 1. 2026 (A3: the vendored SkTax holds the same rates): "Sadzba poistného na invalidné poistenie je pre a) zamestnanca 3 % z vymeriavacieho základu, b) zamestnávateľa 3 % z vymeriavacieho základu, c) povinne dôchodkovo poistenú samostatne zárobkovo činnú osobu 6 % z vymeriavacieho základu". Reviewed. -/
theorem anchor_SkTax_invRates : SkTax.invEE = 3 * 100 ∧ SkTax.invSE = 6 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dp_20260101.txt (sha256 1e901108b8d34918, offset 179239), in force: zákon 595/2003 Z. z. o dani z príjmov § 15 písm. a) bod 2, znenie od 1.1.2026 (slov-lex): "2. 15 % zo základu dane zisteného podľa § 4 ods. 1 písm. b) zníženého o daňovú stratu pre daňovníka, ktorý dosiahol za zdaňovacie obdobie zdaniteľné príjmy (výnosy) podľa § 6 ods. 1 a 2 neprevyšujúce sumu 100 000 eur,". Reviewed. -/
theorem anchor_SkTax_smallBiz : SkTax.rate15 = 15 * 100 ∧ SkTax.smallBizLimit = 100000 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dp_20260101.txt (sha256 1e901108b8d34918, offset 178818), in force: ZDP § 15 písm. a) bod 1b, znenie od 1.1.2026 (the 25 % rate; its 2026 band edges, 154,8 and 212,4 x ŽM, differ from the 2025 model's 176,8 x ŽM): "1b. 25 % z tej časti základu dane, ktorá presiahne 154,8-násobok sumy platného životného minima a nepresiahne 212,4-násobok sumy platného životného minima vrátane,". Reviewed. -/
theorem anchor_SkTax_rate25 : SkTax.rate25 = 25 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dp_20260101.txt (sha256 1e901108b8d34918, offset 178711), in force: ZDP § 15 písm. a) bod 1a, znenie od 1.1.2026 (the 19 % rate; the 2026 band edge 154,8 x ŽM differs from the 2025 model's 176,8 x ŽM): "1a. 19 % z tej časti základu dane, ktorá nepresiahne 154,8-násobok sumy platného životného minima vrátane,". Reviewed. -/
theorem anchor_SkTax_rate19 : SkTax.rate19 = 19 * 100 := by decide
