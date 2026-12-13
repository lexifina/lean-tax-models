import MkGlobal.Y2026.Pit.Basic
import MkGlobal.Y2026.Pit.Params

/-!
# MkGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zpzso_ujp_072026_20261211.txt (sha256 8251f5a206823d3b, offset 41474), in force: Закон за придонеси од задолжително социјално осигурување, UJP consolidated text 07/2026 (through Службен весник 148/2026), член 25 (1), July-December 2026: 2. 4 %: "Стапки по кои се пресметуваат и плаќаат придонесите почнувајќи со исплатата на платата за месец јули 2026 година, заклучно со исплатата на платата за месец декември 2026 година се: 1. 19,9% за задолжително пензиско и инвалидско осигурување; 2. 4% стапка на придонес за инвалидност и телесно оштетување причинето со повреда на работа или професионална болест; 3. 7,5% за задолжително здравствено осигу". Reviewed. -/
theorem anchor_MkTax26_injury26h2 : MkTax26.injury26h2 = 400 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zpzso_ujp_072026_20261211.txt (sha256 8251f5a206823d3b, offset 41474), in force: Закон за придонеси од задолжително социјално осигурување, UJP consolidated text 07/2026 (through Службен весник 148/2026), член 25 (1), July-December 2026: 3. 7,5 %: "Стапки по кои се пресметуваат и плаќаат придонесите почнувајќи со исплатата на платата за месец јули 2026 година, заклучно со исплатата на платата за месец декември 2026 година се: 1. 19,9% за задолжително пензиско и инвалидско осигурување; 2. 4% стапка на придонес за инвалидност и телесно оштетување причинето со повреда на работа или професионална болест; 3. 7,5% за задолжително здравствено осигу". Reviewed. -/
theorem anchor_MkTax26_health26h2 : MkTax26.health26h2 = 750 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zpzso_ujp_072026_20261211.txt (sha256 8251f5a206823d3b, offset 41474), in force: Закон за придонеси од задолжително социјално осигурување, UJP consolidated text 07/2026 (through Службен весник 148/2026), член 25 (1), July-December 2026: 7. 0,5 %: "Стапки по кои се пресметуваат и плаќаат придонесите почнувајќи со исплатата на платата за месец јули 2026 година, заклучно со исплатата на платата за месец декември 2026 година се: 1. 19,9% за задолжително пензиско и инвалидско осигурување; 2. 4% стапка на придонес за инвалидност и телесно оштетување причинето со повреда на работа или професионална болест; 3. 7,5% за задолжително здравствено осигу". Reviewed. -/
theorem anchor_MkTax26_healthExtra26h2 : MkTax26.healthExtra26h2 = 50 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ujp_bases2026_20261211.txt (sha256 335ff29fa80d890a, offset 1461), in force: UJP notice of 22.01.2026 (ujp.gov.mk soopstenija 1187): maximum monthly contribution base for 2026 1 106 256 MKD (16 average pays, Закон за придонеси член 16 (1)); half-year = 6 months: "изнесува 1.106.256,00 денари (16 x 69.141,00)". Reviewed. -/
theorem anchor_MkTax26_maxBaseHalf26 : MkTax26.maxBaseHalf26 = 6 * 1106256 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mk_zakon_2018_sv247-43202_art-007_gl_05c63323.md (sha256 ff28654c357aa905, offset 277), in force: Закон за придонеси од задолжително социјално осигурување чл. 25 ст. (1) as replaced by Закон 247/2018 чл. 7 (lexifina/north-macedonia-law @0a26f824); amendments 3/2025 (чл. 7 ст. 1 т. 10 and чл. 10-а only) and 267/2025 (т. 6 only, from 1.1.2026) leave this point; rate applies to Jan-Jun 2026 pay (H2 2026 rates from 148/2026 anchored separately as *26h2); %x100 = bp; 7,5 % = 750: "3) 7,5% за задолжително здравствено осигурување;". Reviewed. -/
theorem anchor_MkTax26_health_o8 : MkTax26.health = 750 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mk_zakon_2018_sv247-43202_art-007_gl_05c63323.md (sha256 ff28654c357aa905, offset 794), in force: Закон за придонеси од задолжително социјално осигурување чл. 25 ст. (1) as replaced by Закон 247/2018 чл. 7 (lexifina/north-macedonia-law @0a26f824); amendments 3/2025 (чл. 7 ст. 1 т. 10 and чл. 10-а only) and 267/2025 (т. 6 only, from 1.1.2026) leave this point; rate applies to Jan-Jun 2026 pay (H2 2026 rates from 148/2026 anchored separately as *26h2); %x100 = bp; 0,5 % = 50: "7) 0,5% стапка на дополнителен придонес за задолжително здравствено осигурување". Reviewed. -/
theorem anchor_MkTax26_healthExtra_o8 : MkTax26.healthExtra = 50 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mk_zakon_2018_sv247-43202_art-007_gl_05c63323.md (sha256 ff28654c357aa905, offset 99), in force: Закон за придонеси од задолжително социјално осигурување чл. 25 ст. (1) as replaced by Закон 247/2018 чл. 7 (lexifina/north-macedonia-law @0a26f824); amendments 3/2025 (чл. 7 ст. 1 т. 10 and чл. 10-а only) and 267/2025 (т. 6 only, from 1.1.2026) leave this point; rate applies to Jan-Jun 2026 pay (H2 2026 rates from 148/2026 anchored separately as *26h2); %x100 = bp; 18,8 % = 1880: "1) 18,8% за задолжително пензиско и инвалидско осигурување;". Reviewed. -/
theorem anchor_MkTax26_pension_o8 : MkTax26.pension = 1880 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mk_zakon_2018_sv247-43202_art-007_gl_05c63323.md (sha256 ff28654c357aa905, offset 934), in force: Закон за придонеси од задолжително социјално осигурување чл. 25 ст. (1) as replaced by Закон 247/2018 чл. 7 (lexifina/north-macedonia-law @0a26f824); amendments 3/2025 (чл. 7 ст. 1 т. 10 and чл. 10-а only) and 267/2025 (т. 6 only, from 1.1.2026) leave this point; rate applies to Jan-Jun 2026 pay (H2 2026 rates from 148/2026 anchored separately as *26h2); %x100 = bp; 1,2 % = 120: "8) 1,2% за задолжителен придонес за осигурување во случај на невработеност.". Reviewed. -/
theorem anchor_MkTax26_unemployment_o8 : MkTax26.unemployment = 120 := by decide
