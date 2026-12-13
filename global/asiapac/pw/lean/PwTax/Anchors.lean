import PwTax.Basic

/-!
# PwTax: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/pw_pnc40_s1101_mirror2026.md (sha256 96cc962909badd87, offset 97), in force: Palau National Code Title 40 as amended by RPPL 11-11 (law-text mirror lexifina/palau-law f3386a6, national-code/title-40), § 1101: « six percent (6%) upon the first eight thousand dollars ($8,000) », ten percent to $40,000, twelve percent above. In force 2026: RPPL 11-11 tax reform in force from 1 January 2023; no later amendment of this figure in the mirror text. Conditions: wages and salaries: modelled.: "six percent (6%) upon the first eight thousand dollars ($8,000)". Reviewed.b. -/
-- provenance: statute (40 PNC § 1101: 6 % to $8,000, 10 % to $40,000, 12 % above)
theorem anchor_PwTax_sched_o6b : PwTax.sched = TaxKernel.Schedule.ofList [(0, 600), (8000, 1000), (40000, 1200)] := rfl

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/pw_pnc40_s1104_mirror2026.md (sha256 90684dcd54217db5, offset 388), in force: Palau National Code Title 40 as amended by RPPL 11-11 (law-text mirror lexifina/palau-law f3386a6, national-code/title-40), § 1104: citizen with wages « fifteen thousand dollars ($15,000) or less » -> refund of the whole tax. In force 2026: RPPL 11-11 tax reform in force from 1 January 2023; no later amendment of this figure in the mirror text. Conditions: Palauan citizen: input flag.: "fifteen thousand dollars ($15,000) or less". Reviewed.b. -/
-- provenance: statute (40 PNC § 1104: $15,000)
theorem anchor_PwTax_citizenRefundLimit_o6b : PwTax.citizenRefundLimit = 15000 := rfl

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/pw_pnc40_s1104_mirror2026.md (sha256 90684dcd54217db5, offset 787), in force: Palau National Code Title 40 as amended by RPPL 11-11 (law-text mirror lexifina/palau-law f3386a6, national-code/title-40), § 1104: « not more than thirty thousand dollars ($30,000) ». In force 2026: RPPL 11-11 tax reform in force from 1 January 2023; no later amendment of this figure in the mirror text.: "not more than thirty thousand dollars ($30,000)". Reviewed.b. -/
-- provenance: statute (40 PNC § 1104: $30,000)
theorem anchor_PwTax_citizenPartialRefundLimit_o6b : PwTax.citizenPartialRefundLimit = 30000 := rfl

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/pw_pnc40_s1104_mirror2026.md (sha256 90684dcd54217db5, offset 947), in force: Palau National Code Title 40 as amended by RPPL 11-11 (law-text mirror lexifina/palau-law f3386a6, national-code/title-40), § 1104: refund « four hundred eighty dollars ($480) ». In force 2026: RPPL 11-11 tax reform in force from 1 January 2023; no later amendment of this figure in the mirror text.: "four hundred eighty dollars ($480)". Reviewed.b. -/
-- provenance: statute (40 PNC § 1104: $480)
theorem anchor_PwTax_citizenPartialRefund_o6b : PwTax.citizenPartialRefund = 480 := rfl
