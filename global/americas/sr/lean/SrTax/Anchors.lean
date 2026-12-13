import SrTax.Basic

/-!
# SrTax: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sr_sb2024_no3_ib1922_art34_20261127.txt (sha256 88f312786fa2bc27, offset 1028), in force: Staatsbesluit S.B. 2024 no. 3 (11.1.2024, in force 1.1.2024) amending the Inkomstenbelasting 1922 (sris.sr PDF, copied by A25 from exchange/law/SR + ARCHIVE_INDEX); S.B. 2025 no. 130 (29.10.2025, sr/law/sr_sb2025_no130_ib1922_art18_20261128) cites the act «zoals laatstelijk gewijzigd bij S.B. 2024 no. 3» and changes only art. 18 lid 1 sub g, art. I B (art. 34 lid 1): nil to SRD 108.000, 8 % to 150.000, 18 % to 192.000, 28 % to 234.000, 38 % above: "B. Artikel 34 lid 1 wordt vervangen door: 1. Ten aanzien van natuurlijke personen wordt de belasting geheven als volgt: over het eerste gehele bedrag van SRD 108.000.- van het zuiver inkomen bedraagt de belasting nihil; vervolgens wordt de belasting over het gedeelte van het zuiver inkomen dat SRD 108.000,- te boven gaat berekend aan de hand van de volgende tabel: - van het gedeelte van het zuiver". Reviewed. -/
theorem anchor_SrTax_sched_a25 : SrTax.sched = TaxKernel.Schedule.ofList [(0, 0), (108000, 8 * 100), (150000, 18 * 100), (192000, 28 * 100), (234000, 38 * 100)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sr_sb2024_no3_ib1922_art34_20261127.txt (sha256 88f312786fa2bc27, offset 821), in force: Staatsbesluit S.B. 2024 no. 3 (11.1.2024, in force 1.1.2024) amending the Inkomstenbelasting 1922 (sris.sr PDF, copied by A25 from exchange/law/SR + ARCHIVE_INDEX); S.B. 2025 no. 130 (29.10.2025, sr/law/sr_sb2025_no130_ib1922_art18_20261128) cites the act «zoals laatstelijk gewijzigd bij S.B. 2024 no. 3» and changes only art. 18 lid 1 sub g, art. I A (art. 18 lid 3): the cap SRD 1.200 becomes SRD 4.800 (the 4 % rate of art. 18 lid 3 itself is not in this text and is not anchored here): "A. Artikel 18 lid 3 wordt als volgt gewijzigd: De zinsnede “ SRD 1.200,00 (Twaalfhonderd Surinaamse Dollar)” wordt vervangen door “SRD 4.800,- (Vierduizend en Achthonderd Surinaamse Dollar)". Reviewed. -/
theorem anchor_SrTax_costs_cap_a25 : SrTax.costs 1000000 = 4800 := by decide
