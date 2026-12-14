import GRTax.Params

/-!
# GRTax: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x100, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/TRANSCRIBED_A17_n4410_n4387_tables.tsv (sha256 cfbef74884399786, offset 4424), in force: ΚΦΕ art. 40 par. 4 as replaced by ν. 4387/2016 art. 112 par. 7 (ΦΕΚ Α΄ 85/12.05.2016, api.et.gr, law/fek_a85_2016_n4387.pdf p. 69; table printed as an image, transcribed by A17: 0-12.000 15%, 12.001-35.000 35%, 35.001- 45%), income from 1.1.2016 to the tax year 2025 (replaced from 2026 by ν. 5246/2025 art. 8): "rent 2 12.001 – 35.000 12000 35% n4387_2016_img_bae1e6fcaa38.jpeg". Reviewed. -/
theorem anchor_GRTax_rentScale2020 : GRTax.rentScale2020 = TaxKernel.Schedule.ofList [(0, 1500), (1200000, 3500), (3500000, 4500)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/kfe_art039_v20251219_greece-law.md (sha256 672fbdb818c8de9d, offset 2892), in force: ΚΦΕ (ν. 4172/2013) art. 39 par. 3 α): same words as enacted (ΦΕΚ Α΄ 167/2013, law/kfe_art039_v20130723_greece-law.md) and in the Ministry codification in force until 9.2.2026 (Diavgeia Ε7ΔΠΗ-Φ32), so in force in 2025: "Αν ο εκμισθωτής ή ο παραχωρών είναι φυσικό πρόσωπο εκπίπτει ποσοστό πέντε τοις εκατό (5%) για δαπάνες επισκευής, συντήρησης, ανακαίνισης ή άλλες πάγιες και λειτουργικές δαπάνες του ακινήτου.". Reviewed. -/
theorem anchor_GRTax_rentDeduction : GRTax.rentDeduction = 500 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/n4646_2019_text-layer_greece-law.txt (sha256 dd25a311d3c63c02, offset 49516), in force: ΚΦΕ art. 40 par. 1 as replaced by ν. 4646/2019 art. 24 par. 1 (ΦΕΚ Α΄ 201/12.12.2019), for income from 1.1.2020 (application clause of the same law: «εφαρμόζονται για τα εισοδήματα που αποκτώνται από 1.1.2020 και μετά»); same words in the codification in force until 9.2.2026 (law/kfe_art040_v20251219_greece-law.md), so in force in 2025: "Τα μερίσματα φορολογούνται με συντελεστή πέντε τοις εκατό (5%)". Reviewed. -/
theorem anchor_GRTax_dividendRate : GRTax.dividendRate = 500 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/n4646_2019_text-layer_greece-law.txt (sha256 dd25a311d3c63c02, offset 16838), in force: ΚΦΕ art. 15 par. 1 as replaced by ν. 4646/2019 art. 7 (ΦΕΚ Α΄ 201/12.12.2019), income from 1.1.2020 to the tax year 2025 (replaced from the tax year 2026 by ν. 5246/2025 art. 3, law/fek_n5246_2025_20261211): "0-10.000 9% 10.001-20.000 22% 20.001-30.000 28% 30.001-40.000 36% 40.001 - 44%". Reviewed. -/
theorem anchor_GRTax_scale2020 : GRTax.scale2020 = TaxKernel.Schedule.ofList [(0, 900), (1000000, 2200), (2000000, 2800), (3000000, 3600), (4000000, 4400)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/kfe_art015_v20251219_greece-law.md (sha256 8c10636311ed4488, offset 11179), in force: ΚΦΕ art. 15 par. 2 β) as replaced by ν. 4646/2019 art. 7 (same words in its text layer, law/n4646_2019_text-layer_greece-law.txt), income from 1.1.2020, unchanged in the codification in force until 9.2.2026: in force in 2025; the shortfall is taxed at «είκοσι δύο τοις εκατό (22%)»: "ορίζεται σε ποσοστό τριάντα τοις εκατό (30%) του πραγματικού εισοδήματος που προέρχεται από μισθωτή εργασία – συντάξεις και επιχειρηματική δραστηριότητα και μέχρι είκοσι χιλιάδες (20.000) ευρώ δαπανών". Reviewed. -/
theorem anchor_GRTax_cardRule : GRTax.cardShare = 3000 ∧ GRTax.cardCap = 2000000 ∧ GRTax.cardPenaltyRate = 2200 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/kfe_art016_v20251219_greece-law.md (sha256 c77019097eda6c17, offset 962), in force: ΚΦΕ art. 16 par. 2 as replaced by ν. 4646/2019 art. 9 (same words in its text layer), tax years 2020 to 2026 (unchanged in the codification in force until 9.2.2026); full amounts per children from ν. 5045/2023 art. 43 (anchor of GRTax26.credit2024, same values as GRTax.credit2024): "το οποίο υπερβαίνει το ποσό των δώδεκα χιλιάδων (12.000) ευρώ, το ποσό της μείωσης μειώνεται κατά είκοσι (20) ευρώ ανά χίλια (1.000) ευρώ". Reviewed. -/
theorem anchor_GRTax_creditTaper_2025 : (List.range 5).all (fun k => (GRTax.creditTaper 2025 k).start == 1200000 && (GRTax.creditTaper 2025 k).num == 2 && (GRTax.creditTaper 2025 k).den == 100 && (GRTax.creditTaper 2025 k).full == GRTax.credit2024 k) = true ∧ GRTax.credit2024 0 = 77700 ∧ GRTax.credit2024 1 = 90000 ∧ GRTax.credit2024 2 = 112000 ∧ GRTax.credit2024 3 = 134000 ∧ GRTax.credit2024 4 = 158000 ∧ GRTax.credit2024 5 = 178000 ∧ GRTax.credit2024 6 = 200000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/kfe_art028_v20251219_greece-law.md (sha256 a1a2a41f177d8bac, offset 2476), in force: ΚΦΕ art. 28Α par. 2 (added by ν. 5073/2023, tax years 2023 and later), as in the Ministry codification in force until 9.2.2026, i.e. at the end of the tax year 2025: "Ως ελάχιστο ετήσιο εισόδημα από την άσκηση επιχειρηματικής δραστηριότητας τεκμαίρεται ποσό μέχρι πενήντα χιλιάδες (50.000) ευρώ". Reviewed. -/
theorem anchor_GRTax_presumedCap : GRTax.presumedCap = 5000000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/fek_b241_2025_efka_ceiling.txt (sha256 c3f44ff0cdf9cd8d, offset 4165), in force: Υπουργική απόφαση ΦΕΚ Β΄ 241/29.01.2025 (text layer of the official et.gr PDF law/fek_b241_2025_efka_ceiling.pdf, sha256 208b2bf0f623c477), Άρθρο 1: ceiling of ν. 4387/2016 art. 38 par. 2 from 1.1.2025 (2026: 7.761,94 by ΦΕΚ Β΄ 318/2026): "προσαυξάνεται κατά 2,7 % και διαμορφώνεται στο ποσό των 7.572,62 ευρώ.". Reviewed. -/
theorem anchor_GRTax_monthlyCeiling_f1 : GRTax.monthlyCeiling = 757262 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/n4512_2018_art214_greece-law.txt (sha256 a7d2752bb0f7146f, offset 1619), in force: ν. 4512/2018 (ΦΕΚ Α΄ 5/17.01.2018) art. 214 par. 5-6, enacted text (text layer of the gazette via lexifina/greece-law 6b4df9aa, laws/2018/4512); OPEKA page A21 (opeka.gr/oikogeneies/epidoma-paidiou-a21, read Dec 2026) still applies art. 214 with these amounts in 2025-2026: "Για την πρώτη κατηγορία: α) εβδομήντα (70) ευρώ ανά μήνα για το πρώτο εξαρ- τώμενο τέκνο, β) επιπλέον εβδομήντα (70) ευρώ ανά μήνα για το δεύ- τερο εξαρτώμενο τέκνο, γ) επιπλέον εκατόν σαράντα (140) ευρώ ανά μήνα για το τρίτο και κάθε εξαρτώμενο τέκνο πέραν του τρίτου. Για τη δεύτερη κατηγορία: α) σαράντα δύο (42) ευρώ ανά μήνα για το πρώτο εξαρτώμενο τέκνο, β) επιπλέον σαράντα δύο (42) ευρώ ανά μ". Reviewed. -/
theorem anchor_GRTax_childBenefitAnnual_f1 : GRTax.childBenefitAnnual (6000 * 100) 3 = 12 * 100 * (70 * 2 + 140) ∧ GRTax.childBenefitAnnual (6001 * 100) 3 = 12 * 100 * (42 * 2 + 84) ∧ GRTax.childBenefitAnnual (10000 * 100) 4 = 12 * 100 * (42 * 2 + 84 * 2) ∧ GRTax.childBenefitAnnual (10001 * 100) 2 = 12 * 100 * (28 * 2) ∧ GRTax.childBenefitAnnual (15000 * 100) 3 = 12 * 100 * (28 * 2 + 56) ∧ GRTax.childBenefitAnnual (15001 * 100) 3 = 0 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/n4512_2018_art214_greece-law.txt (sha256 a7d2752bb0f7146f, offset 2849), in force: ν. 4512/2018 (ΦΕΚ Α΄ 5/17.01.2018) art. 214 par. 8, enacted text (text layer of the gazette via lexifina/greece-law 6b4df9aa, laws/2018/4512); OPEKA page A21 (opeka.gr/oikogeneies/epidoma-paidiou-a21, read Dec 2026) still applies art. 214 with these amounts in 2025-2026: "εφόσον είναι άγα- μα και δεν υπερβαίνουν το 18ο έτος της ηλικίας τους". Reviewed. -/
theorem anchor_GRTax_benefitAgeLimit_f1 : GRTax.benefitAgeLimit = 18 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/kfe_art011_v20251219_greece-law.md (sha256 c4cf66152b05df6d, offset 264), in force: ΚΦΕ (ν. 4172/2013) Ministry codification as in force until 9.2.2026, updated up to ν. 5264/2025 (ΦΕΚ Α΄ 239/19.12.2025) (Diavgeia Ε7ΔΠΗ-Φ32, via lexifina/greece-law); no later amendment of this provision found; in force for tax year 2026 (art. 11 par. 1 β): "ανήλικα έως 18 ετών ή είναι ενήλικα έως 25 ετών και φοιτούν". Reviewed. -/
theorem anchor_GRTax_dependantAgeLimit_f1 : GRTax.dependantAgeLimit = 18 := by decide
