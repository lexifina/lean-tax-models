import CiTax.Params

/-!
# CiTax: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ci_cgi2026_dgi_page-326_art119bis-120_20261128.txt (sha256 52e356f7eeed5e95, offset 2240), in force: Code général des impôts de Côte d'Ivoire, édition 2026 (DGI, cgici.com/V2026, copied by A24 from exchange/law/CI + ARCHIVE_INDEX): art. 119 bis (Ord. 2023-719): monthly barème 0 / 16 / 21 / 24 / 28 / 32 % at 75 000 / 240 000 / 800 000 / 2 400 000 / 8 000 000 F (ticks = francs x basis points): "barème d’imposition progressive par tranche de salaires qui se présente comme suit: Tranche de revenus mensuels en francs Taux 0 - 75 000 0 % 75 001 - 240 000 16 % 240 001 - 800 000 21 % 800 001 - 2 400 000 24 % 2 400 001 - 8 000 000 28 % Au dessus de 8 000 000 32 %". Reviewed. -/
theorem anchor_CiTax_monthly_a24 : CiTax.monthly.ticks 75000 = 0 ∧ CiTax.monthly.ticks 240000 = 264000000 ∧ CiTax.monthly.ticks 800000 = 1440000000 ∧ CiTax.monthly.ticks 2400000 = 5280000000 ∧ CiTax.monthly.ticks 8000000 = 20960000000 ∧ CiTax.monthly.ticks 10000000 = 27360000000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ci_cgi2026_dgi_page-326_art119bis-120_20261128.txt (sha256 52e356f7eeed5e95, offset 2785), in force: Code général des impôts de Côte d'Ivoire, édition 2026 (DGI, cgici.com/V2026, copied by A24 from exchange/law/CI + ARCHIVE_INDEX): art. 120 1° RICF, montant mensuel: 1 part 0, 1,5 5 500, 2 11 000, 2,5 16 500, 5 44 000; 2° at most five parts (argument = parts x 2): "Nombre de parts Réduction d’Impôt pour Charges de Famille Montant mensuel en francs Montant annuel en francs 1 0 0 1,5 5 500 66 000 2 11 000 132 000 2,5 16 500 198 000 3 22 000 264 000 3,5 27 500 330 000 4 33 000 396 000 4,5 38 500 462 000 5 44 000 528 000". Reviewed. -/
theorem anchor_CiTax_ricfMonthly_a24 : CiTax.ricfMonthly 2 = 0 ∧ CiTax.ricfMonthly 3 = 5500 ∧ CiTax.ricfMonthly 4 = 11000 ∧ CiTax.ricfMonthly 5 = 16500 ∧ CiTax.ricfMonthly 10 = 44000 ∧ CiTax.ricfMonthly 12 = 44000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ci_cgi2026_dgi_page-326_art119bis-120_20261128.txt (sha256 52e356f7eeed5e95, offset 3042), in force: Code général des impôts de Côte d'Ivoire, édition 2026 (DGI, cgici.com/V2026, copied by A24 from exchange/law/CI + ARCHIVE_INDEX): art. 120 1° abattement de 75 % for retirees over seventy (basis points): "Les personnes retraitées âgées de plus de soixante-dix ans bénéficient d’un abattement de 75 % de l’impôt calculé après application de la Réduction d’Impôt pour Charges de Famille.". Reviewed. -/
theorem anchor_CiTax_retiree70Abat_a24 : CiTax.retiree70Abat = 75 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ci_cgi2026_dgi_page-50_art182-183_20261127.txt (sha256 6ec7c1bb77c579d7, offset 603), in force: Code général des impôts de Côte d'Ivoire, édition 2026 (DGI, cgici.com/V2026, copied by A24 from exchange/law/CI + ARCHIVE_INDEX): art. 182 (loi n° 2024-1109, annexe fiscale, art. 37-1): IRVM 17 % for individuals on distributions from 2025 (basis points): "Ce taux est porté à 17 % en ce qui concerne les revenus ci-dessus dont le bénéficiaire est une personne physique. Ce taux s’applique aux distributions effectuées à partir de l’année 2025.". Reviewed. -/
theorem anchor_CiTax_dividendRate_a24 : CiTax.dividendRate = 17 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ci_cgi2026_dgi_page-24_art116_20261128.txt (sha256 2558b39aa3321251, offset 3807), in force: Code général des impôts de Côte d'Ivoire, édition 2026 (DGI, cgici.com/V2026, copied by A24 from exchange/law/CI + ARCHIVE_INDEX): art. 116 13- 1° pensions exempt up to 320 000 F a month (Ord. 2023-719): "13- 1° La fraction des pensions de retraite et des rentes viagères égale ou inférieure à 320 000 francs par mois". Reviewed. -/
theorem anchor_CiTax_pensionExemptMonthly_a24 : CiTax.pensionExemptMonthly = 320000 := by decide
