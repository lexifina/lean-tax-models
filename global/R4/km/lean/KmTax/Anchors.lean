import KmTax.Basic

/-!
# KmTax: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cgi2023_20250301.txt (sha256 8b7b3d283c06421d, offset 63060), in force: CGI éd. 2023 (justice.gouv.km, posted 3.2025); unchanged for 2026 by LF 2025 (Loi 24-016), LFR 2024, LFR 2025 (Loi 25-019, art. 12: CGI art. 39 only), LF 2026 (Loi 25-020/AU, arts. 13-18: LPF, art. 50 bis, REOM/REP, rice licences): "ne peut excéder 6 % du montant brut des appointements" -- text 6 x 100 = 600. Reviewed.B. -/
theorem anchor_KmTax_socCap : KmTax.socCap = 600 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cgi2023_20250301.txt (sha256 8b7b3d283c06421d, offset 63286), in force: CGI éd. 2023 (justice.gouv.km, posted 3.2025); unchanged for 2026 by LF 2025 (Loi 24-016), LFR 2024, LFR 2025 (Loi 25-019, art. 12: CGI art. 39 only), LF 2026 (Loi 25-020/AU, arts. 13-18: LPF, art. 50 bis, REOM/REP, rice licences): "est fixée forfaitairement à 30 % revenu brut" -- text 30 x 100 = 3000. Reviewed.B. -/
theorem anchor_KmTax_frais : KmTax.frais = 3000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cgi2023_20250301.txt (sha256 8b7b3d283c06421d, offset 84821), in force: CGI éd. 2023 (justice.gouv.km, posted 3.2025); unchanged for 2026 by LF 2025 (Loi 24-016), LFR 2024, LFR 2025 (Loi 25-019, art. 12: CGI art. 39 only), LF 2026 (Loi 25-020/AU, arts. 13-18: LPF, art. 50 bis, REOM/REP, rice licences): "chiffre d’affaires inférieur ou égal à 20.000.000 KMF hors taxes" -- text 20000000 x 1 = 20000000. Reviewed.B. -/
theorem anchor_KmTax_tpuLimit : KmTax.tpuLimit = 20000000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cgi2023_20250301.txt (sha256 8b7b3d283c06421d, offset 88575), in force: CGI éd. 2023 (justice.gouv.km, posted 3.2025); unchanged for 2026 by LF 2025 (Loi 24-016), LFR 2024, LFR 2025 (Loi 25-019, art. 12: CGI art. 39 only), LF 2026 (Loi 25-020/AU, arts. 13-18: LPF, art. 50 bis, REOM/REP, rice licences): "barème unique pro- gressif comportant les taux suivants : x 5 % sur la fraction du revenu compris entre 150.001 et 500.000 KMF ; x 10 % sur la fraction du revenu compris entre 500.001 et 1.000.000 KMF ; x 15 % sur la fraction du revenu compris entre 1.000.001 et 1.500.000 KMF ; x 20 % sur la fraction du revenu compris entre 1.500.001 et 2.500.000 KMF ; x 25 % sur la fraction du revenu compris entr". Reviewed.B. -/
-- provenance: statute (CGI art. 97 bands 150.001/500.001/1.000.001/1.500.001/2.500.001/3.500.000 KMF at 5/10/15/20/25/30 %)
theorem anchor_O2B_KmTax_sched : KmTax.sched = TaxKernel.Schedule.ofList [(0, 0), (150000, 500), (500000, 1000), (1000000, 1500), (1500000, 2000), (2500000, 2500), (3500000, 3000)] := rfl
