import MrTax.Basic

/-!
# MrTax: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mr_decret_2021-186_art001_gl_20261212.md (sha256 cdd56b2b638c9577, offset 18), in force: Décret n° 2021-186 fixant le plafond et les taux des cotisations de sécurité sociale, art. 1, effective 1.1.2021 (art. 3), Global law lexifina/mauritania-law; no later amendment in the repository: "Le plafond de rémunération soumise à cotisation est fixé à quinze mille (15.000) MRU par mois.". Reviewed. -/
theorem anchor_MrTax_cnssPlafondMonth : MrTax.cnssPlafondMonth = 15000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mr_cgi_2023_ministere_finances_20261127.txt (sha256 6be74fa56e1ec8b3, offset 139035), in force: CGI (loi 2019-018), official consolidation of March 2023 (Ministère des Finances PDF, copied by A26 from exchange/law/MR + ARCHIVE_INDEX); for 2026 the LFI 2026 (loi 2026-001, JO 1597 bis of 15.1.2026, saved) amends only CGI arts. 278 and 293 octies-terdecies (art. 3.1) and the LFR 2026 (loi 2026-035, Arabic MoF text, saved) only arts. 14, 210, 219, 221, 221 bis, 249 bis, 293 sexies, 263 and L.8-L.54; the LFI / LFR 2024 (exchange f3 / f4) carry no amendment of these articles per their collector; limit: the LFI 2025 (loi 2025-001) is not in the exchange or in Global law mauritania-law: art. 114 1) 15 % to 9.000, 25 % to 21.000, 40 % above (monthly): "Art.114. (LFI2022) - 1) Les taux de l’impôt (I) applicables à la rémunération imposable (R.I.) telle qu’elle est définie à l’article précédent sont fixés suivant le barème progressif suivant :  rémunération mensuelle imposable inférieure ou égale à 9.000 Ouguiya : 15 %  rémunération mensuelle imposable supérieure à 9.000 Ouguiya et inférieure ou égale à 21.000 Ouguiya : 25 %  rémunération mensu". Reviewed. -/
theorem anchor_MrTax_sched_a26 : MrTax.sched = TaxKernel.Schedule.ofList [(0, 15 * 100), (9000, 25 * 100), (21000, 40 * 100)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mr_cgi_2023_ministere_finances_20261127.txt (sha256 6be74fa56e1ec8b3, offset 136104), in force: CGI (loi 2019-018), official consolidation of March 2023 (Ministère des Finances PDF, copied by A26 from exchange/law/MR + ARCHIVE_INDEX); for 2026 the LFI 2026 (loi 2026-001, JO 1597 bis of 15.1.2026, saved) amends only CGI arts. 278 and 293 octies-terdecies (art. 3.1) and the LFR 2026 (loi 2026-035, Arabic MoF text, saved) only arts. 14, 210, 219, 221, 221 bis, 249 bis, 293 sexies, 263 and L.8-L.54; the LFI / LFR 2024 (exchange f3 / f4) carry no amendment of these articles per their collector; limit: the LFI 2025 (loi 2025-001) is not in the exchange or in Global law mauritania-law: art. 110 1) c) 6.000 a month: "c) un montant de six mille (6.000) Ouguiya par mois de la rémunération.". Reviewed. -/
theorem anchor_MrTax_exemptMonthly_a26 : MrTax.exemptMonthly = 6000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mr_decret_2022-189_art001_gl_20261213.md (sha256 374b4106025aabb4, offset 237), in force: Décret n° 2022-189 art. 1 (50 MRU per month per child), effective 1.1.2023 (art. 2); held via Global law mauritania-law (JO RIM); no later decree found in the mirror; in force 2026. Conditions: eligible child, entitled parent: modelled in MrTax.: "Allocations familiales……cinquante (50) ouguiya MRU par mois et par enfant". Reviewed.b. -/
-- provenance: statute (décret 2022-189 art. 1: 50)
theorem anchor_MrTax_allocFamMonth_o6b : MrTax.allocFamMonth = 50 := rfl
