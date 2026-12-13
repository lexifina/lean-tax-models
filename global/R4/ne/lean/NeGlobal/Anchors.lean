import NeGlobal.Corporate

/-!
# NeGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ne_dgi_cgi2025_lf2025.txt (sha256 86eff99b2c5d883b, offset 66625), in force: CGI 2025 (DGI Niger, consolidated with LF 2025, law/ne_dgi_cgi2025_lf2025.pdf) art. 27 « fixé à 30% » (3000 bp); LF 2026 (ord. 2025-44, law/ne_ord2025-44_lf2026_finances-gouv_20261128.txt) art. 11 does not amend this article, so in force 2026. Conditions: flat rate: modelled; rounding down to 1 000 F: modelled in the family (step 1000).: "Le taux de l’impôt sur les bénéfices est fixé à 30%, sans abattement, du bénéfice net imposable et arrondi au millier de francs inférieur.". Reviewed.b. -/
-- provenance: statute (CGI 2025 art. 27: 30 % = 3000 bp)
theorem anchor_NeGlobal_isb_o6b : NeGlobal.isb.sched = TaxKernel.Schedule.flat 3000 := rfl

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ne_dgi_cgi2025_lf2025.txt (sha256 86eff99b2c5d883b, offset 84009), in force: CGI 2025 (DGI Niger, consolidated with LF 2025, law/ne_dgi_cgi2025_lf2025.pdf) art. 37 3) « 0,75 % pour les entreprises industrielles; - 2,50 % pour les autres activités » (75 / 250 bp); LF 2026 art. 11 does not amend art. 37. FLAG: LFR 2026 (ord. 2026-45 of 21.8.2026, owners/NE/sources/LFR2026.pdf, scanned, not read by O6b) is reported in owners/NE/CORPORATE_MINIMUM_EVIDENCE.md to set 1,75 % for other activities from 21.8.2026; not applied. Conditions: industrial flag: input; 5 % / gross-margin base: not modelled.: "- 0,75 % pour les entreprises industrielles; - 2,50 % pour les autres activités". Reviewed.b. -/
theorem anchor_NeGlobal_imfOf_o6b_doc : True := trivial
-- provenance: statute (CGI 2025 art. 37 3): 0,75 % industrial, 2,50 % others)
#guard (NeGlobal.imfOf { flags := ["industrial"] }).bp == 75 && (NeGlobal.imfOf {}).bp == 250

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ne_dgi_cgi2025_lf2025.txt (sha256 86eff99b2c5d883b, offset 93991), in force: CGI 2025 (DGI Niger, consolidated with LF 2025, law/ne_dgi_cgi2025_lf2025.pdf) art. 48 « 20% du montant hors TVA » (2000 bp; LAW_FIX O6b from 1600); LF 2026 (ord. 2025-44, law/ne_ord2025-44_lf2026_finances-gouv_20261128.txt) art. 11 does not amend this article, so in force 2026. Conditions: art. 47 payments to persons without fixed installation in Niger: modelled (paymentsAbroad royalty/services); treaty relief, transport/pilgrimage exclusions: not modelled.: "Le taux de la retenue est de 20% du montant hors TVA de la rémunération, sans abattement pour frais professionnels.". Reviewed.b. -/
-- provenance: statute (CGI 2025 art. 48: 20 % = 2000 bp)
theorem anchor_NeGlobal_nonRes_o6b : (NeGlobal.nonRes.rules.map (·.rateBp)) = [2000, 2000] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ne_dgi_cgi2025_lf2025.txt (sha256 86eff99b2c5d883b, offset 60711), in force: CGI 2025 (DGI Niger, consolidated with LF 2025, law/ne_dgi_cgi2025_lf2025.pdf) art. 21 1) 95 % deducted (« quote-part de 5% ») at a stake « au moins10% du capital », else taxed « sur une part représentative d’au moins 40% » (60 % deducted); LF 2026 (ord. 2025-44, law/ne_ord2025-44_lf2026_finances-gouv_20261128.txt) art. 11 does not amend this article, so in force 2026. Conditions: stake >= 10 %: modelled (participationBp); SA/SARL, UEMOA seat, registered shares: not modelled.: "déduction faite d’une quote-part de 5% représentative des frais et charges". Reviewed.b. -/
theorem anchor_NeGlobal_art21Deduction_o6b_doc : True := trivial
-- provenance: statute (art. 21: 12 345 679 x 95 % = 11 728 395.05 -> 11 728 395 at 10 %; x 60 % = 7 407 407.4 -> 7 407 407 at 9,99 %)
#guard NeGlobal.art21Deduction { dividendsReceived := 12345679, participationBp := 1000 } == 11728395 && NeGlobal.art21Deduction { dividendsReceived := 12345679, participationBp := 999 } == 7407407

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ne_dgi_cgi2025_lf2025.txt (sha256 86eff99b2c5d883b, offset 201048), in force: CGI 2025 (DGI Niger, consolidated with LF 2025, law/ne_dgi_cgi2025_lf2025.pdf) art. 195: impôt synthétique for turnover « inférieur à cinquante millions (50 000 000) de francs CFA »; ISB (real regime) from 50 m; LF 2026 art. 11 does not amend art. 195. Conditions: turnover test approximated by profit: modelled (note in docstring).: "inférieur à cinquante millions (50 000 000) de francs CFA". Reviewed.b. -/
-- provenance: statute (CGI 2025 art. 195: 50 000 000 F)
theorem anchor_NeGlobal_isbIndividualThreshold_o6b : NeGlobal.isbIndividualThreshold = 50000000 := rfl
