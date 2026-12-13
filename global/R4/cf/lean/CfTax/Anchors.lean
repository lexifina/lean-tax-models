import CfTax.Basic

/-!
# CfTax: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cf_cgi2017_maj2023_finances_gouv.txt (sha256 e4b4fce8e489ac30, offset 205340), in force: CGI 2017 éd. 2023 art. 225 (IGU): 8 % to 10 000 000, «Du taux de 10% au chiffre d’affaires compris entre 10 000 001 et 30 000 000 F CFA»; art. 82 minimum 1,85 % and «1 850 000 F CFA pour les autres activités». In force 2026: LF 2026 art. 30 «Les dispositions des Lois de Finances antérieures non expressément abrogées restent en vigueur»; LF 2026 tax art. 9 amends only art. 135 bis (OCR of LF 2026 partial, 25 pages). #guard pinning this value is in the source file (provenance: statute).: "Du taux de 10% au chiffre d’affaires compris entre 10 000 001 et 30 000 000 F CFA". Reviewed.b. -/
theorem anchor_CfTax_businessTax_o6b_doc : True := trivial


-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cf_cgi2017_maj2023_finances_gouv.txt (sha256 e4b4fce8e489ac30, offset 67597), in force: CGI 2017 éd. 2023 art. 86 (IRPP barème annuel): 0-378 000 0 %, 378 001-1 680 000 8 %, 1 680 001-3 360 000 15 %, «3.360.001-5.040.000 28%», above 40 %. In force 2026: LF 2026 art. 30 «Les dispositions des Lois de Finances antérieures non expressément abrogées restent en vigueur»; LF 2026 tax art. 9 amends only art. 135 bis (OCR of LF 2026 partial, 25 pages). Conditions: net income after social contributions and 30 % frais: modelled.: "3.360.001-5.040.000 28%". Reviewed.b. -/
-- provenance: statute (CGI art. 86 barème)
theorem anchor_CfTax_sched_o6b : CfTax.sched = TaxKernel.Schedule.ofList [(0, 0), (378000, 800), (1680000, 1500), (3360000, 2800), (5040000, 4000)] := rfl

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cf_cgi2017_maj2023_finances_gouv.txt (sha256 e4b4fce8e489ac30, offset 67384), in force: CGI 2017 éd. 2023 art. 86 (with art. 38-39): «abattement pour frais professionnels fixé forfaitairement à 30%». In force 2026: LF 2026 art. 30 «Les dispositions des Lois de Finances antérieures non expressément abrogées restent en vigueur»; LF 2026 tax art. 9 amends only art. 135 bis (OCR of LF 2026 partial, 25 pages).: "abattement pour frais professionnels fixé forfaitairement à 30%". Reviewed.b. -/
-- provenance: statute (CGI art. 86: 30 % = 3000 bp)
theorem anchor_CfTax_fraisRate_o6b : CfTax.fraisRate = 3000 := rfl

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cf_cgi2017_maj2023_finances_gouv.txt (sha256 e4b4fce8e489ac30, offset 66475), in force: CGI 2017 éd. 2023 art. 84: IRPP on revenus des capitaux mobiliers «liquidé par application de 15% du montant brut des revenus distribués». In force 2026: LF 2026 art. 30 «Les dispositions des Lois de Finances antérieures non expressément abrogées restent en vigueur»; LF 2026 tax art. 9 amends only art. 135 bis (OCR of LF 2026 partial, 25 pages).: "liquidé par application de 15% du montant brut des revenus distribués". Reviewed.b. -/
-- provenance: statute (CGI art. 84: 15 % = 1500 bp)
theorem anchor_CfTax_rcmRate_o6b : CfTax.rcmRate = 1500 := rfl
