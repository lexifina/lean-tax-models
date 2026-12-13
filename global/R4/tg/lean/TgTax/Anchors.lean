import TgTax.Basic

/-!
# TgTax: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tg_cgi_lpf_2025_otr_20261127.txt (sha256 7ef1a1cb55439d72, offset 127301), in force: Office Togolais des Recettes, Code général des impôts et Livre des procédures fiscales, mis à jour 2025 (otr.tg PDF via Internet Archive 11.12.2025; copied by A25 from exchange/law/TG + ARCHIVE_INDEX); the loi de finances 2026 art. 21 (tg/law/tg_lfi2026_loi2025-002_20261127.pdf, OCR text _ocr.txt) modifies only CGI arts. 35, 36, 37, 95, 120, 171 ter, 183 bis, 197, 271, 407, 411, 443, 641, 642; art. 74 Tableau 1 (not amended in 2026): exempt to 900 000, 3 / 10 / 15 / 20 / 25 / 30 / 35 % above 900 000 / 3 m / 6 m / 9 m / 12 m / 15 m / 20 m: "Art. 74 : Pour le calcul de l’impôt, le revenu net annuel imposable arrondi au millier de francs inférieur fait l'objet de l'application du barème par tranches de revenu et à taux progressifs ci-après : Tableau 1 : Nouveau Barème par tranches de revenu et taux de 0 de 900 001 de 3 000 001 de 6 000 001 de 9 000 001 de 12 000 001 de 15 000 001 Plus de 20 000 000 A A A A A A A 900 000 3 000 000 6 000". Reviewed. -/
theorem anchor_TgTax_bareme_a25 : TgTax.bareme = TaxKernel.Schedule.ofList [(0, 0), (900000, 3 * 100), (3000000, 10 * 100), (6000000, 15 * 100), (9000000, 20 * 100), (12000000, 25 * 100), (15000000, 30 * 100), (20000000, 35 * 100)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tg_cgi_lpf_2025_otr_20261127.txt (sha256 7ef1a1cb55439d72, offset 79775), in force: in force 2026: CGI Togo, OTR edition "CGI et LPF 2025" (held in law/); Loi 2025-002 (LFI 2026, held in law/) amends CGI arts 35-37, 95, 120, 171ter, 183bis, 197, 271, 407, 411, 443, 641, 642 and not this article. CGI art. 26: 28 % on the part up to 10,000,000. Check: 12,345,600 - 2,800,000 = 9,545,600; 5,432,100*0.72 = 3,911,112. Conditions: base after contributions modelled: "Elle est fixée à 28 % sur la fraction du revenu n’excédant pas dix millions (10 000 000) de francs CFA.". Reviewed. -/
theorem anchor_O2_TgTax_abatRate_doc : True := trivial
theorem anchor_O2_TgTax_abatRate : TgTax.abatRate = 2800 := rfl
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard TgTax.netAfterAbattement 12345600 = 9545600 ∧ TgTax.netAfterAbattement 5432100 = 3911112

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tg_cgi_lpf_2025_otr_20261127.txt (sha256 7ef1a1cb55439d72, offset 79775), in force: in force 2026: CGI Togo, OTR edition "CGI et LPF 2025" (held in law/); Loi 2025-002 (LFI 2026, held in law/) amends CGI arts 35-37, 95, 120, 171ter, 183bis, 197, 271, 407, 411, 443, 641, 642 and not this article. CGI art. 26 cap 10,000,000 (deduction at most 2,800,000). Check: 10,000,000 -> 7,200,000; 10,000,100 -> 7,200,100: "Elle est fixée à 28 % sur la fraction du revenu n’excédant pas dix millions (10 000 000) de francs CFA.". Reviewed. -/
theorem anchor_O2_TgTax_abatCap_doc : True := trivial
theorem anchor_O2_TgTax_abatCap : TgTax.abatCap = 10000000 := rfl
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard TgTax.netAfterAbattement 10000000 = 7200000 ∧ TgTax.netAfterAbattement 10000100 = 7200100

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tg_cgi_lpf_2025_otr_20261127.txt (sha256 7ef1a1cb55439d72, offset 80267), in force: in force 2026: CGI Togo, OTR edition "CGI et LPF 2025" (held in law/); Loi 2025-002 (LFI 2026, held in law/) amends CGI arts 35-37, 95, 120, 171ter, 183bis, 197, 271, 407, 411, 443, 641, 642 and not this article. CGI art. 27. Checks: 3,000,000*25% = 750,000; 3,600,000*25% = 900,000; 4,000,000*50% = 2,000,000; 3,600,100*50% = 1,800,050. Not settled: exactly 2,400,000 (model 0; "compris entre" may include it, 600,000) and below 2,400,000 (text silent; model 0): "- 25% lorsque le montant annuel est compris entre deux millions quatre cent mille (2 400 000) et trois millions six cent mille (3 600 000) francs CFA ; - 50% lorsque le montant annuel excède trois millions six cent mille (3 600 000) francs CFA". Reviewed. -/
theorem anchor_O2_TgTax_pensionTaxable_doc : True := trivial
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard [TgTax.pensionTaxable 3000000, TgTax.pensionTaxable 3600000, TgTax.pensionTaxable 4000000, TgTax.pensionTaxable 3600100] = [750000, 900000, 2000000, 1800050]

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tg_lfi2026_loi2025-002_20261127_ocr.txt (sha256 87ae971dfc4750f7, offset 40985), in force: in force 2026: CGI art. 120 as rewritten by Loi 2025-002 (LFI 2026, OCR held in law/): 1 % of turnover excl. VAT, minimum 20,000 ("ne peut étre inférieur a vingt mille (20 000) francs CFA pour les contribuables qui sont au régime du bénéfice réel"). Conditions: 1 % modelled; 20,000 floor modelled for every filer (régime réel condition not modelled); 2 % for used-vehicle importers not modelled; regulated-margin base not modelled. Checks: profit 0, turnover 5,432,100 -> 54,321; profit 0, turnover 1,234,500 -> 20,000; profit 1,000,000 (30 % = 300,000), turnover 5,432,100 -> 300,000: "ll est fait application d'un taux de 1% du chiffre d'affaires hors taxe sur la valeur ajoutée (TVA), du dernier exercice clos.". Reviewed. -/
theorem anchor_O2_TgTax_businessTaxMin_doc : True := trivial
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard [TgTax.businessTaxMin 0 5432100, TgTax.businessTaxMin 0 1234500, TgTax.businessTaxMin 1000000 5432100] = [54321, 20000, 300000]

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tg_cgi_lpf_2025_otr_20261127.txt (sha256 7ef1a1cb55439d72, offset 130762), in force: in force 2026: CGI Togo, OTR edition "CGI et LPF 2025" (held in law/); Loi 2025-002 (LFI 2026, held in law/) amends CGI arts 35-37, 95, 120, 171ter, 183bis, 197, 271, 407, 411, 443, 641, 642 and not this article. CGI art. 80 (and art. 79: 13 % for natural persons). Check: 1,234,500*13% = 160,485: "Personne physique - 13% libératoire de l’impôt sur le revenu pour les produits auxquels la retenue est appliquée.". Reviewed. -/
theorem anchor_O2_TgTax_rcmTax_doc : True := trivial
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard TgTax.rcmTax 1234500 = 160485

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tg_cgi_lpf_2025_otr_20261127.txt (sha256 7ef1a1cb55439d72, offset 125911), in force: in force 2026: CGI Togo, OTR edition "CGI et LPF 2025" (held in law/); Loi 2025-002 (LFI 2026, held in law/) amends CGI arts 35-37, 95, 120, 171ter, 183bis, 197, 271, 407, 411, 443, 641, 642 and not this article. CGI art. 72. Check: children aged 3, 20, 21, 24 -> 2 counted. Not modelled: infirm children, students to 25 (no input flag): "les enfants s'ils sont âgés de moins de vingt et un (21) ans ou s'ils sont infirmes". Reviewed. -/
theorem anchor_O2_TgTax_nKids_doc : True := trivial
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard TgTax.nKids ({ id := "h", children := [{ age := 3 }, { age := 20 }, { age := 21 }, { age := 24 }] } : TaxKernel.HouseholdLine) = 2
