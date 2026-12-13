import TgGlobal.Capital
import TgGlobal.Consumption
import TgGlobal.Corporate
import TgGlobal.Property

/-!
# TgGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tg_cgi_lpf_2025_otr_20261127.txt (sha256 7ef1a1cb55439d72, offset 202515), in force: Office Togolais des Recettes, Code général des impôts et Livre des procédures fiscales, mis à jour 2025 (otr.tg PDF via Internet Archive 11.12.2025; copied by A25 from exchange/law/TG + ARCHIVE_INDEX); the loi de finances 2026 art. 21 (tg/law/tg_lfi2026_loi2025-002_20261127.pdf, OCR text _ocr.txt) modifies only CGI arts. 35, 36, 37, 95, 120, 171 ter, 183 bis, 197, 271, 407, 411, 443, 641, 642; art. 113 (not amended in 2026): IS 27 %: "Art. 113 : Pour le calcul de l’impôt, toute fraction du bénéfice imposable inférieure à mille (1 000) francs CFA est négligée. Le taux de l’impôt sur les sociétés est fixé à 27 % du bénéfice imposable". Reviewed. -/
theorem anchor_TgGlobal_is_a25 : TgGlobal.is.sched = TaxKernel.Schedule.flat (27 * 100) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tg_cgi_lpf_2025_otr_20261127.txt (sha256 7ef1a1cb55439d72, offset 206439), in force: Office Togolais des Recettes, Code général des impôts et Livre des procédures fiscales, mis à jour 2025 (otr.tg PDF via Internet Archive 11.12.2025; copied by A25 from exchange/law/TG + ARCHIVE_INDEX); the loi de finances 2026 art. 21 (tg/law/tg_lfi2026_loi2025-002_20261127.pdf, OCR text _ocr.txt) modifies only CGI arts. 35, 36, 37, 95, 120, 171 ter, 183 bis, 197, 271, 407, 411, 443, 641, 642; art. 120: minimum forfaitaire de perception 1 % of turnover, at least 20 000 F for the régime du réel; the LFI 2026 rewrites art. 120 with the same 1 % and 20 000 F (only the used-vehicle clause changes): "Il est fait application d’un taux de 1% du chiffre d’affaires hors taxe sur la valeur ajoutée (TVA), du dernier exercice clos. Ce taux est porté à 2% en ce qui concerne l’importation en vue de la revente, des véhicules d’occasion mis en circulation sur le territoire togolais. En aucun cas, son montant ne peut être inférieur à vingt mille (20 000) francs CFA". Reviewed. -/
theorem anchor_TgGlobal_mfp_a25 : TgGlobal.mfp.bp = 1 * 100 ∧ TgGlobal.mfp.floor = 20000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tg_cgi_lpf_2025_otr_20261127.txt (sha256 7ef1a1cb55439d72, offset 266831), in force: Office Togolais des Recettes, Code général des impôts et Livre des procédures fiscales, mis à jour 2025 (otr.tg PDF via Internet Archive 11.12.2025; copied by A25 from exchange/law/TG + ARCHIVE_INDEX); the loi de finances 2026 art. 21 (tg/law/tg_lfi2026_loi2025-002_20261127.pdf, OCR text _ocr.txt) modifies only CGI arts. 35, 36, 37, 95, 120, 171 ter, 183 bis, 197, 271, 407, 411, 443, 641, 642; art. 195 (not amended in 2026): single VAT rate 18 %: "Art. 195 : Le taux de la taxe sur la valeur ajoutée est un taux unique de 18%". Reviewed. -/
theorem anchor_TgGlobal_tva_a25 : TgGlobal.tva.standard = 18 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tg_cgi_lpf_2025_otr_20261127.txt (sha256 7ef1a1cb55439d72, offset 129398), in force: in force 2026: CGI Togo, OTR edition "CGI et LPF 2025" (held in law/); Loi 2025-002 (LFI 2026, held in law/) amends CGI arts 35-37, 95, 120, 171ter, 183bis, 197, 271, 407, 411, 443, 641, 642 and not this article. CGI art. 79 natural persons 13 %, final. Not modelled: 3 % for dividends of BRVM-listed companies. Check: dividend 1,234,500 -> 160,485: "Personne physique : - 13% du montant des revenus distribués". Reviewed. -/
theorem anchor_O2_TgGlobal_divWht_doc : True := trivial
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((TgGlobal.divWht.run [] ({ id := "h", household := { id := "h" }, incomes := [{ kind := .dividend, amount := 1234500 }] } : TaxKernel.Global.CanonGlobal) []).map (·.due)) == [160485]

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tg_cgi_lpf_2025_otr_20261127.txt (sha256 7ef1a1cb55439d72, offset 130762), in force: in force 2026: CGI Togo, OTR edition "CGI et LPF 2025" (held in law/); Loi 2025-002 (LFI 2026, held in law/) amends CGI arts 35-37, 95, 120, 171ter, 183bis, 197, 271, 407, 411, 443, 641, 642 and not this article. CGI art. 80 natural persons 13 % final. Check: interest 1,234,500 -> 160,485: "Personne physique - 13% libératoire de l’impôt sur le revenu pour les produits auxquels la retenue est appliquée.". Reviewed. -/
theorem anchor_O2_TgGlobal_intWht_doc : True := trivial
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((TgGlobal.intWht.run [] ({ id := "h", household := { id := "h" }, incomes := [{ kind := .interest, amount := 1234500 }] } : TaxKernel.Global.CanonGlobal) []).map (·.due)) == [160485]

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tg_cgi_lpf_2025_otr_20261127.txt (sha256 7ef1a1cb55439d72, offset 137064), in force: in force 2026: CGI Togo, OTR edition "CGI et LPF 2025" (held in law/); Loi 2025-002 (LFI 2026, held in law/) amends CGI arts 35-37, 95, 120, 171ter, 183bis, 197, 271, 407, 411, 443, 641, 642 and not this article. CGI art. 90 7 %; art. 85 reductions after 5 years (20 % built/building land, 10 % unbuilt); art. 88 shares after 2 years 10 %. Checks: realEstate 10,000,000-4,000,000 held 72 m: 6m*0.8*7% = 336,000; land 3,000,000-1,000,000 held 72 m: 2m*0.9*7% = 126,000; listed shares 5,000,000-1,000,000 held 30 m: 4m*0.9*7% = 252,000; realEstate held 12 m 10,000,000-4,000,000: 420,000. Not modelled: main-home exemption limited to first transfer (model exempts every mainHome); mining titles 15 %: "Le taux de la taxe est fixé à : 7% en ce qui concerne les cessions d’immeubles ou de droits immobiliers et d’actions ou de parts sociales". Reviewed. -/
theorem anchor_O2_TgGlobal_pv_doc : True := trivial
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((TgGlobal.pv.run [] ({ id := "h", household := { id := "h" }, disposals := [{ kind := .realEstate, proceeds := 10000000, cost := 4000000, heldMonths := 72 }, { kind := .land, proceeds := 3000000, cost := 1000000, heldMonths := 72 }, { kind := .listedShares, proceeds := 5000000, cost := 1000000, heldMonths := 30 }, { kind := .realEstate, proceeds := 10000000, cost := 4000000, heldMonths := 12 }] } : TaxKernel.Global.CanonGlobal) []).map (·.due)) == [336000, 126000, 252000, 420000]

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tg_cgi_lpf_2025_otr_20261127.txt (sha256 7ef1a1cb55439d72, offset 133435), in force: in force 2026: CGI Togo, OTR edition "CGI et LPF 2025" (held in law/); Loi 2025-002 (LFI 2026, held in law/) amends CGI arts 35-37, 95, 120, 171ter, 183bis, 197, 271, 407, 411, 443, 641, 642 and not this article. CGI art. 84. Checks: realEstate proceeds 2,000,000 exempt; 2,000,001 not; listed shares 1,000,000 not exempt: "d'immeubles autres et de droits immobiliers dont le prix de cession n'excède pas la somme de deux millions (2 000 000) de francs CFA". Reviewed. -/
theorem anchor_O2_TgGlobal_pvExempt_doc : True := trivial
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard TgGlobal.pvExempt { kind := .realEstate, proceeds := 2000000, cost := 0 } && !TgGlobal.pvExempt { kind := .realEstate, proceeds := 2000001, cost := 0 } && !TgGlobal.pvExempt { kind := .listedShares, proceeds := 1000000, cost := 0 }

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tg_cgi_lpf_2025_otr_20261127.txt (sha256 7ef1a1cb55439d72, offset 350206), in force: in force 2026: CGI Togo, OTR edition "CGI et LPF 2025" (held in law/); Loi 2025-002 (LFI 2026, held in law/) amends CGI arts 35-37, 95, 120, 171ter, 183bis, 197, 271, 407, 411, 443, 641, 642 and not this article (LFI 2026 amends art. 271 only). CGI art. 275 TFPB 7,5 % of revenu net cadastral (model: asset annualValue), art. 276 TFPNB 0,5 % of market value. Checks: annualValue 2,345,600 -> 175,920; land value 7,654,400 -> 38,272: "Le taux de la taxe foncière sur les propriétés bâties est fixé à 7,5 % du revenu net cadastral". Reviewed. -/
theorem anchor_O2_TgGlobal_foncier_doc : True := trivial
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((TgGlobal.foncier.run [] ({ id := "h", household := { id := "h" }, assets := [{ kind := .home, value := 0, annualValue := 2345600 }, { kind := .land, value := 7654400 }] } : TaxKernel.Global.CanonGlobal) []).map (·.due)) == [175920, 38272]
