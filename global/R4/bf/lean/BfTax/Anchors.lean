import BfTax.Basic
import BfTax.Params

/-!
# BfTax: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x100, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/bf_cgi2026_dgi.txt (sha256 0887ed684ad5a83d, offset 163795), in force: Code général des impôts, édition officielle 2026 à jour de la loi de finances 2026 (DGI, dgi.bf CGI-2026-v2.pdf, text layer): art. 112: IUTS monthly bands 0 / 12,10 / 13,90 / 15,70 / 18,40 / 21,70 / 25 % (gaps of 100 F read as continuous limits): "• 0 à 30.000 francs CFA : 0 % pour le compte du Trésor public. • 30.100 à 50.000 francs CFA : 12,10 % Les retenues portent sur le montant net du revenu imposable déterminé dans les • 50.100 à 80.000 francs CFA : conditions indiquées à l’article 109. 13,90 % • 80.100 à 120.000 francs CFA : Les taux applicables au revenu mensuel 15,70 % imposable sont fixés comme suit, pour Code général des impôts 2". Reviewed. -/
theorem anchor_BfTax_monthly : BfTax.monthly = TaxKernel.Schedule.ofList [(0, 0), (30000, 1210), (50000, 1390), (80000, 1570), (120000, 1840), (170000, 2170), (250000, 25 * 100)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/bf_cgi2026_dgi.txt (sha256 0887ed684ad5a83d, offset 162463), in force: Code général des impôts, édition officielle 2026 à jour de la loi de finances 2026 (DGI, dgi.bf CGI-2026-v2.pdf, text layer): art. 111: pension retentions within 8 % of base salary: "limite de 8 % du salaire de base ; la disposition du salarié d’un élément d’actif immobilisé de l’entreprise, • d’un abattement forfaitaire de il est retenu une valeur forfaitaire 25 % du salaire de base pour frais mensuelle égale au douzième de la et charges professionnels. Cet valeur brute du bien figurant au bilan, abattement est réduit à 20 % pour". Reviewed. -/
theorem anchor_BfTax_pensionDedCap : BfTax.pensionDedCap = 8 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/bf_cgi2026_dgi.txt (sha256 0887ed684ad5a83d, offset 162463), in force: Code général des impôts, édition officielle 2026 à jour de la loi de finances 2026 (DGI, dgi.bf CGI-2026-v2.pdf, text layer): art. 111: abattement forfaitaire de 25 % du salaire de base: "limite de 8 % du salaire de base ; la disposition du salarié d’un élément d’actif immobilisé de l’entreprise, • d’un abattement forfaitaire de il est retenu une valeur forfaitaire 25 % du salaire de base pour frais mensuelle égale au douzième de la et charges professionnels. Cet valeur brute du bien figurant au bilan, abattement est réduit à 20 % pour". Reviewed. -/
theorem anchor_BfTax_abatOrdinary : BfTax.abatOrdinary = 25 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/bf_cgi2026_dgi.txt (sha256 0887ed684ad5a83d, offset 164904), in force: Code général des impôts, édition officielle 2026 à jour de la loi de finances 2026 (DGI, dgi.bf CGI-2026-v2.pdf, text layer): art. 113 (loi n°042-2018/AN art. 25): réduction pour charges de famille 8 / 10 / 12 / 14 %: "charges de famille comme suit : mêmes l’impôt afférent aux sommes qui leur sont payées et de verser le montant • 1 charge : 8 % de cet impôt à la recette des impôts, du • 2 charges : 10 % lieu de leur domicile dans les conditions et délais fixés en ce qui concerne les • 3 charges : 12 % retenues à opérer par les employeurs, • 4 charges : 14 %". Reviewed. -/
theorem anchor_BfTax_chargeRate : BfTax.chargeRate 1 = 8 * 100 ∧ BfTax.chargeRate 2 = 10 * 100 ∧ BfTax.chargeRate 3 = 12 * 100 ∧ BfTax.chargeRate 4 = 14 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/bf_cgi2026_dgi.txt (sha256 0887ed684ad5a83d, offset 177030), in force: Code général des impôts, édition officielle 2026 à jour de la loi de finances 2026 (DGI, dgi.bf CGI-2026-v2.pdf, text layer): art. 125 1): abattement forfaitaire de 50 % on gross rent: "par le bailleur au cours du mois ou à construction ; de la période considérée et au titre de • les suppléments de loyers et autres chaque location, sous déduction d’un revenus exceptionnels ; abattement forfaitaire de 50 %.". Reviewed. -/
theorem anchor_BfTax_rentAbat : BfTax.rentAbat = 50 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/bf_cgi2026_dgi.txt (sha256 0887ed684ad5a83d, offset 177521), in force: Code général des impôts, édition officielle 2026 à jour de la loi de finances 2026 (DGI, dgi.bf CGI-2026-v2.pdf, text layer): art. 126: IRF 0 à 100.000 francs CFA 18 %, au-dessus 25 %: "Art.126.- Le montant de l’impôt • les loyers ; sur les revenus fonciers est obtenu • les dépenses incombant par application des taux progressifs normalement au bailleur, mises par tranches ci-après au revenu net contractuellement à la charge du imposable : locataire ; • tranche de 0 à 100.000 francs • la valeur mensuelle de CFA : 18 % l’amortissement des investissements • au-dessus de 100.000 fran". Reviewed. -/
theorem anchor_BfTax_irfMonthly : BfTax.irfMonthly = TaxKernel.Schedule.ofList [(0, 18 * 100), (100000, 25 * 100)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/bf_cgi2026_dgi.txt (sha256 0887ed684ad5a83d, offset 198541), in force: Code général des impôts, édition officielle 2026 à jour de la loi de finances 2026 (DGI, dgi.bf CGI-2026-v2.pdf, text layer): art. 140 1): 25 %, réduit de moitié for deposit and current account interest: "1) Pour les revenus des créances, et pour émises au Burkina Faso ; tous les revenus non soumis à un taux • 12,5 % pour tous autres produits, spécifique, le taux de l’impôt est fixé sous réserve de la réduction à 25 %. temporaire édictée par l’article Il est réduit de moitié pour les intérêts,". Reviewed. -/
theorem anchor_BfTax_bankInterestRate : BfTax.bankInterestRate = 25 * 100 / 2 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/bf_cgi2026_dgi.txt (sha256 0887ed684ad5a83d, offset 198646), in force: Code général des impôts, édition officielle 2026 à jour de la loi de finances 2026 (DGI, dgi.bf CGI-2026-v2.pdf, text layer): art. 140 2): 12,5 % pour tous autres produits (dividends): "• 12,5 % pour tous autres produits,". Reviewed. -/
theorem anchor_BfTax_dividendRate : BfTax.dividendRate = 125 * 10 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/bf_cgi2026_dgi.txt (sha256 0887ed684ad5a83d, offset 27807), in force: Code général des impôts du Burkina Faso, édition 2026 (DGI; law/bf_cgi2026_dgi.txt, saved by A16; two-column PDF text layer): art. 13 bénéfice arrondi aux mille francs inférieurs; 10 % to 500 000, 20 % to 1 000 000, 27,5 % above: "Art.13.- Sur le bénéfice imposable, Le paiement est effectué auprès de arrondi aux mille (1.000) francs CFA la recette des impôts du service de inférieurs, il est fait application des taux rattachement du contribuable au vu de progressifs suivants pour chaque tranche la déclaration de résultat fiscal. de revenu : Art.16.- Le montant du minimum • de 0 à 500.000 francs CFA : 10 % forfaitaire de perc". Reviewed. -/
theorem anchor_BfTax_ibicaYear_a24 : BfTax.ibicaYear 500000 = 50000 ∧ BfTax.ibicaYear 1000000 = 50000 + 500000 * 20 / 100 ∧ BfTax.ibicaYear 1000999 = 50000 + 500000 * 20 / 100 ∧ BfTax.ibicaYear 2000000 = 50000 + 100000 + 1000000 * 275 / 1000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/bf_cgi2026_dgi.txt (sha256 0887ed684ad5a83d, offset 175530), in force: CGI 2026 (DGI official edition) art. 122 4) (text printed in two columns; continues "francs CFA par mois"), in force 2026; model in whole francs CFA: "4) Les loyers dont le cumul par bailleur Art.123.- Sauf dispositions expresses n’excède pas vingt mille (20.000)". Reviewed. -/
theorem anchor_BfTax_rentMonthlyExemption_a28 : BfTax.rentMonthlyExemption = 20000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cnss_decret2023_0129_ocr.txt (sha256 efdd070bbf33233d, offset 2363), in force: Décret n°2023-0129/PRES-TRANS/PM/MFPTPS/MEFP du 24 février 2023 art. 3 (OCR of held official CNSS scan), effective 2022-08-30 (art. 6); no later decree found in the held texts or the burkina-faso-law mirror (searched 'taux de cotisation': only Loi 054-98); cnss.bf unreachable (TLS hostname mismatch) on 2026-12-13. Carried to 2026.: "La participation du travailleur salarié est fixée à 5,5 % au titre de la branche des pensions.". Reviewed. -/
-- provenance: statute (Décret 2023-0129 art. 3 'fixée à 5,5 %' = 550 bp)
theorem anchor_BfTax_cnssEmployee_o6 : BfTax.cnssEmployee = 550 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cnss_arrete2022_067_ocr.txt (sha256 1cb9edb625b5efb0, offset 2080), in force: Arrêté n°2022-067/MFPTPS/SG/DGPS du 30 août 2022 art. 2 (OCR of held official CNSS scan), effective on signature (art. 4); no later arrêté found in the held texts or mirror; cnss.bf unreachable 2026-12-13. Carried to 2026.: "soit huit cent mille (800 000) Francs CFA par assuré et par mois.". Reviewed. -/
-- provenance: statute (Arrêté 2022-067 art. 2 '(800 000) Francs CFA par assuré et par mois')
theorem anchor_BfTax_cnssMonthlyCeiling_o6 : BfTax.cnssMonthlyCeiling = 800000 := by decide
