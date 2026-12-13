import BfGlobal.Capital
import BfGlobal.Consumption
import BfGlobal.Corporate
import BfGlobal.Y2026.Model

/-!
# BfGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x100, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/bf_cgi2026_dgi.txt (sha256 0887ed684ad5a83d, offset 401819), in force: Code général des impôts, édition officielle 2026 à jour de la loi de finances 2026 (DGI, dgi.bf CGI-2026-v2.pdf, text layer): art. 317 (loi n°042-2024/ALT art. 31): TVA 18 %, réduit à 10 %: "Art.317.- (Loi n°042-2024/ALT du 23 • pour les transports aériens décembre 2024 art. 31) Le taux de la nationaux. TVA est fixé à 18 %. Lorsque la liquidation fait apparaître des Ce taux est réduit à 10% :". Reviewed. -/
theorem anchor_BfGlobal_vatX : BfGlobal.vatX.standard = 18 * 100 ∧ BfGlobal.vatX.reduced = 10 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/bf_cgi2026_dgi.txt (sha256 0887ed684ad5a83d, offset 99646), in force: Code général des impôts, édition officielle 2026 à jour de la loi de finances 2026 (DGI, dgi.bf CGI-2026-v2.pdf, text layer): art. 87: impôt sur les sociétés 27,5 %: "Art.87.- Le taux de l’impôt sur les Art.89.- (loi n°029-2022/ALT du 24 sociétés est de 27,5 %.". Reviewed. -/
theorem anchor_BfGlobal_citR : BfGlobal.citR.sched = TaxKernel.Schedule.flat (275 * 10) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/bf_cgi2026_dgi.txt (sha256 0887ed684ad5a83d, offset 100033), in force: Code général des impôts, édition officielle 2026 à jour de la loi de finances 2026 (DGI, dgi.bf CGI-2026-v2.pdf, text layer): art. 89 (loi n°029-2022/ALT art. 23): minimum 0,5 % of turnover, at least 1 000 000 F CFA (régime réel normal): "Il est fait application d’un taux de 0,5% négligée. mais en aucun cas le montant ne peut être inférieur à : A. Minimum forfaitaire • un million (1 000 000) de francs". Reviewed. -/
theorem anchor_BfGlobal_minT : BfGlobal.minT.bp = 50 ∧ BfGlobal.minT.floor = 1000000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/bf_cgi2026_dgi.txt (sha256 0887ed684ad5a83d, offset 198234), in force: Code général des impôts du Burkina Faso, édition 2026 (DGI; law/bf_cgi2026_dgi.txt, saved by A16; two-column PDF text layer): art. 140 2) IRCM 12,5 % on dividends and other products (1 000 000 -> 125 000): "Art.140.- Sous réserve des conventions 2) Pour les revenus de valeurs internationales relatives aux doubles mobilières, le taux de l’impôt est fixé impositions, le taux de l’impôt sur le à: revenu des capitaux mobiliers est le • 6 % pour les intérêts, arrérages suivant : et autres produits des obligations 1) Pour les revenus des créances, et pour émises au Burkina Faso ; tous les revenus non soumi". Reviewed. -/
theorem anchor_BfGlobal_ircmDiv_a24 : (BfGlobal.ircmDiv.run [] BfGlobal.ircmDivT []).map (·.due) = [1000000 * 125 / 1000] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/bf_cgi2026_dgi.txt (sha256 0887ed684ad5a83d, offset 198234), in force: Code général des impôts du Burkina Faso, édition 2026 (DGI; law/bf_cgi2026_dgi.txt, saved by A16; two-column PDF text layer): art. 140 1) 25 % on revenus des créances, halved for interest on deposit accounts = 12,5 % (1 000 000 -> 125 000): "Art.140.- Sous réserve des conventions 2) Pour les revenus de valeurs internationales relatives aux doubles mobilières, le taux de l’impôt est fixé impositions, le taux de l’impôt sur le à: revenu des capitaux mobiliers est le • 6 % pour les intérêts, arrérages suivant : et autres produits des obligations 1) Pour les revenus des créances, et pour émises au Burkina Faso ; tous les revenus non soumi". Reviewed. -/
theorem anchor_BfGlobal_ircmInt_a24 : (BfGlobal.ircmInt.run [] BfGlobal.ircmIntT []).map (·.due) = [1000000 * 25 / 100 / 2] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/bf_cgi2026_dgi.txt (sha256 0887ed684ad5a83d, offset 177521), in force: Code général des impôts du Burkina Faso, édition 2026 (DGI; law/bf_cgi2026_dgi.txt, saved by A16; two-column PDF text layer): art. 125 1) monthly rent less an abattement forfaitaire de 50 %, art. 126 18 % to 100 000 F, 25 % above (rent 4 800 000 a year -> 12 x 43 000): "Art.126.- Le montant de l’impôt • les loyers ; sur les revenus fonciers est obtenu • les dépenses incombant par application des taux progressifs normalement au bailleur, mises par tranches ci-après au revenu net contractuellement à la charge du imposable : locataire ; • tranche de 0 à 100.000 francs • la valeur mensuelle de CFA : 18 % l’amortissement des investissements • au-dessus de 100.000 fran". Reviewed. -/
theorem anchor_BfGlobal_irf_a24 : (BfGlobal.irf.run [] BfGlobal.irfT []).map (·.due) = [12 * (100000 * 18 / 100 + (200000 - 100000) * 25 / 100)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/bf_cgi2026_dgi.txt (sha256 0887ed684ad5a83d, offset 250238), in force: Code général des impôts du Burkina Faso, édition 2026 (DGI; law/bf_cgi2026_dgi.txt, saved by A16; two-column PDF text layer): art. 212 retenue 20 % on payments to non-established persons (services); art. 140 12,5 % (dividends, interest); the royalty row (20 %) not compared: "Art.212.- (loi n°029-2022/ALT du 24 Art.211.- La retenue à la source décembre 2022 art. 36) (Loi n°014- s’applique aux rémunérations payées 2025/ALT du 14 octobre 2025 art. 6) notamment : Le taux de la retenue à la source est • pour la fourniture d’études et fixé à 20% du montant net des sommes". Reviewed. -/
theorem anchor_BfGlobal_whtR_a24 : (BfGlobal.whtR.rules.map (·.rateBp)).take 1 = [20 * 100] ∧ (BfGlobal.whtR.rules.map (·.rateBp)).drop 2 = [1250, 1250] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/bf_cgi2026_dgi.txt (sha256 0887ed684ad5a83d, offset 290222), in force: Code général des impôts, édition officielle 2026 (DGI, CGI-2026-v2.pdf text layer), art. 263 tariff table, in force 2026. Conditions: zone and comfort level: input (declared tariff bfTaxeResidence); exemptions art. 261: not modelled.: "Niveau 1 Non 2.000 1.500 1.000". Reviewed. -/
-- provenance: statute (CGI 2026 art. 263: lowest tariff Niveau 1 zone C '1.000')
theorem anchor_BfGlobal_Y2026_taxeResidenceMin_o6 : BfGlobal.Y2026.taxeResidenceMin = 1000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/bf_cgi2026_dgi.txt (sha256 0887ed684ad5a83d, offset 290895), in force: Code général des impôts, édition officielle 2026 (DGI, CGI-2026-v2.pdf text layer), art. 263 tariff table, in force 2026. Conditions: zone and comfort level: input (declared tariff bfTaxeResidence); exemptions art. 261: not modelled.: "forte (existence 36.000 36.000 36.000 d’une piscine)". Reviewed. -/
-- provenance: statute (CGI 2026 art. 263: highest tariff Niveau 13 '36.000')
theorem anchor_BfGlobal_Y2026_taxeResidenceMax_o6 : BfGlobal.Y2026.taxeResidenceMax = 36000 := by decide
