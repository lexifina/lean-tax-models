import BjGlobal.Capital
import BjGlobal.Consumption
import BjGlobal.Corporate
import BjGlobal.Other
import BjGlobal.Property
import BjGlobal.ShareIncome
import BjGlobal.Social
import BjGlobal.Transfers
import BjGlobal.Y2026.FamilyBenefits
import BjGlobal.Y2026.Model
import BjGlobal.Z1Records5

/-!
# BjGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/bj_cgi2026_dgi_lf2025-22_20261127.txt (sha256 2172d3155589e108, offset 68755), in force: Code général des impôts 2026 du Bénin (loi n° 2021-15, mise à jour de la loi n° 2025-22 du 8 décembre 2025 portant loi de finances pour la gestion 2026), DGI edition (impots.bj, fetched 27.11.2026; copied by A25 from exchange/law/BJ + ARCHIVE_INDEX, text by pdftotext), art. 46 1): 25 % industry (not extractive) and private schools, 30 % otherwise: "Article 46 : 1) Le taux de l’impôt est fixé à : 27 a) 25 % du bénéfice imposable pour : - les personnes morales ayant une activité industrielle, à l’exception des industries extractives ; - les écoles privées d’enseignement scolaire, universitaire, technique et professionnel ; b) 30% du bénéfice imposable pour les personnes morales autres". Reviewed. -/
theorem anchor_BjGlobal_isOf_a25 : (BjGlobal.isOf {}).sched = TaxKernel.Schedule.flat (30 * 100) ∧ (BjGlobal.isOf { flags := ["industrial"] }).sched = TaxKernel.Schedule.flat (25 * 100) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/bj_cgi2026_dgi_lf2025-22_20261127.txt (sha256 2172d3155589e108, offset 69356), in force: Code général des impôts 2026 du Bénin (loi n° 2021-15, mise à jour de la loi n° 2025-22 du 8 décembre 2025 portant loi de finances pour la gestion 2026), DGI edition (impots.bj, fetched 27.11.2026; copied by A25 from exchange/law/BJ + ARCHIVE_INDEX, text by pdftotext), art. 47 (not amended by the LF 2026): minimum 10 % (sociétés à prépondérance immobilière), 3 % (BTP), 1 % otherwise of produits encaissables, at least 250 000: "Article 47 : (Modifié par les lois de finances pour 2023 et 2024) 1) Le montant de l’impôt ne peut être inférieur à un minimum de perception égal à : - 10% des produits encaissables pour les sociétés à prépondérance immobilière au sens de l’article 101 du présent code ; - 3% des produits encaissables pour les entreprises du secteur du bâtiment et des travaux publics ; - 1% des produits encaissable". Reviewed. -/
theorem anchor_BjGlobal_minOf_a25 : (BjGlobal.minOf {}).bp = 1 * 100 ∧ (BjGlobal.minOf {}).floor = 250000 ∧ (BjGlobal.minOf { flags := ["realEstate"] }).bp = 10 * 100 ∧ (BjGlobal.minOf { flags := ["construction"] }).bp = 3 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/bj_cgi2026_dgi_lf2025-22_20261127.txt (sha256 2172d3155589e108, offset 166836), in force: Code général des impôts 2026 du Bénin (loi n° 2021-15, mise à jour de la loi n° 2025-22 du 8 décembre 2025 portant loi de finances pour la gestion 2026), DGI edition (impots.bj, fetched 27.11.2026; copied by A25 from exchange/law/BJ + ARCHIVE_INDEX, text by pdftotext), art. 142 1)-2): 20 % on sums due to non-residents not established in Benin (royalties, services); art. 86 1) 5 % on dividends to non-resident partners; art. 88 15 % on interest: "Article 142 : (Modifié par la loi de finances pour 2023) 1) Le taux de la retenue est fixé à 20%. 2) La retenue s’applique sur le montant des sommes dues aux personnes nonrésidentes et non établies en République du Bénin". Reviewed. -/
theorem anchor_BjGlobal_wht_a25 : BjGlobal.wht.rules.map (·.rateBp) = [20 * 100, 20 * 100, 5 * 100, 15 * 100] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/bj_cgi2026_dgi_lf2025-22_20261127.txt (sha256 2172d3155589e108, offset 118974), in force: Code général des impôts 2026 du Bénin (loi n° 2021-15, mise à jour de la loi n° 2025-22 du 8 décembre 2025 portant loi de finances pour la gestion 2026), DGI edition (impots.bj, fetched 27.11.2026; copied by A25 from exchange/law/BJ + ARCHIVE_INDEX, text by pdftotext), art. 88: 15 % (fixture 1 000 000 of interest): "Article 88 : Pour les revenus des créances, dépôts et cautionnements, l’impôt est calculé par application à la base d’imposition d’un taux de 15%". Reviewed. -/
theorem anchor_BjGlobal_ircmInt_a25 : ((BjGlobal.ircmInt.run [] BjGlobal.ircmIntT []).map (·.due)) = [1000000 * 15 / 100] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/bj_cgi2026_dgi_lf2025-22_20261127.txt (sha256 2172d3155589e108, offset 133137), in force: Code général des impôts 2026 du Bénin (loi n° 2021-15, mise à jour de la loi n° 2025-22 du 8 décembre 2025 portant loi de finances pour la gestion 2026), DGI edition (impots.bj, fetched 27.11.2026; copied by A25 from exchange/law/BJ + ARCHIVE_INDEX, text by pdftotext), art. 104 1): 12 % of gross rent (fixture 1 000 000; the family charges the rate only, the art. 104 2) 4 000 ORTB levy is not in this family): "Article 104 : 1) Le taux de l’impôt sur les revenus fonciers est fixé à 12%. 2) L’impôt résultant de l’application du taux ci-dessus est majoré d’une redevance de quatre mille (4 000) francs CFA". Reviewed. -/
theorem anchor_BjGlobal_irf_a25 : ((BjGlobal.irf.run [] BjGlobal.irfT []).map (·.due)) = [1000000 * 12 / 100] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/bj_cgi2026_dgi_lf2025-22_20261127.txt (sha256 2172d3155589e108, offset 142991), in force: Code général des impôts 2026 du Bénin (loi n° 2021-15, mise à jour de la loi n° 2025-22 du 8 décembre 2025 portant loi de finances pour la gestion 2026), DGI edition (impots.bj, fetched 27.11.2026; copied by A25 from exchange/law/BJ + ARCHIVE_INDEX, text by pdftotext), art. 115: 5 % of the gain, at least 1 % of the price (fixture: price 5 000 000, cost 3 000 000: 100 000 > 50 000): "Article 115 : 1) Le taux de la taxe est fixé à 5%. 2) Le montant de la taxe ne peut en aucun cas être inférieur à 1% du prix de cession". Reviewed. -/
theorem anchor_BjGlobal_tpvi_a25 : ((BjGlobal.tpvi.run [] BjGlobal.tpviT []).map (·.due)) = [(5000000 - 3000000) * 5 / 100] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/bj_cgi2026_dgi_lf2025-22_20261127.txt (sha256 2172d3155589e108, offset 183683), in force: Code général des impôts 2026 du Bénin (loi n° 2021-15, mise à jour de la loi n° 2025-22 du 8 décembre 2025 portant loi de finances pour la gestion 2026), DGI edition (impots.bj, fetched 27.11.2026; copied by A25 from exchange/law/BJ + ARCHIVE_INDEX, text by pdftotext), art. 159: councils set 3-7 % (unbuilt) and 4-8 % (built); where none is adopted 5 % unbuilt and 6 % built (fixture: rental value 1 000 000 built, 1 000 000 land): "Article 159 : (Modifié par les lois de finances pour 2023 et 2024) 1) Les taux de la taxe foncière unique sont fixés chaque année par les conseils municipaux ou communaux et ne peuvent excéder les limites ci-après : - 3 à 7 % pour les propriétés non bâties ; - 4 à 8 % pour les propriétés bâties. 2) Les collectivités locales doivent faire connaître à la direction générale des impôts au plus tard le". Reviewed. -/
theorem anchor_BjGlobal_tfu_a25 : ((BjGlobal.tfu.run [] BjGlobal.tfuT []).map (·.due)) = [1000000 * 6 / 100, 1000000 * 5 / 100] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/bj_cgi2026_dgi_lf2025-22_20261127.txt (sha256 2172d3155589e108, offset 330084), in force: Code général des impôts 2026 du Bénin (loi n° 2021-15, mise à jour de la loi n° 2025-22 du 8 décembre 2025 portant loi de finances pour la gestion 2026), DGI edition (impots.bj, fetched 27.11.2026; copied by A25 from exchange/law/BJ + ARCHIVE_INDEX, text by pdftotext), art. 331 1): 5 % on transfers for consideration of immovables (fixture 1 000 000): "Article 331 : (Modifié par la loi de finances pour 2024) 1) Sont soumises à un droit de 5 %, les mutations à titre onéreux d’immeubles, de droits réels immobiliers ou de parts de sociétés à prépondérance immobilière au sens de l’article 109 du présent Code". Reviewed. -/
theorem anchor_BjGlobal_mutImm_a25 : ((BjGlobal.mutImm.run [] BjGlobal.mutImmT []).map (·.due)) = [1000000 * 5 / 100] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/bj_cgi2026_dgi_lf2025-22_20261127.txt (sha256 2172d3155589e108, offset 265508), in force: Code général des impôts 2026 du Bénin (mis à jour de la loi de finances n° 2025-22 pour 2026), DGI, art. 241: "Article 241 : Le taux de la taxe sur la valeur ajoutée est fixé à 18%.". Reviewed. -/
theorem anchor_BjGlobal_tva_o7 : BjGlobal.tva.standard = 18 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/bj_cgi2026_dgi_lf2025-22_20261127.txt (sha256 2172d3155589e108, offset 302267), in force: Code général des impôts 2026 du Bénin (mis à jour de la loi de finances n° 2025-22 pour 2026), DGI, art. 283 2) (petroleum products); ad valorem rates 40 % / 15 % / 7 % at art. 277 (modifié par la loi de finances pour 2025): "2) Le tarif de la taxe est de : - 65 francs CFA/litre pour le super carburant ; - 55 francs CFA/litre pour l’essence ordinaire ; - 0 franc/litre pour le pétrole ; - 20 francs CFA/litre pour le gas-oil". Reviewed. -/
theorem anchor_BjGlobal_accises_o7 : BjGlobal.accises.map (·.advBp) = [40*100,40*100,15*100,15*100,15*100,7*100,0,0] ∧ BjGlobal.accises.map (·.perUnitNum) = [0,0,0,0,0,0,65,20] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/bj_cgi2026_dgi_lf2025-22_20261127.txt (sha256 2172d3155589e108, offset 300190), in force: Code général des impôts 2026 du Bénin (mis à jour de la loi de finances n° 2025-22 pour 2026), DGI, art. 277 (ad valorem rates): "Article 277 : (Modifié par la loi de finances pour 2025) Le taux de la taxe est fixé comme suit : 1) cigarettes, cigares, cigarillos, tabac à fumer et autres succédanés de tabacs : 40". Reviewed. -/
theorem anchor_BjGlobal_accises_adv_o7 : BjGlobal.accises.map (·.advBp) = [40*100,40*100,15*100,15*100,15*100,7*100,0,0] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/bj_cgi2026_dgi_lf2025-22_20261127.txt (sha256 2172d3155589e108, offset 0), in force: Code général des impôts 2026 du Bénin (mis à jour de la loi de finances n° 2025-22 pour 2026), DGI, taxe sur les véhicules à moteur (9 CV -> 30 000; 16 CV -> 60 000): "- de 8 à 10 chevaux : 30 000 francs CFA ; - de 11 à 15 chevaux : 40 000 francs CFA ; - au-dessus de 15 chevaux : 60 000 francs CFA.". Reviewed. -/
theorem anchor_BjGlobal_tvm_o7 : (BjGlobal.tvm.run [] { id := "h", household := { id := "h" }, raw := Lean.Json.mkObj [("assets", Lean.Json.arr #[Lean.Json.mkObj [("kind", "vehicle"), ("value", (1 : Int)), ("fiscalHp", (9 : Int))], Lean.Json.mkObj [("kind", "vehicle"), ("value", (1 : Int)), ("fiscalHp", (16 : Int))]])] } []).map (·.due) = [30000, 60000] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/bj_cgi2026_dgi_lf2025-22_20261127.txt (sha256 2172d3155589e108, offset 214261), in force: Code général des impôts 2026 du Bénin (mis à jour de la loi de finances n° 2025-22 pour 2026), DGI, patente: droit fixe (turnover 3 000 000 000 -> 70 000 + 2 x 10 000) and art. 205 droit proportionnel Cotonou 17 % (rental value 60 000 000 -> 10 200 000): "Chiffre d’affaires inférieur ou égal à un milliard 70 000 francs CFA 60 000 francs CFA Chiffre d’affaires supérieur au milliard Ajouter au tarif ci-dessus 10 000 francs CFA par milliard ou fraction de milliard supplémentaire". Reviewed. -/
theorem anchor_BjGlobal_patente_o7 : (BjGlobal.patente.run [] { id := "c", entity := .company, household := { id := "c" }, company := { turnover := 3000000000, profit := 0, payroll := 0 }, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("premisesRentalValue", (60000000 : Int)), ("premisesOwned", false)])] } []).map (·.due) = [70000 + 2 * 10000, 60000000 * 17 / 100] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/bj_cgi2026_dgi_lf2025-22_20261127.txt (sha256 2172d3155589e108, offset 0), in force: Code général des impôts 2026 du Bénin (mis à jour de la loi de finances n° 2025-22 pour 2026), DGI, art. 205 (droit proportionnel, Cotonou): "Localités Taux Cotonou 17%". Reviewed. -/
theorem anchor_BjGlobal_patente_prop_o7 : ((BjGlobal.patente.run [] { id := "c", entity := .company, household := { id := "c" }, company := { turnover := 3000000000, profit := 0, payroll := 0 }, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("premisesRentalValue", (60000000 : Int)), ("premisesOwned", false)])] } []).map (·.due)).getLast? = some (60000000 * 17 / 100) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/bj_cgi2026_dgi_lf2025-22_20261127.txt (sha256 2172d3155589e108, offset 208298), in force: Code général des impôts 2026 du Bénin (mis à jour de la loi de finances n° 2025-22 pour 2026), DGI, art. 194 (fixture vpsT: payroll 1 000 000): "Article 194 : Le taux du versement patronal sur salaires est fixé à 4%.". Reviewed. -/
theorem anchor_BjGlobal_vps_o7 : (BjGlobal.vps.run [] BjGlobal.vpsT []).map (·.due) = [1000000 * 4 / 100] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/bj_cgi2026_dgi_lf2025-22_20261127.txt (sha256 2172d3155589e108, offset 387355), in force: Code général des impôts 2026 du Bénin (mis à jour de la loi de finances n° 2025-22 pour 2026), DGI, droits d'enregistrement, donations entre vifs (fixture donationT: 10 000 000): "2) Les donations entre vifs sont assujetties à un droit proportionnel de 5%.". Reviewed. -/
theorem anchor_BjGlobal_donation_o7 : (BjGlobal.donation.run [] BjGlobal.donationT []).map (·.due) = [10000000 * 5 / 100] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/bj_cgi2026_dgi_lf2025-22_20261127.txt (sha256 2172d3155589e108, offset 401836), in force: Code général des impôts 2026 du Bénin (mis à jour de la loi de finances n° 2025-22 pour 2026), DGI, droit de timbre (papier 1 200); other fixed rows at arts. 415, 423, 429, 348: "Le tarif du droit de timbre est fixé à mille deux cents (1.200) francs CFA, quelle que soit la dimension du papier.". Reviewed. -/
theorem anchor_BjGlobal_Z1Records5_levies26_o7 : BjGlobal.Z1Records5.levies26.map (·.fixed) = [1200,0,100,0,1000,3000,10000] ∧ BjGlobal.Z1Records5.levies26.map (·.above) = [-1,-1,-1,100000,-1,-1,-1] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/bj_rescrits2026_dgi_20261127.txt (sha256 299b64d0f8d58260, offset 127538), in force: Recueil des rescrits 2026, DGI Bénin (arrêté n° 529-c/MEF du 03 mars 2022, in force 2026): "Ce seuil est fixé à 50 000 000 par l’arrêté n° 529-c/MEF/DC/SGM/DGI/DLC/054SGG22 du 03 mars 2022". Reviewed. -/
theorem anchor_BjGlobal_ShareIncome_tpsThreshold_o7 : BjGlobal.ShareIncome.tpsThreshold = 50000000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/bj_decret2014-786_sgg_20261213.txt (sha256 61ceb4ac57b05ae7, offset 1747), in force: Décret n° 2014-786 (SGG), art. 1; no later decree found in the mirror or on sgg.gouv.bj, taken as in force 2026: "Le taux mensuel des allocations familiales du régime général de sécurité sociale géré par la Caisse Nationale de Sécurité Sociale est fixé à deux mille cinq cents (2.500) francs CFA par enfant". Reviewed. -/
theorem anchor_BjGlobal_Y2026_FamilyBenefits_monthlyRate_o7 : BjGlobal.Y2026.FamilyBenefits.monthlyRate = 2500 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/bj_lfr2026_loi2026-10_dgi.ocr.txt (sha256 f7bd0b6772448164, offset 5837), in force: Loi n° 2026-10 portant loi de finances rectificative pour 2026 (OCR text of the official scan, DGI): "qui régularisent leur situation avant le 31 décembre 2026 bénéficient d'un taux réduit d'imposition égal a 7,5 %". Reviewed. -/
theorem anchor_BjGlobal_Y2026_ircmNonDistribues26_o7 : (BjGlobal.Y2026.ircmNonDistribues26.run [] { id := "c", entity := .company, household := { id := "c" }, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("retainedProfits2022", (1234567 : Int))])] } []).map (·.due) = [1234567 * 75 / 1000] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/bj_cgi2026_dgi_lf2025-22_20261127.txt (sha256 2172d3155589e108, offset 117035), in force: Code général des impôts 2026 du Bénin (mis à jour de la loi de finances n° 2025-22 pour 2026), DGI, art. 86 1) (listed shares, 5 %): "Article 86 : Pour les revenus des valeurs mobilières autres que les obligations, l’impôt est calculé comme suit : 1) 5% pour". Reviewed. -/
def anchorBjEmptyFamily : TaxKernel.Global.Family := { name := "x", covers := [], run := fun _ _ _ => [] }
theorem anchor_BjGlobal_ShareIncome_wrapDividend_o7 : ((BjGlobal.ShareIncome.wrapDividend anchorBjEmptyFamily).run [] { id := "h", household := { id := "h" }, incomes := [{ kind := .dividend, amount := 1234567 }], raw := Lean.Json.mkObj [("incomes", Lean.Json.arr #[Lean.Json.mkObj [("listed", true)]])] } []).map (·.due) = [1234567 * 5 / 100] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/bj_cgi2026_dgi_lf2025-22_20261127.txt (sha256 2172d3155589e108, offset 200375), in force: Code général des impôts 2026 du Bénin (mis à jour de la loi de finances n° 2025-22 pour 2026), DGI, TPS art. 1) 5 %; minimum 10 000 and 4 000 at art. 183 2), 3); 30 % at art. 63; 1,5 % at art. 64: "1) La taxe professionnelle synthétique est déterminée par application au montant des recettes annuelles, d’un taux de 5%.". Reviewed. -/
theorem anchor_BjGlobal_ShareIncome_businessCharges_o7 : (BjGlobal.ShareIncome.businessCharges { id := "h", year := 2026, household := { id := "h", adults := [{ }], raw := Lean.Json.mkObj [("adults", Lean.Json.arr #[Lean.Json.mkObj [("businessRevenue", (43210987 : Int))]])] } }).map (·.due) = [43210987 * 5 / 100, 4000] ∧ (BjGlobal.ShareIncome.businessCharges { id := "h", year := 2026, household := { id := "h", adults := [{ }], raw := Lean.Json.mkObj [("adults", Lean.Json.arr #[Lean.Json.mkObj [("businessRevenue", (100000 : Int))]])] } }).map (·.due) = [10000, 4000] ∧ (BjGlobal.ShareIncome.businessCharges { id := "h", year := 2026, household := { id := "h", adults := [{ selfEmployment := 123456789 }] } }).map (·.due) = [123456789 * 30 / 100, 4000] ∧ (BjGlobal.ShareIncome.businessCharges { id := "h", year := 2026, household := { id := "h", adults := [{ }], raw := Lean.Json.mkObj [("adults", Lean.Json.arr #[Lean.Json.mkObj [("businessRevenue", (876543210 : Int)), ("businessCosts", (866543210 : Int))]])] } }).map (·.due) = [876543210 * 15 / 1000, 4000] := by decide
