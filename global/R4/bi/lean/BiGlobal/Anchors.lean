import BiGlobal.Accommodation
import BiGlobal.Capital
import BiGlobal.Consumption
import BiGlobal.Corporate
import BiGlobal.ExciseValues
import BiGlobal.Social
import BiGlobal.VehicleAnnual

/-!
# BiGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lf2026_27_ocr.txt (sha256 93fe8200b3c9a8b1, offset 53743), in force: LF 2026/2027 art. 74 (5 %, from 1 July 2026; LF 2025/26 modifiée art. 75 for Jan-Jun 2026); VAT 10 % Loi TVA 2020 art. 19 (loi_tva_2020_p11_ocr.txt): "Article 74 Tl est opéré une taxe de consommation de services de 5% sur les tarifs d*hébergement hors toute taxe". Reviewed.B. -/
theorem anchor_BiGlobal_Accommodation_rule : (BiGlobal.Accommodation.rule { (default : TaxKernel.Global.CanonGlobal) with year := 2026 }).adValoremBp = 5 * 100 ∧ (BiGlobal.Accommodation.rule { (default : TaxKernel.Global.CanonGlobal) with year := 2026 }).vatBp = 10 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/loi_ir_2020_bob12ter.txt (sha256 e75e50c8e200b453, offset 23805), in force: Loi IR 2020 art. 23 (15 %), art. 122 1° restated 15 % by LF 2026/27 art. 156; in force 2026: "Article 23 Le montant des revenus du capital et des plus-values est imposable au taux proportionnel de quinze pour cent (15%)". Reviewed.B. -/
theorem anchor_BiGlobal_divWht : (BiGlobal.divWht.run [] BiGlobal.divWhtT []).map (·.due) = [1000000 * 15 / 100] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/loi_ir_2020_bob12ter.txt (sha256 e75e50c8e200b453, offset 23805), in force: Loi IR 2020 art. 23 (15 %), art. 122 2° restated 15 % by LF 2026/27 art. 156; in force 2026: "Article 23 Le montant des revenus du capital et des plus-values est imposable au taux proportionnel de quinze pour cent (15%)". Reviewed.B. -/
theorem anchor_BiGlobal_intWht : (BiGlobal.intWht.run [] BiGlobal.intWhtT []).map (·.due) = [1000000 * 15 / 100] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/loi_ir_2020_bob12ter.txt (sha256 e75e50c8e200b453, offset 23805), in force: Loi IR 2020 art. 23 (plus-values 15 %); not derogated by LF 2025/26 or 2026/27; in force 2026: "Article 23 Le montant des revenus du capital et des plus-values est imposable au taux proportionnel de quinze pour cent (15%)". Reviewed.B. -/
theorem anchor_BiGlobal_gains : (BiGlobal.gains.run [] BiGlobal.gainsT []).map (·.due) = [(5000000 - 3000000) * 15 / 100] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/loi_tva_2020_p11_ocr.txt (sha256 d10eb76364601541, offset 1507), in force: Loi TVA 2020 art. 19; LF 2025/26 and 2026/27 derogate only TVA arts 5,10,22; in force 2026: "rdinaire de la TVA est fixé a dix-huit pour cent (18%) de la base taxable. Le taux intermédiaire de la TVA est fixé a dix pour cent (10%)". Reviewed.B. -/
theorem anchor_BiGlobal_vatX : BiGlobal.vatX.standard = 18 * 100 ∧ BiGlobal.vatX.reduced = 10 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lf2026_27_ocr.txt (sha256 93fe8200b3c9a8b1, offset 66388), in force: LF 2026/2027 (Loi 1/10 du 30 juin 2026) art. 90 b) 1,2,4,5,6 and a) 3 (autres vins 80 %), art. 130 (cigarettes 40 BIF/tige), from 1 July 2026; same values as LF 2025/26 art. 91 for Jan-Jun 2026. Not modelled: beer from 100 % local raw materials 12 430 BIF/hl; import surtaxes: "1. la biére : 40 000 BIF/h1 4 l’exception des biéres produites avec 100% de matiéres premiéres locales. Pour cette catégorie de biére, la taxe est fixée 4 12 430 BIF/hl ; 2. les limonades, soda, jus de toute nature et autres boissons non alcoolisées non repris dans cet article : 30 400 BIF/hl ; les vins mousseux : 500 BIF/litre ; 4. autres vins : 130 BIF/litre ; . alcool, liqueurs et autres boisso". Reviewed.B. -/
theorem anchor_BiGlobal_accises : BiGlobal.accises.map (fun e => (e.perUnitNum, e.advBp)) = [(40000 * 1000 / 100, 0), (130 * 1000, 80 * 100), (500 * 1000, 0), (30400 * 1000 / 100, 0), (40 * 1000, 0), (210 * 1000, 0), (210 * 1000, 0)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/loi_ir_2020_bob12ter.txt (sha256 e75e50c8e200b453, offset 65298), in force: Loi IR 2020 art. 103 (30 %); not derogated by LF 2025/26 or 2026/27; in force 2026: "Article 103 Le montant des revenus imposables est arrondi en millier de francs burundais le plus proche et imposé au taux de trente pour cent (30%)". Reviewed.B. -/
theorem anchor_BiGlobal_citR : BiGlobal.citR.sched = TaxKernel.Schedule.flat (30 * 100) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lf2026_27_ocr.txt (sha256 93fe8200b3c9a8b1, offset 113559), in force: Loi IR 2020 art. 122 1°-4° as restated by LF 2026/27 art. 156 (from 1 July 2026), same 15 % as LF 2025/26 art. 148: "Article 156 Par dérogation aux dispositions de l’article 122 de la loi n°1/14 du 24 décembre 2020 portant modification de la loi n°1/02 du 24 janvier 2013 relative aux impéts sur les revenus, cet article est modifié comme suit : “ et { 47 Loi de finances 2026/2027 Une retenue de quinze pour cent (15%) est prati". Reviewed.B. -/
theorem anchor_BiGlobal_whtR : BiGlobal.whtR.rules.map (·.rateBp) = [15*100, 15*100, 15*100, 15*100] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lf2026_27_ocr.txt (sha256 93fe8200b3c9a8b1, offset 95431), in force: LF 2026/2027 art. 130 (40 BIF/tige) and art. 90 a) 3 (autres vins 80 %) + b) 4 (130 BIF/l); from 1 July 2026: "Article 130 Il est opéré un systéme de taxation spécifique sur les cigarettes contenant du tabac en remplacement du systéme de taxation ad-valorem pour le calcul de la taxe de consommation. Le montant de la taxe spécifique applicable est de quarante francs burundais (40 BIF)". Reviewed.B. -/
theorem anchor_BiGlobal_ExciseValues_valueDuty : BiGlobal.ExciseValues.valueDuty { (default : TaxKernel.Global.CanonGlobal) with year := 2026 } { good := .wine, amount := 1000000, quantity := 7000 } { (default : TaxKernel.Global.SpendX) with sub := "statutoryExciseValue" } = some (1000000 * 80 / 100 + 7 * 130) ∧ BiGlobal.ExciseValues.valueDuty { (default : TaxKernel.Global.CanonGlobal) with year := 2026 } { good := .cigarettes, amount := 0, quantity := 20000 } { (default : TaxKernel.Global.SpendX) with sub := "kingSizeStatutoryValue" } = some (20 * 40) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lf2026_27_ocr.txt (sha256 93fe8200b3c9a8b1, offset 80430), in force: LF 2026/2027 art. 113 (75 BIF/l) plus art. 90 b) 6 (210 BIF/l), from 1 July 2026: "Article 113 La redevance routiére est fixée 4 un montant de soixante-quinze de francs burundais (75 BIF) par litre de carburant". Reviewed.B. -/
theorem anchor_BiGlobal_ExciseValues_fuelRule : (BiGlobal.ExciseValues.fuelRule { (default : TaxKernel.Global.CanonGlobal) with year := 2026 } { (default : TaxKernel.Global.ExciseRule) with good := .petrol }).perUnitNum = (210 + 75) * 1000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/inss_calcul_cotisations.txt (sha256 d6bf35b6091e691d, offset 891), in force: INSS Calcul des cotisations (inss.gov.bi, 13.4.2026): employer 6 %, ceiling 450.000 FBU/month (12 x 450000 = 5400000/yr); Loi 1/011 du 29.11.2002 arts 7-9: "le travailleur (4 %) et son employeur (6 %)". Reviewed.B. -/
theorem anchor_BiGlobal_inssPension : (BiGlobal.inssPension.run [] BiGlobal.inssPensionT []).map (·.due) = [12 * 450000 * 6 / 100] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/inss_calcul_cotisations.txt (sha256 d6bf35b6091e691d, offset 1315), in force: INSS Calcul des cotisations (inss.gov.bi, 13.4.2026): 3 % employer, ceiling 80.000 FB/month (12 x 80000 = 960000/yr): "risques professionnels de 3% est entièrement à charge de l’employeur". Reviewed.B. -/
theorem anchor_BiGlobal_inssRisks : (BiGlobal.inssRisks.run [] BiGlobal.inssRisksT []).map (·.due) = [12 * 80000 * 3 / 100] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lf2026_27_ocr.txt (sha256 93fe8200b3c9a8b1, offset 80569), in force: LF 2026/2027 art. 114 (from 1 July 2026; payable by 31 March), same bands as LF 2025/26 art. 108: "Article 114 Il est opéré une redevance annuelle environnementale forfaitaire fixée comme suit : - pour les motocyclettes, tricycles et les quadricycles : 1° fes motocyclettes : dix mille francs burundais (10 000 BIF) 2°Les tricycles et les quadricycles 4 moteurs : vingt mille francs burundais (20 000 BIF) ; - pour les véhicules et les autres engins d’un poids : 1° inférieur ou égal 4 1400 kg : cin". Reviewed.B. -/
theorem anchor_BiGlobal_VehicleAnnual_annualDue : [1400, 1401, 2501, 3501, 9001].map (fun m => BiGlobal.VehicleAnnual.annualDue { (default : TaxKernel.Global.CanonGlobal) with year := 2026 } { (default : TaxKernel.Global.Vehicle) with kind := .car, fuel := .petrol, months := 12, massKg := m }) = [some 50000, some 100000, some 500000, some 1000000, some 1500000] ∧ BiGlobal.VehicleAnnual.annualDue { (default : TaxKernel.Global.CanonGlobal) with year := 2026 } { (default : TaxKernel.Global.Vehicle) with kind := .motorcycle, fuel := .petrol, months := 12 } = some 10000 := by decide
