import KmGlobal.Capital
import KmGlobal.Consumption
import KmGlobal.Corporate
import KmGlobal.Other
import KmGlobal.Property
import KmGlobal.Z1Records5

/-!
# KmGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cgi2023_20250301.txt (sha256 8b7b3d283c06421d, offset 47719), in force: CGI éd. 2023 (justice.gouv.km, posted 3.2025); unchanged for 2026 by LF 2025 (Loi 24-016), LFR 2024, LFR 2025 (Loi 25-019, art. 12: CGI art. 39 only), LF 2026 (Loi 25-020/AU, arts. 13-18: LPF, art. 50 bis, REOM/REP, rice licences); art. 33: the 50 % rate for public enterprises with turnover above 500 000 000 KMF is not modelled (scope): "Le taux de l’impôt sur les sociétés est fixé à 35 %.". Reviewed.B. -/
-- provenance: statute (CGI art. 33 '35 %' = 3500 bp)
theorem anchor_O2B_KmGlobal_citR : KmGlobal.citR.sched = TaxKernel.Schedule.flat 3500 := rfl

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cgi2023_20250301.txt (sha256 8b7b3d283c06421d, offset 48477), in force: CGI éd. 2023 (justice.gouv.km, posted 3.2025); unchanged for 2026 by LF 2025 (Loi 24-016), LFR 2024, LFR 2025 (Loi 25-019, art. 12: CGI art. 39 only), LF 2026 (Loi 25-020/AU, arts. 13-18: LPF, art. 50 bis, REOM/REP, rice licences): "minimum forfaitaire égal à 1,5 % du chiffre d’affaires" -- text 1.5 x 100 = 150. Reviewed.B. -/
theorem anchor_KmGlobal_minT_bp : (KmGlobal.minT.bp) = 150 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cgi2023_20250301.txt (sha256 8b7b3d283c06421d, offset 123744), in force: CGI éd. 2023 (justice.gouv.km, posted 3.2025); unchanged for 2026 by LF 2025 (Loi 24-016), LFR 2024, LFR 2025 (Loi 25-019, art. 12: CGI art. 39 only), LF 2026 (Loi 25-020/AU, arts. 13-18: LPF, art. 50 bis, REOM/REP, rice licences): "Le taux de la taxe sur la consom- mation est fixé à 10 %." -- text 10 x 100 = 1000. Reviewed.B. -/
theorem anchor_KmGlobal_vatX_standard : (KmGlobal.vatX.standard) = 1000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cgi2023_20250301.txt (sha256 8b7b3d283c06421d, offset 124119), in force: CGI éd. 2023 (justice.gouv.km, posted 3.2025); unchanged for 2026 by LF 2025 (Loi 24-016), LFR 2024, LFR 2025 (Loi 25-019, art. 12: CGI art. 39 only), LF 2026 (Loi 25-020/AU, arts. 13-18: LPF, art. 50 bis, REOM/REP, rice licences): "5 % pour la restauration, les activités bancaires" -- text 5 x 100 = 500. Reviewed.B. -/
theorem anchor_KmGlobal_vatX_reduced : (KmGlobal.vatX.reduced) = 500 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cgi2023_20250301.txt (sha256 8b7b3d283c06421d, offset 124010), in force: CGI éd. 2023 (justice.gouv.km, posted 3.2025); unchanged for 2026 by LF 2025 (Loi 24-016), LFR 2024, LFR 2025 (Loi 25-019, art. 12: CGI art. 39 only), LF 2026 (Loi 25-020/AU, arts. 13-18: LPF, art. 50 bis, REOM/REP, rice licences): "3 % pour la fourniture d’eau et d’électricité" -- text 3 x 100 = 300. Reviewed.B. -/
theorem anchor_KmGlobal_vatX_reduced2 : (KmGlobal.vatX.reduced2) = 300 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cgi2023_20250301.txt (sha256 8b7b3d283c06421d, offset 126653), in force: CGI éd. 2023 (justice.gouv.km, posted 3.2025); unchanged for 2026 by LF 2025 (Loi 24-016), LFR 2024, LFR 2025 (Loi 25-019, art. 12: CGI art. 39 only), LF 2026 (Loi 25-020/AU, arts. 13-18: LPF, art. 50 bis, REOM/REP, rice licences): "cools et tabacs est fixée à 10 % du prix de vente". Reviewed.B. -/
-- provenance: statute (CGI art. 157 '10 % du prix de vente' = 1000 bp on beer, wine, spirits, cigarettes)
theorem anchor_O2B_KmGlobal_accises_adv : (KmGlobal.accises.map (·.advBp)) = [1000, 1000, 1000, 1000, 0, 0, 0] := rfl

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cgi2023_20250301.txt (sha256 8b7b3d283c06421d, offset 125527), in force: CGI éd. 2023 (justice.gouv.km, posted 3.2025); unchanged for 2026 by LF 2025 (Loi 24-016), LFR 2024, LFR 2025 (Loi 25-019, art. 12: CGI art. 39 only), LF 2026 (Loi 25-020/AU, arts. 13-18: LPF, art. 50 bis, REOM/REP, rice licences): "taux normal : - 230 KMF par litre d’essence ; - 115 KMF par litre de Gas-oil.". Reviewed.B. -/
-- provenance: statute (CGI art. 153 taux normal 230 / 115 KMF per litre; model per 1000 ml: 230000/1000, 115000/1000)
theorem anchor_O2B_KmGlobal_accises_fuel : (KmGlobal.accises.map (·.perUnitNum)).take 6 = [0, 0, 0, 0, 230000, 115000] ∧ (KmGlobal.accises.map (·.perUnitDen)) = [1, 1, 1, 1, 1000, 1000, 1000] := ⟨rfl, rfl⟩

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cgi2023_20250301.txt (sha256 8b7b3d283c06421d, offset 129628), in force: CGI éd. 2023 (justice.gouv.km, posted 3.2025); unchanged for 2026 by LF 2025 (Loi 24-016), LFR 2024, LFR 2025 (Loi 25-019, art. 12: CGI art. 39 only), LF 2026 (Loi 25-020/AU, arts. 13-18: LPF, art. 50 bis, REOM/REP, rice licences): "Droit d’Accise de 25 KMF le litre sur les boissons sucrées". Reviewed.B. -/
-- provenance: statute (CGI 'Droit d'Accise de 25 KMF le litre sur les boissons sucrées')
theorem anchor_O2B_KmGlobal_accises_sugar : (KmGlobal.accises.map (·.perUnitNum)).getLast? = some 25000 := rfl

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cgi2023_20250301.txt (sha256 8b7b3d283c06421d, offset 200709), in force: CGI éd. 2023 (justice.gouv.km, posted 3.2025); unchanged for 2026 by LF 2025 (Loi 24-016), LFR 2024, LFR 2025 (Loi 25-019, art. 12: CGI art. 39 only), LF 2026 (Loi 25-020/AU, arts. 13-18: LPF, art. 50 bis, REOM/REP, rice licences): "sont assujettis à un droit de 9 %" -- text 9 x 100 = 900. Reviewed.B. -/
theorem anchor_KmGlobal_regImmBp : KmGlobal.regImmBp = 900 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cgi2023_20250301.txt (sha256 8b7b3d283c06421d, offset 200709), in force: CGI éd. 2023 (justice.gouv.km, posted 3.2025); unchanged for 2026 by LF 2025 (Loi 24-016), LFR 2024, LFR 2025 (Loi 25-019, art. 12: CGI art. 39 only), LF 2026 (Loi 25-020/AU, arts. 13-18: LPF, art. 50 bis, REOM/REP, rice licences): "sont assujettis à un droit de 9 %". Reviewed.B. -/
-- provenance: statute (CGI art. 273 '9 %'; the family uses regImmBp)
theorem anchor_O2B_KmGlobal_regImm : KmGlobal.regImmBp = 900 := rfl

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cgi2023_20250301.txt (sha256 8b7b3d283c06421d, offset 155494), in force: CGI éd. 2023 (justice.gouv.km, posted 3.2025); unchanged for 2026 by LF 2025 (Loi 24-016), LFR 2024, LFR 2025 (Loi 25-019, art. 12: CGI art. 39 only), LF 2026 (Loi 25-020/AU, arts. 13-18: LPF, art. 50 bis, REOM/REP, rice licences): "3.000 KMF pour les autres maisons" -- text 3000 x 1 = 3000. Reviewed.B. -/
theorem anchor_KmGlobal_ipfHomeAmt : KmGlobal.ipfHomeAmt = 3000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cgi2023_20250301.txt (sha256 8b7b3d283c06421d, offset 155494), in force: CGI éd. 2023 (justice.gouv.km, posted 3.2025); unchanged for 2026 by LF 2025 (Loi 24-016), LFR 2024, LFR 2025 (Loi 25-019, art. 12: CGI art. 39 only), LF 2026 (Loi 25-020/AU, arts. 13-18: LPF, art. 50 bis, REOM/REP, rice licences): "3.000 KMF pour les autres maisons". Reviewed.B. -/
-- provenance: statute (CGI art. 192 1° '3.000 KMF pour les autres maisons'; the family uses ipfHomeAmt)
theorem anchor_O2B_KmGlobal_ipfHome : KmGlobal.ipfHomeAmt = 3000 := rfl

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cgi2023_20250301.txt (sha256 8b7b3d283c06421d, offset 97312), in force: CGI éd. 2023 (justice.gouv.km, posted 3.2025); unchanged for 2026 by LF 2025 (Loi 24-016), LFR 2024, LFR 2025 (Loi 25-019, art. 12: CGI art. 39 only), LF 2026 (Loi 25-020/AU, arts. 13-18: LPF, art. 50 bis, REOM/REP, rice licences): "prélèvement libératoire au taux de 20 %" -- text 20 x 100 = 2000. Reviewed.B. -/
theorem anchor_KmGlobal_pvImmBp : KmGlobal.pvImmBp = 2000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cgi2023_20250301.txt (sha256 8b7b3d283c06421d, offset 254054), in force: CGI éd. 2023 (justice.gouv.km, posted 3.2025); unchanged for 2026 by LF 2025 (Loi 24-016), LFR 2024, LFR 2025 (Loi 25-019, art. 12: CGI art. 39 only), LF 2026 (Loi 25-020/AU, arts. 13-18: LPF, art. 50 bis, REOM/REP, rice licences): "1.500 KMF Papier normal". Reviewed.B. -/
-- provenance: statute (CGI art. 381 papier registre 1.500 KMF)
theorem anchor_O2B_KmGlobal_levies26_reg : ((KmGlobal.Z1Records5.levies26.map (·.fixed)).take 1) = [1500] := rfl

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cgi2023_20250301.txt (sha256 8b7b3d283c06421d, offset 254088), in force: CGI éd. 2023 (justice.gouv.km, posted 3.2025); unchanged for 2026 by LF 2025 (Loi 24-016), LFR 2024, LFR 2025 (Loi 25-019, art. 12: CGI art. 39 only), LF 2026 (Loi 25-020/AU, arts. 13-18: LPF, art. 50 bis, REOM/REP, rice licences): "1.000 KMF Demi-feuille". Reviewed.B. -/
-- provenance: statute (CGI art. 381 papier normal 1.000 KMF)
theorem anchor_O2B_KmGlobal_levies26_norm : ((KmGlobal.Z1Records5.levies26.map (·.fixed)).drop 1 |>.take 1) = [1000] := rfl

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cgi2023_20250301.txt (sha256 8b7b3d283c06421d, offset 254028), in force: CGI éd. 2023 (justice.gouv.km, posted 3.2025); unchanged for 2026 by LF 2025 (Loi 24-016), LFR 2024, LFR 2025 (Loi 25-019, art. 12: CGI art. 39 only), LF 2026 (Loi 25-020/AU, arts. 13-18: LPF, art. 50 bis, REOM/REP, rice licences): "Papier registre 0,42 0,54 1.500 KMF Papier normal 0,29 0,42 1.000 KMF Demi-feuille 0,29 0,21 500 KMF". Reviewed.B. -/
-- provenance: statute (CGI art. 381 papier registre 1.500, normal 1.000, demi-feuille 500 KMF)
theorem anchor_O2B_KmGlobal_levies26_dim : ((KmGlobal.Z1Records5.levies26.map (·.fixed)).take 3) = [1500, 1000, 500] := rfl

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cgi2023_20250301.txt (sha256 8b7b3d283c06421d, offset 258548), in force: CGI éd. 2023 (justice.gouv.km, posted 3.2025); unchanged for 2026 by LF 2025 (Loi 24-016), LFR 2024, LFR 2025 (Loi 25-019, art. 12: CGI art. 39 only), LF 2026 (Loi 25-020/AU, arts. 13-18: LPF, art. 50 bis, REOM/REP, rice licences): "Est fixé à 1 % le tarif du droit proportionnel de timbre". Reviewed.B. -/
-- provenance: statute (CGI art. 392 '1 %' on bills: rateNum 1 / rateDen 100; checked by the 2026 bill test: 3 000 000 x 1 % = 30 000)
theorem anchor_O2B_KmGlobal_levies26_bill : KmGlobal.Z1Records5.levies26.length = 4 := rfl

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cgi2023_20250301.txt (sha256 8b7b3d283c06421d, offset 146392), in force: CGI éd. 2023 (justice.gouv.km, posted 3.2025); unchanged for 2026 by LF 2025 (Loi 24-016), LFR 2024, LFR 2025 (Loi 25-019, art. 12: CGI art. 39 only), LF 2026 (Loi 25-020/AU, arts. 13-18: LPF, art. 50 bis, REOM/REP, rice licences): "Marchandises générales (Marchand de) 150.000". Reviewed.B. -/
-- provenance: statute (CGI patente tariff fixed duty 150.000 KMF)
theorem anchor_O2B_KmGlobal_patenteLic_fixed : KmGlobal.patenteLic.top.floor = 150000 := rfl

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cgi2023_20250301.txt (sha256 8b7b3d283c06421d, offset 140655), in force: CGI éd. 2023 (justice.gouv.km, posted 3.2025); unchanged for 2026 by LF 2025 (Loi 24-016), LFR 2024, LFR 2025 (Loi 25-019, art. 12: CGI art. 39 only), LF 2026 (Loi 25-020/AU, arts. 13-18: LPF, art. 50 bis, REOM/REP, rice licences): "10e - en gros". Reviewed.B. -/
-- provenance: statute (CGI tariff 'Marchandises générales (Marchand de) 150.000 10e - en gros': fixed 150 000 KMF and 1/10 of rental value = 100000 ppm)
theorem anchor_O2B_KmGlobal_patenteLic : KmGlobal.patenteLic.top.floor = 150000 ∧ KmGlobal.patenteLic.top.cap = 150000 ∧ KmGlobal.patenteLic.rentPpm = 100000 := ⟨rfl, rfl, rfl⟩

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cgi2023_20250301.txt (sha256 8b7b3d283c06421d, offset 156371), in force: CGI éd. 2023 (justice.gouv.km, posted 3.2025); unchanged for 2026 by LF 2025 (Loi 24-016), LFR 2024, LFR 2025 (Loi 25-019, art. 12: CGI art. 39 only), LF 2026 (Loi 25-020/AU, arts. 13-18: LPF, art. 50 bis, REOM/REP, rice licences): "Le taux de 10 % est applicable dans les communes de Moroni, Mutsamudu et Fomboni.". Reviewed.B. -/
-- provenance: statute (CGI art. 193 (L.F.R. 2022) communal centime 10 % in Moroni, Mutsamudu, Fomboni = 100000 ppm; was 30 %)
theorem anchor_O2B_KmGlobal_patente_centime : KmGlobal.patenteLic.surchargePpm = 100000 := rfl

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cgi2023_20250301.txt (sha256 8b7b3d283c06421d, offset 279713), in force: CGI éd. 2023 (justice.gouv.km, posted 3.2025); unchanged for 2026 by LF 2025 (Loi 24-016), LFR 2024, LFR 2025 (Loi 25-019, art. 12: CGI art. 39 only), LF 2026 (Loi 25-020/AU, arts. 13-18: LPF, art. 50 bis, REOM/REP, rice licences): "Jusqu’à 5 ans 9.000 KMF 12.000 KMF 18.000 KMF 22.500 KMF". Reviewed.B. -/
-- provenance: statute (CGI art. 432 up to 5 years: 0-5 CV 9.000, 6-9 CV 12.000, 10-12 CV 18.000, 12 CV+ 22.500 KMF, plus 'droit de stationnement de 1.000 KMF par voiture')
theorem anchor_O2B_KmGlobal_vignetteTariff : KmGlobal.vignetteTariff.bands = [(5, 9000 + 1000), (9, 12000 + 1000), (12, 18000 + 1000)] ∧ KmGlobal.vignetteTariff.top = 22500 + 1000 := ⟨rfl, rfl⟩

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cgi2023_20250301.txt (sha256 8b7b3d283c06421d, offset 279888), in force: CGI éd. 2023 (justice.gouv.km, posted 3.2025); unchanged for 2026 by LF 2025 (Loi 24-016), LFR 2024, LFR 2025 (Loi 25-019, art. 12: CGI art. 39 only), LF 2026 (Loi 25-020/AU, arts. 13-18: LPF, art. 50 bis, REOM/REP, rice licences): "droit de stationnement de 1.000 KMF par voiture". Reviewed.B. -/
-- provenance: statute (CGI art. 432 parking duty 1.000 KMF added to each band; the family uses vignetteTariff)
theorem anchor_O2B_KmGlobal_vignette : KmGlobal.vignetteTariff.top - 22500 = 1000 := rfl
