import LuGlobal.Capital
import LuGlobal.Consumption
import LuGlobal.Corporate
import LuGlobal.CxeConcepts
import LuGlobal.Social
import LuGlobal.Y2026.Pit.Params
import LuGlobal.Y2026.Social

/-!
# LuGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/LIR_2026-01-01_ver08052026.txt (sha256 791c341ec06682ca, offset 339744), in force: L.I.R., texte coordonné en vigueur au 1er janvier 2026 (ACD, actualisé 08/05/2026), art. 118: "0% pour la tranche de revenu inférieure à 13 230 euros 8% pour la tranche de revenu comprise entre 13 230 et 15 435 euros 9% pour la tranche de revenu comprise entre 15 435 et 17 640 euros 10% pour la tranche de revenu comprise entre 17 640 et 19 845 euros 11% pour la tranche de revenu comprise entre 19 845 et 22 050 euros 12% pour la tranche de revenu comprise entre 22 050 et 24 255 euros 14% pou". Reviewed. -/
theorem anchor_LuTax26_tarifBands : LuTax26.tarifBands = [(0, 0), (13230, 800), (15435, 900), (17640, 1000), (19845, 1100), (22050, 1200), (24255, 1400), (26550, 1600), (28845, 1800), (31140, 2000), (33435, 2200), (35730, 2400), (38025, 2600), (40320, 2800), (42615, 3000), (44910, 3200), (47205, 3400), (49500, 3600), (51795, 3800), (54090, 3900), (117450, 4000), (176160, 4100), (234870, 4200)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/LIR_2026-01-01_ver08052026.txt (sha256 791c341ec06682ca, offset 343698), in force: L.I.R., texte coordonné en vigueur au 1er janvier 2026 (ACD, actualisé 08/05/2026), art. 120bis: "complément à 79 380 euros, sous réserve que le taux d’accroissement maximal ne puisse pas dépasser 39 pour cent pour la tranche de revenu comprise entre 51 804 euros" -- text 79380 x 1 = 79380. Reviewed. -/
theorem anchor_LuTax26_c1aComplement : LuTax26.c1aComplement = 79380 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/LIR_2026-01-01_ver08052026.txt (sha256 791c341ec06682ca, offset 343698), in force: L.I.R., texte coordonné en vigueur au 1er janvier 2026 (ACD, actualisé 08/05/2026), art. 120bis: "complément à 79 380 euros, sous réserve que le taux d’accroissement maximal ne puisse pas dépasser 39 pour cent pour la tranche de revenu comprise entre 51 804 euros" -- text 51804 x 1 = 51804. Reviewed. -/
theorem anchor_LuTax26_c1aCapFrom : LuTax26.c1aCapFrom = 51804 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/LIR_2026-01-01_ver08052026.txt (sha256 791c341ec06682ca, offset 359608), in force: L.I.R., texte coordonné en vigueur au 1er janvier 2026 (ACD, actualisé 08/05/2026), art. 126 (2): "le revenu imposable est arrondi au multiple inférieur de 50 euros" -- text 50 x 1 = 50. Reviewed. -/
theorem anchor_LuTax26_incomeStep : LuTax26.incomeStep = 50 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/LIR_2026-01-01_ver08052026.txt (sha256 791c341ec06682ca, offset 358879), in force: L.I.R., texte coordonné en vigueur au 1er janvier 2026 (ACD, actualisé 08/05/2026), art. 124 (2): "Les cotes d’impôt inférieures à 12 euros sont considérées comme nulles". Reviewed. -/
theorem anchor_LuTax26_minCote : LuTax26.minCote = 12 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/LIR_2026-01-01_ver08052026.txt (sha256 791c341ec06682ca, offset 266129), in force: L.I.R., texte coordonné en vigueur au 1er janvier 2026 (ACD, actualisé 08/05/2026), art. 107 (1) 1.: "1. à 540 euros pour les revenus nets provenant d’une occupation salariée; ce minimum forfaitaire se rapporte aux frais d’obtention autres que les frais de déplacement visés aux articles 105bis et 107bis; 2. à 300 euros pour les revenus nets résultant de pensions ou de rentes; 3. à 25 euros pour les revenus nets provenant de capitaux mobiliers" -- text 540 x 1 = 540. Reviewed. -/
theorem anchor_LuTax26_foWage : LuTax26.foWage = 540 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/LIR_2026-01-01_ver08052026.txt (sha256 791c341ec06682ca, offset 266129), in force: L.I.R., texte coordonné en vigueur au 1er janvier 2026 (ACD, actualisé 08/05/2026), art. 107 (1) 2.: "1. à 540 euros pour les revenus nets provenant d’une occupation salariée; ce minimum forfaitaire se rapporte aux frais d’obtention autres que les frais de déplacement visés aux articles 105bis et 107bis; 2. à 300 euros pour les revenus nets résultant de pensions ou de rentes; 3. à 25 euros pour les revenus nets provenant de capitaux mobiliers" -- text 300 x 1 = 300. Reviewed. -/
theorem anchor_LuTax26_foPension : LuTax26.foPension = 300 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/LIR_2026-01-01_ver08052026.txt (sha256 791c341ec06682ca, offset 266129), in force: L.I.R., texte coordonné en vigueur au 1er janvier 2026 (ACD, actualisé 08/05/2026), art. 107 (1) 3.: "1. à 540 euros pour les revenus nets provenant d’une occupation salariée; ce minimum forfaitaire se rapporte aux frais d’obtention autres que les frais de déplacement visés aux articles 105bis et 107bis; 2. à 300 euros pour les revenus nets résultant de pensions ou de rentes; 3. à 25 euros pour les revenus nets provenant de capitaux mobiliers" -- text 25 x 1 = 25. Reviewed. -/
theorem anchor_LuTax26_foCapital : LuTax26.foCapital = 25 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/LIR_2026-01-01_ver08052026.txt (sha256 791c341ec06682ca, offset 301137), in force: L.I.R., texte coordonné en vigueur au 1er janvier 2026 (ACD, actualisé 08/05/2026), art. 113 (1): "Il est déduit un minimum forfaitaire de 480 euros au titre des dépenses spéciales" -- text 480 x 1 = 480. Reviewed. -/
theorem anchor_LuTax26_dsForfait : LuTax26.dsForfait = 480 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/LIR_2026-01-01_ver08052026.txt (sha256 791c341ec06682ca, offset 274389), in force: L.I.R., texte coordonné en vigueur au 1er janvier 2026 (ACD, actualisé 08/05/2026), art. 109 (1) 3.: "dans la mesure où elles ne dépassent pas vingt pour-cent du total des revenus nets, ni 1.000.000 euros" -- text 1000000 x 1 = 1000000. Reviewed. -/
theorem anchor_LuTax26_giftCap : LuTax26.giftCap = 1000000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/LIR_2026-01-01_ver08052026.txt (sha256 791c341ec06682ca, offset 274389), in force: L.I.R., texte coordonné en vigueur au 1er janvier 2026 (ACD, actualisé 08/05/2026), art. 109 (1) 3. (number printed in words: "vingt pour-cent" = 2000 bp): "dans la mesure où elles ne dépassent pas vingt pour-cent du total des revenus nets". Reviewed. -/
theorem anchor_LuTax26_giftPct : LuTax26.giftPct = 20 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/LIR_2026-01-01_ver08052026.txt (sha256 791c341ec06682ca, offset 369759), in force: L.I.R., texte coordonné en vigueur au 1er janvier 2026 (ACD, actualisé 08/05/2026), art. 129b (1): "qualifié d’abattement extra-professionnel et fixé à 4.500 euros" -- text 4500 x 1 = 4500. Reviewed. -/
theorem anchor_LuTax26_abattExtraPro : LuTax26.abattExtraPro = 4500 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/LIR_2026-01-01_ver08052026.txt (sha256 791c341ec06682ca, offset 369995), in force: L.I.R., texte coordonné en vigueur au 1er janvier 2026 (ACD, actualisé 08/05/2026), art. 129b (1): "qualifié d’abattement extra-professionnel et fixé à 2.250 euros" -- text 2250 x 1 = 2250. Reviewed. -/
theorem anchor_LuTax26_abattExtraProIndiv : LuTax26.abattExtraProIndiv = 2250 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/LIR_2026-01-01_ver08052026.txt (sha256 791c341ec06682ca, offset 331850), in force: L.I.R., texte coordonné en vigueur au 1er janvier 2026 (ACD, actualisé 08/05/2026), art. 115 n° 15a: "15a. 50% des revenus de capitaux" -- text 50 x 100 = 5000. Reviewed. -/
theorem anchor_LuTax26_divExemptPct : LuTax26.divExemptPct = 5000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/LIR_2026-01-01_ver08052026.txt (sha256 791c341ec06682ca, offset 330887), in force: L.I.R., texte coordonné en vigueur au 1er janvier 2026 (ACD, actualisé 08/05/2026), art. 115 n° 15: "la première tranche de 1.500 euros par an des revenus visés à l’article 97" -- text 1500 x 1 = 1500. Reviewed. -/
theorem anchor_LuTax26_capExempt : LuTax26.capExempt = 1500 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/LIR_2026-01-01_ver08052026.txt (sha256 791c341ec06682ca, offset 512883), in force: L.I.R., texte coordonné en vigueur au 1er janvier 2026 (ACD, actualisé 08/05/2026), art. 154quater (2): "de 936 euros à 11.265 euros, le CIS s’élève à [300 + (salaire brut - 936) x 0,029] euros par an, – de 11.266 euros à 40.000 euros, le CIS s’élève à 600 euros par an, – de 40.001 euros à 79.999 euros, le CIS s’élève à [600 - (salaire brut - 40.000) x 0,015] euros par an" -- text 936 x 1 = 936. Reviewed. -/
theorem anchor_LuTax26_cisLow : LuTax26.cisLow = 936 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/LIR_2026-01-01_ver08052026.txt (sha256 791c341ec06682ca, offset 512883), in force: L.I.R., texte coordonné en vigueur au 1er janvier 2026 (ACD, actualisé 08/05/2026), art. 154quater (2): "de 936 euros à 11.265 euros, le CIS s’élève à [300 + (salaire brut - 936) x 0,029] euros par an, – de 11.266 euros à 40.000 euros, le CIS s’élève à 600 euros par an, – de 40.001 euros à 79.999 euros, le CIS s’élève à [600 - (salaire brut - 40.000) x 0,015] euros par an" -- text 11265 x 1 = 11265. Reviewed. -/
theorem anchor_LuTax26_cisKink : LuTax26.cisKink = 11265 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/LIR_2026-01-01_ver08052026.txt (sha256 791c341ec06682ca, offset 512883), in force: L.I.R., texte coordonné en vigueur au 1er janvier 2026 (ACD, actualisé 08/05/2026), art. 154quater (2): "de 936 euros à 11.265 euros, le CIS s’élève à [300 + (salaire brut - 936) x 0,029] euros par an, – de 11.266 euros à 40.000 euros, le CIS s’élève à 600 euros par an, – de 40.001 euros à 79.999 euros, le CIS s’élève à [600 - (salaire brut - 40.000) x 0,015] euros par an" -- text 300 x 1 = 300. Reviewed. -/
theorem anchor_LuTax26_cisBase : LuTax26.cisBase = 300 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/LIR_2026-01-01_ver08052026.txt (sha256 791c341ec06682ca, offset 512883), in force: L.I.R., texte coordonné en vigueur au 1er janvier 2026 (ACD, actualisé 08/05/2026), art. 154quater (2): "de 936 euros à 11.265 euros, le CIS s’élève à [300 + (salaire brut - 936) x 0,029] euros par an, – de 11.266 euros à 40.000 euros, le CIS s’élève à 600 euros par an, – de 40.001 euros à 79.999 euros, le CIS s’élève à [600 - (salaire brut - 40.000) x 0,015] euros par an" -- text 600 x 1 = 600. Reviewed. -/
theorem anchor_LuTax26_cisFull : LuTax26.cisFull = 600 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/LIR_2026-01-01_ver08052026.txt (sha256 791c341ec06682ca, offset 512883), in force: L.I.R., texte coordonné en vigueur au 1er janvier 2026 (ACD, actualisé 08/05/2026), art. 154quater (2): "de 936 euros à 11.265 euros, le CIS s’élève à [300 + (salaire brut - 936) x 0,029] euros par an, – de 11.266 euros à 40.000 euros, le CIS s’élève à 600 euros par an, – de 40.001 euros à 79.999 euros, le CIS s’élève à [600 - (salaire brut - 40.000) x 0,015] euros par an" -- text 40000 x 1 = 40000. Reviewed. -/
theorem anchor_LuTax26_cisStart : LuTax26.cisStart = 40000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/LIR_2026-01-01_ver08052026.txt (sha256 791c341ec06682ca, offset 512883), in force: L.I.R., texte coordonné en vigueur au 1er janvier 2026 (ACD, actualisé 08/05/2026), art. 154quater (2) (0,029 = 29 per mille): "de 936 euros à 11.265 euros, le CIS s’élève à [300 + (salaire brut - 936) x 0,029] euros par an, – de 11.266 euros à 40.000 euros, le CIS s’élève à 600 euros par an, – de 40.001 euros à 79.999 euros, le CIS s’élève à [600 - (salaire brut - 40.000) x 0,015] euros par an". Reviewed. -/
theorem anchor_LuTax26_cisInRateM : LuTax26.cisInRateM = 29 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/LIR_2026-01-01_ver08052026.txt (sha256 791c341ec06682ca, offset 512883), in force: L.I.R., texte coordonné en vigueur au 1er janvier 2026 (ACD, actualisé 08/05/2026), art. 154quater (2) (0,015 = 150 per ten-thousand): "de 936 euros à 11.265 euros, le CIS s’élève à [300 + (salaire brut - 936) x 0,029] euros par an, – de 11.266 euros à 40.000 euros, le CIS s’élève à 600 euros par an, – de 40.001 euros à 79.999 euros, le CIS s’élève à [600 - (salaire brut - 40.000) x 0,015] euros par an". Reviewed. -/
theorem anchor_LuTax26_cisOutRateM10 : LuTax26.cisOutRateM10 = 150 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/LIR_2026-01-01_ver08052026.txt (sha256 791c341ec06682ca, offset 514224), in force: L.I.R., texte coordonné en vigueur au 1er janvier 2026 (ACD, actualisé 08/05/2026), art. 154quater (2): "A partir d’un salaire brut de 80.000 euros par an" -- text 80000 x 1 = 80000. Reviewed. -/
theorem anchor_LuTax26_cisEnd : LuTax26.cisEnd = 80000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/LIR_2026-01-01_ver08052026.txt (sha256 791c341ec06682ca, offset 513281), in force: L.I.R., texte coordonné en vigueur au 1er janvier 2026 (ACD, actualisé 08/05/2026), art. 154quater (2) CI-CO2: "de 936 euros à 40.000 euros, le CI-CO2 salarié s’élève à 216 euros par an, – de 40.001 euros à 79.999 euros, le CI-CO2 salarié s’élève à [216 - (salaire brut - 40.000) x 0,0054] euros par an". Reviewed. -/
theorem anchor_LuTax26_co2Full : LuTax26.co2Full = 216 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/LIR_2026-01-01_ver08052026.txt (sha256 791c341ec06682ca, offset 513281), in force: L.I.R., texte coordonné en vigueur au 1er janvier 2026 (ACD, actualisé 08/05/2026), art. 154quater (2) (0,0054 = 54 per ten-thousand): "de 936 euros à 40.000 euros, le CI-CO2 salarié s’élève à 216 euros par an, – de 40.001 euros à 79.999 euros, le CI-CO2 salarié s’élève à [216 - (salaire brut - 40.000) x 0,0054] euros par an". Reviewed. -/
theorem anchor_LuTax26_co2OutRateM10 : LuTax26.co2OutRateM10 = 54 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/LIR_2026-01-01_ver08052026.txt (sha256 791c341ec06682ca, offset 509175), in force: L.I.R., texte coordonné en vigueur au 1er janvier 2026 (ACD, actualisé 08/05/2026), art. 154ter (2): "inférieur à 60 000 euros, le crédit d’impôt monoparental s’élève à 3 504 euros ; - pour un revenu imposable ajusté compris entre 60 000 euros et 105 000 euros, le montant du crédit d’impôt monoparental s’élève à [3 504 – (revenu imposable ajusté – 60 000) x 0,0612] ; - pour un revenu imposable ajusté du contribuable supérieur à 105 000 euros, le crédit d’impôt monoparental s’élève à 750 euros" -- text 3504 x 1 = 3504. Reviewed. -/
theorem anchor_LuTax26_cimFull : LuTax26.cimFull = 3504 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/LIR_2026-01-01_ver08052026.txt (sha256 791c341ec06682ca, offset 509175), in force: L.I.R., texte coordonné en vigueur au 1er janvier 2026 (ACD, actualisé 08/05/2026), art. 154ter (2): "inférieur à 60 000 euros, le crédit d’impôt monoparental s’élève à 3 504 euros ; - pour un revenu imposable ajusté compris entre 60 000 euros et 105 000 euros, le montant du crédit d’impôt monoparental s’élève à [3 504 – (revenu imposable ajusté – 60 000) x 0,0612] ; - pour un revenu imposable ajusté du contribuable supérieur à 105 000 euros, le crédit d’impôt monoparental s’élève à 750 euros" -- text 60000 x 1 = 60000. Reviewed. -/
theorem anchor_LuTax26_cimStart : LuTax26.cimStart = 60000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/LIR_2026-01-01_ver08052026.txt (sha256 791c341ec06682ca, offset 509175), in force: L.I.R., texte coordonné en vigueur au 1er janvier 2026 (ACD, actualisé 08/05/2026), art. 154ter (2): "inférieur à 60 000 euros, le crédit d’impôt monoparental s’élève à 3 504 euros ; - pour un revenu imposable ajusté compris entre 60 000 euros et 105 000 euros, le montant du crédit d’impôt monoparental s’élève à [3 504 – (revenu imposable ajusté – 60 000) x 0,0612] ; - pour un revenu imposable ajusté du contribuable supérieur à 105 000 euros, le crédit d’impôt monoparental s’élève à 750 euros" -- text 105000 x 1 = 105000. Reviewed. -/
theorem anchor_LuTax26_cimEnd : LuTax26.cimEnd = 105000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/LIR_2026-01-01_ver08052026.txt (sha256 791c341ec06682ca, offset 509175), in force: L.I.R., texte coordonné en vigueur au 1er janvier 2026 (ACD, actualisé 08/05/2026), art. 154ter (2): "inférieur à 60 000 euros, le crédit d’impôt monoparental s’élève à 3 504 euros ; - pour un revenu imposable ajusté compris entre 60 000 euros et 105 000 euros, le montant du crédit d’impôt monoparental s’élève à [3 504 – (revenu imposable ajusté – 60 000) x 0,0612] ; - pour un revenu imposable ajusté du contribuable supérieur à 105 000 euros, le crédit d’impôt monoparental s’élève à 750 euros" -- text 750 x 1 = 750. Reviewed. -/
theorem anchor_LuTax26_cimFloor : LuTax26.cimFloor = 750 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/LIR_2026-01-01_ver08052026.txt (sha256 791c341ec06682ca, offset 509175), in force: L.I.R., texte coordonné en vigueur au 1er janvier 2026 (ACD, actualisé 08/05/2026), art. 154ter (2) (0,0612 = 612 per ten-thousand): "inférieur à 60 000 euros, le crédit d’impôt monoparental s’élève à 3 504 euros ; - pour un revenu imposable ajusté compris entre 60 000 euros et 105 000 euros, le montant du crédit d’impôt monoparental s’élève à [3 504 – (revenu imposable ajusté – 60 000) x 0,0612] ; - pour un revenu imposable ajusté du contribuable supérieur à 105 000 euros, le crédit d’impôt monoparental s’élève à 750 euros". Reviewed. -/
theorem anchor_LuTax26_cimRateM10 : LuTax26.cimRateM10 = 612 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/LIR_2026-01-01_ver08052026.txt (sha256 791c341ec06682ca, offset 421920), in force: L.I.R., texte coordonné en vigueur au 1er janvier 2026 (ACD, actualisé 08/05/2026), art. 139quater (3): "de 1 800 euros à 3 000 euros, le CISSM s’élève à 81 euros par mois, – de 3 000 à 3 600 euros, le CISSM s’élève à 81 / 600 x [3 600 – salaire brut mensuel (fictif)] euros par mois" -- text 1800 x 1 = 1800. Reviewed. -/
theorem anchor_LuTax26_cissmLow : LuTax26.cissmLow = 1800 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/LIR_2026-01-01_ver08052026.txt (sha256 791c341ec06682ca, offset 421920), in force: L.I.R., texte coordonné en vigueur au 1er janvier 2026 (ACD, actualisé 08/05/2026), art. 139quater (3): "de 1 800 euros à 3 000 euros, le CISSM s’élève à 81 euros par mois, – de 3 000 à 3 600 euros, le CISSM s’élève à 81 / 600 x [3 600 – salaire brut mensuel (fictif)] euros par mois" -- text 3000 x 1 = 3000. Reviewed. -/
theorem anchor_LuTax26_cissmKink : LuTax26.cissmKink = 3000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/LIR_2026-01-01_ver08052026.txt (sha256 791c341ec06682ca, offset 421920), in force: L.I.R., texte coordonné en vigueur au 1er janvier 2026 (ACD, actualisé 08/05/2026), art. 139quater (3): "de 1 800 euros à 3 000 euros, le CISSM s’élève à 81 euros par mois, – de 3 000 à 3 600 euros, le CISSM s’élève à 81 / 600 x [3 600 – salaire brut mensuel (fictif)] euros par mois" -- text 3600 x 1 = 3600. Reviewed. -/
theorem anchor_LuTax26_cissmEnd : LuTax26.cissmEnd = 3600 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/LIR_2026-01-01_ver08052026.txt (sha256 791c341ec06682ca, offset 421920), in force: L.I.R., texte coordonné en vigueur au 1er janvier 2026 (ACD, actualisé 08/05/2026), art. 139quater (3): "de 1 800 euros à 3 000 euros, le CISSM s’élève à 81 euros par mois, – de 3 000 à 3 600 euros, le CISSM s’élève à 81 / 600 x [3 600 – salaire brut mensuel (fictif)] euros par mois". Reviewed. -/
theorem anchor_LuTax26_cissmFull : LuTax26.cissmFull = 81 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/LIR_2026-01-01_ver08052026.txt (sha256 791c341ec06682ca, offset 290141), in force: L.I.R., texte coordonné en vigueur au 1er janvier 2026 (ACD, actualisé 08/05/2026), art. 111bis (7): "Le montant annuel maximal déductible au titre d’un ou de plusieurs contrats individuels de prévoyance-vieillesse au sens du présent article ou de l’article 111ter, est fixé à 4 500 euros". Reviewed. -/
theorem anchor_LuTax26_prevoyanceCapY_2026 : LuTax26.prevoyanceCapY 2026 = 4500 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/LIR_2025-01-01.txt (sha256 92bd6de3dcecfb51, offset 289632), in force: L.I.R., texte coordonné en vigueur au 1er janvier 2025 (ACD), art. 111bis (7) (value for 2017-2025; prevoyanceCapY 2026 = 4 500 anchored separately): "est fixé à 3.200 euros" -- text 3200 x 1 = 3200. Reviewed. -/
theorem anchor_LuTax26_prevoyanceCap : LuTax26.prevoyanceCap = 3200 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ccss_parametres_sociaux_20261211.txt (sha256 bcae75c5f16e2837, offset 1779), in force: CCSS, Paramètres sociaux (official table, read 2026-12-11): first column = 2026 (rates); échéance rows 01.01.2026 (968,04 / 2.703,74 / 13.518,68) and 01.06.2026 (992,24 / 2.771,33 / 13.856,63); CSS art. 240 1): insured and employer bear equal parts (17 / 2): "Pension 17". Reviewed. -/
theorem anchor_LuTax26_pensionRate : LuTax26.pensionRate = 17 * 100 / 2 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ccss_parametres_sociaux_20261211.txt (sha256 bcae75c5f16e2837, offset 1515), in force: CCSS, Paramètres sociaux (official table, read 2026-12-11): first column = 2026 (rates); échéance rows 01.01.2026 (968,04 / 2.703,74 / 13.518,68) and 01.06.2026 (992,24 / 2.771,33 / 13.856,63); CSS art. 32: equal parts (5,60 / 2): "Maladie - soins de santé 5,60". Reviewed. -/
theorem anchor_LuTax26_healthRate : LuTax26.healthRate = 560 / 2 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ccss_parametres_sociaux_20261211.txt (sha256 bcae75c5f16e2837, offset 1605), in force: CCSS, Paramètres sociaux (official table, read 2026-12-11): first column = 2026 (rates); échéance rows 01.01.2026 (968,04 / 2.703,74 / 13.518,68) and 01.06.2026 (992,24 / 2.771,33 / 13.856,63); equal parts (0,50 / 2): "Maladie - prestations en espèces 0,50". Reviewed. -/
theorem anchor_LuTax26_cashRate : LuTax26.cashRate = 50 / 2 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ccss_parametres_sociaux_20261211.txt (sha256 bcae75c5f16e2837, offset 1703), in force: CCSS, Paramètres sociaux (official table, read 2026-12-11): first column = 2026 (rates); échéance rows 01.01.2026 (968,04 / 2.703,74 / 13.518,68) and 01.06.2026 (992,24 / 2.771,33 / 13.856,63) (dépendance, borne by the insured): "Dépendance 1,40". Reviewed. -/
theorem anchor_LuTax26_depRate : LuTax26.depRate = 140 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ccss_parametres_sociaux_20261211.txt (sha256 bcae75c5f16e2837, offset 1779), in force: CCSS, Paramètres sociaux (official table, read 2026-12-11): first column = 2026 (rates); échéance rows 01.01.2026 (968,04 / 2.703,74 / 13.518,68) and 01.06.2026 (992,24 / 2.771,33 / 13.856,63) (self-employed bear the whole pension rate, CSS art. 240 3)): "Pension 17". Reviewed. -/
theorem anchor_LuTax26_sePensionRate : LuTax26.sePensionRate = 17 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ccss_parametres_sociaux_20261211.txt (sha256 bcae75c5f16e2837, offset 1515), in force: CCSS, Paramètres sociaux (official table, read 2026-12-11): first column = 2026 (rates); échéance rows 01.01.2026 (968,04 / 2.703,74 / 13.518,68) and 01.06.2026 (992,24 / 2.771,33 / 13.856,63) (self-employed: 5,60 + 0,50): "Maladie - soins de santé 5,60". Reviewed. -/
theorem anchor_LuTax26_seHealthRate : LuTax26.seHealthRate = 560 + 50 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ccss_parametres_sociaux_20261211.txt (sha256 bcae75c5f16e2837, offset 2883), in force: CCSS, Paramètres sociaux (official table, read 2026-12-11): first column = 2026 (rates); échéance rows 01.01.2026 (968,04 / 2.703,74 / 13.518,68) and 01.06.2026 (992,24 / 2.771,33 / 13.856,63) (cents / index x 100): "2.703,74". Reviewed. -/
theorem anchor_LuTax26_ssm1C : LuTax26.ssm1C = 270374 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ccss_parametres_sociaux_20261211.txt (sha256 bcae75c5f16e2837, offset 2825), in force: CCSS, Paramètres sociaux (official table, read 2026-12-11): first column = 2026 (rates); échéance rows 01.01.2026 (968,04 / 2.703,74 / 13.518,68) and 01.06.2026 (992,24 / 2.771,33 / 13.856,63) (cents / index x 100): "2.771,33". Reviewed. -/
theorem anchor_LuTax26_ssm2C : LuTax26.ssm2C = 277133 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ccss_parametres_sociaux_20261211.txt (sha256 bcae75c5f16e2837, offset 2901), in force: CCSS, Paramètres sociaux (official table, read 2026-12-11): first column = 2026 (rates); échéance rows 01.01.2026 (968,04 / 2.703,74 / 13.518,68) and 01.06.2026 (992,24 / 2.771,33 / 13.856,63) (cents / index x 100): "13.518,68". Reviewed. -/
theorem anchor_LuTax26_maxCot1C : LuTax26.maxCot1C = 1351868 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ccss_parametres_sociaux_20261211.txt (sha256 bcae75c5f16e2837, offset 2843), in force: CCSS, Paramètres sociaux (official table, read 2026-12-11): first column = 2026 (rates); échéance rows 01.01.2026 (968,04 / 2.703,74 / 13.518,68) and 01.06.2026 (992,24 / 2.771,33 / 13.856,63) (cents / index x 100): "13.856,63". Reviewed. -/
theorem anchor_LuTax26_maxCot2C : LuTax26.maxCot2C = 1385663 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ccss_parametres_sociaux_20261211.txt (sha256 bcae75c5f16e2837, offset 2869), in force: CCSS, Paramètres sociaux (official table, read 2026-12-11): first column = 2026 (rates); échéance rows 01.01.2026 (968,04 / 2.703,74 / 13.518,68) and 01.06.2026 (992,24 / 2.771,33 / 13.856,63) (cents / index x 100): "968,04". Reviewed. -/
theorem anchor_LuTax26_index1 : LuTax26.index1 = 96804 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ccss_parametres_sociaux_20261211.txt (sha256 bcae75c5f16e2837, offset 2811), in force: CCSS, Paramètres sociaux (official table, read 2026-12-11): first column = 2026 (rates); échéance rows 01.01.2026 (968,04 / 2.703,74 / 13.518,68) and 01.06.2026 (992,24 / 2.771,33 / 13.856,63) (cents / index x 100): "992,24". Reviewed. -/
theorem anchor_LuTax26_index2 : LuTax26.index2 = 99224 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ccss_parametres_sociaux_20261211.txt (sha256 bcae75c5f16e2837, offset 2843), in force: CCSS, Paramètres sociaux (official table, read 2026-12-11): first column = 2026 (rates); échéance rows 01.01.2026 (968,04 / 2.703,74 / 13.518,68) and 01.06.2026 (992,24 / 2.771,33 / 13.856,63); CSS art. 241 (3): 5 months at 13 518,68 + 7 at 13 856,63, whole euros down: "13.856,63". Reviewed. -/
theorem anchor_LuGlobal_Y2026_Social_ceil26 : LuGlobal.Y2026.Social.ceil26 = (5 * 1351868 + 7 * 1385663) / 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ccss_parametres_sociaux_20261211.txt (sha256 bcae75c5f16e2837, offset 1779), in force: CCSS, Paramètres sociaux (official table, read 2026-12-11): first column = 2026 (rates); échéance rows 01.01.2026 (968,04 / 2.703,74 / 13.518,68) and 01.06.2026 (992,24 / 2.771,33 / 13.856,63); CSS art. 240 1) equal parts: employer 17 / 2: "Pension 17". Reviewed. -/
theorem anchor_LuGlobal_Y2026_Social_c0_26 : LuGlobal.Y2026.Social.c0_26.sched = TaxKernel.Schedule.flat (17 * 100 / 2) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ccss_parametres_sociaux_20261211.txt (sha256 bcae75c5f16e2837, offset 1826), in force: CCSS, Paramètres sociaux (official table, read 2026-12-11): first column = 2026 (rates); échéance rows 01.01.2026 (968,04 / 2.703,74 / 13.518,68) and 01.06.2026 (992,24 / 2.771,33 / 13.856,63) (accident, taux unique 2026): "Accident 0,65*". Reviewed. -/
theorem anchor_LuGlobal_Y2026_Social_c3_26 : LuGlobal.Y2026.Social.c3_26.sched = TaxKernel.Schedule.flat 65 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ccss_parametres_sociaux_20261211.txt (sha256 bcae75c5f16e2837, offset 1994), in force: CCSS, Paramètres sociaux (official table, read 2026-12-11): first column = 2026 (rates); échéance rows 01.01.2026 (968,04 / 2.703,74 / 13.518,68) and 01.06.2026 (992,24 / 2.771,33 / 13.856,63) (mutualité classe 2, first column 0,95; no text_values: the class digit joins the rate in the number scanner): "Mutualité - classe 2 0,95". Reviewed. -/
theorem anchor_LuGlobal_Y2026_Social_c4_26 : LuGlobal.Y2026.Social.c4_26.sched = TaxKernel.Schedule.flat 95 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ccss_parametres_sociaux_20261211.txt (sha256 bcae75c5f16e2837, offset 1515), in force: CCSS, Paramètres sociaux (official table, read 2026-12-11): first column = 2026 (rates); échéance rows 01.01.2026 (968,04 / 2.703,74 / 13.518,68) and 01.06.2026 (992,24 / 2.771,33 / 13.856,63); CSS art. 32 equal parts: employer 5,60 / 2 (c1_26 = c1 with the 2026 ceiling): "Maladie - soins de santé 5,60". Reviewed. -/
theorem anchor_LuGlobal_Social_c1_rate : LuGlobal.Social.c1.sched = TaxKernel.Schedule.flat (560 / 2) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ccss_parametres_sociaux_20261211.txt (sha256 bcae75c5f16e2837, offset 1605), in force: CCSS, Paramètres sociaux (official table, read 2026-12-11): first column = 2026 (rates); échéance rows 01.01.2026 (968,04 / 2.703,74 / 13.518,68) and 01.06.2026 (992,24 / 2.771,33 / 13.856,63); equal parts: employer 0,50 / 2 (c2_26 = c2 with the 2026 ceiling): "Maladie - prestations en espèces 0,50". Reviewed. -/
theorem anchor_LuGlobal_Social_c2_rate : LuGlobal.Social.c2.sched = TaxKernel.Schedule.flat (50 / 2) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/loi_2012-12-21_n2_art5_o4_luxembourg-law.md (sha256 2a5f0a10f63b72fc, offset 292), in force: Loi modifiée du 30 juin 1976 art. 6, 1. as replaced by loi du 21.12.2012 art. 5, 1°; same wording in the Legilux consolidation of 1.1.2024 (law/loi_1976-06-30_art6_o4_luxembourg-law.md), in force 2026; text 107 %/109 % of the tax = surcharge 7 %/9 % (700/900 bp): "l’impôt sur le revenu des personnes physiques est porté à 107% du montant". Reviewed. -/
theorem anchor_LuTax26_feRate : LuTax26.feRate = 700 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/loi_2012-12-21_n2_art5_o4_luxembourg-law.md (sha256 2a5f0a10f63b72fc, offset 542), in force: Loi modifiée du 30 juin 1976 art. 6, 1., second sentence (loi 21.12.2012 art. 5, 1°), in force 2026; text 107 %/109 % of the tax = surcharge 7 %/9 % (700/900 bp): "Le même impôt est porté à 109% pour la tranche de revenu imposable ajusté dépassant respectivement 150.000 euros en classes 1 et 1a ou 300.000 euros en classe 2.". Reviewed. -/
theorem anchor_LuTax26_feRateHigh : LuTax26.feRateHigh = 900 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/loi_2012-12-21_n2_art5_o4_luxembourg-law.md (sha256 2a5f0a10f63b72fc, offset 542), in force: Loi modifiée du 30 juin 1976 art. 6, 1. (loi 21.12.2012 art. 5, 1°), in force 2026: "Le même impôt est porté à 109% pour la tranche de revenu imposable ajusté dépassant respectivement 150.000 euros en classes 1 et 1a ou 300.000 euros en classe 2.". Reviewed. -/
theorem anchor_LuTax26_feThreshold12 : LuTax26.feThreshold12 = 150000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/loi_2012-12-21_n2_art5_o4_luxembourg-law.md (sha256 2a5f0a10f63b72fc, offset 542), in force: Loi modifiée du 30 juin 1976 art. 6, 1. (loi 21.12.2012 art. 5, 1°: '300.000 euros'; the Legilux 2024 consolidation prints '300.00 €', a typo), in force 2026: "Le même impôt est porté à 109% pour la tranche de revenu imposable ajusté dépassant respectivement 150.000 euros en classes 1 et 1a ou 300.000 euros en classe 2.". Reviewed. -/
theorem anchor_LuTax26_feThreshold2 : LuTax26.feThreshold2 = 300000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/loi_2016-12-23_n11_art9_o4_luxembourg-law.md (sha256 72dbc96d510307bf, offset 190), in force: Loi modifiée du 23.12.2005 (RELIBI) art. 6, 1. (original 10 %, law/loi_2005-12-23_relibi_art6_o4_luxembourg-law.md) as amended by loi 23.12.2016 art. 9, 1° from 1.1.2017; no later amendment found in the luxembourg-law mirror: "A l’article 6, paragraphe 1er, les termes «10 pour cent» sont remplacés par les termes «20 pour cent».". Reviewed. -/
theorem anchor_LuTax26_relibiRate : LuTax26.relibiRate = 2000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/LIR_2026-01-01_ver08052026.txt (sha256 791c341ec06682ca, offset 710571), in force: L.I.R., texte coordonné en vigueur au 1er janvier 2026 (ACD, actualisé 08/05/2026), art. 174 (1) (the 16 % on the whole income above 200 000 equals the marginal chain: 24 500 + 30 % x 25 000 = 16 % x 200 000): "1° 14 pour cent lorsque le revenu imposable ne dépasse pas 175 000 euros ; 2° 24 500 euros plus 30 pour cent du revenu dépassant 175 000 euros lorsque le revenu imposable est compris entre 175 000 euros et 200 001 euros ; 3° 16 pour cent lorsque le revenu imposable dépasse 200 000 euros". Reviewed. -/
theorem anchor_LuGlobal_Corporate_cit : LuGlobal.Corporate.cit.sched = TaxKernel.Schedule.ofList [(0, 1400), (175000, 3000), (200000, 1600)] ∧ 24500 + 30 * 25000 / 100 = 16 * 200000 / 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/css_consolide_20260101.txt (sha256 55777847be899eef, offset 871690), in force: Code de la sécurité sociale, consolidation Legilux au 1.1.2026 (PDF, data.legilux filestore), art. 272 (amounts at index 100, cents): "Le montant de l’allocation familiale est fixé à 31,75 euros par enfant et par mois. 17.12.21, 26, 1° Le montant ainsi fixé est majoré mensuellement de 2,40 euros pour chaque enfant à partir du mois où il atteint l’âge de six ans et de 5,99 euros pour chaque enfant à partir du mois où il atteint l’âge de douze ans". Reviewed. -/
theorem anchor_LuTax26_af_2026 : LuTax26.afBaseC100 = 3175 ∧ LuTax26.afSupp6C100 = 240 ∧ LuTax26.afSupp12C100 = 599 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/css_consolide_20260101.txt (sha256 55777847be899eef, offset 880353), in force: Code de la sécurité sociale, consolidation Legilux au 1.1.2026 (PDF, data.legilux filestore), art. 275 (1): "Le montant de l’allocation de rentrée scolaire est fixé à: - 115 euros pour l’enfant âgé de plus de six ans; - 235 euros pour l’enfant âgé de plus de douze ans". Reviewed. -/
theorem anchor_LuTax26_rentree_2026 : LuTax26.rentree6 = 115 ∧ LuTax26.rentree12 = 235 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/LIR_2026-01-01_ver08052026.txt (sha256 791c341ec06682ca, offset 445380), in force: L.I.R. art. 148 (1), texte coordonné en vigueur au 1er janvier 2026 (actualisation 08/05/2026); family carried to 2026 (.same): "(1) Le taux de la retenue est fixé à 15%.". Reviewed. -/
theorem anchor_LuGlobal_Corporate_p8wht : (LuGlobal.Corporate.p8wht.rules.map (·.rateBp)).head? = some (15 * 100) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/loi_tva_2025-01-01.txt (sha256 ce3e0d74b0ebd6ba, offset 91366), in force: Loi modifiée du 12 février 1979 concernant la TVA, texte coordonné au 1er janvier 2025 (pfi.public.lu); the 2026 coordinated text is not saved, the model applies the same rates in 2025 and 2026: art. 39 § 3: "3. Le taux normal de la taxe sur la valeur ajoutée applicable aux opérations imposables est fixé à dix- sept pour cent de la base d'imposition établie conformément aux dispositions des articles 28 à 38. Le taux réduit de la taxe est fixé à huit pour cent de ladite base d'imposition. Le taux super-réduit de la taxe est fixé à trois pour cent de ladite base d'imposition. Le taux intermédiaire de la ". Reviewed. -/
theorem anchor_LuGlobal_Consumption_vat : LuGlobal.Consumption.vat.standard = 17 * 100 ∧ LuGlobal.Consumption.vat.reduced = 8 * 100 ∧ LuGlobal.Consumption.vat.superReduced = 3 * 100 ∧ LuGlobal.Consumption.vat.reduced2 = 14 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/loi_tva_2025-01-01.txt (sha256 ce3e0d74b0ebd6ba, offset 239507), in force: Loi modifiée du 12 février 1979 concernant la TVA, texte coordonné au 1er janvier 2025 (pfi.public.lu); the 2026 coordinated text is not saved, the model applies the same rates in 2025 and 2026: art. 57bis § 1: "Art.57bis 1. Sont exonérées de la taxe sur la valeur ajoutée les livraisons de biens et les prestations de services effectuées à l’intérieur du pays par un assujetti établi au Grand-Duché de Luxembourg dont le chiffre d’affaires annuel au Grand-Duché de Luxembourg n’excède pas le seuil de 50 000 euros.". Reviewed. -/
theorem anchor_LuGlobal_Consumption_vat_threshold : LuGlobal.Consumption.vat.threshold = 50000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/LIR_2026-01-01_ver08052026.txt (sha256 791c341ec06682ca, offset 228777), in force: L.I.R. art. 99bis (2), texte coordonné en vigueur au 1er janvier 2026 (ACD, actualisé 08/05/2026); six-month rule art. 99bis (1) 1. b) same text: "Les bénéfices de spéculation ne sont pas imposables, lorsque le bénéfice total réalisé pendant l’année civile est inférieur à 500 euros.". Reviewed. -/
theorem anchor_LuGlobal_Capital_p10luMov : LuGlobal.Capital.p10luMov.exclusion.amount = 500 ∧ LuGlobal.Capital.p10luMov.exclusion.threshold = true := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/LIR_2026-01-01_ver08052026.txt (sha256 791c341ec06682ca, offset 635476), in force: L.I.R. art. 166 (1) and (4), texte coordonné en vigueur au 1er janvier 2026 (ACD, actualisé 08/05/2026). Anchored: div and liq tiers (10 % = 1000 bp, EUR 1 200 000, 12 months = 365 days, 100 % exempt). The 6 000 000 gain threshold rests on the règlement grand-ducal of 21.12.2001 (art. 166 (9)), not saved: not anchored here.; 12 months written «douze mois»: "pendant une période ininterrompue d’au moins douze mois et que pendant toute cette période le taux de participation ne descend pas au-dessous du seuil de 10 pour cent ou le prix d’acquisition au-dessous de 1.200.000 euros.". Reviewed. -/
theorem anchor_LuGlobal_CxeConcepts_params26 : (LuGlobal.CxeConcepts.params26.div.map (·.tiers)) = some [(1000, 1200000, 365, 10000)] ∧ (LuGlobal.CxeConcepts.params26.liq.map (·.tiers)) = some [(1000, 1200000, 365, 10000)] := by decide
