import LuTax.Params

/-!
# LuTax: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/LIR_2025-01-01.txt (sha256 92bd6de3dcecfb51, offset 338442), in force: L.I.R., texte coordonné en vigueur au 1er janvier 2025 (ACD) (2025 model, vendored LuTax 1.x), art. 118: "0% pour la tranche de revenu inférieure à 13 230 euros 8% pour la tranche de revenu comprise entre 13 230 et 15 435 euros 9% pour la tranche de revenu comprise entre 15 435 et 17 640 euros 10% pour la tranche de revenu comprise entre 17 640 et 19 845 euros 11% pour la tranche de revenu comprise entre 19 845 et 22 050 euros 12% pour la tranche de revenu comprise entre 22 050 et 24 255 euros 14% pou". Reviewed. -/
theorem anchor_LuTax_tarifBands : LuTax.tarifBands = [(0, 0), (13230, 800), (15435, 900), (17640, 1000), (19845, 1100), (22050, 1200), (24255, 1400), (26550, 1600), (28845, 1800), (31140, 2000), (33435, 2200), (35730, 2400), (38025, 2600), (40320, 2800), (42615, 3000), (44910, 3200), (47205, 3400), (49500, 3600), (51795, 3800), (54090, 3900), (117450, 4000), (176160, 4100), (234870, 4200)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/LIR_2025-01-01.txt (sha256 92bd6de3dcecfb51, offset 342396), in force: L.I.R., texte coordonné en vigueur au 1er janvier 2025 (ACD) (2025 model, vendored LuTax 1.x), art. 120bis: "complément à 79 380 euros, sous réserve que le taux d’accroissement maximal ne puisse pas dépasser 39 pour cent pour la tranche de revenu comprise entre 51 804 euros" -- text 79380 x 1 = 79380. Reviewed. -/
theorem anchor_LuTax_c1aComplement : LuTax.c1aComplement = 79380 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/LIR_2025-01-01.txt (sha256 92bd6de3dcecfb51, offset 342396), in force: L.I.R., texte coordonné en vigueur au 1er janvier 2025 (ACD) (2025 model, vendored LuTax 1.x), art. 120bis: "complément à 79 380 euros, sous réserve que le taux d’accroissement maximal ne puisse pas dépasser 39 pour cent pour la tranche de revenu comprise entre 51 804 euros" -- text 51804 x 1 = 51804. Reviewed. -/
theorem anchor_LuTax_c1aCapFrom : LuTax.c1aCapFrom = 51804 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/LIR_2025-01-01.txt (sha256 92bd6de3dcecfb51, offset 358307), in force: L.I.R., texte coordonné en vigueur au 1er janvier 2025 (ACD) (2025 model, vendored LuTax 1.x), art. 126 (2): "le revenu imposable est arrondi au multiple inférieur de 50 euros" -- text 50 x 1 = 50. Reviewed. -/
theorem anchor_LuTax_incomeStep : LuTax.incomeStep = 50 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/LIR_2025-01-01.txt (sha256 92bd6de3dcecfb51, offset 357578), in force: L.I.R., texte coordonné en vigueur au 1er janvier 2025 (ACD) (2025 model, vendored LuTax 1.x), art. 124 (2): "Les cotes d’impôt inférieures à 12 euros sont considérées comme nulles". Reviewed. -/
theorem anchor_LuTax_minCote : LuTax.minCote = 12 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/LIR_2025-01-01.txt (sha256 92bd6de3dcecfb51, offset 265470), in force: L.I.R., texte coordonné en vigueur au 1er janvier 2025 (ACD) (2025 model, vendored LuTax 1.x), art. 107 (1) 1.: "1. à 540 euros pour les revenus nets provenant d’une occupation salariée; ce minimum forfaitaire se rapporte aux frais d’obtention autres que les frais de déplacement visés aux articles 105bis et 107bis; 2. à 300 euros pour les revenus nets résultant de pensions ou de rentes; 3. à 25 euros pour les revenus nets provenant de capitaux mobiliers" -- text 540 x 1 = 540. Reviewed. -/
theorem anchor_LuTax_foWage : LuTax.foWage = 540 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/LIR_2025-01-01.txt (sha256 92bd6de3dcecfb51, offset 265470), in force: L.I.R., texte coordonné en vigueur au 1er janvier 2025 (ACD) (2025 model, vendored LuTax 1.x), art. 107 (1) 2.: "1. à 540 euros pour les revenus nets provenant d’une occupation salariée; ce minimum forfaitaire se rapporte aux frais d’obtention autres que les frais de déplacement visés aux articles 105bis et 107bis; 2. à 300 euros pour les revenus nets résultant de pensions ou de rentes; 3. à 25 euros pour les revenus nets provenant de capitaux mobiliers" -- text 300 x 1 = 300. Reviewed. -/
theorem anchor_LuTax_foPension : LuTax.foPension = 300 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/LIR_2025-01-01.txt (sha256 92bd6de3dcecfb51, offset 265470), in force: L.I.R., texte coordonné en vigueur au 1er janvier 2025 (ACD) (2025 model, vendored LuTax 1.x), art. 107 (1) 3.: "1. à 540 euros pour les revenus nets provenant d’une occupation salariée; ce minimum forfaitaire se rapporte aux frais d’obtention autres que les frais de déplacement visés aux articles 105bis et 107bis; 2. à 300 euros pour les revenus nets résultant de pensions ou de rentes; 3. à 25 euros pour les revenus nets provenant de capitaux mobiliers" -- text 25 x 1 = 25. Reviewed. -/
theorem anchor_LuTax_foCapital : LuTax.foCapital = 25 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/LIR_2025-01-01.txt (sha256 92bd6de3dcecfb51, offset 300449), in force: L.I.R., texte coordonné en vigueur au 1er janvier 2025 (ACD) (2025 model, vendored LuTax 1.x), art. 113 (1): "Il est déduit un minimum forfaitaire de 480 euros au titre des dépenses spéciales" -- text 480 x 1 = 480. Reviewed. -/
theorem anchor_LuTax_dsForfait : LuTax.dsForfait = 480 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/LIR_2025-01-01.txt (sha256 92bd6de3dcecfb51, offset 273730), in force: L.I.R., texte coordonné en vigueur au 1er janvier 2025 (ACD) (2025 model, vendored LuTax 1.x), art. 109 (1) 3.: "dans la mesure où elles ne dépassent pas vingt pour-cent du total des revenus nets, ni 1.000.000 euros" -- text 1000000 x 1 = 1000000. Reviewed. -/
theorem anchor_LuTax_giftCap : LuTax.giftCap = 1000000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/LIR_2025-01-01.txt (sha256 92bd6de3dcecfb51, offset 273730), in force: L.I.R., texte coordonné en vigueur au 1er janvier 2025 (ACD) (2025 model, vendored LuTax 1.x), art. 109 (1) 3. (number printed in words: "vingt pour-cent" = 2000 bp): "dans la mesure où elles ne dépassent pas vingt pour-cent du total des revenus nets". Reviewed. -/
theorem anchor_LuTax_giftPct : LuTax.giftPct = 20 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/LIR_2025-01-01.txt (sha256 92bd6de3dcecfb51, offset 368457), in force: L.I.R., texte coordonné en vigueur au 1er janvier 2025 (ACD) (2025 model, vendored LuTax 1.x), art. 129b (1): "qualifié d’abattement extra-professionnel et fixé à 4.500 euros" -- text 4500 x 1 = 4500. Reviewed. -/
theorem anchor_LuTax_abattExtraPro : LuTax.abattExtraPro = 4500 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/LIR_2025-01-01.txt (sha256 92bd6de3dcecfb51, offset 368693), in force: L.I.R., texte coordonné en vigueur au 1er janvier 2025 (ACD) (2025 model, vendored LuTax 1.x), art. 129b (1): "qualifié d’abattement extra-professionnel et fixé à 2.250 euros" -- text 2250 x 1 = 2250. Reviewed. -/
theorem anchor_LuTax_abattExtraProIndiv : LuTax.abattExtraProIndiv = 2250 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/LIR_2025-01-01.txt (sha256 92bd6de3dcecfb51, offset 331000), in force: L.I.R., texte coordonné en vigueur au 1er janvier 2025 (ACD) (2025 model, vendored LuTax 1.x), art. 115 n° 15a: "15a. 50% des revenus de capitaux" -- text 50 x 100 = 5000. Reviewed. -/
theorem anchor_LuTax_divExemptPct : LuTax.divExemptPct = 5000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/LIR_2025-01-01.txt (sha256 92bd6de3dcecfb51, offset 330037), in force: L.I.R., texte coordonné en vigueur au 1er janvier 2025 (ACD) (2025 model, vendored LuTax 1.x), art. 115 n° 15: "la première tranche de 1.500 euros par an des revenus visés à l’article 97" -- text 1500 x 1 = 1500. Reviewed. -/
theorem anchor_LuTax_capExempt : LuTax.capExempt = 1500 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/LIR_2025-01-01.txt (sha256 92bd6de3dcecfb51, offset 507160), in force: L.I.R., texte coordonné en vigueur au 1er janvier 2025 (ACD) (2025 model, vendored LuTax 1.x), art. 154quater (2): "de 936 euros à 11.265 euros, le CIS s’élève à [300 + (salaire brut - 936) x 0,029] euros par an, – de 11.266 euros à 40.000 euros, le CIS s’élève à 600 euros par an, – de 40.001 euros à 79.999 euros, le CIS s’élève à [600 - (salaire brut - 40.000) x 0,015] euros par an" -- text 936 x 1 = 936. Reviewed. -/
theorem anchor_LuTax_cisLow : LuTax.cisLow = 936 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/LIR_2025-01-01.txt (sha256 92bd6de3dcecfb51, offset 507160), in force: L.I.R., texte coordonné en vigueur au 1er janvier 2025 (ACD) (2025 model, vendored LuTax 1.x), art. 154quater (2): "de 936 euros à 11.265 euros, le CIS s’élève à [300 + (salaire brut - 936) x 0,029] euros par an, – de 11.266 euros à 40.000 euros, le CIS s’élève à 600 euros par an, – de 40.001 euros à 79.999 euros, le CIS s’élève à [600 - (salaire brut - 40.000) x 0,015] euros par an" -- text 11265 x 1 = 11265. Reviewed. -/
theorem anchor_LuTax_cisKink : LuTax.cisKink = 11265 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/LIR_2025-01-01.txt (sha256 92bd6de3dcecfb51, offset 507160), in force: L.I.R., texte coordonné en vigueur au 1er janvier 2025 (ACD) (2025 model, vendored LuTax 1.x), art. 154quater (2): "de 936 euros à 11.265 euros, le CIS s’élève à [300 + (salaire brut - 936) x 0,029] euros par an, – de 11.266 euros à 40.000 euros, le CIS s’élève à 600 euros par an, – de 40.001 euros à 79.999 euros, le CIS s’élève à [600 - (salaire brut - 40.000) x 0,015] euros par an" -- text 300 x 1 = 300. Reviewed. -/
theorem anchor_LuTax_cisBase : LuTax.cisBase = 300 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/LIR_2025-01-01.txt (sha256 92bd6de3dcecfb51, offset 507160), in force: L.I.R., texte coordonné en vigueur au 1er janvier 2025 (ACD) (2025 model, vendored LuTax 1.x), art. 154quater (2): "de 936 euros à 11.265 euros, le CIS s’élève à [300 + (salaire brut - 936) x 0,029] euros par an, – de 11.266 euros à 40.000 euros, le CIS s’élève à 600 euros par an, – de 40.001 euros à 79.999 euros, le CIS s’élève à [600 - (salaire brut - 40.000) x 0,015] euros par an" -- text 600 x 1 = 600. Reviewed. -/
theorem anchor_LuTax_cisFull : LuTax.cisFull = 600 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/LIR_2025-01-01.txt (sha256 92bd6de3dcecfb51, offset 507160), in force: L.I.R., texte coordonné en vigueur au 1er janvier 2025 (ACD) (2025 model, vendored LuTax 1.x), art. 154quater (2): "de 936 euros à 11.265 euros, le CIS s’élève à [300 + (salaire brut - 936) x 0,029] euros par an, – de 11.266 euros à 40.000 euros, le CIS s’élève à 600 euros par an, – de 40.001 euros à 79.999 euros, le CIS s’élève à [600 - (salaire brut - 40.000) x 0,015] euros par an" -- text 40000 x 1 = 40000. Reviewed. -/
theorem anchor_LuTax_cisStart : LuTax.cisStart = 40000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/LIR_2025-01-01.txt (sha256 92bd6de3dcecfb51, offset 507160), in force: L.I.R., texte coordonné en vigueur au 1er janvier 2025 (ACD) (2025 model, vendored LuTax 1.x), art. 154quater (2) (0,029 = 29 per mille): "de 936 euros à 11.265 euros, le CIS s’élève à [300 + (salaire brut - 936) x 0,029] euros par an, – de 11.266 euros à 40.000 euros, le CIS s’élève à 600 euros par an, – de 40.001 euros à 79.999 euros, le CIS s’élève à [600 - (salaire brut - 40.000) x 0,015] euros par an". Reviewed. -/
theorem anchor_LuTax_cisInRateM : LuTax.cisInRateM = 29 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/LIR_2025-01-01.txt (sha256 92bd6de3dcecfb51, offset 507160), in force: L.I.R., texte coordonné en vigueur au 1er janvier 2025 (ACD) (2025 model, vendored LuTax 1.x), art. 154quater (2) (0,015 = 150 per ten-thousand): "de 936 euros à 11.265 euros, le CIS s’élève à [300 + (salaire brut - 936) x 0,029] euros par an, – de 11.266 euros à 40.000 euros, le CIS s’élève à 600 euros par an, – de 40.001 euros à 79.999 euros, le CIS s’élève à [600 - (salaire brut - 40.000) x 0,015] euros par an". Reviewed. -/
theorem anchor_LuTax_cisOutRateM10 : LuTax.cisOutRateM10 = 150 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/LIR_2025-01-01.txt (sha256 92bd6de3dcecfb51, offset 508501), in force: L.I.R., texte coordonné en vigueur au 1er janvier 2025 (ACD) (2025 model, vendored LuTax 1.x), art. 154quater (2): "A partir d’un salaire brut de 80.000 euros par an" -- text 80000 x 1 = 80000. Reviewed. -/
theorem anchor_LuTax_cisEnd : LuTax.cisEnd = 80000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/LIR_2025-01-01.txt (sha256 92bd6de3dcecfb51, offset 503497), in force: L.I.R., texte coordonné en vigueur au 1er janvier 2025 (ACD) (2025 model, vendored LuTax 1.x), art. 154ter (2): "inférieur à 60 000 euros, le crédit d’impôt monoparental s’élève à 3 504 euros ; - pour un revenu imposable ajusté compris entre 60 000 euros et 105 000 euros, le montant du crédit d’impôt monoparental s’élève à [3 504 – (revenu imposable ajusté – 60 000) x 0,0612] ; - pour un revenu imposable ajusté du contribuable supérieur à 105 000 euros, le crédit d’impôt monoparental s’élève à 750 euros" -- text 3504 x 1 = 3504. Reviewed. -/
theorem anchor_LuTax_cimFull : LuTax.cimFull = 3504 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/LIR_2025-01-01.txt (sha256 92bd6de3dcecfb51, offset 503497), in force: L.I.R., texte coordonné en vigueur au 1er janvier 2025 (ACD) (2025 model, vendored LuTax 1.x), art. 154ter (2): "inférieur à 60 000 euros, le crédit d’impôt monoparental s’élève à 3 504 euros ; - pour un revenu imposable ajusté compris entre 60 000 euros et 105 000 euros, le montant du crédit d’impôt monoparental s’élève à [3 504 – (revenu imposable ajusté – 60 000) x 0,0612] ; - pour un revenu imposable ajusté du contribuable supérieur à 105 000 euros, le crédit d’impôt monoparental s’élève à 750 euros" -- text 60000 x 1 = 60000. Reviewed. -/
theorem anchor_LuTax_cimStart : LuTax.cimStart = 60000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/LIR_2025-01-01.txt (sha256 92bd6de3dcecfb51, offset 503497), in force: L.I.R., texte coordonné en vigueur au 1er janvier 2025 (ACD) (2025 model, vendored LuTax 1.x), art. 154ter (2): "inférieur à 60 000 euros, le crédit d’impôt monoparental s’élève à 3 504 euros ; - pour un revenu imposable ajusté compris entre 60 000 euros et 105 000 euros, le montant du crédit d’impôt monoparental s’élève à [3 504 – (revenu imposable ajusté – 60 000) x 0,0612] ; - pour un revenu imposable ajusté du contribuable supérieur à 105 000 euros, le crédit d’impôt monoparental s’élève à 750 euros" -- text 105000 x 1 = 105000. Reviewed. -/
theorem anchor_LuTax_cimEnd : LuTax.cimEnd = 105000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/LIR_2025-01-01.txt (sha256 92bd6de3dcecfb51, offset 503497), in force: L.I.R., texte coordonné en vigueur au 1er janvier 2025 (ACD) (2025 model, vendored LuTax 1.x), art. 154ter (2): "inférieur à 60 000 euros, le crédit d’impôt monoparental s’élève à 3 504 euros ; - pour un revenu imposable ajusté compris entre 60 000 euros et 105 000 euros, le montant du crédit d’impôt monoparental s’élève à [3 504 – (revenu imposable ajusté – 60 000) x 0,0612] ; - pour un revenu imposable ajusté du contribuable supérieur à 105 000 euros, le crédit d’impôt monoparental s’élève à 750 euros" -- text 750 x 1 = 750. Reviewed. -/
theorem anchor_LuTax_cimFloor : LuTax.cimFloor = 750 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/LIR_2025-01-01.txt (sha256 92bd6de3dcecfb51, offset 503497), in force: L.I.R., texte coordonné en vigueur au 1er janvier 2025 (ACD) (2025 model, vendored LuTax 1.x), art. 154ter (2) (0,0612 = 612 per ten-thousand): "inférieur à 60 000 euros, le crédit d’impôt monoparental s’élève à 3 504 euros ; - pour un revenu imposable ajusté compris entre 60 000 euros et 105 000 euros, le montant du crédit d’impôt monoparental s’élève à [3 504 – (revenu imposable ajusté – 60 000) x 0,0612] ; - pour un revenu imposable ajusté du contribuable supérieur à 105 000 euros, le crédit d’impôt monoparental s’élève à 750 euros". Reviewed. -/
theorem anchor_LuTax_cimRateM10 : LuTax.cimRateM10 = 612 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/LIR_2025-01-01.txt (sha256 92bd6de3dcecfb51, offset 416696), in force: L.I.R., texte coordonné en vigueur au 1er janvier 2025 (ACD) (2025 model, vendored LuTax 1.x), art. 139quater (3): "de 1 800 euros à 3 000 euros, le CISSM s’élève à 81 euros par mois, – de 3 000 à 3 600 euros, le CISSM s’élève à 81 / 600 x [3 600 – salaire brut mensuel (fictif)] euros par mois" -- text 1800 x 1 = 1800. Reviewed. -/
theorem anchor_LuTax_cissmLow : LuTax.cissmLow = 1800 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/LIR_2025-01-01.txt (sha256 92bd6de3dcecfb51, offset 416696), in force: L.I.R., texte coordonné en vigueur au 1er janvier 2025 (ACD) (2025 model, vendored LuTax 1.x), art. 139quater (3): "de 1 800 euros à 3 000 euros, le CISSM s’élève à 81 euros par mois, – de 3 000 à 3 600 euros, le CISSM s’élève à 81 / 600 x [3 600 – salaire brut mensuel (fictif)] euros par mois" -- text 3000 x 1 = 3000. Reviewed. -/
theorem anchor_LuTax_cissmKink : LuTax.cissmKink = 3000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/LIR_2025-01-01.txt (sha256 92bd6de3dcecfb51, offset 416696), in force: L.I.R., texte coordonné en vigueur au 1er janvier 2025 (ACD) (2025 model, vendored LuTax 1.x), art. 139quater (3): "de 1 800 euros à 3 000 euros, le CISSM s’élève à 81 euros par mois, – de 3 000 à 3 600 euros, le CISSM s’élève à 81 / 600 x [3 600 – salaire brut mensuel (fictif)] euros par mois" -- text 3600 x 1 = 3600. Reviewed. -/
theorem anchor_LuTax_cissmEnd : LuTax.cissmEnd = 3600 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/LIR_2025-01-01.txt (sha256 92bd6de3dcecfb51, offset 416696), in force: L.I.R., texte coordonné en vigueur au 1er janvier 2025 (ACD) (2025 model, vendored LuTax 1.x), art. 139quater (3): "de 1 800 euros à 3 000 euros, le CISSM s’élève à 81 euros par mois, – de 3 000 à 3 600 euros, le CISSM s’élève à 81 / 600 x [3 600 – salaire brut mensuel (fictif)] euros par mois". Reviewed. -/
theorem anchor_LuTax_cissmFull : LuTax.cissmFull = 81 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/LIR_2025-01-01.txt (sha256 92bd6de3dcecfb51, offset 289632), in force: L.I.R., texte coordonné en vigueur au 1er janvier 2025 (ACD) (2025 model, vendored LuTax 1.x), art. 111bis (7): "est fixé à 3.200 euros" -- text 3200 x 1 = 3200. Reviewed. -/
theorem anchor_LuTax_prevoyanceCap : LuTax.prevoyanceCap = 3200 := by decide
