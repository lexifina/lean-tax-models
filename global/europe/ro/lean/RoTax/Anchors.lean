import RoTax.Params

/-!
# RoTax: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cf_20261211.txt (sha256 856551c395343394, offset 554293), in force: Legea 227/2015 Codul fiscal, forma consolidată legislatie.just.ro DetaliiDocument/171282 (fetched 2026-12-11), art. 64 (1): "Articolul 64 Cotele de impozitare (1) Cota de impozit este de 10% și se aplică asupra venitului impozabil corespunzător". Reviewed. -/
theorem anchor_RoTax_taxRate : RoTax.taxRate = 10 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cf_20261211.txt (sha256 856551c395343394, offset 949266), in force: Legea 227/2015 Codul fiscal, forma consolidată legislatie.just.ro DetaliiDocument/171282 (fetched 2026-12-11), art. 138 a): "Articolul 138 Cotele de contribuții de asigurări sociale Cotele de contribuții de asigurări sociale sunt următoarele: a) 25% datorată de către persoanele fizice care au calitatea de angajați". Reviewed. -/
theorem anchor_RoTax_casRate : RoTax.casRate = 25 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cf_20261211.txt (sha256 856551c395343394, offset 1092285), in force: Legea 227/2015 Codul fiscal, forma consolidată legislatie.just.ro DetaliiDocument/171282 (fetched 2026-12-11), art. 156: "Cota de contribuție de asigurări sociale de sănătate este de 10%". Reviewed. -/
theorem anchor_RoTax_cassRate : RoTax.cassRate = 10 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cf_20261211.txt (sha256 856551c395343394, offset 103373), in force: Legea 227/2015 Codul fiscal, forma consolidată legislatie.just.ro DetaliiDocument/171282 (fetched 2026-12-11), art. 17: "Cota de impozit pe profit care se aplică asupra profitului impozabil este de 16%". Reviewed. -/
theorem anchor_RoTax_citRate : RoTax.citRate = 16 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cf_20261211.txt (sha256 856551c395343394, offset 478517), in force: Legea 227/2015 Codul fiscal art. 47 (1) c) (la 25-02-2026), legislatie.just.ro DetaliiDocument/171282 fetched 2026-12-11: "c) a realizat venituri care nu au depășit echivalentul în lei a 100.000 euro". Reviewed. -/
theorem anchor_RoTax_microCeilingEur2026 : RoTax.microCeilingEur2026 = 100000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cf_20261211.txt (sha256 856551c395343394, offset 763307), in force: Codul fiscal art. 97 alin. (7), legislatie.just.ro consolidated text as of 2026-12-11 (16 % from 1.1.2026, Legea 141/2025): "(7) Veniturile sub formă de dividende, inclusiv câștigul obținut ca urmare a deținerii de titluri de participare definite de legislația în materie la organisme de plasament colectiv, se impozitează cu o cotă de 16% din suma acestora, impozitul fiind final.". Reviewed. -/
theorem anchor_RoTax_dividendRate2026 : RoTax.dividendRate2026 = 16 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cf_20261211.txt (sha256 856551c395343394, offset 772698), in force: Codul fiscal art. 100 alin. (1), consolidated text as of 2026-12-11: "Articolul 100 Stabilirea venitului impozabil lunar din pensii (1) Venitul impozabil lunar din pensii se stabilește prin deducerea din venitul din pensie a sumei neimpozabile lunare de 3.000 lei". Reviewed. -/
theorem anchor_RoTax_pensionAllow : RoTax.pensionAllow = 3000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cf_20261211.txt (sha256 856551c395343394, offset 677252), in force: Codul fiscal art. 77 alin. (10) lit. a), consolidated text as of 2026-12-11: "(10) Deducerea personală suplimentară se acordă astfel: a) 15% din salariul de bază minim brut pe țară garantat în plată pentru persoanele fizice cu vârsta de până la 26 de ani". Reviewed. -/
theorem anchor_RoTax_young : RoTax.youngPct = 15 * 100 ∧ RoTax.youngAge = 26 := by decide
