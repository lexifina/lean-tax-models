import StTax.Basic

/-!
# StTax: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/st_cirs_lei17_2008_art6.md (sha256 25c00d5228ab72fb, offset 390), in force: CIRS (Lei 17/2008) art. 6(1)(b) (mirror @528a2d2e); amount in old dobras, 24.000.000 / 1.000 = 24.000 new dobras (DL 6/2016 nova dobra, 1 new = 1.000 old); no later amendment of art. 6 in the mirror, Lei 3/2026 does not touch it -> in force 2026. Conditions: pensions a) and d): modelled as the pension input; annual amount: input.: "inferior ou igual a Dbs. 24.000.000,00". Reviewed. -/
-- provenance: statute (CIRS art. 6(1)(b) 'inferior ou igual a Dbs. 24.000.000,00' old dobras = 24.000 new)
theorem anchor_StTax_pensionLimit_o6 : StTax.pensionLimit = 24000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/st_lei11_2009_cirs_art66.md (sha256 c402462fc3b44c67, offset 93), in force: Lei 11/2009 art. 66 CIRS table (old dobras), the historic table this definition records (docstring 'for the record'); not the 2026 table (rewritten by DL 16/2016, rows2016). Rows: 10 % 881.250; 13 % 1.380.000; 15 % 1.875.000; 20 % 5.625.000; >240.000.000 25 % 9.000.000.: "Até Dbs. 11.700.000,00 0 De Dbs. 11.700.001,00 até Dbs. 50.000.000,00 10% Dbs. 881.250,00". Reviewed. -/
-- provenance: statute (Lei 11/2009 CIRS art. 66 table, old dobras)
theorem anchor_StTax_rows2009old_o6 : StTax.rows2009old = [⟨0, 0, 0⟩, ⟨11700001, 1000, 881250⟩, ⟨50000001, 1300, 1380000⟩, ⟨100000001, 1500, 1875000⟩, ⟨150000001, 2000, 5625000⟩, ⟨240000001, 2500, 9000000⟩] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/st_cirs_lei17_2008_art69.md (sha256 87e060b3a425eedb, offset 0), in force: CIRS (Lei 17/2008) art. 69(1) (mirror @528a2d2e); not amended by Lei 11/2009, Lei 3/2026 art. 8 does not touch it -> in force 2026. Conditions: capital income in STP not Category B: modelled (dividends/interest inputs); payer an art. 88 entity: not modelled.: "à taxa de 15%, os seguintes rendimentos". Reviewed.B. -/
-- provenance: statute (CIRS art. 69(1) 'à taxa de 15%')
theorem anchor_StTax_taxaLiberatoriaPct_o9b : StTax.taxaLiberatoriaPct = 15 := by decide
