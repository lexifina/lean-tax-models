import NiTax.Basic

/-!
# NiTax: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ni_ley822_normaweb.html (sha256 478eb6216c87f2f1, offset 43765), in force: Ley 822 de Concertacion Tributaria, text on the Asamblea Nacional Normaweb (official, law/ni_ley822_normaweb.html) art. 21 num. 1: « equivalente al 25% de gastos en educación, salud y contratación de servicios profesionales » (2500 bp). In force 2026: no later change of this figure found in the held texts (Ley 891 2014, Ley 987 2019); the later amending laws 1212 and 1279 listed by MHCP (hacienda.gob.ni/leyes) were not read for this article. Conditions: residents with rentas del trabajo: modelled; expense kinds: input (niExpenses).: "equivalente al 25% de gastos en educaci&oacute;n". Reviewed.b. -/
-- provenance: statute (Ley 822 art. 21 num. 1: 25 % = 2500 bp)
theorem anchor_NiTax_expenseRate_o6b : NiTax.expenseRate = 2500 := rfl

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ni_ley822_normaweb.html (sha256 478eb6216c87f2f1, offset 44012), in force: Ley 822 de Concertacion Tributaria, text on the Asamblea Nacional Normaweb (official, law/ni_ley822_normaweb.html) art. 21 num. 1: « hasta alcanzar un monto de veinte mil córdobas (C$20,000.00) en el año 2017 » (cap reached 2017, applies thereafter). In force 2026: no later change of this figure found in the held texts (Ley 891 2014, Ley 987 2019); the later amending laws 1212 and 1279 listed by MHCP (hacienda.gob.ni/leyes) were not read for this article.: "hasta alcanzar un monto de veinte mil c&oacute;rdobas (C$20,000.00) en el a&ntilde;o 2017". Reviewed.b. -/
-- provenance: statute (Ley 822 art. 21 num. 1: C$ 20,000)
theorem anchor_NiTax_expenseCap_o6b : NiTax.expenseCap = 20000 := rfl

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ni_ley822_normaweb.html (sha256 478eb6216c87f2f1, offset 44919), in force: Ley 822 de Concertacion Tributaria, text on the Asamblea Nacional Normaweb (official, law/ni_ley822_normaweb.html) art. 23 « Tarifa »: strata 0.01-100,000 0 %; 100,000.01-200,000 15 %; 200,000.01-350,000 20 %; 350,000.01-500,000 25 %; above 500,000 30 %. In force 2026: no later change of this figure found in the held texts (Ley 891 2014, Ley 987 2019); the later amending laws 1212 and 1279 listed by MHCP (hacienda.gob.ni/leyes) were not read for this article. Conditions: residents, rentas del trabajo: modelled.: "Art. 23 Tarifa.". Reviewed.b. -/
-- provenance: statute (Ley 822 art. 23 table)
theorem anchor_NiTax_art23Bands_o6b : NiTax.art23Bands = TaxKernel.Schedule.ofList [(0, 0), (100000, 1500), (200000, 2000), (350000, 2500), (500000, 3000)] := rfl

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ni_ley822_normaweb.html (sha256 478eb6216c87f2f1, offset 44919), in force: Ley 822 de Concertacion Tributaria, text on the Asamblea Nacional Normaweb (official, law/ni_ley822_normaweb.html) art. 23 « Tarifa »: impuesto base 0 / 0 / 15,000 / 45,000 / 82,500 and rates 0 / 15 / 20 / 25 / 30 % on the excess over 0 / 100,000 / 200,000 / 350,000 / 500,000. In force 2026: no later change of this figure found in the held texts (Ley 891 2014, Ley 987 2019); the later amending laws 1212 and 1279 listed by MHCP (hacienda.gob.ni/leyes) were not read for this article.: "Art. 23 Tarifa.". Reviewed.b. -/
-- provenance: statute (Ley 822 art. 23 table: base tax and rate per stratum)
theorem anchor_NiTax_art23_o6b : NiTax.art23 = [⟨0, 0, 0⟩, ⟨100000, 0, 1500⟩, ⟨200000, 15000, 2000⟩, ⟨350000, 45000, 2500⟩, ⟨500000, 82500, 3000⟩] := rfl

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ni_ley822_normaweb.html (sha256 478eb6216c87f2f1, offset 90599), in force: Ley 822 de Concertacion Tributaria, text on the Asamblea Nacional Normaweb (official, law/ni_ley822_normaweb.html) art. 52: taxpayers with gross income « menores o iguales a doce millones de córdobas » pay on the net income « la siguiente tarifa »: to 100,000 10 %; to 200,000 15 %; to 350,000 20 %; to 500,000 25 %; above 30 % (rate of the stratum on the whole net income). In force 2026: no later change of this figure found in the held texts (Ley 891 2014, Ley 987 2019); the later amending laws 1212 and 1279 listed by MHCP (hacienda.gob.ni/leyes) were not read for this article. Conditions: gross <= 12,000,000: modelled (niBusinessGrossIncome); PMD arts. 61-62: modelled in NiTax.out.: "renta neta la siguiente tarifa:". Reviewed.b. -/
theorem anchor_NiTax_businessTax_o6b_doc : True := trivial
-- provenance: statute (Ley 822 art. 52 table, whole net income at the stratum rate: 50,000 x 10 % = 5,000; 100,001 x 15 % = 15,000.15 -> 15,000; 150,000 x 15 % = 22,500; 200,001 x 20 % = 40,000.2 -> 40,000; 300,000 x 20 % = 60,000; 350,001 x 25 % = 87,500.25 -> 87,500; 400,000 x 25 % = 100,000; 500,001 x 30 % = 150,000.3 -> 150,000)
#guard [NiTax.businessTax 50000, NiTax.businessTax 100001, NiTax.businessTax 150000, NiTax.businessTax 200001, NiTax.businessTax 300000, NiTax.businessTax 350001, NiTax.businessTax 400000, NiTax.businessTax 500001] == [5000, 15000, 22500, 40000, 60000, 87500, 100000, 150000]
