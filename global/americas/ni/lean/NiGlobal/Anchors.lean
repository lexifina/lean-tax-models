import NiGlobal.Capital
import NiGlobal.Consumption
import NiGlobal.Corporate
import NiGlobal.MF

/-!
# NiGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ni_ley822_normaweb.html (sha256 478eb6216c87f2f1, offset 89730), in force: Ley 822 de Concertacion Tributaria, text on the Asamblea Nacional Normaweb (official, law/ni_ley822_normaweb.html) art. 52: « La alícuota del IR a pagar por la renta de actividades económicas, será del treinta por ciento (30%). » (the yearly one-point reduction paragraph was not applied: the 2026 rate read as 30 %). In force 2026: no later change of this figure found in the held texts (Ley 891 2014, Ley 987 2019); the later amending laws 1212 and 1279 listed by MHCP (hacienda.gob.ni/leyes) were not read for this article. Conditions: gross income > 12,000,000 (table below that): not modelled in this family (flat 30 %); PMD: not modelled here.: "ser&aacute; del treinta por ciento (30%).". Reviewed.b. -/
-- provenance: statute (Ley 822 art. 52: 30 % = 3000 bp)
theorem anchor_NiGlobal_Corporate_regime_o6b : NiGlobal.Corporate.regime.sched = TaxKernel.Schedule.flat 3000 := rfl

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ni_ley822_normaweb.html (sha256 478eb6216c87f2f1, offset 158186), in force: Ley 822 de Concertacion Tributaria, text on the Asamblea Nacional Normaweb (official, law/ni_ley822_normaweb.html) art. 109: « La alícuota del IVA es del quince por ciento (15%) ». In force 2026: no later change of this figure found in the held texts (Ley 891 2014, Ley 987 2019); the later amending laws 1212 and 1279 listed by MHCP (hacienda.gob.ni/leyes) were not read for this article. Conditions: exemptions art. 127: modelled for food / medicines / books / newspapers by good class (approximation); zero rate on exports: not modelled.: "La al&iacute;cuota del IVA es del quince por ciento (15%)". Reviewed.b. -/
theorem anchor_NiGlobal_Consumption_vat_o6b_doc : True := trivial
-- provenance: statute (Ley 822 art. 109: 15 % = 1500 bp; embedded in 1,234,567: 1,234,567 x 15 / 115 = 161,030.48 -> 161,030)
theorem anchor_NiGlobal_Consumption_vat_o6b : NiGlobal.Consumption.vat.standard = 1500 := rfl
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard NiGlobal.Consumption.vat.embedded { good := .clothing, amount := 1234567 } == 161030

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ni_ley987_normaweb.html (sha256 323c9556fad526b1, offset 13663), in force: Ley 987 (reforms Ley 822, La Gaceta 41, 28.2.2019), Asamblea Nacional Normaweb (official, law/ni_ley987_normaweb.html): art. 53 num. 3 as reformed: « Del veinte por ciento (20%) sobre las restantes actividades » (non-residents); art. 87 num. 2: « Quince por ciento (15%), para residentes y no residentes » (dividends, interest, royalties). In force 2026: no later change of this figure found in the held texts (Ley 891 2014, Ley 987 2019); the later amending laws 1212 and 1279 listed by MHCP (hacienda.gob.ni/leyes) were not read for these articles. Conditions: reinsurance 1.5 %, insurance / transport / telecom 3 % (art. 53 num. 1-2): not modelled.: "Del veinte por ciento (20%) sobre las restantes actividades". Reviewed.b. -/
-- provenance: statute (Ley 987: art. 87 num. 2 15 % (dividend, interest, royalty); art. 53 num. 3 20 % (services))
theorem anchor_NiGlobal_Corporate_wht_o6b : NiGlobal.Corporate.wht.rules.map (·.rateBp) = [1500, 1500, 1500, 2000] := rfl

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ni_ley987_normaweb.html (sha256 323c9556fad526b1, offset 21275), in force: Ley 987 (reforms Ley 822, La Gaceta 41, 28.2.2019), Asamblea Nacional Normaweb (official, law/ni_ley987_normaweb.html): Ley 822 art. 87 num. 2 as reformed: « 2. Quince por ciento (15%), para residentes y no residentes » (ganancias de capital). In force 2026: no later change of this figure found in the held texts (Ley 891 2014, Ley 987 2019); the later amending laws 1212 and 1279 listed by MHCP (hacienda.gob.ni/leyes) were not read for this article. Conditions: gain = proceeds - updated cost - costs (art. 83): modelled; 1 % / 2 % / 3 % / 5 % / 7 % / 10 % of art. 87 num. 1 (real estate transfer bands): not modelled here.: "2. Quince por ciento (15%), para residentes y no residentes". Reviewed.b. -/
theorem anchor_NiGlobal_Capital_taxOf_o6b_doc : True := trivial
-- provenance: statute (art. 87 num. 2: gain 2,345,678 - 1,111,111 = 1,234,567 x 15 % = 185,185.05 -> 185,185)
#guard NiGlobal.Capital.taxOf { kind := .listedShares, proceeds := 2345678, cost := 1111111 } == 185185

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ni_ley987_normaweb.html (sha256 323c9556fad526b1, offset 21275), in force: Ley 987 (reforms Ley 822, La Gaceta 41, 28.2.2019), Asamblea Nacional Normaweb (official, law/ni_ley987_normaweb.html): art. 87 num. 2 (15 %) applied by the capital-gains family to each disposal. In force 2026: no later change of this figure found in the held texts (Ley 891 2014, Ley 987 2019); the later amending laws 1212 and 1279 listed by MHCP (hacienda.gob.ni/leyes) were not read for this article.: "2. Quince por ciento (15%), para residentes y no residentes". Reviewed.b. -/
theorem anchor_NiGlobal_Capital_cgF_o6b_doc : True := trivial
-- provenance: statute (art. 87 num. 2: listed-share disposal, gain 1,234,567 x 15 % = 185,185)
#guard ((NiGlobal.Capital.cgF.run [] (match Lean.Json.parse "{\"id\": \"h\", \"schema\": \"global/2.0\", \"year\": 2026, \"entity\": \"household\", \"household\": {\"adults\": [{\"wages\": 0}]}, \"disposals\": [{\"kind\": \"listedShares\", \"proceeds\": 2345678, \"cost\": 1111111}]}" with | .ok j => (match TaxKernel.Global.parseGlobal j with | .ok g => g | .error _ => default) | .error _ => default) []).map (·.due)) == [185185]

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ni_ley987_normaweb.html (sha256 323c9556fad526b1, offset 19763), in force: Ley 987 (reforms Ley 822, La Gaceta 41, 28.2.2019), Asamblea Nacional Normaweb (official, law/ni_ley987_normaweb.html): rentas de capital inmobiliario: deduction « única del veinte por ciento (20%) de la renta bruta » (art. 85 as reformed), and art. 87 num. 2 « Quince por ciento (15%) » for interest, dividends and the net rent. In force 2026: no later change of this figure found in the held texts (Ley 891 2014, Ley 987 2019); the later amending laws 1212 and 1279 listed by MHCP (hacienda.gob.ni/leyes) were not read for these articles. Conditions: residents: modelled; withholding as definitive payment (art. 89): modelled as the charge.: "nica del veinte por ciento (20%) de la renta bruta". Reviewed.b. -/
theorem anchor_NiGlobal_MF_charges_o6b_doc : True := trivial
-- provenance: statute (arts. 85, 87 num. 2: interest 1,234,567 x 15 % = 185,185.05 -> 185,185; dividends 7,654,321 x 15 % = 1,148,148.15 -> 1,148,148; rent 2,345,678 x 80 % = 1,876,542.4 -> 1,876,542, x 15 % = 281,481.3 -> 281,481)
#guard ((NiGlobal.MF.charges NiGlobal.MF.before.base [] (match Lean.Json.parse "{\"id\": \"h\", \"schema\": \"global/2.0\", \"year\": 2026, \"entity\": \"household\", \"household\": {\"adults\": [{\"wages\": 0}], \"interest\": 1234567, \"dividends\": 7654321, \"rentalIncome\": 2345678}}" with | .ok j => (match TaxKernel.Global.parseGlobal j with | .ok g => g | .error _ => default) | .error _ => default)).map (·.due)) == [185185, 1148148, 281481]
