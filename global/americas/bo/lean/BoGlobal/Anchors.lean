import BoGlobal.Consumption
import BoGlobal.Corporate
import BoGlobal.Property
import BoGlobal.Y2026.Pit.Basic

/-!
# BoGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/bo_ley843_to_sin_al2026-10-31_20261127.txt (sha256 50bb221841226ab4, offset 90938), in force: Ley N° 843 y decretos reglamentarios, texto ordenado y complementado actualizado al 31/10/2026, Servicio de Impuestos Nacionales (impuestos.gob.bo PDF, fetched 27.11.2026; copied by A25 from exchange/law/BO + ARCHIVE_INDEX; the SIN compilation, its preface refers to the Gaceta Oficial for legal reference), art. 15: IVA 13 % (1 000 -> 130): "ARTÍCULO 15.- La alícuota general única del impuesto será del 13% (trece por ciento)". Reviewed. -/
theorem anchor_BoGlobal_Consumption_ivaIn_a25 : BoGlobal.Consumption.ivaIn 1000 = 1000 * 13 / 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/bo_ley843_to_sin_al2026-10-31_20261127.txt (sha256 50bb221841226ab4, offset 90938), in force: Ley N° 843 y decretos reglamentarios, texto ordenado y complementado actualizado al 31/10/2026, Servicio de Impuestos Nacionales (impuestos.gob.bo PDF, fetched 27.11.2026; copied by A25 from exchange/law/BO + ARCHIVE_INDEX; the SIN compilation, its preface refers to the Gaceta Oficial for legal reference), art. 15: IVA 13 % included in the price, 13/87 of the net-of-tax part (8 700 -> 1 300): "ARTÍCULO 15.- La alícuota general única del impuesto será del 13% (trece por ciento)". Reviewed. -/
theorem anchor_BoGlobal_Consumption_ivaOnNet_a25 : BoGlobal.Consumption.ivaOnNet 8700 = 8700 * 13 / (100 - 13) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/bo_ley843_to_sin_al2026-10-31_20261127.txt (sha256 50bb221841226ab4, offset 163799), in force: Ley N° 843 y decretos reglamentarios, texto ordenado y complementado actualizado al 31/10/2026, Servicio de Impuestos Nacionales (impuestos.gob.bo PDF, fetched 27.11.2026; copied by A25 from exchange/law/BO + ARCHIVE_INDEX; the SIN compilation, its preface refers to the Gaceta Oficial for legal reference), art. 30: RC-IVA 13 %: "ARTÍCULO 30.- El impuesto correspondiente se determinará aplicando la alícuota del 13% (trece por ciento) sobre los ingresos determinados de acuerdo a los Capítulos IV y V de este Título". Reviewed. -/
theorem anchor_BoTax26_rcivaRate_a25 : BoTax26.rcivaRate = 13 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/bo_ley843_to_sin_al2026-10-31_20261127.txt (sha256 50bb221841226ab4, offset 243635), in force: Ley N° 843 y decretos reglamentarios, texto ordenado y complementado actualizado al 31/10/2026, Servicio de Impuestos Nacionales (impuestos.gob.bo PDF, fetched 27.11.2026; copied by A25 from exchange/law/BO + ARCHIVE_INDEX; the SIN compilation, its preface refers to the Gaceta Oficial for legal reference), art. 50: IUE 25 %: "ARTÍCULO 50.- Las utilidades netas imponibles que obtengan las empresas obligadas al pago del impuesto creado por este Título, quedan sujetas a la tasa del 25% (veinticinco por ciento)". Reviewed. -/
theorem anchor_BoGlobal_Corporate_regime_a25 : BoGlobal.Corporate.regime.sched = TaxKernel.Schedule.flat (25 * 100) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/bo_ley843_to_sin_al2026-10-31_20261127.txt (sha256 50bb221841226ab4, offset 243860), in force: Ley N° 843 y decretos reglamentarios, texto ordenado y complementado actualizado al 31/10/2026, Servicio de Impuestos Nacionales (impuestos.gob.bo PDF, fetched 27.11.2026; copied by A25 from exchange/law/BO + ARCHIVE_INDEX; the SIN compilation, its preface refers to the Gaceta Oficial for legal reference), art. 51: presumed net 50 % of the payment, withheld at 25 %: 12.5 % of every payment to beneficiaries abroad: "ARTÍCULO 51.- Cuando se paguen rentas de fuente boliviana a beneficiarios del exterior, se presumirá, sin admitir prueba en contrario, que la utilidad neta gravada será equivalente al 50% (cincuenta por ciento) del monto total pagado o remesado. Quienes paguen o remesen dichos conceptos a beneficiarios del exterior, deberán retener con carácter de pago único y definitivo, la tasa del 25% (veintici". Reviewed. -/
theorem anchor_BoGlobal_Corporate_wht_a25 : BoGlobal.Corporate.wht.rules.all (fun r => r.rateBp == 50 * 25) = true := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/bo_ley843_to_sin_al2026-10-31_20261127.txt (sha256 50bb221841226ab4, offset 840373), in force: in force 2026: SIN Texto Ordenado Ley 843 and complementary laws, updated to 31/10/2026 (impuestos.gob.bo, held in law/). Ley 1357 art. 5 (fortune "mayor a los Bs30.000.000"), art. 9 scale: 1,4 % less 150.000; 1,9 % less 350.000; 2,4 % less 600.000. Check: assets 45,678,901 less debt 1,000,000 = 44,678,901 -> 1.9 % = 848,899.12 -> 848,899 - 350,000 = 498,899. Not modelled: art. 10 credits (municipal property tax), art. 8 valuation regulation: "De 40.000.001.- a 50.000.000.- 1,9% 350.000.-". Reviewed. -/
theorem anchor_O2_BoGlobal_Property_igf_doc : True := trivial
-- provenance: statute (Ley 1357 arts. 5, 9; arithmetic in in_force)
#guard BoGlobal.Property.igf [{ kind := .deposits, value := 45678901, debt := 1000000 }] == 498899

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/bo_ley843_to_sin_al2026-10-31_20261127.txt (sha256 50bb221841226ab4, offset 252075), in force: in force 2026: SIN Texto Ordenado Ley 843 and complementary laws, updated to 31/10/2026 (impuestos.gob.bo, held in law/). Ley 843 art. 51 ter (text as amended by Ley 921 / Ley 1356 add. 8): ASFI entities whose return on equity exceeds 6 % pay an additional 25 % on net taxable profit. Checks (ASFI intermediation, profit 1,234,567): equity 10,000,000 (12.3 %) -> 25 % = 308,641.75 -> 308,641; equity 20,576,117 (6 % = 1,234,567.02, not exceeded) -> 0. Not modelled: APS insurers (left uncomputed), tax-base adjustments: "exceda el seis por ciento (6%), las utilidades netas imponibles de estas entidades estarán gravadas con una Alícuota Adicional al Impuesto sobre las Utilidades de las Empresas del veinticinco por ciento (25%)". Reviewed. -/
theorem anchor_O2_BoGlobal_Corporate_financialF_doc : True := trivial
-- provenance: statute (Ley 843 art. 51 ter, 6 % threshold, 25 %)
#guard ((BoGlobal.Corporate.financialF.run [] (match Lean.Json.parse "{\"id\": \"c\", \"schema\": \"global/2.0\", \"year\": 2026, \"entity\": \"company\", \"company\": {\"profit\": 1234567, \"equity\": 10000000, \"flags\": [\"asfiIntermediation\"]}}" with | .ok j => (match TaxKernel.Global.parseGlobal j with | .ok g => g | .error _ => default) | .error _ => default) []).map (·.due)) == [308641] && ((BoGlobal.Corporate.financialF.run [] (match Lean.Json.parse "{\"id\": \"c\", \"schema\": \"global/2.0\", \"year\": 2026, \"entity\": \"company\", \"company\": {\"profit\": 1234567, \"equity\": 20576117, \"flags\": [\"asfiIntermediation\"]}}" with | .ok j => (match TaxKernel.Global.parseGlobal j with | .ok g => g | .error _ => default) | .error _ => default) []).map (·.due)) == [0]
