import PeGlobal.Consumption
import PeGlobal.Corporate
import PeGlobal.Flows
import PeGlobal.HouseholdConcepts
import PeGlobal.Property
import PeGlobal.SharedWiring
import PeGlobal.Social
import PeGlobal.Transfers
import PeGlobal.Y2026.Pit.Basic
import PeGlobal.Y2026.Property
import PeGlobal.Y2026.Transfers

/-!
# PeGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sunat_uit_20261211.txt (sha256 cd8dd4e91507e1ac, offset 216), in force: UIT 2026 = S/ 5,500 under D.S. N° 301-2025-EF, as listed by SUNAT (official tax administration page Valores de la UIT, fetched 11.12.2026): "| 2026 | 5,500 | D.S. N° 301-2025-EF". Reviewed. -/
theorem anchor_PeGlobal_Y2026_Transfers_uit26 : PeGlobal.Y2026.Transfers.uit26 = 5500 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sunat_uit_20261211.txt (sha256 cd8dd4e91507e1ac, offset 216), in force: UIT 2026 S/ 5,500 (D.S. 301-2025-EF) and 2025 S/ 5,350 (D.S. 260-2024-EF), SUNAT Valores de la UIT: "| 2026 | 5,500 | D.S. N° 301-2025-EF | | 2025 | 5,350 | D.S. N° 260-2024-EF". Reviewed. -/
theorem anchor_PeGlobal_SharedWiring_uitOf : PeGlobal.SharedWiring.uitOf 2026 = 5500 ∧ PeGlobal.SharedWiring.uitOf 2025 = 5350 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lir_capvii.txt (sha256 f341a5dd99eab7fa, offset 11963), in force: TUO de la Ley del Impuesto a la Renta (D.S. 179-2004-EF) art. 55 first paragraph as amended by D.Leg. 1261 (from 1.1.2017), SUNAT consolidated chapter VII: "se determinará aplicando la tasa de veintinueve coma cincuenta por ciento (29,50%) sobre su renta neta.". Reviewed. -/
theorem anchor_PeGlobal_Corporate_regime : PeGlobal.Corporate.regime.sched = TaxKernel.Schedule.flat 2950 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/isc_apendiceIV-a.txt (sha256 cade0951cf0350c9, offset 8900), in force: TUO de la Ley del IGV e ISC, Nuevo Apéndice IV literal A (SUNAT text updated to 13.9.2024; no later change to these tiers saved): 12 % for drinks with no more than 0,5 g of sugar per 100 ml (DS 181-2019-EF): "PRODUCTOS AFECTOS A LA TASA DEL 12% (Incluidos por el artículo 1° del Decreto Supremo N° 181-2019-EF, publicado el 15.6.2019 vigente desde el 16.6.2019) PARTIDAS PRODUCTOS ARANCELARIAS 2202.10.00.00 Agua, incluida el agua mineral y la gaseada, con adición de azúcar u otro edulcorante o aromatizada, excepto con un contenido de azúcares totales superior a 0,5 g/100 ml.". Reviewed. -/
theorem anchor_PeGlobal_Consumption_drink12 : PeGlobal.Consumption.drink12.adValoremBp = 12 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/isc_apendiceIV-a.txt (sha256 cade0951cf0350c9, offset 9963), in force: TUO de la Ley del IGV e ISC, Nuevo Apéndice IV literal A (SUNAT text updated to 13.9.2024; no later change to these tiers saved): 17 % for more than 0,5 g and less than 5 g of sugar per 100 ml (DS 266-2021-EF, from 1.10.2021): "PRODUCTOS AFECTOS A LA TASA DEL 17% (De acuerdo con lo establecido por el artículo 1° del Decreto Supremo N° 266-2021-EF publicado el 30.9.2021 vigente desde el 1.10.2021) PARTIDAS PRODUCTOS ARANCELARIAS 2202.10.00.00 Agua, incluida el agua mineral y la gaseada, con adición de azúcar u otro edulcorante o aromatizada, con un contenido de azúcares totales superior a 0,5 g/100 ml pero inferior a 5 g/". Reviewed. -/
theorem anchor_PeGlobal_Consumption_drink17 : PeGlobal.Consumption.drink17.adValoremBp = 17 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/isc_apendiceIV-a.txt (sha256 cade0951cf0350c9, offset 19128), in force: TUO de la Ley del IGV e ISC, Nuevo Apéndice IV literal A (SUNAT text updated to 13.9.2024; no later change to these tiers saved): 25 % for 5 g or more of sugar per 100 ml (DS 266-2021-EF, from 1.10.2021): "PRODUCTOS AFECTOS A LA TASA DEL 25% (De acuerdo con la modificación dispuesta por el artículo 1 del D.S. N.° 266-2021-EF publicado el 30.9.2021, vigente desde el 1.10.2021). PARTIDAS PRODUCTOS ARANCELARIAS 2202.10.00.00 Agua, incluida el agua mineral y la gaseada, con adición de azúcar u otro edulcorante o aromatizada, con contenido de azúcares totales igual o superior a 5g/100ml.". Reviewed. -/
theorem anchor_PeGlobal_Consumption_drink25 : PeGlobal.Consumption.drink25.adValoremBp = 25 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/isc_apendiceIV-a.txt (sha256 cade0951cf0350c9, offset 30908), in force: TUO de la Ley del IGV e ISC, Nuevo Apéndice IV literal A (SUNAT text updated to 13.9.2024; no later change to these tiers saved): 50 % for cigars, cigarillos and other manufactured tobacco: "PRODUCTOS AFECTOS A LA TASA DEL 50% PARTIDAS PRODUCTOS ARANCELARIAS 2402.10.00.00 Cigarros y cigarritos que contengan tabaco.". Reviewed. -/
theorem anchor_PeGlobal_Consumption_otherTobacco : PeGlobal.Consumption.otherTobacco.adValoremBp = 50 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/elperuano_ds301-2025-ef.txt (sha256 47937ebcf787d048, offset 888), in force: D.S. N° 301-2025-EF art. 1 (El Peruano, saved earlier, not compared): UIT 2026 = S/ 5 500: "Artículo 1.- Aprobación de la UIT para el año 2026 Durante el año 2026, el valor de la Unidad Impositiva Tributaria (UIT) como índice de referencia en normas tributarias será de S/ 5 500,00". Reviewed. -/
theorem anchor_PeTax26_uit_a21 : PeTax26.uit = 5500 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lir_capvii.txt (sha256 f341a5dd99eab7fa, offset 3666), in force: TUO Ley del Impuesto a la Renta, Capítulo VII (SUNAT official consolidated text, law/lir_capvii.txt, saved earlier, not compared): art. 53 (Ley 30296, from 1.1.2015): 8 % to 5 UIT, 14 % to 20, 17 % to 35, 20 % to 45, 30 % above: "A partir del ejercicio gravable 2015: Suma de la Renta Neta de Trabajo y de la Tasa Renta de Fuente Extranjera Hasta 5 UIT 8% Más de 5 UIT hasta 20 UIT 14% Más de 20 UIT hasta 35 UIT 17% Más de 35 UIT hasta 45 UIT 20% Más de 45 UIT 30%". Reviewed. -/
theorem anchor_PeTax26_art53Units_a21 : PeTax26.art53Units = [(0, 8 * 100), (5, 14 * 100), (20, 17 * 100), (35, 20 * 100), (45, 30 * 100)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lir_capvii.txt (sha256 f341a5dd99eab7fa, offset 81), in force: TUO Ley del Impuesto a la Renta, Capítulo VII (SUNAT official consolidated text, law/lir_capvii.txt, saved earlier, not compared): art. 52-A first paragraph: 6,25 % on net capital income: "Artículo 52°-A.- El impuesto a cargo de personas naturales, sucesiones indivisas y sociedades conyugales que optaron por tributar como tales, domiciliadas en el país, se determina aplicando la tasa de seis coma veinticinco por ciento (6,25%) sobre sus rentas netas del capital.". Reviewed. -/
theorem anchor_PeTax26_capitalRate_a21 : PeTax26.capitalRate = 625 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lir_capvii.txt (sha256 f341a5dd99eab7fa, offset 1508), in force: TUO Ley del Impuesto a la Renta, Capítulo VII (SUNAT official consolidated text, law/lir_capvii.txt, saved earlier, not compared): art. 52-A last paragraph (D.Leg. 1261, from 1.1.2017): dividends 5 %: "Lo previsto en los párrafos precedentes no se aplica a los dividendos y cualquier otra forma de distribución de utilidades a que se refiere el inciso i) del artículo 24° de esta ley, los cuales están gravados con la tasa de cinco por ciento (5%).". Reviewed. -/
theorem anchor_PeTax26_dividendRate_a21 : PeTax26.dividendRate = 5 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/pe_ltm_tuo_ds156-2004-ef_art013_gl_20261212.md (sha256 f61a7f801bf7dec7, offset 0), in force: TUO de la Ley de Tributación Municipal (D.S. 156-2004-EF), Global law peru-law@c2b6a89 (El Peruano; latest version in force 2026-07-05; Ley 32701 of 2026 amends only art. 19, from 2027), saved by A26 + ARCHIVE_INDEX, art. 13: 0,2 % to 15 UIT, 0,6 % to 60 UIT, 1,0 % above; UIT 2026 S/ 5 500 (D.S. 301-2025-EF art. 1, law/elperuano_ds301-2025-ef.txt; uit26 already anchored): "Artículo 13.- El impuesto se calcula aplicando a la base imponible la escala progresiva acumulativa siguiente: Tramo de autoavalúo Alícuota Hasta 15 UIT 0.2% Más de 15 UIT y hasta 60 UIT 0.6% Más de 60 UIT 1.0%". Reviewed. -/
theorem anchor_PeGlobal_Y2026_Transfers_predialSched26_a26 : PeGlobal.Y2026.Transfers.predialSched26 = TaxKernel.Schedule.ofList [(0, 20), (15 * 5500, 60), (60 * 5500, 100)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/pe_ltm_tuo_ds156-2004-ef_art025_gl_20261212.md (sha256 c38dcc54c4172cae, offset 0), in force: TUO de la Ley de Tributación Municipal (D.S. 156-2004-EF), Global law peru-law@c2b6a89 (El Peruano; latest version in force 2026-07-05; Ley 32701 of 2026 amends only art. 19, from 2027), saved by A26 + ARCHIVE_INDEX, art. 25: 3 % above the first 10 UIT; UIT 2026 S/ 5 500 (D.S. 301-2025-EF art. 1, law/elperuano_ds301-2025-ef.txt; uit26 already anchored): 1 000 000 -> 3 % x 945 000 = 28 350; 55 000 -> nil: "Artículo 25.- La tasa del impuesto es de 3%, siendo de cargo exclusivo del comprador, sin admitir pacto en contrario. No está afecto al Impuesto de Alcabala, el tramo comprendido por las primeras 10 UIT del valor del inmueble". Reviewed. -/
theorem anchor_PeGlobal_Y2026_Transfers_alcabala26_a26 : PeGlobal.Y2026.Transfers.alcabala26 1000000 = 28350 ∧ PeGlobal.Y2026.Transfers.alcabala26 55000 = 0 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/pe_ltm_tuo_ds156-2004-ef_art033_gl_20261212.md (sha256 352ed131b0abed74, offset 0), in force: TUO de la Ley de Tributación Municipal (D.S. 156-2004-EF), Global law peru-law@c2b6a89 (El Peruano; latest version in force 2026-07-05; Ley 32701 of 2026 amends only art. 19, from 2027), saved by A26 + ARCHIVE_INDEX, art. 33 1 % of the value and art. 30 vehicles no older than three years (2026: first registered 2023-2025); the minimum of art. 33 (1,5 % of the UIT = S/ 82,50) is held as minAmount 82 in whole soles (model unit), not part of this anchor: "Artículo 33.- La tasa del impuesto es de 1%, aplicable sobre el valor del vehículo.". Reviewed. -/
theorem anchor_PeGlobal_Y2026_Property_vehicular26_a26 : PeGlobal.Y2026.Property.vehicular26.parts.map (fun p => (p.2.steps, p.2.den)) = [([(0, 100)], 10000)] ∧ PeGlobal.Y2026.Property.vehicular26.regFrom = 2023 ∧ PeGlobal.Y2026.Property.vehicular26.regTo = 2025 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/pe_ley26504_disp_transitorias_gl_20261212.md (sha256 d210f4fb9247e462, offset 620), in force: Ley 26504, Segunda Disposición Transitoria (original 1995 text, Congreso archive, Global law peru-law@c2b6a89; saved by A26): SNP contributions not below 13 % from 1.1.1997: "Segunda.- A partir del 1 de enero de 1997 las aportaciones al Sistema Nacional de Pensiones a que se refiere el Decreto Ley No. 19990 no serán menores a 13% de la remuneración asegurable.". Reviewed. -/
theorem anchor_PeTax26_snpRate_a26 : PeTax26.snpRate = 13 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sunat_itf_ds150-2007-ef.txt (sha256 cfc4c2dce7e2dd16, offset 37131), in force: TUO ITF D.S. 150-2007-EF art. 10 (sust. Ley 29667, vig. 1.4.2011), SUNAT text updated 3.3.2022; in force 2026; 0,005 % = 5/100000 on credits and debits; Apéndice exemptions not modelled (note in model): "La alícuota del Impuesto a las Transacciones Financieras (ITF) es cero coma cero cero cinco por ciento (0,005%)". Reviewed. -/
theorem anchor_O2_PeGlobal_Flows_levies : PeGlobal.Flows.levies.map (fun l => (l.rateNum, l.rateDen)) = [(5, 100000), (5, 100000)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sunat_nrus_tuo.txt (sha256 693fb900a224ffc9, offset 7622), in force: TUO NRUS D.Leg. 937 art. 3.1 a) (mod. D.Leg. 1270, vig. 1.1.2017), SUNAT text updated 18.2.2022; in force 2026; boundary 96 000 in, 96 001 out. Monthly 8 000 test and purchases limit not modelled: "el monto de sus ingresos brutos supere los S/ 96,000.00 (noventa y seis mil y 00/100 Soles)". Reviewed. -/
theorem anchor_O2_PeGlobal_HouseholdConcepts_peNrus : PeGlobal.HouseholdConcepts.peNrus (Lean.Json.mkObj [("simplifiedRegime", Lean.Json.bool true), ("businessRevenue", Lean.toJson (96000:Int))]) = true ∧ PeGlobal.HouseholdConcepts.peNrus (Lean.Json.mkObj [("simplifiedRegime", Lean.Json.bool true), ("businessRevenue", Lean.toJson (96001:Int))]) = false := by decide +kernel

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sunat_nrus_tuo.txt (sha256 693fb900a224ffc9, offset 7622), in force: TUO NRUS D.Leg. 937 art. 3.1 a) (mod. D.Leg. 1270, vig. 1.1.2017), SUNAT text updated 18.2.2022; in force 2026; prior-months revenue capped at the 96 000 limit: input 123 457 -> 96 000: "el monto de sus ingresos brutos supere los S/ 96,000.00 (noventa y seis mil y 00/100 Soles)". Reviewed. -/
theorem anchor_O2_PeGlobal_HouseholdConcepts_peNrusPriorRev : PeGlobal.HouseholdConcepts.peNrusPriorRev (Lean.Json.mkObj [("simplifiedRegime", Lean.Json.bool true), ("businessRevenue", Lean.toJson (200000:Int)), ("peNrusPriorRevenue", Lean.toJson (123457:Int)), ("peNrusPriorMonths", Lean.toJson (3:Int))]) = 96000 := by decide +kernel

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lir_capxv.txt (sha256 92bca2fe198692c0, offset 1249), in force: TUO LIR art. 118 a)(i),(iv) and 120 a) (Régimen Especial), SUNAT chapter XV; in force 2026. Not modelled: art. 118 a)(ii)-(iii) asset/purchase limits, 118 b) excluded activities; boundary 525 000 in, 525 001 out: "el monto de sus ingresos netos superen los S/. 525,000.00 (Quinientos Veinticinco Mil y 00/100 Nuevos soles)". Reviewed. -/
theorem anchor_O2_PeGlobal_HouseholdConcepts_peRer : PeGlobal.HouseholdConcepts.peRer (Lean.Json.mkObj [("simplifiedRegime", Lean.Json.bool true), ("businessRevenue", Lean.toJson (525000:Int))]) = true ∧ PeGlobal.HouseholdConcepts.peRer (Lean.Json.mkObj [("simplifiedRegime", Lean.Json.bool true), ("businessRevenue", Lean.toJson (525001:Int))]) = false := by decide +kernel

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lir_capxv.txt (sha256 92bca2fe198692c0, offset 1249), in force: TUO LIR art. 118 a)(i),(iv) and 120 a) (Régimen Especial), SUNAT chapter XV; in force 2026. Not modelled: art. 118 a)(ii)-(iii) asset/purchase limits, 118 b) excluded activities; prior-months revenue capped at 525 000: input 612 345 -> 525 000: "el monto de sus ingresos netos superen los S/. 525,000.00 (Quinientos Veinticinco Mil y 00/100 Nuevos soles)". Reviewed. -/
theorem anchor_O2_PeGlobal_HouseholdConcepts_peRerPriorRev : PeGlobal.HouseholdConcepts.peRerPriorRev (Lean.Json.mkObj [("simplifiedRegime", Lean.Json.bool true), ("businessRevenue", Lean.toJson (900000:Int)), ("peRerPriorRevenue", Lean.toJson (612345:Int))]) = 525000 := by decide +kernel

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lir_capxv.txt (sha256 92bca2fe198692c0, offset 2686), in force: TUO LIR art. 118 a)(i),(iv) and 120 a) (Régimen Especial), SUNAT chapter XV; in force 2026. Not modelled: art. 118 a)(ii)-(iii) asset/purchase limits, 118 b) excluded activities (also «el monto de sus ingresos netos superen los S/. 525,000.00 (Quinientos Veinticinco Mil y 00/100 Nuevos soles)»); turnover 525 000 / 10 employees in; 525 001 out; 11 employees out: "personal afectado a la actividad mayor a 10 (diez) personas". Reviewed. -/
theorem anchor_O2_PeGlobal_Corporate_rerApplies_doc : True := trivial
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard PeGlobal.Corporate.rerApplies ({ (default : TaxKernel.Global.CanonGlobal) with entity := .company, company := { (default : TaxKernel.Global.CanonGlobal).company with flags := ["peRER"], turnover := 525000, employees := 10 } }) && !PeGlobal.Corporate.rerApplies ({ (default : TaxKernel.Global.CanonGlobal) with entity := .company, company := { (default : TaxKernel.Global.CanonGlobal).company with flags := ["peRER"], turnover := 525001, employees := 10 } }) && !PeGlobal.Corporate.rerApplies ({ (default : TaxKernel.Global.CanonGlobal) with entity := .company, company := { (default : TaxKernel.Global.CanonGlobal).company with flags := ["peRER"], turnover := 525000, employees := 11 } })

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lir_capxv.txt (sha256 92bca2fe198692c0, offset 11101), in force: TUO LIR art. 118 a)(i),(iv) and 120 a) (Régimen Especial), SUNAT chapter XV; in force 2026. Not modelled: art. 118 a)(ii)-(iii) asset/purchase limits, 118 b) excluded activities; 1.5 % x 524 999 = 7 874.985 -> 7 874 (down): "pagarán una cuota ascendente a 1.5% (uno punto cinco por ciento) de sus ingresos netos mensuales". Reviewed. -/
theorem anchor_O2_PeGlobal_Corporate_rerCharge : (PeGlobal.Corporate.rerCharge ({ (default : TaxKernel.Global.CanonGlobal) with entity := .company, company := { (default : TaxKernel.Global.CanonGlobal).company with flags := ["peRER"], turnover := 524999, employees := 3 } })).gross = 7874 := by decide +kernel

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lir_capxv.txt (sha256 92bca2fe198692c0, offset 11101), in force: TUO LIR art. 118 a)(i),(iv) and 120 a) (Régimen Especial), SUNAT chapter XV; in force 2026. Not modelled: art. 118 a)(ii)-(iii) asset/purchase limits, 118 b) excluded activities; art. 122 prior months at 1.5 %: 1 234 567 x 0.015 = 18 518.505 -> 18 518: "pagarán una cuota ascendente a 1.5% (uno punto cinco por ciento) de sus ingresos netos mensuales". Reviewed. -/
theorem anchor_O2_PeGlobal_Corporate_rerPriorCharge : (PeGlobal.Corporate.rerPriorCharge 1234567).gross = 18518 := by decide +kernel

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lir_capxv.txt (sha256 92bca2fe198692c0, offset 1249), in force: TUO LIR art. 118 a)(i),(iv) and 120 a) (Régimen Especial), SUNAT chapter XV; in force 2026. Not modelled: art. 118 a)(ii)-(iii) asset/purchase limits, 118 b) excluded activities; art. 122: revenue of months before the threshold was crossed, capped at 525 000: input 612 345 -> 525 000 (turnover 900 000, 5 employees): "el monto de sus ingresos netos superen los S/. 525,000.00 (Quinientos Veinticinco Mil y 00/100 Nuevos soles)". Reviewed. -/
theorem anchor_O2_PeGlobal_Corporate_rerPriorRevenue_doc : True := trivial
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard PeGlobal.Corporate.rerPriorRevenue { (default : TaxKernel.Global.CanonGlobal) with entity := .company, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("peRerPriorRevenue", Lean.toJson (612345:Int))])], company := { (default : TaxKernel.Global.CanonGlobal).company with flags := ["peRER"], turnover := 900000, employees := 5 } } == 525000

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ley26790.ocr.txt (sha256 a8c91be04455f117, offset 4513), in force: Ley 26790 art. 6 a), 9 % employer; in force 2026; 1 234 567 x 9 % = 111 111.03 -> 111 111: "equivale al 9% de la remune- racién o ingreso. Es de cargo de la entidad empleadora". Reviewed. -/
theorem anchor_O2_PeGlobal_Social_essalud : PeGlobal.Social.essalud 1234567 = 111111 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/pe_ltm_tuo_ds156-2004-ef_art013_gl_20261212.md (sha256 f61a7f801bf7dec7, offset 140), in force: TUO LTM art. 13 (D.S. 156-2004-EF); 2025 key with UIT 5 350: 15 UIT = 80 250, 60 UIT = 321 000; rates 0.2/0.6/1.0 % = 20/60/100 bp; 2026 key predialSched26 uses UIT 5 500: "Hasta 15 UIT 0.2% Más de 15 UIT y hasta 60 UIT 0.6% Más de 60 UIT 1.0%". Reviewed. -/
theorem anchor_O2_PeGlobal_Transfers_predialSched : PeGlobal.Transfers.predialSched = TaxKernel.Schedule.ofList [(0, 20), (80250, 60), (321000, 100)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/pe_ltm_tuo_ds156-2004-ef_art025_gl_20261212.md (sha256 c38dcc54c4172cae, offset 14), in force: TUO LTM art. 25; 2025 key UIT 5 350: 3 % x (1 000 000 - 53 500) = 28 395: "La tasa del impuesto es de 3%, siendo de cargo exclusivo del comprador, sin admitir pacto en contrario. No está afecto al Impuesto de Alcabala, el tramo comprendido por las primeras 10 UIT". Reviewed. -/
theorem anchor_O2_PeGlobal_Transfers_alcabala : PeGlobal.Transfers.alcabala 1000000 = 28395 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/pe_ltm_tuo_ds156-2004-ef_art033_gl_20261212.md (sha256 352ed131b0abed74, offset 14), in force: TUO LTM art. 33; 2025 key: 1 % = 100 bp, minimum 1.5 % x UIT 5 350 = 80.25 -> 80 (2026 key vehicular26: 82 = 1.5 % x 5 500 = 82.5): "La tasa del impuesto es de 1%, aplicable sobre el valor del vehículo. En ningún caso, el monto a pagar será inferior al 1.5% de la UIT vigente al 1 de enero del año". Reviewed. -/
theorem anchor_O2_PeGlobal_Property_vehicular : (PeGlobal.Property.vehicular.parts.map (fun p => p.2.steps), PeGlobal.Property.vehicular.minAmount) = ([[(0, 100)]], 80) := by decide
