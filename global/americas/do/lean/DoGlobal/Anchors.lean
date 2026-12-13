import DoGlobal.Capital
import DoGlobal.Consumption
import DoGlobal.Corporate
import DoGlobal.CxeConcepts
import DoGlobal.F2Gifts14
import DoGlobal.Social
import DoGlobal.Y2026.Social

/-!
# DoGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tss_reso01-2025_wb20250404.txt (sha256 5e3dc0586578b187, offset 9478), in force: TSS Resolución 01-2025 (11.3.2025), Tercero: monthly caps from 1.4.2025 and from 1.2.2026 (an archived copy of the TSS PDF); 2026 = January at the 2025 cap + 11 months at the 2026 cap, whole pesos down: SVDS 433 496 / 464 460: "TERCERO: SE FIJA el tope de salario cotizable del Régimen Contributivo del Sistema de Seguridad Social (SDSS), para el Seguro de Vejez, Discapacidad y Sobrevivencia, el Seguro Familiar de Salud, y el Seguro de Riesgos Laborales, como sigue: Con efectividad al Con efectividad al 01 Régimen Contributivo 01 de abril 2025 de febrero 2026 Seguro de Riesgos Laboral RD$86,699.20 RD$92,892.00 Seguro Famil". Reviewed. -/
theorem anchor_DoGlobal_Y2026_Social_topeSvds26 : DoGlobal.Y2026.Social.topeSvds26 = 433496 + 11 * 464460 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tss_reso01-2025_wb20250404.txt (sha256 5e3dc0586578b187, offset 9478), in force: TSS Resolución 01-2025 (11.3.2025), Tercero: monthly caps from 1.4.2025 and from 1.2.2026 (an archived copy of the TSS PDF); 2026 = January at the 2025 cap + 11 months at the 2026 cap, whole pesos down: SFS 216 748 / 232 230: "TERCERO: SE FIJA el tope de salario cotizable del Régimen Contributivo del Sistema de Seguridad Social (SDSS), para el Seguro de Vejez, Discapacidad y Sobrevivencia, el Seguro Familiar de Salud, y el Seguro de Riesgos Laborales, como sigue: Con efectividad al Con efectividad al 01 Régimen Contributivo 01 de abril 2025 de febrero 2026 Seguro de Riesgos Laboral RD$86,699.20 RD$92,892.00 Seguro Famil". Reviewed. -/
theorem anchor_DoGlobal_Y2026_Social_topeSfs26 : DoGlobal.Y2026.Social.topeSfs26 = 216748 + 11 * 232230 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tss_reso01-2025_wb20250404.txt (sha256 5e3dc0586578b187, offset 9478), in force: TSS Resolución 01-2025 (11.3.2025), Tercero: monthly caps from 1.4.2025 and from 1.2.2026 (an archived copy of the TSS PDF); 2026 = January at the 2025 cap + 11 months at the 2026 cap, whole pesos down: SRL 86 699,20 / 92 892: "TERCERO: SE FIJA el tope de salario cotizable del Régimen Contributivo del Sistema de Seguridad Social (SDSS), para el Seguro de Vejez, Discapacidad y Sobrevivencia, el Seguro Familiar de Salud, y el Seguro de Riesgos Laborales, como sigue: Con efectividad al Con efectividad al 01 Régimen Contributivo 01 de abril 2025 de febrero 2026 Seguro de Riesgos Laboral RD$86,699.20 RD$92,892.00". Reviewed. -/
theorem anchor_DoGlobal_Y2026_Social_topeSrl26 : DoGlobal.Y2026.Social.topeSrl26 = (8669920 + 11 * 9289200) / 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ct_titulo2_wb20250404.txt (sha256 98a2cb724f59b2e3, offset 66433), in force: Código Tributario Título II, DGII consolidated text (an archived copy 2025-04-04); in force 2025; 2026 unchanged for this provision (Ley 30-26 changes to arts. 297/305-1 are separate defs) (art. 299 m)): "m) El beneficio obtenido hasta la suma de RD$500,000.00 en la enajenación de la casa habitación". Reviewed. -/
theorem anchor_DoGlobal_Capital_doCg_o8 : DoGlobal.Capital.doCg.gainRule.mainHomeCap = 500000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ct_titulo4_isc.txt (sha256 8e4f4406fc4f80ff, offset 19550), in force: Código Tributario Título IV, DGII consolidated text; in force 2025 and 2026; art. 375 Párrafo I 2017 column RD$595.4 per litre of absolute alcohol, Párrafo II 10 %, Párrafo VII 2015 column RD$50.0 per pack of 20 (= 2.5 per stick), Párrafo VIII 20 %; limit: the quarterly inflation indexation (Párrafos III and IX) is not applied, so the anchored figures are the printed statutory amounts, not the DGII-published 2026 indexed amounts: "Cerveza de Malta (excepto extracto de malta) 489.6 514.1 540.0 567.0 595.4". Reviewed. -/
theorem anchor_DoGlobal_Consumption_lines_o8 : DoGlobal.Consumption.lines.map (fun l => (l.num, l.den, l.advBp)) = [(5954, 10, 1000), (5954, 10, 1000), (5954, 10, 1000), (25, 10, 2000)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ct_titulo4_isc.txt (sha256 8e4f4406fc4f80ff, offset 31368), in force: Código Tributario Título IV, DGII consolidated text; in force 2025 and 2026; art. 383 (Ley 495-06 art. 28) insurance 16 %; art. 381 (Ley 253-12) telecom "Tasa 10%": "Se establece un impuesto de dieciséis por ciento (16%) a los servicios de seguro en general.". Reviewed. -/
theorem anchor_DoGlobal_Consumption_svcLines_o8 : DoGlobal.Consumption.svcLines.map (fun l => l.2.2.1) = [1000, 1600] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ct_titulo2_wb20250404.txt (sha256 98a2cb724f59b2e3, offset 62931), in force: Código Tributario (Ley 11-92) art. 297 Párrafo II as modified by Ley 253-12 (27 % from fiscal year 2015): "Párrafo II. A partir del ejercicio fiscal del año 2014 se reducirá la tasa prevista en la parte capital del presente artículo en la forma siguiente: i) Ejercicio fiscal 2014: 28%; ii) A partir del ejercicio fiscal 2015: 27%.". Reviewed. -/
theorem anchor_DoGlobal_Corporate_regime : DoGlobal.Corporate.regime.sched = TaxKernel.Schedule.flat (27 * 100) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ct_titulo2_wb20250404.txt (sha256 98a2cb724f59b2e3, offset 75108), in force: Código Tributario Título II, DGII consolidated text (an archived copy 2025-04-04); in force 2025; 2026 unchanged for this provision (Ley 30-26 changes to arts. 297/305-1 are separate defs); art. 306 interest 10 %, art. 305 other payments abroad at the art. 297 rate (27 %, art. 297 Párrafo II ii), art. 308 dividends 10 %: "Administración, con carácter de pago único y definitivo el impuesto de diez por ciento (10%) de esos intereses.". Reviewed. -/
theorem anchor_DoGlobal_Corporate_wht_o8 : DoGlobal.Corporate.wht.rules.map (·.rateBp) = [1000, 2700, 2700, 1000] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ct_titulo2_wb20250404.txt (sha256 98a2cb724f59b2e3, offset 42962), in force: Código Tributario Título II, DGII consolidated text (an archived copy 2025-04-04); in force 2025; 2026 unchanged for this provision (Ley 30-26 changes to arts. 297/305-1 are separate defs) (art. 287 i)); key year 2026: "hasta un cinco por ciento (5%) de la renta neta imponible del ejercicio, después de efectuada la compensación de las pérdidas". Reviewed. -/
theorem anchor_DoGlobal_CxeConcepts_params26_o8 : (DoGlobal.CxeConcepts.params26.don.map (·.capProfitBp)) = some 500 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/do_ley288-04_art016_drlaw_8a6564fd.md (sha256 fc464320dd37ea07, offset 210), in force: Ley 2569 art. 6 as replaced by Ley 288-04 art. 16 (lexifina/dominican-republic-law @8a6564fd); donations: Ley 2569 art. 15 as replaced by Ley 253-12 art. 41 (law/do_ley253-12_art041_drlaw_8a6564fd.md: "equivalente a la tasa del impuesto sobre la renta de personas jurídicas que se encuentre vigente al momento de la donación" = 27 %, CT art. 297 Párrafo II ii)); limit: a Ley 30-26 change to the art. 297 rate for large companies is not read for donations: "La tasa de este impuesto será de un 3% de la masa sucesoral". Reviewed. -/
theorem anchor_DoGlobal_F2Gifts14_classes26_o8 : DoGlobal.F2Gifts14.classes26.map (fun c => c.rate.map (fun r => (r.bands.map (·.rateNum), r.rateDen))) = [some ([3], 100), some ([27], 100), none] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/do_ley87-01_actualizada_2020-07_20261127.txt (sha256 49e0c66809c7b6c5, offset 180297), in force: Ley 87-01 y modificaciones, actualizada julio 2020 (sb.gob.do PDF); no later amendment of arts. 56/140 held; applied 2025 and 2026 (art. 140, Ley 188-07): "un tres punto cero cuatro por ciento (3.04%) a cargo del afiliado y un siete punto cero nueve por ciento (7.09%) del empleador". Reviewed. -/
theorem anchor_DoGlobal_Social_sfs_o8 : DoGlobal.Social.sfs.sched = TaxKernel.Schedule.flat 709 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/do_ley87-01_actualizada_2020-07_20261127.txt (sha256 49e0c66809c7b6c5, offset 95406), in force: Ley 87-01 y modificaciones, actualizada julio 2020 (sb.gob.do PDF); no later amendment of arts. 56/140 held; applied 2025 and 2026 (art. 56, Ley 13-20): "Un siete punto diez por ciento (7.10%) a cargo del empleador". Reviewed. -/
theorem anchor_DoGlobal_Social_svds_o8 : DoGlobal.Social.svds.sched = TaxKernel.Schedule.flat 710 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/do_ley87-01_actualizada_2020-07_20261127.txt (sha256 49e0c66809c7b6c5, offset 179971), in force: Ley 87-01 que crea el Sistema Dominicano de Seguridad Social y sus modificaciones, actualizada julio 2020 (sb.gob.do PDF, copied by A26 from exchange/law/DO + ARCHIVE_INDEX); limit: no later amendment of arts. 56 / 140 is in the exchange; the TSS FAQ read by the model builder gives the same 2026 rates: art. 140 SFS 10,13 %, employer 7,09 %: "Art. 140.- Costo y Financiamiento del Régimen Contributivo (Modificado por la Ley No. 188-07 del 9/8/2007 G.O.)30 El Seguro Familiar de Salud (SFS) del Régimen Contributivo se fundamenta en un régimen financiero de reparto simple, basado en una cotización total del diez punto trece por ciento (10.13%) del salario cotizable: un tres punto cero cuatro por ciento (3.04%) a cargo del afiliado y un sie". Reviewed. -/
theorem anchor_DoGlobal_Y2026_Social_sfs26_a26 : DoGlobal.Y2026.Social.sfs26.sched = TaxKernel.Schedule.flat 709 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/do_ley87-01_actualizada_2020-07_20261127.txt (sha256 49e0c66809c7b6c5, offset 95273), in force: Ley 87-01 que crea el Sistema Dominicano de Seguridad Social y sus modificaciones, actualizada julio 2020 (sb.gob.do PDF, copied by A26 from exchange/law/DO + ARCHIVE_INDEX); limit: no later amendment of arts. 56 / 140 is in the exchange; the TSS FAQ read by the model builder gives the same 2026 rates: art. 56 (as modified by Ley 13-20) SVDS employer 7,10 %: "Las aportaciones para cubrir este costo serán como siguen: • Un dos punto ochenta y siete por ciento (2.87%) a cargo del afiliado; • Un siete punto diez por ciento (7.10%) a cargo del empleador". Reviewed. -/
theorem anchor_DoGlobal_Y2026_Social_svds26_a26 : DoGlobal.Y2026.Social.svds26.sched = TaxKernel.Schedule.flat 710 := by decide
