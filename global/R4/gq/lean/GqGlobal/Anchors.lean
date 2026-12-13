import GqGlobal.Consumption
import GqGlobal.Corporate
import GqGlobal.Owner
import GqGlobal.Property
import GqGlobal.Social
import GqGlobal.Transfers

/-!
# GqGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/gq_ley1-2024_boe_print_ocr.txt (sha256 4ad6fc17f9d5917f, offset 128428), in force: Ley n° 1/2024, de 19 de noviembre (tax code of Equatorial Guinea, in force from its launch in January 2025), BOE print reproduced on jonesandsacristan.es (gq/law/gq_ley1-2024_boe_print.pdf, OCR text); no later amendment in the record: Impuesto sobre Sociedades, tipo de gravamen: "2) El tipo de gravamen del Impuesto sobre Sociedades se fija en 25%.". Reviewed. -/
theorem anchor_GqGlobal_citR : GqGlobal.citR.sched = TaxKernel.Schedule.flat (25 * 100) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/gq_ley1-2024_boe_print_ocr.txt (sha256 4ad6fc17f9d5917f, offset 128497), in force: Ley n° 1/2024, de 19 de noviembre (tax code of Equatorial Guinea, in force from its launch in January 2025), BOE print reproduced on jonesandsacristan.es (gq/law/gq_ley1-2024_boe_print.pdf, OCR text); no later amendment in the record: Impuesto sobre Sociedades, importe mínimo (cuota mínima fiscal 1,5 %): "3) El importe minimo del impuesto sobre sociedades adeudado por cada entidad, no podra ser inferior al que resulte de la aplicacién del 1,5% sobre el volumen de ingresos". Reviewed. -/
theorem anchor_GqGlobal_minT : GqGlobal.minT.bp = 15 * 100 / 10 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/gq_ley1-2024_boe_print_ocr.txt (sha256 4ad6fc17f9d5917f, offset 211884), in force: in force 2026: Ley n° 1/2024, de 19 de noviembre (tax code, in force from January 2025; no later amendment found; in force 2026), BOE print OCR gq/law/gq_ley1-2024_boe_print_ocr.txt art. 155 2)-3): "Tipo general de 15%" and "tipo reducido de 5%". Check 1,234,567 x 15 % = 185,185.05 -> 185,185. Reduced-rate class list (art. 155 3)) not modelled: classOf maps every good to standard: "2) Tipo general de 15%: aplicable a todas las operaciones imponibles, con exclusion de las sujetas al tipo reducido de 5% y 0%.". Reviewed. -/
theorem anchor_O2_GqGlobal_vatX_doc : True := trivial
-- provenance: statute (Ley 1/2024 art. 155 2); 1,234,567 x 15 % = 185,185.05 -> 185,185)
#guard GqGlobal.vatX.standard == 1500 && GqGlobal.vatX.reduced == 500
#guard GqGlobal.vatX.outputTax [{ good := .other, net := 1234567 }] == 185185

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/gq_ley1-2024_boe_print_ocr.txt (sha256 4ad6fc17f9d5917f, offset 159575), in force: in force 2026: Ley n° 1/2024, de 19 de noviembre (tax code, in force from January 2025; no later amendment found; in force 2026), BOE print OCR gq/law/gq_ley1-2024_boe_print_ocr.txt art. 105 1) b) "15% sobre las rentas percibidas por las personas fisicas y juridicas no residentes" (IRCM: dividends, interest) and art. 76 "un tipo de gravamen equivalente al 10% sobre la facturacion bruta" (non-resident services/royalties). Checks 1,234,567: 10 % = 123,456.7 -> 123,456; 15 % = 185,185.05 -> 185,185: "b) 15% sobre las rentas percibidas por las personas fisicas y juridicas no residentes.". Reviewed. -/
theorem anchor_O2_GqGlobal_whtR_doc : True := trivial
-- provenance: statute (Ley 1/2024 arts. 76, 105 1) b); 1,234,567 x 10 % = 123,456.7; x 15 % = 185,185.05)
#guard GqGlobal.whtR.amount { kind := .services, amount := 1234567 } == 123456
#guard GqGlobal.whtR.amount { kind := .royalty, amount := 1234567 } == 123456
#guard GqGlobal.whtR.amount { kind := .dividend, amount := 1234567 } == 185185
#guard GqGlobal.whtR.amount { kind := .interest, amount := 1234567 } == 185185

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/gq_ley1-2024_boe_print_ocr.txt (sha256 4ad6fc17f9d5917f, offset 241649), in force: in force 2026: Ley n° 1/2024, de 19 de noviembre (tax code, in force from January 2025; no later amendment found; in force 2026), BOE print OCR gq/law/gq_ley1-2024_boe_print_ocr.txt art. 176 1)-4): 30 % + 75 FCFA per degree and litre (alcohol; perUnitNum 7500 = 75 x 100 degrees applied to pure-alcohol litres); beer +200 FCFA/l; sugared non-alcoholic 30 % + 50 FCFA/l; tobacco 30 % + 15.000 FCFA per 1.000. Pinned: the six per-unit and ad-valorem figures: "1) Para las bebidas alcohdélicas: un impuesto proporcional del 30%, incrementado de 75 FCFA por grado de alcohol y por litro; 2) Para la cerveza, esta tarifa esta incrementada en 200 FCFA por litro.". Reviewed. -/
theorem anchor_O2_GqGlobal_accises_doc : True := trivial
-- provenance: statute (Ley 1/2024 art. 176: 75 FCFA x 100 degrees = 7500 per litre of pure alcohol; 200; 50; 15.000/1.000; 30 %)
#guard GqGlobal.accises.map (·.perUnitNum) == [7500, 200, 7500, 7500, 50, 15000]
#guard GqGlobal.accises.map (·.advBp) == [3000, 0, 3000, 3000, 3000, 3000]
#guard GqGlobal.accises.map (·.perUnitDen) == [1, 1, 1, 1, 1, 1000]

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/gq_ley1-2024_boe_print_ocr.txt (sha256 4ad6fc17f9d5917f, offset 242001), in force: in force 2026: Ley n° 1/2024, de 19 de noviembre (tax code, in force from January 2025; no later amendment found; in force 2026), BOE print OCR gq/law/gq_ley1-2024_boe_print_ocr.txt art. 176 3): non-alcoholic drinks "un impuesto proporcional del 30%, incrementado de" ... "Para bebidas energéticas 100 FCFA por litro": "Para bebidas energéticas 100 FCFA por litro". Reviewed. -/
theorem anchor_O2_GqGlobal_Owner_energyDrinkRate_doc : True := trivial
-- provenance: statute (Ley 1/2024 art. 176 3): 30 % + 100 FCFA per litre for energy drinks)
#guard GqGlobal.Owner.energyDrinkRate.perUnitNum == 100 && GqGlobal.Owner.energyDrinkRate.advBp == 3000

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/gq_ley1-2024_boe_print_ocr.txt (sha256 4ad6fc17f9d5917f, offset 275324), in force: in force 2026: Ley n° 1/2024, de 19 de noviembre (tax code, in force from January 2025; no later amendment found; in force 2026), BOE print OCR gq/law/gq_ley1-2024_boe_print_ocr.txt art. 213 1) "la base liquidable estara constituida por el 30% de la suma de los valores del terreno y de la construccion" and art. 214 1) "tipo de gravamen del 0,05%": 30 % x 0,05 % = 15/100,000. Check 123,456,789 x 15 / 100,000 = 18,518.5 -> 18,518. Not modelled here: rural cuota (art. 214 2)), exemptions art. 210: "el impuesto se calculara aplicando el tipo de gravamen del 0,05% sobre la base liquidable.". Reviewed. -/
theorem anchor_O2_GqGlobal_ibi_doc : True := trivial
-- provenance: statute (Ley 1/2024 arts. 213 1), 214 1); 123,456,789 x 30 % x 0,05 % = 18,518.5 -> 18,518 down)
#guard ((GqGlobal.ibi.run [] { id := "h", household := { id := "h" }, assets := [{ kind := .home, value := 123456789 }] } []).map (·.due)) == [18518]

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/gq_ley1-2024_boe_print_ocr.txt (sha256 4ad6fc17f9d5917f, offset 268082), in force: in force 2026: Ley n° 1/2024, de 19 de noviembre (tax code, in force from January 2025; no later amendment found; in force 2026), BOE print OCR gq/law/gq_ley1-2024_boe_print_ocr.txt art. 201 1) minimo exento "Trescientos Millones (300.000.000)" and art. 202 2) baremo (0,015 % to 500M, 0,030 % to 700M, 0,045 % to 900M, 0,060 % to 1.1bn, 0,075 % to 1.5bn, 0,090 % above; cumulative 30.000/90.000/180.000/300.000/600.000). Checks: 1,234,567,890 -> 300,000 + 134,567,890 x 0,075 % = 100,925.9 -> 400,925; 1,987,654,321 -> 600,000 + 487,654,321 x 0,090 % = 438,888.9 -> 1,038,888: "Mas de 1.500.000.000 0,090%". Reviewed. -/
theorem anchor_O2_GqGlobal_patrimonio_doc : True := trivial
-- provenance: statute (Ley 1/2024 arts. 201-202; 300,000 + 134,567,890 x 0,075 % = 400,925.9; 600,000 + 487,654,321 x 0,09 % = 1,038,888.9, down)
#guard ((GqGlobal.patrimonio.run [] { id := "h", household := { id := "h" }, assets := [{ kind := .deposits, value := 1234567890 }] } []).map (·.due)) == [400925]
#guard ((GqGlobal.patrimonio.run [] { id := "h", household := { id := "h" }, assets := [{ kind := .deposits, value := 1987654321 }] } []).map (·.due)) == [1038888]

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/gq_inseso_seguridad_social_compilacion.txt (sha256 0bb822a8cb82346b, offset 183194), in force: in force 2026: INSESO official BOE compilation (inseso.org/descargas/normativas/seguridad-social, pdf SHA256 7fa7d3a9...), gq/law/gq_inseso_seguridad_social_compilacion.txt; no later amending decree in the compilation (through Decreto 97/2020); in force 2026: Decreto 13/1985 art. 2 "Aportacion De la Empresa ... Concepto 1 al 4 19,5 ... Concepto 5 2,0/21,5" -> employer 21,5 %, no ceiling. Check payroll 1,234,567 x 21,5 % = 265,431.9 -> 265,431. Not modelled: legal minimum base (Reglamento 100/1990 art. 90): "Concepto 5 ………………………….2,0/21,5". Reviewed. -/
theorem anchor_O2_GqGlobal_inseso_doc : True := trivial
-- provenance: statute (Decreto 13/1985 art. 2; 1,234,567 x 21,5 % = 265,431.905 -> 265,431)
#guard ((GqGlobal.inseso.run [] { id := "c", entity := .company, household := { id := "c" }, company := { payroll := 1234567, employees := 1 } } []).map (·.due)) == [265431]

-- O2B step-2 pins (13 Dec 2026), Ley 1/2024 (law/gq_ley1-2024_boe_print_ocr.txt, sha256 4ad6fc17...), national GQ except IBI (local, Malabo).
-- provenance: statute (art. 233(2)a "Entre residentes: 5%"): 1234567 * 5 % = 61728.35 -> 61728
#guard ((GqGlobal.Owner.itpCharges { id := "h", household := { id := "h" }, purchases := [{ kind := .home, price := 1234567 }] }).map (·.due)) == [61728]
-- provenance: statute (art. 233(2)b "no residentes: 10%"): 1234567 * 10 % = 123456.7 -> 123456
#guard ((GqGlobal.Owner.itpCharges { id := "h", household := { id := "h" }, purchases := [{ kind := .home, price := 1234567, nonResident := true }] }).map (·.due)) == [123456]
-- provenance: statute (arts. 213(1) 30 %, 214(1) "0,05%", Malabo): 34567890 * 0.3 * 0.0005 = 5185.18 -> 5185
#guard ((GqGlobal.Owner.ibiCharges { id := "h", household := { id := "h" }, assets := [{ kind := .home, value := 0, assessed := 34567890, region := "malabo" }] }).map (·.due)) == [5185]
-- provenance: statute (art. 210(5) "veinticinco Millones (25.000.000)", sum not exceeding): assessed exactly 25000000 -> exempt 0
#guard ((GqGlobal.Owner.ibiCharges { id := "h", household := { id := "h" }, assets := [{ kind := .home, value := 0, assessed := 25000000, region := "malabo" }] }).map (·.due)) == [0]
-- provenance: statute (art. 210(5), one franc above the limit): 25000001 * 15/100000 = 3750.00015 -> 3750
#guard ((GqGlobal.Owner.ibiCharges { id := "h", household := { id := "h" }, assets := [{ kind := .home, value := 0, assessed := 25000001, region := "malabo" }] }).map (·.due)) == [3750]
-- provenance: statute (art. 176(3) "impuesto proporcional del 30%", (3)(b) "bebidas energéticas 100 FCFA por litro"; IVA tipo general 15 %)
#guard GqGlobal.Owner.energyDrinkRate.perUnitNum == 100 && GqGlobal.Owner.energyDrinkRate.advBp == 3000 && GqGlobal.Owner.energyDrinkRate.vatBp == 1500
-- provenance: statute (art. 176(1) 75 FCFA/grado/litro, (2) cerveza +200, (3)(a) 50 FCFA/l, (4)(b) 15.000 per 1.000; all 30 %; IVA 15 %)
#guard GqGlobal.accises.map (·.perUnitNum) == [7500, 200, 7500, 7500, 50, 15000]
#guard GqGlobal.accises.map (·.advBp) == [3000, 0, 3000, 3000, 3000, 3000]
#guard GqGlobal.accises.map (·.vatBp) == [1500, 0, 1500, 1500, 1500, 1500]
