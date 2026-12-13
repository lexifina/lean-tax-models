import GqTax.Basic

/-!
# GqTax: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/gq_ley1-2024_boe_print_ocr.txt (sha256 4ad6fc17f9d5917f, offset 179531), in force: Ley n° 1/2024, de 19 de noviembre (tax code of Equatorial Guinea, in force from its launch in January 2025), BOE print reproduced on jonesandsacristan.es (gq/law/gq_ley1-2024_boe_print.pdf, OCR text); no later amendment in the record: art. 130 (1): "Articulo 130.-1) El Impuesto sobre los Sueldos y Salarios gravara el total de la renta neta anual imponible con arreglo al siguiente baremo: - Tramo de la Renta Neta Imponible Tipo de Impuesto Gravamen - De 0 a 1.400.000 0% Exento De 1.400.001 a 5.000.000 10% 360.000 - De 5.000.001 a 12.500.000 15% 1.485.000 De 12.500.001 a 20.000.000 20% 2.985.000 Mas de 20.000.000 25%". Reviewed. -/
theorem anchor_GqTax_baremo : GqTax.baremo = TaxKernel.Schedule.ofList [(0, 0), (1400000, 10 * 100), (5000000, 15 * 100), (12500000, 20 * 100), (20000000, 25 * 100)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/gq_inseso_seguridad_social_compilacion.txt (sha256 0bb822a8cb82346b, offset 183133), in force: in force 2026: INSESO official BOE compilation (inseso.org/descargas/normativas/seguridad-social, pdf SHA256 7fa7d3a9...), gq/law/gq_inseso_seguridad_social_compilacion.txt; no later amending decree in the compilation (through Decreto 97/2020); in force 2026: Decreto 13/1985 art. 2 "Aportacion del Asegurado ... Concepto 1 al 4 ... 4,5" -> employee 4,5 % of wages, no ceiling. Check wages 1,234,567 x 4,5 % = 55,555.5 -> 55,555. Input flag: insesoEmployeeContributions (amount withheld) overrides: "Concepto 1 al 4 ……………………19,5…………………………………… 4,5". Reviewed. -/
theorem anchor_O2_GqTax_employeeContributions_doc : True := trivial
-- provenance: statute (Decreto 13/1985 art. 2; 1,234,567 x 4,5 % = 55,555.515 -> 55,555)
#guard GqTax.employeeContributions ({ id := "e", year := 2026, adults := [{ wages := 1234567 }], raw := Lean.Json.mkObj [("adults", Lean.Json.arr #[Lean.Json.mkObj []])] } : TaxKernel.HouseholdLine) 0 == 55555

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/gq_inseso_seguridad_social_compilacion.txt (sha256 0bb822a8cb82346b, offset 61337), in force: in force 2026: INSESO official BOE compilation (inseso.org/descargas/normativas/seguridad-social, pdf SHA256 7fa7d3a9...), gq/law/gq_inseso_seguridad_social_compilacion.txt; no later amending decree in the compilation (through Decreto 97/2020); in force 2026: Reglamento 100/1990 art. 76 2)-3) points table (married 5; 1 child 6; 2: 7; 3: 8; 4: 10; 5: 13; 6: 16; 7: 19; 8: 22; 9: 25; 10: 30) and "Por cada hijo que exceda de los diez, cinco puntos mas" (OCR of two-column layout interleaves the words). Checks: 10 -> 30; 12 -> 30 + 2 x 5 = 40; 13 -> 45. Value of a point not pinned here: "3.- Por cada hijo que exceda de los diez, sos siguientes: cinco puntos más.". Reviewed. -/
theorem anchor_O2_GqTax_subsidioFamiliarPoints_doc : True := trivial
-- provenance: statute (Reglamento 100/1990 art. 76 3); 10 children 30 points, each child above ten +5: 12 -> 40, 13 -> 45)
#guard GqTax.subsidioFamiliarPoints false 10 == 30 && GqTax.subsidioFamiliarPoints false 12 == 40 && GqTax.subsidioFamiliarPoints true 13 == 45

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/gq_inseso_prestaciones_familiares_20261212.txt (sha256 e26094465184214c, offset 292), in force: in force 2026: INSESO official page https://www.inseso.org/prestacion/prestaciones-familiares (fetched 2026-12-12, gq/law/gq_inseso_prestaciones_familiares_20261212.txt), restating Reglamento 100/1990 art. 74: children under 14; 14 to 19 only if students or incapacitated. Checks: age 13 yes; 16 student yes; 16 no flag no; 19 student yes; 20 student no. Input flags: student/studying/disabled/incapacitated: "Los hijos menores de 14 años y los mayores de esa edad hasta 19 años que acrediten ser estudiantes o estar incapacitados para todo tipo de trabajo.". Reviewed. -/
theorem anchor_O2_GqTax_childQualifiesForSubsidio_doc : True := trivial
-- provenance: statute (Reglamento 100/1990 art. 74 via INSESO page: under 14, or to 19 if student/incapacitated)
#guard (let c : TaxKernel.HouseholdLine := { id := "c", year := 2026, raw := Lean.Json.mkObj [("children", Lean.Json.arr #[Lean.Json.mkObj [("student", true)], Lean.Json.mkObj []])] }
  [GqTax.childQualifiesForSubsidio c 1 { age := 13 }, GqTax.childQualifiesForSubsidio c 0 { age := 16 }, GqTax.childQualifiesForSubsidio c 1 { age := 16 }, GqTax.childQualifiesForSubsidio c 0 { age := 19 }, GqTax.childQualifiesForSubsidio c 0 { age := 20 }]) == [true, true, false, true, false]
