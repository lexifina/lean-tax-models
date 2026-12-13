import PaTax.Basic

/-!
# PaTax: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ley51_2005_texto_unico_go_2025-05-22.txt (sha256 b3fba4d9a7f3f019, offset 186810), in force: Ley 51 de 2005 (Caja de Seguro Social), texto único as amended by Ley 462 de 2025, Gaceta Oficial 22.5.2025, Invalidez, Vejez y Muerte financing article, num. 1: employees 9.75 %; points 10 000 and 1 000 000: "1. La cuota pagada por los empleados, la cual será el equivalente a 9.75 % de sus sueldos.". Reviewed. -/
theorem anchor_PaTax_cssEmployee : PaTax.cssEmployee 10000 = 975 ∧ PaTax.cssEmployee 1000000 = 97500 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dgi_planilla03_20261127.txt (sha256 1205ed597e5e82d5, offset 5800), in force: Código Fiscal art. 700 (Ley 8 de 2010), as printed by the DGI Planilla 03 page (fetched 27.11.2026): 0 % to 11,000; 15 % 11,000-50,000; 5,850 + 25 % above 50,000; unindexed, in force 2026: "Hasta B/. 11,000.00 0%. De más de B/. 11,000.00 hasta B/. 50,000.00 El 15% por el excedente de B/. 11,000.00 hasta B/. 50,000.00. De más de B/. 50,000.00 Pagarán B/. 5,850.00 por los primeros B/. 50,000.00 y una tarifa". Reviewed.B. -/
theorem anchor_PaTax_art700_o7b : PaTax.art700 = [⟨0, 0, 0⟩, ⟨11000, 0, 1500⟩, ⟨50000, 5850, 2500⟩] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dgi_planilla03_20261127.txt (sha256 1205ed597e5e82d5, offset 5800), in force: Código Fiscal art. 700 (Ley 8 de 2010), DGI Planilla 03: same bands as marginal schedule; in force 2026: "Hasta B/. 11,000.00 0%. De más de B/. 11,000.00 hasta B/. 50,000.00 El 15% por el excedente de B/. 11,000.00 hasta B/. 50,000.00. De más de B/. 50,000.00 Pagarán B/. 5,850.00 por los primeros B/. 50,000.00 y una tarifa". Reviewed.B. -/
theorem anchor_PaTax_art700Bands_o7b : PaTax.art700Bands = TaxKernel.Schedule.ofList [(0, 0), (11000, 1500), (50000, 2500)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/go26489a_ley8_2010.txt (sha256 ec56da722d7ea410, offset 132885), in force: Ley 10 de 1993 art. 6 as replaced by Ley 8 de 2010 art. 139 (G.O. 26489-A, 15.3.2010), in force 2026. Test: wage 200000, plan contributions 30000: deduction min(30000, 20000, 15000) = 15000, base 185000, tax 5850 + 25 % x 135000 = 39600 (art. 700): "diez por ciento (10%) del ingreso anual bruto del contribuyente o a la suma anual de quince mil balboas (B/.15,000.00), lo que resulte menor". Reviewed.B. -/
theorem anchor_PaTax_person_o7b : (PaTax.person 200000 0 0 30000).tax = 39600 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ley13_1987.txt (sha256 f74422129d7f1183, offset 511), in force: Decreto de Gabinete 168 de 1971 art. Primero num. 2 as replaced by Ley 13 de 1987 art. 1 (G.O. 20858), unindexed, in force 2026. 123457 x 1.25 % = 1543.21 -> 1543: "2. Del 1.25% de los salarios básicos recibidos que será aportado por los empleados del Sector público y privado.". Reviewed.B. -/
theorem anchor_PaTax_educationEmployee_o7b : PaTax.educationEmployee 123457 123457 = 1543 := by decide
