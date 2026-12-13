import EcGlobal.Corporate
import EcGlobal.Y2026.Capital
import EcGlobal.Y2026.Consumption
import EcGlobal.Y2026.Pit.Basic

/-!
# EcGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sri_NAC-DGERCGC25-00000040.txt (sha256 5e7d04133a0f1a81, offset 5188), in force: SRI Resolución NAC-DGERCGC25-00000040 (29.12.2025), ICE specific rates for 2026 (signed resolution PDF, copy hosted by expreso.ec): cigarettes 0,16 / unit, alcohol 10,41, craft beer 1,56, industrial beer 13,62 per litre of pure alcohol: "DESCRIPCIÓN TARIFA ESPECÍFICA VIGENTE PARA 2026 Cigarrillos US $ 0,16 por unidad Alcohol (uso distinto a bebidas alcohólicas y US $ 10,41 por litro de alcohol puro farmacéuticos) y, bebidas alcohólicas Cerveza Artesanal US $ 1,56 por litro de alcohol puro Cerveza Industrial US $ 13,62 por litro de alcohol puro". Reviewed. -/
theorem anchor_EcGlobal_Y2026_Consumption_ice26 : EcGlobal.Y2026.Consumption.ice26.map (·.perUnitNum) = [16, 1041, 1041, 156, 1362] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ltso2025_disp_ref04.md (sha256 17b08c4d5874712e, offset 3848), in force: LRTI art. 39.2 num. 7 as substituted by Ley Orgánica de Transparencia Social (R.O. 3S 112, 28.8.2025), in force 2026; SBU 2026 = USD 482 per Acuerdo MDT-2025-195 art. único ('se fija en cuatrocientos ochenta y dos dólares ... (US$ 482,00), a partir del 01 de enero de 2026', law/mdt2025_195_art_unico.md sha 80625d34...); 3 x 482 = 1446: "este tendrá derecho a una franja exenta de tres salarios unificados del trabajador en general, respecto de cada sociedad que distribuya el dividendo". Reviewed.B. -/
theorem anchor_EcGlobal_Y2026_Capital_dividendExempt26_o7b : EcGlobal.Y2026.Capital.dividendExempt26 = 1446 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dl742_2023_art003.md (sha256 d2e585b930551445, offset 614), in force: LRTI art. innumerado after art. 10 (rebaja por gastos personales) as substituted by Decreto-Ley 742 art. 3 (R.O. S 335, 20.6.2023), in force 2026: 18 % in basis points = 1800: "el monto de la rebaja por gastos personales será equivalente al 18% del menor valor entre". Reviewed.B. -/
theorem anchor_EcTax26_rebateRate_o7b : EcTax26.rebateRate = 1800 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sri_impuesto_renta_page.txt (sha256 205bea80544ac19f, offset 9498), in force: LRTI art. 37 general company rate 25 % as stated by the SRI official page Impuesto a la Renta (fetched 13.12.2026, current rate); flat schedule 2500 bp: "Tarifa general de IR 25,00%". Reviewed.B. -/
theorem anchor_EcGlobal_Corporate_regime_o7b : EcGlobal.Corporate.regime.sched = TaxKernel.Schedule.flat 2500 := by decide
