import EcGlobal.Y2026.Consumption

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
