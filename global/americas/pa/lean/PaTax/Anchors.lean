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
