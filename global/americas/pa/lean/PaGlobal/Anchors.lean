import PaGlobal.Social

/-!
# PaGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ley51_2005_texto_unico_go_2025-05-22.txt (sha256 b3fba4d9a7f3f019, offset 186901), in force: Ley 51 de 2005 (Caja de Seguro Social), texto único as amended by Ley 462 de 2025, Gaceta Oficial 22.5.2025, Invalidez, Vejez y Muerte financing article, num. 2 (a): employer 13.25 % from the entry into force of Ley 462 (18.3.2025) to 28.2.2027: "2. La cuota pagada por los empleadores, la cual será: a. A partir de la entrada en vigencia de la presente Ley y hasta el 28 de febrero de 2027, el equivalente a 13.25 % de los sueldos que paguen a sus empleados.". Reviewed. -/
theorem anchor_PaGlobal_Social_css : PaGlobal.Social.css.sched = TaxKernel.Schedule.flat (1325) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ley51_2005_texto_unico_go_2025-05-22.txt (sha256 b3fba4d9a7f3f019, offset 186901), in force: Ley 51 de 2005 (Caja de Seguro Social), texto único as amended by Ley 462 de 2025, Gaceta Oficial 22.5.2025, Invalidez, Vejez y Muerte financing article, num. 2 (a): employer 13.25 % from 18.3.2025: "2. La cuota pagada por los empleadores, la cual será: a. A partir de la entrada en vigencia de la presente Ley y hasta el 28 de febrero de 2027, el equivalente a 13.25 % de los sueldos que paguen a sus empleados.". Reviewed. -/
theorem anchor_PaGlobal_Social_cssNew : PaGlobal.Social.cssNew.sched = TaxKernel.Schedule.flat (1325) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ley51_2005_texto_unico_go_2025-05-22.txt (sha256 b3fba4d9a7f3f019, offset 187346), in force: Ley 51 de 2005 (Caja de Seguro Social), texto único as amended by Ley 462 de 2025, Gaceta Oficial 22.5.2025, Invalidez, Vejez y Muerte financing article, num. 3: independent workers 9.36 % of the contributory income: "3. La cuota pagada por los trabajadores independientes, la cual será equivalente al 9.36 % del ingreso cotizable". Reviewed. -/
theorem anchor_PaGlobal_Social_independentQuota : PaGlobal.Social.independentQuota 10000 = 936 := by decide
