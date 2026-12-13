import PyTax.Basic

/-!
# PyTax: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/py_ley98_1992_mirror.md (sha256 06874e33cd4b42b1, offset 9557), in force: Ley 98/1992 art 17 a) as in force 2026 (art 17 not amended on the worker share; Ley 7446/2024 adds art 17 bis): worker 9% -> 900 bp: "a) La cuota mensual de los trabajadores que será el 9% (nueve por ciento) de sus salarios;". Reviewed.B. -/
theorem anchor_O5B_PyTax_ipsRate : PyTax.ipsRate = 9*100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/py_ley6380_2019_dnit_portal_20261126.txt (sha256 c232bb8472c9d0c7, offset 92282), in force: Ley Nº 6380/2019 de modernización y simplificación del sistema tributario nacional, text on the DNIT portal (dnit.gov.py, fetched 26.11.2026; copied by A25 from exchange/law/PY + ARCHIVE_INDEX) art. 69: 8 % to ₲ 50.000.000, 9 % to ₲ 150.000.000, 10 % above: "Artículo 69. Tasas. El impuesto correspondiente a las rentas derivadas de la prestación de servicios personales se determinará mediante la aplicación de tasas progresivas vinculadas a una escala de rentas netas. A tales efectos, se aplicará a la porción de renta neta comprendida en cada tramo de la escala, la tasa correspondiente a dicho tramo: Renta Neta Tasa aplicable 1. Hasta ₲ 50.000.000 8% 2.". Reviewed. -/
theorem anchor_PyTax_art69_a25 : PyTax.art69 = TaxKernel.Schedule.ofList [(0, 8 * 100), (50000000, 9 * 100), (150000000, 10 * 100)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/py_ley6380_2019_dnit_portal_20261126.txt (sha256 c232bb8472c9d0c7, offset 83261), in force: Ley Nº 6380/2019 de modernización y simplificación del sistema tributario nacional, text on the DNIT portal (dnit.gov.py, fetched 26.11.2026; copied by A25 from exchange/law/PY + ARCHIVE_INDEX) art. 63 (IRP servicios personales): G. 80.000.000: "Toda persona física quedará alcanzada por las rentas derivadas de la prestación de servicios personales, una vez que el total de sus ingresos brutos gravados en dicho concepto, computados desde el 1 de enero de ese año, sea superior a G. 80.000.000 (ochenta millones de guaraníes)". Reviewed. -/
theorem anchor_PyTax_threshold_a25 : PyTax.threshold = 80000000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/py_ley6380_2019_dnit_portal_20261126.txt (sha256 c232bb8472c9d0c7, offset 80440), in force: Ley Nº 6380/2019 de modernización y simplificación del sistema tributario nacional, text on the DNIT portal (dnit.gov.py, fetched 26.11.2026; copied by A25 from exchange/law/PY + ARCHIVE_INDEX) art. 60: rentas y ganancias del capital 8 %: "Artículo 60. Tasa. La tasa aplicable para las rentas y ganancias del capital será del 8% (ocho por ciento)". Reviewed. -/
theorem anchor_PyTax_capitalRate_a25 : PyTax.capitalRate = 8 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/py_ley6380_2019_dnit_portal_20261126.txt (sha256 c232bb8472c9d0c7, offset 62252), in force: Ley Nº 6380/2019 de modernización y simplificación del sistema tributario nacional, text on the DNIT portal (dnit.gov.py, fetched 26.11.2026; copied by A25 from exchange/law/PY + ARCHIVE_INDEX) art. 43: IDU 8 % resident, 15 % non-resident: "Artículo 43. Tasas. La tasa IDU será del: 1. 8% (ocho por ciento) cuando el perceptor de los dividendos, utilidades o rendimientos sea una persona física, jurídica o entidad residente en el país. 2. 15% (quince por ciento) cuando el perceptor de los dividendos, utilidades o rendimientos sea una persona física, jurídica o entidad no residente en el país, incluidos los obtenidos por la casa matriz d". Reviewed. -/
theorem anchor_PyTax_iduRate_a25 : PyTax.iduRate = 8 * 100 := by decide
