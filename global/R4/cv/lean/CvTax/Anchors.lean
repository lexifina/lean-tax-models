import CvTax.Basic
import CvTax.Params

/-!
# CvTax: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cv_lei115-IX-2021_cirps_republ.txt (sha256 b3ddfe6fae5ccf2a, offset 135108), in force: 2026 (CIRPS as republished by Lei 115/IX/2021; no later amendment of these articles found in Budget law 2025 Lei 45/X/2024; Budget 2026 PDF held but not text-extractable): "a) 16,5% para rendimentos até 960.000$00". Reviewed. -/
-- provenance: statute (CIRPS, Lei 115/IX/2021 republication, art. 46.º 1: "a) 16,5% para rendimentos até 960.000$00 ... b) 23,1% ... até 1.800.000$00 ... c) 27,5%"; in force 2026)
theorem anchor_CvTax_sched_o5 : CvTax.sched = TaxKernel.Schedule.ofList [(0, 1650), (960000, 2310), (1800000, 2750)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cv_lei115-IX-2021_cirps_republ.txt (sha256 b3ddfe6fae5ccf2a, offset 135967), in force: 2026 (CIRPS as republished by Lei 115/IX/2021; no later amendment of these articles found in Budget law 2025 Lei 45/X/2024; Budget 2026 PDF held but not text-extractable): "é fixado 220.000$00 (duzentos e vinte mil escudos), a título de mínimo de existência". Reviewed. -/
-- provenance: statute (CIRPS, Lei 115/IX/2021 republication, art. 46.º 2: "é fixado 220.000$00 ... a título de mínimo de existência"; in force 2026)
theorem anchor_CvTax_minimoExistencia_o5 : CvTax.minimoExistencia = 220000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cv_lei115-IX-2021_cirps_republ.txt (sha256 b3ddfe6fae5ccf2a, offset 141010), in force: 2026 (CIRPS as republished by Lei 115/IX/2021; no later amendment of these articles found in Budget law 2025 Lei 45/X/2024; Budget 2026 PDF held but not text-extractable): "deduzido o valor de 5.000$00 (cinco mil escudos) por cada uma das seguintes pessoas". Reviewed. -/
-- provenance: statute (CIRPS, Lei 115/IX/2021 republication, art. 54.º: "deduzido o valor de 5.000$00 ... por cada uma das seguintes pessoas"; in force 2026)
theorem anchor_CvTax_perDependant_o5 : CvTax.perDependant = 5000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cv_lei115-IX-2021_cirps_republ.txt (sha256 b3ddfe6fae5ccf2a, offset 141095), in force: 2026 (CIRPS as republished by Lei 115/IX/2021; no later amendment of these articles found in Budget law 2025 Lei 45/X/2024; Budget 2026 PDF held but not text-extractable): "com o máximo de 25.000$00 (vinte e cinco mil escudos". Reviewed. -/
-- provenance: statute (CIRPS, Lei 115/IX/2021 republication, art. 54.º: "com o máximo de 25.000$00"; in force 2026)
theorem anchor_CvTax_dependantCap_o5 : CvTax.dependantCap = 25000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cv_lei115-IX-2021_cirps_republ.txt (sha256 b3ddfe6fae5ccf2a, offset 135108), in force: 2026: CIRPS art. 46.º 1 as republished by Lei 115/IX/2021; the 2026 budget law (Lei 69/X/2025) does not amend art. 46.º. Conditions: income subject to englobamento: modelled; bands 960.000$00 / 1.800.000$00: modelled; whole-rate reading is an alternative reading (Art46Reading.whole), default is the band reading.: "a) 16,5% para rendimentos até 960.000$00 (novecentos e sesse". Reviewed.C. -/
-- provenance: statute (CIRPS art. 46.º 1: "a) 16,5% para rendimentos até 960.000$00 ... b) 23,1% ... até 1.800.000$00 ... c) 27,5%"; 1000000*0.231 = 231000, 960000*0.165 = 158400, 2000000*0.275 = 550000)
theorem anchor_CvTax_wholeRateTax_o5c : CvTax.wholeRateTax 1000000 = 231000 ∧ CvTax.wholeRateTax 960000 = 158400 ∧ CvTax.wholeRateTax 2000000 = 550000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cv_inps_obrigacoes_taxas_20261128.txt (sha256 517651184b592fdc, offset 735), in force: INPS Cabo Verde, Obrigações (inps.cv, fetched 28.11.2026; copied by A25 from exchange/law/CV + ARCHIVE_INDEX): trabalhador por conta de outrem 24,5 % = 16 % entidade empregadora + 8,5 % trabalhador (the rates of Portaria Conjunta n.º 28/2024 cited by the model): "Trabalhador por Conta de Outrem – Contribuição mensal, fixada em 24,5% é assim distribuída: 16% é parcela a cargo das entidades empregadoras (contribuintes); 8,5% é a cotização a cargo dos trabalhadores (segurado)". Reviewed. -/
theorem anchor_CvTax_inps_a25 : CvTax.inps 1000000 = 1000000 * 85 / 1000 := by decide
