import HtGlobal.Corporate
import HtGlobal.Pit

/-!
# HtGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dgi_decret_ir_2005_consolide.txt (sha256 211629998cbb30ca, offset 128473), in force: Décret du 29 septembre 2005 sur l impôt sur le revenu, DGI consolidated text, art. 149 (in force to 30.9.2026; the Code fiscal applies from 1.10.2026, key 2027), A: 0 % to 60,000, 10 % to 240,000, 15 % to 480,000, 25 % to 1,000,000, 30 % above: "A. Personnes physiques Pour la fraction du revenu allant de: De A Taux 1.00 60,000.00 0% 60,001.00 240,000.00 10% 240,001.00 480,000.00 15% 480,001.00 1,000,000.00 25% Au delà de 1,000,000.00 30%". Reviewed. -/
theorem anchor_HtGlobal_sched2005 : HtGlobal.sched2005 = TaxKernel.Schedule.ofList [(0, 0), (60000, 10 * 100), (240000, 15 * 100), (480000, 25 * 100), (1000000, 30 * 100)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dgi_decret_ir_2005_consolide.txt (sha256 211629998cbb30ca, offset 128669), in force: Décret du 29 septembre 2005 sur l impôt sur le revenu, DGI consolidated text, art. 149 (in force to 30.9.2026; the Code fiscal applies from 1.10.2026, key 2027), B: companies 30 %: "B. Personnes morales L’impôt sur les sociétés et assimilées sera calculé sur les revenus nets réalisés par les sociétés et autres personnes morales au taux de 30%.". Reviewed. -/
theorem anchor_HtGlobal_Corporate_regime : HtGlobal.Corporate.regime.sched = TaxKernel.Schedule.flat (30 * 100) := by decide
