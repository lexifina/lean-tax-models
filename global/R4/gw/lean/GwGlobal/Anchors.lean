import GwGlobal.Y2026.Ci2026
import GwGlobal.Y2026.Oge2026

/-!
# GwGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/gw_oge2026_art12_idpc_ocr.txt (sha256 464f52061adae5dd, offset 200), in force: Lei do Orçamento Geral do Estado 2026 art. 12 n. 3 (imposto de democracia e participação cidadã, monthly amounts by income band), in force for 2026: "- 41.667 500 41.668 83.333 1.000 83.334 208.333 2.000 208.334 300.000 4.000 300.001 400.500 6.000 400.501 750.000 10.000 750.001 1.100.000 | 15.000 1.100.001 1.500.000 | 17.000 >1.500.000 20.000". Reviewed.B. -/
theorem anchor_GwGlobal_Y2026_idpcMonth_o7b : GwGlobal.Y2026.idpcMonth 41667 = 500 ∧ GwGlobal.Y2026.idpcMonth 41668 = 1000 ∧ GwGlobal.Y2026.idpcMonth 83333 = 1000 ∧ GwGlobal.Y2026.idpcMonth 83334 = 2000 ∧ GwGlobal.Y2026.idpcMonth 208333 = 2000 ∧ GwGlobal.Y2026.idpcMonth 208334 = 4000 ∧ GwGlobal.Y2026.idpcMonth 300000 = 4000 ∧ GwGlobal.Y2026.idpcMonth 300001 = 6000 ∧ GwGlobal.Y2026.idpcMonth 400500 = 6000 ∧ GwGlobal.Y2026.idpcMonth 400501 = 10000 ∧ GwGlobal.Y2026.idpcMonth 750000 = 10000 ∧ GwGlobal.Y2026.idpcMonth 750001 = 15000 ∧ GwGlobal.Y2026.idpcMonth 1100000 = 15000 ∧ GwGlobal.Y2026.idpcMonth 1100001 = 17000 ∧ GwGlobal.Y2026.idpcMonth 1500000 = 17000 ∧ GwGlobal.Y2026.idpcMonth 1500001 = 20000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/gw_oge2026_art12_idpc_ocr.txt (sha256 464f52061adae5dd, offset 599), in force: Lei do Orçamento Geral do Estado 2026 art. 12 n. 3 (imposto de democracia e participação cidadã, monthly amounts by income band), in force for 2026 (pension table): "200.500 | 500 200.501 500.000 1.000 500.001 1.000.000 | 2.000 1.000.001 1.500.000 | 3.000 ~| >1.500.001 5.000". Reviewed.B. -/
theorem anchor_GwGlobal_Y2026_idpcPensionMonth_o7b : GwGlobal.Y2026.idpcPensionMonth 200500 = 500 ∧ GwGlobal.Y2026.idpcPensionMonth 200501 = 1000 ∧ GwGlobal.Y2026.idpcPensionMonth 500000 = 1000 ∧ GwGlobal.Y2026.idpcPensionMonth 500001 = 2000 ∧ GwGlobal.Y2026.idpcPensionMonth 1000000 = 2000 ∧ GwGlobal.Y2026.idpcPensionMonth 1000001 = 3000 ∧ GwGlobal.Y2026.idpcPensionMonth 1500000 = 3000 ∧ GwGlobal.Y2026.idpcPensionMonth 1500001 = 5000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/gw_oge2026_mef_20261211.txt (sha256 ada4c7d01014de8d, offset 9923), in force: Lei do OGE 2026 amendment of the IGV/IVA rates: "d) Para fornecimento de energia eléctrica e água, a taxa de 15%." (two-column layout interleaves the next paragraph), in force for 2026: "energia eléctrica e água, a de IVA ficam sujeitas a uma taxa forfetária taxa de 15%.". Reviewed.B. -/
theorem anchor_GwGlobal_Y2026_vatX26_o7b : GwGlobal.Y2026.vatX26.reduced2 = 1500 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/gw_cci_kontaktu_consolidation_20261126.txt (sha256 9f6f032198304d7b, offset 127739), in force: Código da Contribuição Industrial art. 49 n.1 as amended by Lei 8/2020 art. 14 (DGCI consolidation); OGE 2026 art. 15 adds only art. 49-B, rate unchanged for 2026: "1 - A taxa da Contribuição Industrial é fixada em 25%. (Redação atribuída pelo art. 14º da Lei nº 8/2020).". Reviewed.B. -/
theorem anchor_GwGlobal_Y2026_Ci_ciR_o7b : GwGlobal.Y2026.Ci.ciR.sched = TaxKernel.Schedule.flat 2500 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/gw_cci_kontaktu_consolidation_20261126.txt (sha256 9f6f032198304d7b, offset 129836), in force: Código da Contribuição Industrial derrama article n.1 as amended by Lei 1/2021 art. 9 (DGCI consolidation), unchanged by OGE 2026; in force 2026: "A taxa da derrama prevista no artigo 206º, da Lei nº 5/2018,de 7 de agosto, relativa ao Código da Administração Autárquica, é de 2%. (Redação atribuída pelo art. 9º da Lei nº 1/2021).". Reviewed.B. -/
theorem anchor_GwGlobal_Y2026_Ci_derramaBp_o7b : GwGlobal.Y2026.Ci.derramaBp = 200 := by decide
