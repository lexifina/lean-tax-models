import VnGlobal.Consumption
import VnGlobal.Y2026.Social

/-!
# VnGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/nd293_2025_congbao_pdf_20261211.txt (sha256 8f82e304ed3a0747, offset 1669), in force: Nghị định 293/2025/NĐ-CP art. 3(1) (Công báo số 1591+1592, 19.11.2025, congbaocdn.chinhphu.vn PDF), in force 1.1.2026 (art. 5(1)): "Vùng I 5.310.000 25.500 Vùng II 4.730.000 22.700 Vùng III 4.140.000 20.000 Vùng IV 3.700.000 17.800". Reviewed. -/
theorem anchor_VnGlobal_Y2026_regionalMinimum26 : VnGlobal.Y2026.regionalMinimum26 { id := "g", household := { id := "g" }, raw := Lean.Json.mkObj [("vnEmployerRegion", (1 : Nat))] } = 5310000 ∧ VnGlobal.Y2026.regionalMinimum26 { id := "g", household := { id := "g" }, raw := Lean.Json.mkObj [("vnEmployerRegion", (2 : Nat))] } = 4730000 ∧ VnGlobal.Y2026.regionalMinimum26 { id := "g", household := { id := "g" }, raw := Lean.Json.mkObj [("vnEmployerRegion", (3 : Nat))] } = 4140000 ∧ VnGlobal.Y2026.regionalMinimum26 { id := "g", household := { id := "g" }, raw := Lean.Json.mkObj [("vnEmployerRegion", (4 : Nat))] } = 3700000 := by decide +kernel

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/vat/vbhn12_2026_law48.txt (sha256 371673a68ae5c22f, offset 25710), in force: Luật Thuế GTGT 48/2024/QH15, văn bản hợp nhất 12/VBHN-VPQH 2026, Điều 9 khoản 3: "Mức thuế suất 10% áp dụng đối với hàng hóa, dịch vụ không quy định tại khoản 1 và khoản 2 Điều này". Reviewed. -/
theorem anchor_VnGlobal_Consumption_vat_standard : VnGlobal.Consumption.vat.standard = 1000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/vat/vbhn12_2026_law48.txt (sha256 371673a68ae5c22f, offset 23978), in force: Luật Thuế GTGT 48/2024/QH15, văn bản hợp nhất 12/VBHN-VPQH 2026, Điều 9 khoản 2: "2. Mức thuế suất 5% áp dụng đối với hàng hóa, dịch vụ sau đây". Reviewed. -/
theorem anchor_VnGlobal_Consumption_vat_reduced : VnGlobal.Consumption.vat.reduced = 500 := by decide
