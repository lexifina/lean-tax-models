import VnGlobal.Consumption
import VnGlobal.Corporate
import VnGlobal.CoverageSct
import VnGlobal.Y2026.Consumption
import VnGlobal.Y2026.Pit.Basic
import VnGlobal.Y2026.Social

/-!
# VnGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cit/vn_cit67_2025_ocr.txt (sha256 e9a35c408e7069eb, offset 20645), in force: 2026: "2. Thuế suất 15% áp dụng đối với doanh nghiệp có tổng doanh thu năm không quá 03 tỷ đồng. 3. Thuế suất 17% áp dụng đối với doanh nghiệp có tông doanh thu năm từ trên 03 tỷ đồng đến không quá 50 tỷ đồng.". Reviewed. -/
-- provenance: statute (Luật 67/2025/QH15 art. 10(1)-(3), OCR text of law/cit/vn_cit67_2025.pdf: "Thuế suất ... là 20%"; "Thuế suất 15% ... không quá 03 tỷ đồng"; "Thuế suất 17% ... từ trên 03 tỷ đồng đến không quá 50 tỷ đồng"; boundaries checked at 3e9, 3e9+1, 5e10, 5e10+1)
theorem anchor_VnGlobal_Corporate_rateOf_o5 : VnGlobal.Corporate.rateOf { turnover := 3000000000 } = 1500 ∧ VnGlobal.Corporate.rateOf { turnover := 3000000001 } = 1700 ∧ VnGlobal.Corporate.rateOf { turnover := 50000000000 } = 1700 ∧ VnGlobal.Corporate.rateOf { turnover := 50000000001 } = 2000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/nd293_2025_congbao_pdf_20261211.txt (sha256 8f82e304ed3a0747, offset 1669), in force: Nghị định 293/2025/NĐ-CP art. 3(1) (Công báo số 1591+1592, 19.11.2025, congbaocdn.chinhphu.vn PDF), in force 1.1.2026 (art. 5(1)): "Vùng I 5.310.000 25.500 Vùng II 4.730.000 22.700 Vùng III 4.140.000 20.000 Vùng IV 3.700.000 17.800". Reviewed. -/
theorem anchor_VnGlobal_Y2026_regionalMinimum26 : VnGlobal.Y2026.regionalMinimum26 { id := "g", household := { id := "g" }, raw := Lean.Json.mkObj [("vnEmployerRegion", (1 : Nat))] } = 5310000 ∧ VnGlobal.Y2026.regionalMinimum26 { id := "g", household := { id := "g" }, raw := Lean.Json.mkObj [("vnEmployerRegion", (2 : Nat))] } = 4730000 ∧ VnGlobal.Y2026.regionalMinimum26 { id := "g", household := { id := "g" }, raw := Lean.Json.mkObj [("vnEmployerRegion", (3 : Nat))] } = 4140000 ∧ VnGlobal.Y2026.regionalMinimum26 { id := "g", household := { id := "g" }, raw := Lean.Json.mkObj [("vnEmployerRegion", (4 : Nat))] } = 3700000 := by decide +kernel

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mirror/vn_law41_2024_art033.md (sha256 3f11bb0a3fc91fa2, offset 249), in force: 2026: "Mức đóng hằng tháng bằng 8% tiền lương làm căn cứ đóng bảo hiểm xã hội bắt buộc vào quỹ hưu trí và tử tuất". Reviewed.B. -/
-- provenance: statute (Luật Bảo hiểm xã hội 41/2024/QH15 art. 33(1)(a), in force 1.7.2025, applies 2026: "8% tiền lương làm căn cứ đóng bảo hiểm xã hội bắt buộc vào quỹ hưu trí và tử tuất" -> 800 bp)
theorem anchor_VnTax26_siRate_o5b : VnTax26.siRate = 800 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/2026/ins/nghi-dinh-so-188-2025-nd-cp-45593.txt (sha256 ab0155fb498765ba, offset 12368), in force: 2026: "bằng 4,5% tiền lương tháng làm căn cứ đóng bảo hiểm xã hội bắt buộc, trong đó người sử dụng lao động đóng hai phần ba và người lao động đóng một phần ba". Reviewed.B. -/
-- provenance: statute (Nghị định 188/2025/NĐ-CP art. 6(1)(a), 2026: "4,5% ... người lao động đóng một phần ba" -> employee 4.5 %/3 = 1.5 % = 150 bp; 150*3 = 450)
theorem anchor_VnTax26_hiRate_o5b : VnTax26.hiRate * 3 = 450 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sct/vn_vbhn111_2026_sct_law66_docx.txt (sha256 43970107b6c6094d, offset 13764), in force: 2026: "a) Xăng | 10 | | | b) Xăng E5 | 8 | | | c) Xăng E10 | 7". Reviewed.B. -/
-- provenance: statute (Luật Thuế TTĐB 66/2025/QH15, VBHN 111/2026, art. 8(1) table I.8, in force 1.1.2026: "Xăng | 10", "Xăng E5 | 8", "Xăng E10 | 7" percent -> rules e5 800, e10 700, other 1000 bp)
theorem anchor_VnGlobal_Y2026_petrol26_o5b : (VnGlobal.Y2026.petrol26 none none "" 0 0 0 VnGlobal.Consumption.vat).map (·.adValoremBp) = [800, 700, 1000] := by rfl

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/vat/vbhn12_2026_law48.txt (sha256 371673a68ae5c22f, offset 25710), in force: Luật Thuế GTGT 48/2024/QH15, văn bản hợp nhất 12/VBHN-VPQH 2026, Điều 9 khoản 3: "Mức thuế suất 10% áp dụng đối với hàng hóa, dịch vụ không quy định tại khoản 1 và khoản 2 Điều này". Reviewed. -/
theorem anchor_VnGlobal_Consumption_vat_standard : VnGlobal.Consumption.vat.standard = 1000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/vat/vbhn12_2026_law48.txt (sha256 371673a68ae5c22f, offset 23978), in force: Luật Thuế GTGT 48/2024/QH15, văn bản hợp nhất 12/VBHN-VPQH 2026, Điều 9 khoản 2: "2. Mức thuế suất 5% áp dụng đối với hàng hóa, dịch vụ sau đây". Reviewed. -/
theorem anchor_VnGlobal_Consumption_vat_reduced : VnGlobal.Consumption.vat.reduced = 500 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sct/vn_vbhn111_2026_sct_law66_docx.txt (sha256 43970107b6c6094d, offset 17334), in force: 2026: "- Loại có dung tích xi lanh từ 1.500 cm3 trở xuống | 35". Reviewed.B. -/
-- provenance: statute (Luật Thuế TTĐB 66/2025/QH15, VBHN 111/2026, art. 8(1) table I.4(a), 2026: "từ 1.500 cm3 trở xuống | 35", "trên 1.500 ... 2.000 | 40", "2.000 ... 2.500 | 50", "2.500 ... 3.000 | 60", "3.000 ... 4.000 | 90", "4.000 ... 5.000 | 110", "5.000 ... 6.000 | 130", "trên 6.000 | 150" percent; both sides of each boundary)
theorem anchor_VnGlobal_CoverageSct_passengerBp_o5b : VnGlobal.CoverageSct.passengerBp 1500 = 3500 ∧ VnGlobal.CoverageSct.passengerBp 1501 = 4000 ∧ VnGlobal.CoverageSct.passengerBp 2000 = 4000 ∧ VnGlobal.CoverageSct.passengerBp 2001 = 5000 ∧ VnGlobal.CoverageSct.passengerBp 2500 = 5000 ∧ VnGlobal.CoverageSct.passengerBp 2501 = 6000 ∧ VnGlobal.CoverageSct.passengerBp 3000 = 6000 ∧ VnGlobal.CoverageSct.passengerBp 3001 = 9000 ∧ VnGlobal.CoverageSct.passengerBp 4000 = 9000 ∧ VnGlobal.CoverageSct.passengerBp 4001 = 11000 ∧ VnGlobal.CoverageSct.passengerBp 5000 = 11000 ∧ VnGlobal.CoverageSct.passengerBp 5001 = 13000 ∧ VnGlobal.CoverageSct.passengerBp 6000 = 13000 ∧ VnGlobal.CoverageSct.passengerBp 6001 = 15000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/vn_luat109-2025-qh15_tncn_congbao37_20260122_20261127.txt (sha256 9498140a0bcbb71d, offset 15059), in force: Luật Thuế thu nhập cá nhân số 109/2025/QH15 (Công báo số 37, 22.1.2026; congbaocdn.chinhphu.vn PDF, copied by A26 from exchange/law/VN + ARCHIVE_INDEX); art. 29 (2): wage and business provisions for residents apply from tax period 2026: art. 9 (2): 5 / 10 / 20 / 30 / 35 % at 120 / 360 / 720 / 1 200 million dong a year: "2. Biểu thuế luỹ tiến từng phần được quy định như sau: Bậc thuế 1 2 3 4 5 Phần thu nhập tính thuế/năm (triệu đồng) Đến 120 Trên 120 đến 360 Trên 360 đến 720 Trên 720 đến 1.200 Trên 1.200 Phần thu nhập tính thuế/tháng (triệu đồng) Đến 10 Trên 10 đến 30 Trên 30 đến 60 Trên 60 đến 100 Trên 100 Thuế suất (%) 5 10 20 30 35". Reviewed. -/
theorem anchor_VnTax26_sched_a26 : VnTax26.sched = TaxKernel.Schedule.ofList [(0, 5 * 100), (120000000, 10 * 100), (360000000, 20 * 100), (720000000, 30 * 100), (1200000000, 35 * 100)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/vn_luat109-2025-qh15_tncn_congbao37_20260122_20261127.txt (sha256 9498140a0bcbb71d, offset 15593), in force: Luật Thuế thu nhập cá nhân số 109/2025/QH15 (Công báo số 37, 22.1.2026; congbaocdn.chinhphu.vn PDF, copied by A26 from exchange/law/VN + ARCHIVE_INDEX); art. 29 (2): wage and business provisions for residents apply from tax period 2026: art. 10 (1) (a) 15,5 million a month, 186 million a year: "a) Mức giảm trừ đối với người nộp thuế là 15,5 triệu đồng/tháng (186 triệu đồng/năm);". Reviewed. -/
theorem anchor_VnTax26_selfDeduction_a26 : VnTax26.selfDeduction = 186000000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/vn_luat109-2025-qh15_tncn_congbao37_20260122_20261127.txt (sha256 9498140a0bcbb71d, offset 15679), in force: Luật Thuế thu nhập cá nhân số 109/2025/QH15 (Công báo số 37, 22.1.2026; congbaocdn.chinhphu.vn PDF, copied by A26 from exchange/law/VN + ARCHIVE_INDEX); art. 29 (2): wage and business provisions for residents apply from tax period 2026: art. 10 (1) (b) 6,2 million a month per dependant: "b) Mức giảm trừ đối với mỗi người phụ thuộc là 6,2 triệu đồng/tháng.". Reviewed. -/
theorem anchor_VnTax26_dependantDeduction_a26 : VnTax26.dependantDeduction = 12 * 6200000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/vn_luat109-2025-qh15_tncn_congbao37_20260122_20261127.txt (sha256 9498140a0bcbb71d, offset 17974), in force: Luật Thuế thu nhập cá nhân số 109/2025/QH15 art. 12 (1): residents' capital investment income 5 % (in force from 1.7.2026, art. 29 (1); limit: for 1.1-30.6.2026 Law 04/2007/QH12 as amended applies, not saved): "Thuế đối với thu nhập từ đầu tư vốn của cá nhân cư trú được xác định bằng thu nhập tính thuế nhân (x) với thuế suất 5%.". Reviewed. -/
theorem anchor_VnTax26_dividendRate_a26 : VnTax26.dividendRate = 5 * 100 := by decide
