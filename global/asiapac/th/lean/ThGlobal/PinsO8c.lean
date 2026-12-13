import ThGlobal.Y2026.Pit

/-! # TH pins (O8C): exact-value tests of 2026 PIT literal sites; expected values from the statute and hand arithmetic
(baht). Law texts: th/law/th_rc_s38-64_rd5937_text_20261127.md (sha256 3b6fd25a, Revenue Code ss. 38-64, rd.go.th/5937.html
updated 17-11-2026), th/law/th_rc_rate_schedule_rd5938_text.md (sha256 4e409241, rate schedule), exchange/law/TH/
adj39_th_rd_37669.html (sha256 8b29e922, Royal Decree 470 s. 4), exchange/law/TH/th_rd480_40923_adj31.html (sha256 1e41f189,
Royal Decree 480 s. 3), exchange/law/TH/th_rd_mr126_adj16.html (sha256 b4541eb5, MR 126 cl. 2 (72)). In force 2025 and 2026
(no Revenue Code amendment after No. 52 on the consolidation). Social security is switched off (w5Contrib false) because the
2026 wage ceiling 17,500 and the 5 % rate are not read in a held official text (recorded unread). -/

namespace ThGlobal.PinsO8c
open TaxKernel ThTax ThGlobal.Y2026.Pit

private def noSs : Lean.Json := Lean.Json.mkObj [("w5Contrib", Lean.Json.bool false)]
private def tax (c : HouseholdLine) : Int := (k26.computeWith [] c).incomeTax

-- provenance: statute (RC s. 42 bis, sha256 3b6fd25a: «ยอมให้หักค่าใช้จ่ายเป็นการเหมาได้ร้อยละ 50 แต่รวมกันต้องไม่เกิน 100,000 บาท»: 50 % x 123,457 = 61,728.5 -> 61,728 (below the cap))
#guard expenseDeduction 123457 = 61728
-- provenance: statute (RC s. 48 (2): «ตั้งแต่ 120,000 บาทขึ้นไป ... ไม่น้อยกว่าร้อยละ 0.5»; RD 480 s. 3 «ไม่เกินห้าพันบาท» exempt: 0.5 % x 2,345,678 = 11,728.39 -> 11,728 > 5,000, due)
#guard minTax 2345678 = 11728
-- provenance: statute (RC s. 42 bis cap 100,000; s. 47 (1) (ก) «ผู้มีเงินได้ 60,000 บาท»; RD 470 «ไม่เกินหนึ่งแสนห้าหมื่นบาทแรก» exempt; schedule rd5938 «ร้อยละ 5 ... 10 ... 15 ... 20 ... 25»: net 1,234,568 - 100,000 - 60,000 = 1,074,568; 7,500 + 20,000 + 37,500 + 50,000 + 25 % x 74,568 = 18,642; total 133,642)
#guard tax { id := "p1", year := 2026, adults := [{ age := 40, wages := 1234568 }], raw := noSs } = 133642
-- provenance: statute (schedule rd5938 «ร้อยละ 30 ... เกิน 5,000,000 บาท ร้อยละ 35»: self-employment 6,543,220 (no s. 42 bis), net 6,483,220; 115,000 + 25 % x 1,000,000 = 250,000 + 30 % x 3,000,000 = 900,000 + 35 % x 1,483,220 = 519,127; total 1,784,127 > s. 48 (2) 0.5 % x 6,543,220 = 32,716)
#guard tax { id := "p2", year := 2026, adults := [{ age := 40, selfEmployment := 6543220 }], raw := noSs } = 1784127
-- provenance: statute (MR 126 cl. 2 (72), sha256 b4541eb5: «อายุไม่ต่ำกว่าหกสิบห้าปีบริบูรณ์ ... ไม่เกินหนึ่งแสนเก้าหมื่นบาท»: wages 1,234,570 age 66: 1,044,570 - 100,000 - 60,000 = 884,570; 65,000 + 20 % x 134,570 = 26,914; total 91,914)
#guard tax { id := "p3", year := 2026, adults := [{ age := 66, wages := 1234570 }], raw := noSs } = 91914
-- provenance: statute (RC s. 47 (1) (ข) «สามีหรือภริยาของผู้มีเงินได้ 60,000 บาท», (ค) «คนละ 30,000 บาท ... ตั้งแต่คนที่สองเป็นต้นไปที่เกิดในหรือหลังปี พ.ศ. 2561 ... เพิ่มอีกคนละ 30,000 บาท»: children aged 10 and 5 in 2026 = 30,000 + 60,000; net 1,234,570 - 100,000 - 60,000 - 60,000 - 90,000 = 924,570; 65,000 + 20 % x 174,570 = 34,914; total 99,914; spouse without income pays 0)
#guard tax { id := "p4", year := 2026, married := true, adults := [{ age := 40, wages := 1234570 }, { age := 40 }], children := [{ age := 10 }, { age := 5 }], raw := noSs } = 99914
-- provenance: statute (RC s. 47 (7): donations up to «ร้อยละสิบ» of income after allowances: net 1,234,600 - 160,000 = 1,074,600; min(200,000, 107,460) -> 967,140; 65,000 + 20 % x 217,140 = 43,428; total 108,428)
#guard tax { id := "p5", year := 2026, adults := [{ age := 40, wages := 1234600 }], charitable := 200000, raw := noSs } = 108428
-- provenance: statute (RC s. 48 (3): «เลือกเสียภาษีในอัตราร้อยละ 15.0 ของเงินได้โดยไม่ต้องนำไปรวมคำนวณ»: 15 % x 1,234,567 = 185,185.05 -> 185,185; no other income)
#guard tax { id := "p6", year := 2026, interest := 1234567, raw := Lean.Json.mkObj [("w5Contrib", Lean.Json.bool false), ("thInterestSeparateElection", Lean.Json.bool true)] } = 185185

end ThGlobal.PinsO8c
