import IdGlobal.Corporate
import IdGlobal.Y2026.Social

/-!
# Indonesia 2026: exact-value pins of the literals on the 2026 path (O7C, 13 Dec 2026)
Expected values worked out by hand from the law; arithmetic in each comment.
-/

namespace IdGlobal.Pins
open TaxKernel TaxKernel.Global

-- provenance: statute (UU PPh Pasal 31E(1), UU 36/2008: "peredaran bruto sampai dengan Rp50.000.000.000,00 ... pengurangan tarif sebesar 50% ... bagian peredaran bruto sampai dengan Rp4.800.000.000,00"; Pasal 17(1)b 22 %)
-- turnover 12,345,678,901: part = floor(987,654,321 x 4.8e9 / 12,345,678,901) = 384,000,003; cut = floor(384,000,003 x 11 %) = 42,240,000
#guard IdGlobal.Corporate.cut31E { turnover := 12345678901, profit := 987654321 } == 42240000
-- provenance: statute (Pasal 31E(1), turnover exactly 4.8 bn: all taxable income in the reduced part; floor(987,654,321 x 11 %) = 108,641,975)
#guard IdGlobal.Corporate.cut31E { turnover := 4800000000, profit := 987654321 } == 108641975
-- provenance: statute (Pasal 31E(1), turnover 4,800,000,001: part = floor(987,654,321 x 4.8e9 / 4,800,000,001) = 987,654,320; cut = floor(x 11 %) = 108,641,975)
#guard IdGlobal.Corporate.cut31E { turnover := 4800000001, profit := 987654321 } == 108641975
-- provenance: statute (Pasal 31E(1), "sampai dengan Rp50.000.000.000,00" includes 50 bn: part = floor(987,654,321 x 4.8e9 / 5e10) = 94,814,814; cut = 10,429,629)
#guard IdGlobal.Corporate.cut31E { turnover := 50000000000, profit := 987654321 } == 10429629
-- provenance: statute (Pasal 31E(1): turnover above 50 bn, no reduction)
#guard IdGlobal.Corporate.cut31E { turnover := 50000000001, profit := 987654321 } == 0

private def one (w : Int) : CanonGlobal :=
  match Lean.Json.parse ("{\"id\":\"t\",\"year\":2026,\"household\":{\"id\":\"t\",\"adults\":[{\"wages\":" ++ toString w ++ ",\"employerRiskClass\":\"1\"}]}}") with
  | .ok j => (match parseGlobal j with | .ok g => g | .error _ => default)
  | .error _ => default

-- provenance: statute (PP 46/2015 Pasal 16 "3,7%"; PP 44/2015 JKK 0,24 % lowest class, JKM 0,3 %; Perpres 64/2020 Pasal 32(1) "Batas paling tinggi Gaji atau Upah per bulan ... Rp12.000.000,00" -> 144,000,000 a year, 4 %; JP 2 % with cap 2 x 10,547,400 + 10 x 11,086,300 = 131,957,800 (BPJS letter B/1226/022026, independent reading))
-- wage 234,567,891: JHT floor(x 3.7 %) = 8,679,011; JP 2 % x 131,957,800 = 2,639,156; JKK floor(x 0.24 %) = 562,962; JKM floor(x 0.3 %) = 703,703; Kesehatan 4 % x 144,000,000 = 5,760,000
#guard (IdGlobal.Y2026.Social.fam0.run [] (one 234567891) []).map (·.due) == [8679011, 2639156, 562962, 703703, 5760000]
-- provenance: statute (same texts; wage 140,000,000 lies between the two caps: JP capped at 131,957,800 -> 2,639,156; Kesehatan not capped: 4 % x 140,000,000 = 5,600,000; JHT 5,180,000; JKK 336,000; JKM 420,000)
#guard (IdGlobal.Y2026.Social.fam0.run [] (one 140000000) []).map (·.due) == [5180000, 2639156, 336000, 420000, 5600000]

-- provenance: statute (Perpres 64/2020 Pasal 32(1): "Batas paling tinggi Gaji atau Upah per bulan ... yaitu sebesar Rp12.000.000,00"; 12 months)
theorem kesCap26_statute : IdGlobal.Y2026.Social.kesCap26 = 12 * 12000000 := rfl
-- provenance: independent (BPJS Ketenagakerjaan letter B/1226/022026: JP cap Rp 10.547.400 a month to Feb 2026, Rp 11.086.300 from 1.3.2026; official text not saved on the build server)
theorem jpCap26_letter : IdGlobal.Y2026.Social.jpCap26 = 2 * 10547400 + 10 * 11086300 := rfl
-- provenance: statute (Pasal 31E(1); profit 987,654,384, turnover 12,345,678,901: part = floor(987,654,384 x 4.8e9 / 12,345,678,901) = 384,000,027; cut = floor(384,000,027 x 0.11) = 42,240,002)
#guard IdGlobal.Corporate.cut31E { turnover := 12345678901, profit := 987654384 } == 42240002
-- provenance: statute (Pasal 31E(1); turnover 4,800,000,001 just above 4.8 bn: part = floor(987,654,328 x 4.8e9 / 4,800,000,001) = 987,654,327; cut = floor(x 0.11) = 108,641,975)
#guard IdGlobal.Corporate.cut31E { turnover := 4800000001, profit := 987654328 } == 108641975

end IdGlobal.Pins
