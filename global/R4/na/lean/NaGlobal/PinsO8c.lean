import NaGlobal.Y2026.Pit

/-! # NA pins (O8C): exact-value tests of the 2026 PIT path literals (year of assessment 1.3.2026-28.2.2027).
Law text: na/law/namiblii_ita_2024-09-16_wayback20260212.txt (sha8 3b4592cc, Income Tax Act 24 of 1981 as amended to
Act 4 of 2024; NamibLII consolidation eng@2024-09-16). The 2026 key carries these figures because no Income Tax
amendment Act of 2025 or 2026 is listed (Y2026/Pit.lean header, reviewer R6 na pit). Amounts in N$. Not pinned here: the
MSD ceiling N$12 500 (GN 236 of 2026 not held as a file in na/law; existing guards in Y2026/Pit.lean and Social.lean). -/

namespace NaGlobal.PinsO8c
open TaxKernel NaGlobal.Y2026.Pit

def h (w pc i : Int) : HouseholdLine :=
  { id := "p", adults := [{ age := 40, wages := w }], pensionContributions := pc, interest := i }

-- provenance: statute (ITA Sch. 4 para 1 (b), sha8 3b4592cc: «exceeds N$100 000 but does not exceed N$150 000 18 per cent of the amount by which the taxable amount exceeds N$100 000»: 18 % x 23,457 = 4,222.26 -> 4,222)
#guard (k26.computeWith [] (h 123457 0 0)).incomeTax == 4222
-- provenance: statute (Sch. 4 para 1 (c): «N$9 000 plus 25 per cent of the amount by which the taxable amount exceeds N$150 000»: 9,000 + 25 % x 84,567 = 9,000 + 21,141.75 -> 30,141)
#guard (k26.computeWith [] (h 234567 0 0)).incomeTax == 30141
-- provenance: statute (Sch. 4 para 1 (d): «N$59 000 plus 28 per cent of the amount by which the taxable amount exceeds N$350 000»: 59,000 + 28 % x 106,789 = 59,000 + 29,900.92 -> 88,900)
#guard (k26.computeWith [] (h 456789 0 0)).incomeTax == 88900
-- provenance: statute (Sch. 4 para 1 (e): «N$115 000 plus 30 per cent of the amount by which the taxable amount exceeds N$550 000»: 115,000 + 30 % x 128,901 = 115,000 + 38,670.3 -> 153,670)
#guard (k26.computeWith [] (h 678901 0 0)).incomeTax == 153670
-- provenance: statute (Sch. 4 para 1 (f): «N$205 000 plus 32 per cent of the amount by which the taxable amount exceeds N$850 000»: 205,000 + 32 % x 384,567 = 205,000 + 123,061.44 -> 328,061)
#guard (k26.computeWith [] (h 1234567 0 0)).incomeTax == 328061
-- provenance: statute (Sch. 4 para 1 (g): «N$429 000 plus 37 per cent of the amount by which the taxable amount exceeds N$1 550 000»: 429,000 + 37 % x 795,678 = 429,000 + 294,400.86 -> 723,400)
#guard (k26.computeWith [] (h 2345678 0 0)).incomeTax == 723400
-- provenance: statute (Sch. 4 para 1 (a): «does not exceed N$100 000 no tax payable»: 99,999 -> 0)
#guard (k26.computeWith [] (h 99999 0 0)).incomeTax == 0
-- provenance: statute (ITA s. 17 (2): «shall not ... exceed the sum of N$150 000»: 1,000,000 - min(234,567, 150,000) = 850,000 -> 205,000; with 123,456 below the cap: 876,544 -> 205,000 + 32 % x 26,544 = 8,494.08 -> 213,494)
#guard (k26.computeWith [] (h 1000000 234567 0)).incomeTax == 205000 && (k26.computeWith [] (h 1000000 123456 0)).incomeTax == 213494
-- provenance: statute (ITA s. 34A (1): «equal to 10 per cent of any amount of interest»: 10 % x 1,234,567 = 123,456.7 -> 123,456)
#guard ((k26.computeWith [] (h 0 0 1234567)).surtaxes.lookup "interestWithholdingTax") == some 123456

end NaGlobal.PinsO8c
