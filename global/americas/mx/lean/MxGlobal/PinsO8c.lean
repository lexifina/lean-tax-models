import MxGlobal.Y2026.Social
import MxGlobal.Y2026.Pit.Params

/-! O8C pins (13 Dec 2026): exact-value tests for 2026 literals not yet pinned by a statute-derived test. -/

-- provenance: statute (LSS arts. 25 «1.05%», 106 tr.19o «20.40%» cuota fija x UMA and «1.10%» over 3 UMA,
-- 107 «0.70%», 147 «1.75%», 211 «1%», 73 class I «0.54355%»; UMA y2026/research/src/mx/inegi_uma2026.pdf sha8 9c9c4ff3
-- «117.31 pesos mexicanos» «a partir del 1 de febrero de 2026», Jan 2026 at 113.14: arithmetic)
-- Wage 456,789 pesos/yr, daily 456,789/365 = 1,251.48 (between 3 and 25 UMA).
-- Jan: 31 x (0.2040x113.14 + 0.0110x(1251.48-339.42) + 0.0505355x1251.48) = 2,983.19
-- Feb-Dec: 334 x (0.2040x117.31 + 0.0110x(1251.48-351.93) + 0.0505355x1251.48) = 32,379.67
-- total 35,362.86, whole pesos down = 35,362.
#guard MxGlobal.Y2026.Social.employerImss26 456789 == 35362

-- provenance: statute (INEGI comunicado 1/26, y2026/research/src/mx/inegi_uma2026.pdf sha8 9c9c4ff3:
-- diario «117.31 pesos mexicanos», mensual «3 566.22 pesos mexicanos», anual «42 794.64 pesos mexicanos»)
#guard MxTax26.mxY2026.umaDaily == 11731 && MxTax26.mxY2026.umaMonthly == 356622 && MxTax26.mxY2026.umaAnnual == 4279464

-- provenance: statute (Anexo 8 RMF 2026, DOF 28-12-2025, mx/law/dof_anexo8_rmf2026_20251228.txt sha8 1d3a7787, art.152 LISR tarifa
-- row «668,840.15 ... 125,485.07 ... 30.00»: 77,777,777 centavos -> 12,548,507 x 1e4 + 3000 x (77,777,777 - 66,884,015)
-- = 125,485,070,000 + 32,681,286,000 = 158,166,356,000 ticks)
#guard MxTax26.tarifaTicks MxTax26.tarifa152_2026 77777777 == 158166356000
