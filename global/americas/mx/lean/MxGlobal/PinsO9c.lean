import MxGlobal.Y2026.Social

/-! O9C pins (13 Dec 2026): exact-value tests for 2026 literals the +1 probe did not break. -/

-- provenance: statute (LSS arts. 25 «1.05%», 106 tr.19o «20.40%» of UMA and «1.10%» over 3 UMA, 107 «0.70%»,
-- 147 «1.75%», 211 «1%», 73 class I «0.54355%»; UMA y2026/research/src/mx/inegi_uma2026.pdf sha8 9c9c4ff3
-- «117.31 pesos mexicanos» «a partir del 1 de febrero de 2026», January 2026 at the 2025 value 113.14: arithmetic)
-- Wage 456,791 pesos/yr, daily 456,791/365 = 1,251.482192 (between 3 and 25 UMA); SBC rate 5.04355 %.
-- Jan: 31 x (0.2040x113.14 + 0.0110x(1251.482192-339.42) + 0.0504355x1251.482192)
--    = 31 x (23.08056 + 10.03268 + 63.11913) = 2,983.2036
-- Feb-Dec: 334 x (0.2040x117.31 + 0.0110x(1251.482192-351.93) + 0.0504355x1251.482192)
--    = 334 x (23.93124 + 9.89507 + 63.11913) = 32,379.7784
-- total 35,362.982, whole pesos down = 35,362. A January UMA of 113.15, a later UMA of 117.32 or a rate one
-- ten-millionth higher each give 35,363.
#guard MxGlobal.Y2026.Social.employerImss26 456791 == 35362
