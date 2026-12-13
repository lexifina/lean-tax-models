import CrGlobal.Model
import CrGlobal.Y2026.Model
import CrGlobal.Corporate

/-! # CR pins (O8C): exact-value tests of 2026 literal sites; expected values from the statute and hand arithmetic.
Law texts: cr/law/dec45333_2025_sinalevi_v148657_20261211.txt (sha256 0d773773, DE 45333-H, «Rige a partir del primero
de enero de dos mil veintiséis»), cr/law/cr_ley7092_art31ter_gl_20261212.md (sha256 666d0460), cr/law/
cr_ley7092_art29_gl_20261212.md (sha256 917d1cbf), cr/law/ley7983_sinalevi_v145867.json (art. 71).
Unread for 2026 (not pinned here): CCSS SEM / IVM / Banco Popular employee rates (no held Reglamento text). -/

namespace CrGlobal.PinsO8c
open CrTax26

-- provenance: statute (DE 45333-H art. 1, sha8 0d773773: «hasta ¢918.000,00 ... no estarán sujetas», 10 % to 1.347.000, 15 % to 2.364.000, 20 % to 4.727.000; Ley 2412 aguinaldo exempt: s = 31,234,567 / 13 = 2,402,659; 42,900 + 152,550 + 20 % x 38,659 = 7,731.8 -> 203,182; x 12 = 2,438,184)
#guard (person true 31234567 0 0 0 0 0 0 0 false).salaryTax == 2438184
-- provenance: statute (Ley 2412 / Ley 7092 art. 35 b): the 13th payment = 31,234,567 / 13 = 2,402,659 exactly)
#guard (person true 31234567 0 0 0 0 0 0 0 false).aguinaldoExempt == 2402659
-- provenance: statute (DE 45333-H art. 2, sha8 0d773773: «Por cada hijo, la suma de mil setecientos diez colones (¢1.710,00)», «Por el cónyuge ... (¢2.590,00)»: 203,182 - 2 x 1,710 - 2,590 = 197,172; x 12 = 2,366,064)
#guard (person true 31234567 0 0 0 0 0 0 2 true).salaryTax == 2366064
-- provenance: statute (DE 45333-H art. 1 e) «Sobre el exceso de ¢4.727.000,00 ... veinticinco por ciento (25%)»; no aguinaldo: s = 61,234,567 / 12 = 5,102,880; 42,900 + 152,550 + 472,600 + 25 % x 375,880 = 93,970 -> 762,020; x 12 = 9,144,240)
#guard (person false 61234567 0 0 0 0 0 0 0 false).salaryTax == 9144240
-- provenance: statute (Ley 7983 art. 71 (SINALEVI v145867): contributions deductible up to 10 % of gross salary: cap 10 % x 12 x 2,402,659 = 2,883,190; (28,831,908 - 2,883,190) / 12 = 2,162,393)
#guard (person true 31234567 0 0 0 0 0 0 0 false 5000000 0).salary == 2162393
-- provenance: statute (Ley 7092 art. 32 ch), DE 45333-H art. 1: pension 30,000,000 / 12 = 2,500,000; 42,900 + 152,550 + 20 % x 136,000 = 27,200 -> 222,650; x 12 = 2,671,800)
#guard (person true 0 30000000 0 0 0 0 0 0 false).pensionTax == 2671800
-- provenance: statute (DE 45333-H art. 4, sha8 0d773773: «hasta ¢6.244.000,00 ... no estarán sujetas», 10 % to 8.329.000, 15 % to 10.414.000, 20 % to 20.872.000; Ley 7092 art. 8 q) donations up to 10 %: deduction min(3,000,000, 1,234,567); net 11,111,111; 208,500 + 312,750 + 20 % x 697,111 = 139,422.2 -> 660,672)
#guard (person true 0 0 12345678 0 0 0 0 0 false 0 3000000).profitTax == 660672
-- provenance: statute (DE 45333-H art. 5, sha8 0d773773: «Por cada hijo ... (¢20.520,00) anuales», «Por el cónyuge ... (¢31.080,00) anuales»: 660,672 - 2 x 20,520 - 31,080 = 588,552)
#guard (person true 0 0 12345678 0 0 0 0 2 true 0 3000000).profitTax == 588552
-- provenance: statute (DE 45333-H art. 4 v) «Sobre el exceso de ¢20.872.000,00 ... veinticinco por ciento (25%)»: SE 23,456,789: 208,500 + 312,750 + 20 % x 10,458,000 = 2,091,600 + 25 % x 2,584,789 = 646,197.25 -> 3,259,047)
#guard (person true 0 0 23456789 0 0 0 0 0 false).profitTax == 3259047
-- provenance: statute (Ley 7092 art. 15 c) last para. (Ley 8114 art. 21 b)), as the model reads it: a salaried person who used the full 918,000 x 12 = 11,016,000 exempt band pays 10 % from the first colón: 10 % x 5,000,000 = 500,000)
#guard (person false 12000000 0 5000000 0 0 0 0 0 false).profitTax == 500000
-- provenance: statute (Ley 7092 art. 31 ter, sha8 666d0460: 15 % on capital income: 15 % x 1,234,567 = 185,185.05 -> 185,185)
#guard (person true 0 0 0 1234567 0 0 0 0 false).capitalTax == 185185
-- provenance: statute (Ley 7092 art. 31 ter, sha8 666d0460: 15 % on dividends: 15 % x 7,654,321 = 1,148,148.15 -> 1,148,148)
#guard (person true 0 0 0 0 7654321 0 0 0 false).capitalTax == 1148148
-- provenance: statute (Ley 7092 art. 29.3, sha8 917d1cbf: 15 % lump deduction on rent; art. 31 ter 15 %: 12,345,678 - 1,851,851 = 10,493,827; x 15 % = 1,574,074.05 -> 1,574,074)
#guard (person true 0 0 0 0 0 0 12345678 0 false).capitalTax == 1574074
-- provenance: statute (DE 45333-H art. 3, sha8 0d773773: 5 % to 5.621.000, 10 % to 8.433.000, 15 % to 11.243.000, 20 % above: 281,050 + 281,200 + 421,500 + 20 % x 1,102,678 = 220,535.6 -> 1,204,285 (kernel CIT rounds down))
#guard (CrGlobal.Corporate.smallRegime 2026).citTax { profit := 12345678, turnover := 100000000 } == 1204285
-- provenance: statute (DE 45333-H art. 3 b) «cuya renta bruta no supere la suma de ... (¢119.174.000,00)»: one colón above is out)
#guard CrGlobal.Corporate.smallEligible 2026 { turnover := 119174001 } == false
#guard CrGlobal.Corporate.smallEligible 2026 { turnover := 119174000 }

end CrGlobal.PinsO8c
