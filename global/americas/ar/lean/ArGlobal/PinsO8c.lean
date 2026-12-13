import ArGlobal.Y2026.Pit.Basic
import ArGlobal.Y2026.Corporate
import ArGlobal.Social

/-! O8C pins (13 Dec 2026): exact-value tests for literals of the 2026 path. Expected values are worked out by
hand from the statute; amounts in centavos; halfUp(n/d) = floor((2n+d)/(2d)). The 2026 ARCA amounts (mni,
especial2, art. 94 scale, art. 73 tramos) are used as held in the model; the ARCA 2026 PDFs were not text-readable
(recorded unread), so these tests pin the statutory formula (rates, 3.8x/twelfth structure, 5 % cap). -/

namespace ArGlobal.PinsO8c
open ArTax26 TaxKernel

-- provenance: statute (exchange/law/AR/ley24241.html a7273aa5 art. 11 «once por ciento (11 %)»; law/ley23660_texact.txt a439243e art. 16 b) «tres por ciento»; Ley 19.032 3 %: 17 % x 8,765,432,100 = 1,490,123,457.00)
#guard wageContrib 87654321 false == 1490123457
-- provenance: statute (Ley 24.241 art. 11 11 % only on wages outside the excluded payer: (600x12x2,987,654,300 + 1100x12x1,753,086,500)/120000 = 372,098,772.6 -> 372,098,773 halfUp)
#guard wageContribWithPartner 29876543 12345678 false == 372098773
-- provenance: statute (Ley 24.241 arts. 11, 34: retiree pays 11 % only; base below the monthly caps: 1100x12x2,987,654,300/120000 = 328,641,973)
#guard (personTax 29876543 0 0 false 0 true 0 0 0 true).2.2 == 328641973
-- provenance: statute (law/lig_actualizado.txt 826e2805 art. 30 c) 2, art. 94: net0 = 8,765,432,100 - 1,490,123,457 = 7,275,308,643; esp = min(2,889,442,256, net wages); twelfth = (601,967,136+2,889,442,256)/12 = 290,950,782; ti = 7,275,308,643 - 3,782,360,174 = 3,492,948,469; tax = 313,151,794 + 23 % x 1,389,690,151 = 646,302,969)
#guard (personTax 87654321 0 0 false 0).2.1 == 3492948469
#guard (personTax 87654321 0 0 false 0).1 == 646302969
-- provenance: statute (lig_actualizado.txt 826e2805 art. 85 c) «CINCO POR CIENTO (5 %) de la ganancia neta»: cap 7,275,308,643 x 5 % = 363,765,432 -> ti 3,129,183,037; tax 313,151,794 + 23 % x 1,025,924,719 = 549,114,479)
#guard (personTax 87654321 0 0 false 0 (donation := 999999999)).2.1 == 3129183037
#guard (personTax 87654321 0 0 false 0 (donation := 999999999)).1 == 549114479
-- provenance: statute (law/ley27541_texact.txt 8b8a1d33 art. 19 b) «Dieciocho por ciento (18%)», art. 22 «$ 7.003,68» x 13: 18 % x (2,345,678,900 - 9,104,784)/100 = 4,205,833.4 -> 4,205,833 pesos)
#guard ArGlobal.Social.employerAr 23456789 == 4205833
-- provenance: statute (lig_actualizado.txt 826e2805 arts. 97 (7 %), 102-103 «TREINTA Y CINCO POR CIENTO (35 %)», 104 c) 2 «CIEN POR CIENTO (100 %)», i) «NOVENTA POR CIENTO (90 %)»: 35 % x 100 % = 3500 bp; 35 % x 90 % = 3150 bp)
#guard ArGlobal.Y2026.Corporate.wht.rules.map (·.rateBp) == [700, 3500, 3150, 3150]

end ArGlobal.PinsO8c
