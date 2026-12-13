import IeGlobal.Y2026.Pit.Model
import IeGlobal.Y2026.Pit.Params

/-!
# Ireland 2026: exact-value checks for literal sites of the 2026 PIT path (O9C)

Each expected value is worked out by hand from the provision quoted (money in cents, rates in basis points), never
from the model's output. Inputs are large and non-round so that a change of one unit in the literal changes the result.
-/

namespace IeTax26.Pins
open IeTax26

/-! ## s. 774(7)(c) age percentages, s. 790A earnings limit €115,000
Wages €135,792.46 exceed the €115,000 limit, contribution €999,999.99 exceeds every limit, so the relief is
pct × 11,500,000 / 10,000: 15 % → 1,725,000; 20 % → 2,300,000; 25 % → 2,875,000; 30 % → 3,450,000;
35 % → 4,025,000; 40 % → 4,600,000. Ages at each step boundary (29/30, 39/40, 49/50, 54/55, 59/60). -/
def pp (age : Nat) : Int := ({ age := age, wages := 13579246, contrib := 99999999 } : Person).pensionRelief
-- provenance: statute (TCA 1997 s. 774(7)(c) "15 per cent ... 40 per cent" by age, s. 790A earnings limit "€115,000"; notes for guidance Part 30)
#guard pp 29 = 1725000
-- provenance: statute (TCA 1997 s. 774(7)(c), s. 790A)
#guard pp 30 = 2300000
-- provenance: statute (TCA 1997 s. 774(7)(c), s. 790A)
#guard pp 39 = 2300000
-- provenance: statute (TCA 1997 s. 774(7)(c), s. 790A)
#guard pp 40 = 2875000
-- provenance: statute (TCA 1997 s. 774(7)(c), s. 790A)
#guard pp 49 = 2875000
-- provenance: statute (TCA 1997 s. 774(7)(c), s. 790A)
#guard pp 50 = 3450000
-- provenance: statute (TCA 1997 s. 774(7)(c), s. 790A)
#guard pp 54 = 3450000
-- provenance: statute (TCA 1997 s. 774(7)(c), s. 790A)
#guard pp 55 = 4025000
-- provenance: statute (TCA 1997 s. 774(7)(c), s. 790A)
#guard pp 59 = 4025000
-- provenance: statute (TCA 1997 s. 774(7)(c), s. 790A)
#guard pp 60 = 4600000

/-! ## Rent tax credit, TCA s. 473B(2)/(13) as amended by FA 2024 s. 5: 20 % of payments up to €5,000 (single),
€10,000 (joint), i.e. caps €1,000 / €2,000. Wages €123,456.78 so the tax far exceeds the credit.
Single, rent €76,543.21: 2000 × 500,000 / 10,000 = 100,000. Single, rent €3,456.78: 2000 × 345,678 / 10,000 =
69,135.6 → 69,135 (integer division). Joint, rents €76,543.21 + €12,345.67: 2000 × 1,000,000 / 10,000 = 200,000.
Joint, rents €4,567.89 + €2,345.67 = 691,356: 2000 × 691,356 / 10,000 = 138,271.2 → 138,271. -/
def rp (r : Int) : Person := { wages := 12345678, rentQualifyingPayments := some r, prsiRuleYear := 2026 }
-- provenance: statute (TCA 1997 s. 473B(2),(13), FA 2024 s. 5: "€5,000", "€1,000")
#guard (singleIT (rp 7654321) false 0 yp2026).rentCredit = 100000
-- provenance: statute (TCA 1997 s. 473B(2), FA 2024 s. 5: standard rate 20 % of the payments)
#guard (singleIT (rp 345678) false 0 yp2026).rentCredit = 69135
-- provenance: statute (TCA 1997 s. 473B(13), FA 2024 s. 5: joint "€10,000", "€2,000")
#guard (jointIT (rp 7654321) (rp 1234567) 0 yp2026).rentCredit = 200000
-- provenance: statute (TCA 1997 s. 473B(2),(13), FA 2024 s. 5)
#guard (jointIT (rp 456789) (rp 234567) 0 yp2026).rentCredit = 138271

/-! ## USC 2026, s. 531AN Table Part 1 (2026 bands 12,012 / 16,688 / 41,344, rates 0.5 / 2 / 3 / 8 %)
Income €123,456.78: 1,201,200×0.5 % + 1,668,800×2 % + 4,134,400×3 % + (12,345,678 − 7,004,400)×8 %
= 6,006 + 33,376 + 124,032 + 427,302.24 = 590,716.24 → 590,716 (rounded down to the cent).
Surcharge s. 531AN(2): same income as Case I profits adds (12,345,678 − 10,000,000)×3 % = 70,370.34;
total 661,086.58 → 661,086.
Aged 72, income €54,321.98 (≤ €60,000, Table Part 2): 1,201,200×0.5 % + 4,230,998×2 % = 6,006 + 84,619.96
= 90,625.96 → 90,625. Aged 69 same income (Part 1): 6,006 + 1,668,800×2 % + (5,432,198 − 2,870,000)×3 %
= 6,006 + 33,376 + 76,865.94 = 116,247.94 → 116,247. -/
-- provenance: statute (TCA 1997 s. 531AN Table Part 1, 2026 bands; 8 % on the remainder)
#guard usc ({ wages := 12345678, prsiRuleYear := 2026 } : Person) yp2026 = 590716
-- provenance: statute (TCA 1997 s. 531AN(2): relevant income above €100,000, excess +3 %)
#guard usc ({ se := 12345678, prsiRuleYear := 2026 } : Person) yp2026 = 661086
-- provenance: statute (TCA 1997 s. 531AN(1), Table Part 2: aged 70 or over, income not over €60,000)
#guard usc ({ age := 72, wages := 5432198, prsiRuleYear := 2026 } : Person) yp2026 = 90625
-- provenance: statute (TCA 1997 s. 531AN Table Part 1 under 70)
#guard usc ({ age := 69, wages := 5432198, prsiRuleYear := 2026 } : Person) yp2026 = 116247

/-! ## PRSI Class A1 2026 (SWCA 2005 s. 13(2); 4.2 % to 30.9.2026, 4.35 % from 1.10.2026, 39 of 52 pay weeks)
Wages €61,234.56: 6,123,456 × (39×420 + 13×435) / (52×10,000) = 259,481.448 → 259,481.
Wages €20,800 (€400 a week, inside the credit band €352.01-€424): weekly credit = €12 − (400 − 352.01)/6 =
€4.0016667; weekly contribution 400×4.2 % − 4.0016667 = 12.7983333 (39 weeks), 400×4.35 % − 4.0016667 =
13.3983333 (13 weeks); year 499.135 + 174.178333 = 673.313333 → 67,331 cents.
Age 66 without the s. 12(1)(a)(ii) continuing facts: 0 (pensionable age, s. 12). -/
-- provenance: statute (SWCA 2005 s. 13(2)(b),(db); SW(MP)A 2024 s. 3 Table: 4.2 % / 4.35 %)
#guard prsiA ({ wages := 6123456, prsiRuleYear := 2026 } : Person) {} yp2026 = 259481
-- provenance: statute (SWCA 2005 s. 13(2)(b): "€12" less one-sixth of the excess over "€352.01")
#guard prsiA ({ wages := 2080000, prsiRuleYear := 2026 } : Person) {} yp2026 = 67331
-- provenance: statute (SWCA 2005 ss. 2, 12: pensionable age 66)
#guard prsiA ({ age := 66, wages := 6123456, prsiRuleYear := 2026 } : Person) {} yp2026 = 0
-- provenance: statute (SWCA 2005 ss. 2, 12: under pensionable age)
#guard prsiA ({ age := 65, wages := 6123456, prsiRuleYear := 2026 } : Person) {} yp2026 = 259481

/-! ## PRSI Class S 2026 (SWCA 2005 s. 21(1)(a), s. 38BA(3): ((9 × 4.2 %) + (3 × 4.35 %)) / 12 = 4.2375 %)
Profits €87,654.32: 8,765,432 × 5,085 / 120,000 = 371,435.18 → 371,435. Profits €12,345.67: 52,314.78 is below the
€650 minimum → 65,000. Director with wages €87,654.32 (inherited fraction 42,375 / 1,000,000 = 4.2375 %):
371,435.18 → 371,435. -/
-- provenance: statute (SWCA 2005 s. 38BA(3) "((A x C) + (B x D))/12"; SW(MP)A 2024 s. 3 Table item 9)
#guard prsiS ({ se := 8765432, prsiRuleYear := 2026 } : Person) yp2026 = 371435
-- provenance: statute (SWCA 2005 s. 21(1)(a): "the amount of €650")
#guard prsiS ({ se := 1234567, prsiRuleYear := 2026 } : Person) yp2026 = 65000
-- provenance: statute (SWCA 2005 s. 21(1)(a),(c), s. 38BA(3): 4.2375 % for 2026)
#guard prsiS ({ director := true, wages := 8765432, prsiRuleYear := 2026 } : Person) yp2026 = 371435

/-! ## Minimum age 16 (SWCA 2005 ss. 3(1)(a),(c), 12(1)(a)(i), 20(1)(a)(i): "over the age of 16" = attained 16)
Aged 15: no contribution. Aged 16 the ordinary values above (Class A1 259,481; Class S 371,435). -/
-- provenance: statute (SWCA 2005 s. 12(1)(a)(i))
#guard prsiA ({ age := 15, wages := 6123456, prsiRuleYear := 2026 } : Person) {} yp2026 = 0
-- provenance: statute (SWCA 2005 s. 12(1)(a)(i))
#guard prsiA ({ age := 16, wages := 6123456, prsiRuleYear := 2026 } : Person) {} yp2026 = 259481
-- provenance: statute (SWCA 2005 s. 20(1)(a)(i))
#guard prsiS ({ age := 15, se := 8765432, prsiRuleYear := 2026 } : Person) yp2026 = 0
-- provenance: statute (SWCA 2005 s. 20(1)(a)(i))
#guard prsiS ({ age := 16, se := 8765432, prsiRuleYear := 2026 } : Person) yp2026 = 371435

/-! ## Continuing contribution after 66 (SWCA 2005 s. 12(1)(a)(ii), s. 20(1)(a)(ii), as replaced by SWMPA 2023
ss. 30/32, from 1 January 2024): born on or after 1 January 1958, under 70, no State pension (contributory) awarded.
Age 67 born 1959 (1959 + 67 = 2026): ordinary Class A1, 259,481 as above. Age 69 born 1957: before 1958, 0. Age 68 born 1958: 259,481.
(The under-70 limit cannot bind in 2026 for a person born in or after 1958.) -/
def cp (age birth : Nat) : Person :=
  { age := age, wages := 6123456, prsiRuleYear := 2026, prsiBirthYear := some birth,
    statePensionContributoryAwarded := some false }
-- provenance: statute (SWCA 2005 s. 12(1)(a)(ii) as replaced by SWMPA 2023 s. 30)
#guard prsiA (cp 67 1959) {} yp2026 = 259481
-- provenance: statute (SWCA 2005 s. 12(1)(a)(ii): "on or after 1 January 1958")
#guard prsiA (cp 69 1957) {} yp2026 = 0
-- provenance: statute (SWCA 2005 s. 12(1)(a)(ii): born 1958, age 68 at the end of 2026, under 70)
#guard prsiA (cp 68 1958) {} yp2026 = 259481

end IeTax26.Pins
