import MhGlobal.Y2026.Corporate
import MhGlobal.Y2026.Pit.Basic
import MhGlobal.SoleTrade
import MhGlobal.Y2026.Model
import MhGlobal.Housing
import MhGlobal.HealthFund
import MhGlobal.FoodEntry
import MhGlobal.ServiceFees
/-! O7C pins (13 Dec 2026): exact-value tests for literals the +1 probe left alive (probe/mh.survivors.tsv). -/
open TaxKernel TaxKernel.Global

/- Company, event 1 July 2026 (before the Net Profit Tax Act 2025 applies, s. 49 (2): tax years from 1 Oct 2026).
   Income Tax Act 1989 s. 117 (law/mh_mirc48c1_s117_gl_20261213.md, sha 44ac… blob; file sha in SHA256SUMS):
   "a non-resident tax of ten percent (10%) on the gross income": 10 % x 98 765 = 9 876.5 -> 9 876 (rounded down).
   s. 109 (law/mh_mirc48c1_s109_gl_20261213.md, sha 970e082f…): "$80 per year ... which does not exceed $10,000 per
   year; ... three percent (3%) per year ... in excess of $10,000": 80 + 3 % x (987 654 - 10 000) = 80 + 29 329.62
   = 29 409.62 -> 29 409. -/
-- provenance: statute (Income Tax Act 1989 ss. 109, 117; arithmetic above)
#guard MhGlobal.Y2026.Corporate.dues (MhGlobal.Y2026.Corporate.gl "{\"id\":\"c\",\"schema\":\"global/2.0\",\"entity\":\"company\",\"date\":\"2026-07-01\",\"company\":{\"turnover\":987654,\"profit\":1,\"paymentsAbroad\":[{\"kind\":\"services\",\"amount\":98765}]}}") == [("Non-resident tax (Income Tax Act 1989 § 117)", 9876), ("Tax on gross revenues (§ 109)", 29409)]

/- Social Security Act 1990 (49 MIRC ch. 1), law/mh_mirc49c1_s129_gl_20261213.md s. 129 (1) "(d) from March 6, 2017,
   and thereafter 8%"; s. 103 (k) (law/mh_mirc49c1_s103_gl_20261213.md) covered earnings "ten thousand dollars
   (US$10,000)" a quarter. Annual 54 321, cap 4 x 10 000 = 40 000: 8 % x 40 000 = 3 200. Uncapped below the cap:
   8 % x 39 999 = 3 199.92 -> 3 199 (rounded down). -/
-- provenance: statute (49 MIRC ch. 1 ss. 103 (k), 129 (1)(d); arithmetic above)
#guard MhTax26.ssEmployee true 54321 == 3200 && MhTax26.ssEmployee true 39999 == 3199

/- Sole trader, quarterly gross receipts 12 340, 15 000, 5 008, 20 000 (no other worker).
   Retirement: s. 103 (k) cap 10 000 a quarter; deemed earnings 75 % of gross (as in Health Fund Act s. 202 (gg),
   law/mh_mirc7c2_s202_216_217_gl_20261213.md "seventy-five per cent (75%) of his gross revenues"); 8 % worker
   (s. 129 (1)(d)) + 8 % employer (s. 130 (d), law/mh_mirc49c1_s130_gl_20261213.md "from March 6, 2017, and thereafter
   8%") = 16 %. Quarters 75 %: 9 255, 11 250, 3 756, 15 000 (only 15 000 exceeds the cap and counts as 10 000):
   9 255 + 10 000 + 3 756 + 10 000 = 33 011; 16 % x 33 011 = 5 281.76 -> 5 281.
   Health Fund: s. 202 (h) cap "maximum of five thousand dollars (US$5,000)" a quarter; ss. 216 (1), 217 (1) "three
   and one half per cent" each = 7 %: 5 000 + 5 000 + 3 756 + 5 000 = 18 756; 7 % x 18 756 = 1 312.92 -> 1 312. -/
-- provenance: statute (49 MIRC ch. 1 ss. 103 (k), 129, 130; 7 MIRC ch. 2 ss. 202 (gg),(h), 216, 217; arithmetic above)
#guard (MhGlobal.SoleTrade.fund ⟨52348, some [12340, 15000, 5008, 20000]⟩ MhGlobal.SoleTrade.retirementQuarterCap MhGlobal.SoleTrade.retirementPct "L" "e" "s").1.map (·.due) == [5281]
-- provenance: statute (7 MIRC ch. 2 ss. 202 (gg),(h), 216, 217; arithmetic above)
#guard (MhGlobal.SoleTrade.fund ⟨52348, some [12340, 15000, 5008, 20000]⟩ MhGlobal.SoleTrade.healthQuarterCap MhGlobal.SoleTrade.healthPct "L" "e" "s").1.map (·.due) == [1312]

/- Net Profit Tax Act 2025 s. 706 (law/mh_mirc48c7i_s706_gl_20261213.md): "$80" on the first $10,000 and "3%" of gross
   revenue above $10,000: 80 + 3 % x (287 654 - 10 000) = 80 + 8 329.62 = 8 409.62 -> 8 409. -/
-- provenance: statute (48 MIRC ch. 7I s. 706; arithmetic above)
#guard MhGlobal.Y2026.grossRevenueTax 287654 == 8409

/- Income Tax Act 1989 s. 102 (law/mh_mirc48c1_s102_gl_20261213.md): employer housing "more than nine thousand
   dollars ($9,000) per annum, the excess amount shall be considered wages": 12 345 - 9 000 = 3 345. -/
-- provenance: statute (48 MIRC ch. 1 s. 102; arithmetic above)
#guard (MhGlobal.Housing.wageChange (Lean.Json.mkObj [("employerHousingValue", (12345 : Int))]) { wages := 50000 }).toOption == some 3345

/- Health Fund Act s. 202 (h) "maximum of five thousand dollars (US$5,000)" a quarter: quarters 6 001, 4 000, 5 000,
   7 345 -> 5 000 + 4 000 + 5 000 + 5 000 = 19 000; no quarters, annual 54 321 -> 4 x 5 000 = 20 000.
   ss. 216 (1) + 217 (1) "three and one half per cent" each: 3.5 % x 54 321 = 1 901.235 -> 1 901. -/
-- provenance: statute (7 MIRC ch. 2 ss. 202 (h), 216, 217; arithmetic above)
#guard (MhGlobal.HealthFund.coveredWages 2026 (Lean.Json.mkObj [("healthFundQuarterlyEarnings", Lean.Json.mkObj [("q1", (6001 : Int)), ("q2", (4000 : Int)), ("q3", (5000 : Int)), ("q4", (7345 : Int))])]) 60000).toOption == some 19000
-- provenance: statute (7 MIRC ch. 2 s. 202 (h); arithmetic above)
#guard (MhGlobal.HealthFund.coveredWages 2026 (Lean.Json.mkObj []) 54321).toOption == some 20000
-- provenance: statute (7 MIRC ch. 2 ss. 216 (1), 217 (1); arithmetic above)
#guard MhGlobal.HealthFund.contribution 54321 == 1901

/- Net Profit Tax Act 2025 s. 708 (2)(b) (law/mh_mirc48c7i_s708_gl_20261213.md) "for interest, royalty ... or a fee
   for the provision of professional or other independent services, 10%": company dated 1 Nov 2026,
   10 % x 12 345 = 1 234.5 -> 1 234; 10 % x 23 457 = 2 345.7 -> 2 345; 10 % x 34 567 = 3 456.7 -> 3 456.
   Before 1 Oct 2026, Income Tax Act s. 117 "ten percent (10%)": 10 % x 12 345 -> 1 234. -/
-- provenance: statute (48 MIRC ch. 7I s. 708 (2)(b); arithmetic above)
#guard (MhGlobal.Y2026.Corporate.dues (MhGlobal.Y2026.Corporate.gl "{\"id\":\"c\",\"schema\":\"global/2.0\",\"entity\":\"company\",\"date\":\"2026-11-01\",\"company\":{\"turnover\":987654,\"profit\":1,\"paymentsAbroad\":[{\"kind\":\"services\",\"amount\":12345},{\"kind\":\"interest\",\"amount\":23457},{\"kind\":\"royalty\",\"amount\":34567}]}}")).map (·.2) == [1234, 2345, 3456]
-- provenance: statute (Income Tax Act 1989 s. 117; arithmetic above)
#guard (MhGlobal.Y2026.Corporate.dues (MhGlobal.Y2026.Corporate.gl "{\"id\":\"c\",\"schema\":\"global/2.0\",\"entity\":\"company\",\"date\":\"2026-07-01\",\"company\":{\"turnover\":987654,\"profit\":1,\"paymentsAbroad\":[{\"kind\":\"services\",\"amount\":12345}]}}")).map (·.2) == [1234, 29409]

/- s. 708 (2)(c) "for a management fee, 16%"; (2)(b) professional services 10 %; pending interest exemption 10 %. -/
-- provenance: statute (48 MIRC ch. 7I s. 708 (2)(b),(c))
#guard (match MhGlobal.ServiceFees.treatment (Lean.Json.mkObj [("resident", true)]) (Lean.Json.mkObj [("serviceCategory", "management"), ("mhServiceFacts", Lean.Json.mkObj [])]) true with | .rate bp _ _ => bp == 1600 | _ => false)
-- provenance: statute (48 MIRC ch. 7I s. 708 (2)(b))
#guard (match MhGlobal.ServiceFees.treatment (Lean.Json.mkObj [("resident", true)]) (Lean.Json.mkObj [("serviceCategory", "professional"), ("mhServiceFacts", Lean.Json.mkObj [])]) true with | .rate bp _ _ => bp == 1000 | _ => false)
-- provenance: statute (48 MIRC ch. 7I ss. 708 (2)(b), 711 (1)(d))
#guard (match MhGlobal.ServiceFees.capitalTreatment (Lean.Json.mkObj [("resident", true)]) (Lean.Json.mkObj [("amount", (5000 : Int)), ("mhCapitalPaymentFacts", Lean.Json.mkObj [("interestDecision", "pending")])]) .interest true with | .rate bp _ _ => bp == 1000 | _ => false)

/- Calendar for dated entries (property): last day of each month of 2026 valid, the day after invalid; 2026 is not a
   leap year, so 29 February is invalid. -/
-- provenance: property (Gregorian calendar, 2026 not a leap year)
#guard ["2026-01-31","2026-01-32","2026-02-28","2026-02-29","2026-03-31","2026-03-32","2026-04-30","2026-04-31","2026-05-31","2026-05-32","2026-06-30","2026-06-31","2026-07-31","2026-07-32","2026-08-31","2026-08-32","2026-09-30","2026-09-31","2026-10-31","2026-10-32","2026-11-30","2026-11-31","2026-12-31","2026-12-32"].map (MhGlobal.FoodEntry.validDate 2026) == [true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false]
-- provenance: property (Gregorian calendar, 2024 a leap year)
#guard MhGlobal.FoodEntry.validDate 2024 "2024-02-29" && !MhGlobal.FoodEntry.validDate 2024 "2024-02-30"
