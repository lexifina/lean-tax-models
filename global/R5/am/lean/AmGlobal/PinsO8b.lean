import AmGlobal.Vehicles
import AmGlobal.Y2026.Consumption
import AmGlobal.Y2026.Pit
import AmGlobal.Property
import AmGlobal.CxeConcepts

/-! # Armenia 2026: exact-value pins for literal sites (O8b, 13 Dec 2026)
Expected values worked out by hand from the held texts:
`law/am_tc_en_arlis229632.txt` (Tax Code, English, arlis 229632; sha256 ecf06b69...a60a25) and
`law/am_decree1566n_2026_arlis203345.txt` (Decree 1566-N, ed. 19.02.2026 N 186-N; sha256 a977c97a...1273). -/

namespace AmGlobal.PinsO8b
open TaxKernel TaxKernel.Global AmGlobal

/- Vehicle property tax, Tax Code art. 244(1)-(2), (4)-(5), (7) (in force 2026). `vptFull` is AMD x 100 per hp x 100.
   (1)(1)a "1-120 (inclusive) horsepower — AMD 200 per horsepower": 115.6 hp -> 200 x 11 560 = 2 312 000.
   (1)(1)b "121-250 ... AMD 300 per horsepower, as well as additional AMD 1 000 per each horsepower exceeding 150":
     121 hp -> 300 x 12 100 = 3 630 000; 136 hp -> 300 x 13 600 = 4 080 000; 231.2 hp -> 6 936 000 + 1 000 x 8 120 = 15 056 000.
   (1)(1)c "251 and more ... AMD 500 ... additional AMD 1 000 ... exceeding 150": 272 hp -> 13 600 000 + 12 200 000 = 25 800 000.
   (1)(2) "10 and more seats ... 1-200 (inclusive) — AMD 100; 201 and more — AMD 200": 190.4 hp -> 1 904 000; 217.6 hp -> 4 352 000.
   (2) "motorcycles ... AMD 40 per each horsepower": 50.32 hp -> 201 280. -/
-- provenance: statute (Tax Code art. 244(1)(1)a, law/am_tc_en_arlis229632.txt l.5491)
#guard vptFull .car 5 11560 == 2312000
-- provenance: statute (Tax Code art. 244(1)(1)b, l.5492)
#guard vptFull .car 5 12100 == 3630000
-- provenance: statute (Tax Code art. 244(1)(1)b, l.5492)
#guard vptFull .car 5 13600 == 4080000
-- provenance: statute (Tax Code art. 244(1)(1)b, l.5492)
#guard vptFull .car 5 23120 == 15056000
-- provenance: statute (Tax Code art. 244(1)(1)c, l.5493)
#guard vptFull .car 5 27200 == 25800000
-- provenance: statute (Tax Code art. 244(1)(2)a, l.5495)
#guard vptFull .car 10 19040 == 1904000
-- provenance: statute (Tax Code art. 244(1)(2)b, l.5496)
#guard vptFull .car 10 21760 == 4352000
-- provenance: statute (Tax Code art. 244(2), l.5497)
#guard vptFull .motorcycle (-1) 5032 == 201280

/- art. 244(4) "release date ... and each of the two tax years following it ... 100 percent"; (5) "third and each
   subsequent tax year ... reduced in the amount of 10 percent ... but not more than 50 percent" (cumulative per year).
   2026 / release 2024 -> 100; 2023 -> 90; 2020 -> 100 - 10 x 4 = 60; 2010 -> 50 (cap). -/
-- provenance: statute (Tax Code art. 244(4)-(5), l.5499-5500)
#guard vptAgePct 2026 2024 == 100
-- provenance: statute (Tax Code art. 244(4)-(5), l.5499-5500)
#guard vptAgePct 2026 2023 == 90
-- provenance: statute (Tax Code art. 244(4)-(5), l.5499-5500)
#guard vptAgePct 2026 2020 == 60
-- provenance: statute (Tax Code art. 244(5), l.5500)
#guard vptAgePct 2026 2010 == 50
/- art. 244(7) "coefficient 1.36": 100 kW = 136 hp car, 5 seats, released 2020, tax year 2026:
   136 x 300 = 40 800 x 60 % = 24 480 AMD (12 months); 6 months -> 12 240. -/
-- provenance: statute (Tax Code art. 244(1)(1)b, (5), (7), l.5492-5502)
#guard vptAmount 2026 { kind := .car, engineKw := 100, seats := 5, firstRegYear := 2020 } == 24480
-- provenance: statute (Tax Code art. 244(1)(1)b, (5), (7); months held pro rata)
#guard vptAmount 2026 { kind := .car, engineKw := 100, seats := 5, firstRegYear := 2020, months := 6 } == 12240

/- Environmental tax, art. 168(1)(2) table (AMD per hp x 10): <=50 hp 2,5; 51-80 5; 81-100 7,5; 101-150 10;
   151-200 12,5; 201-250 15; 251-300 17,5; 301+ 25. -/
-- provenance: statute (Tax Code art. 168(1)(2) table, l.3180-3268)
#guard envBase10 4488 == 25 ∧ envBase10 7480 == 50 ∧ envBase10 9520 == 75 ∧ envBase10 13600 == 100
-- provenance: statute (Tax Code art. 168(1)(2) table, l.3180-3268)
#guard envBase10 19040 == 125 ∧ envBase10 23120 == 150 ∧ envBase10 28560 == 175 ∧ envBase10 31280 == 250
/- year columns: 1st-3rd year x1, 4th x1,2, 5th x1,4, 6th x1,6, 7th x1,8, 8th and later x2 (production year = year 1).
   2026/2024 = 3rd year -> 10; 2026/2023 = 4th -> 12; 2026/2020 = 7th -> 18; 2026/2010 -> 20. -/
-- provenance: statute (Tax Code art. 168(1)(2) table columns, l.3180-3268)
#guard envYearFactor10 2026 2024 == 10 ∧ envYearFactor10 2026 2023 == 12 ∧ envYearFactor10 2026 2020 == 18 ∧ envYearFactor10 2026 2010 == 20
/- 136 hp (101-150 band, AMD 10/hp), 7th year x1,8: 136 x 10 x 1,8 = 2 448 AMD. -/
-- provenance: statute (Tax Code art. 168(1)(2), kW x 1,36 l.3268)
#guard envAmount 2026 { kind := .car, engineKw := 100, seats := 5, firstRegYear := 2020 } == 2448

/- Spirits excise 2026, art. 88(1) row 2 AMD 4 600/litre and art. 88(3) "+AMD 7.5 ... for each full percentage point
   exceeding 40 percent" (l.1814). 2 litres: 41 % -> 2 x 4 607,5 = 9 215; 45,5 % -> 5 full points -> 2 x 4 637,5 = 9 275;
   50 % -> 10 points -> 2 x 4 675 = 9 350. -/
-- provenance: statute (Tax Code art. 88(1) row 2, 88(3), l.1814)
#guard Y2026.spiritsDuty26 { good := .spirits, amount := 20000, quantity := 2000, abvBp := 4100 } == 9215
-- provenance: statute (Tax Code art. 88(1) row 2, 88(3), l.1814)
#guard Y2026.spiritsDuty26 { good := .spirits, amount := 20000, quantity := 2000, abvBp := 4550 } == 9275
-- provenance: statute (Tax Code art. 88(1) row 2, 88(3), l.1814)
#guard Y2026.spiritsDuty26 { good := .spirits, amount := 20000, quantity := 2000, abvBp := 5000 } == 9350

/- Income tax, art. 150(7) "rentals ... 10 percent ... exceeding AMD 60 million ... additional ... 10 percent":
   73 000 000 -> 7 300 000 + 1 300 000 = 8 600 000. art. 150(5.1) "bank deposit ... 10 percent": 1 234 567 -> 123 456,7 -> 123 457. -/
-- provenance: statute (Tax Code art. 150(7), l.2870)
#guard AmTax.pct AmTax.rentRate 73000000 + AmTax.pct AmTax.rentRate (pos (73000000 - AmTax.rentExtraFrom)) == 8600000
-- provenance: statute (Tax Code art. 150(5.1), l.2868)
#guard AmTax.pct AmTax.depositRate 1234567 == 123457

/- Property tax on residential-development land, art. 229(1)(2)(a) "0.6 percent" (l.5275), 2026 at 100 %:
   12 345 678 x 0,6 % = 74 074,07 -> 74 074. -/
-- provenance: statute (Tax Code art. 229(1)(2)(a), l.5275)
#guard phaseIn 2026 (divR .down (60 * 12345678) 10000) == 74074

/- Profit tax donations cap, art. 123(1)(5) "not more than 0.25 percent of the gross income" (l.2448): 25 bp. -/
-- provenance: statute (Tax Code art. 123(1)(5), l.2448)
#guard (CxeConcepts.params26.don.map (·.capTurnoverBp)) == some 25

/- Childcare benefit 2026, Decree 1566-N pt. 2(1) "31600 դրամ, եթե ծնողը չի գտնվում ... խնամքի արձակուրդում";
   pt. 2(2) 50 % of the 75 000 minimum wage = 37 500 on childcare leave; Annex pt. 3 rural parent on leave gets
   2(1) and 2(2) "միաժամանակ" = 69 100. Age 1: 12 months -> 829 200 (rural, leave), 450 000 (leave); age 0: 9 months x
   31 600 = 284 400 (70-day waiting period, HO-154-N art. 28.3(1)(3)). -/
def hLeaveRural : HouseholdLine := { id := "ccr", year := 2026, children := [{ age := 1 }], raw := Lean.Json.mkObj [("childcareLeave", Lean.Json.bool true), ("rural", Lean.Json.bool true)] }
def hLeave : HouseholdLine := { id := "ccl", year := 2026, children := [{ age := 1 }], raw := Lean.Json.mkObj [("childcareLeave", Lean.Json.bool true)] }
def hBaby : HouseholdLine := { id := "ccb", year := 2026, children := [{ age := 0 }] }
-- provenance: statute (Decree 1566-N pt. 2(1), 2(2), Annex pt. 3, law/am_decree1566n_2026_arlis203345.txt l.20-21, 45)
#guard Y2026.Pit.childcareBenefit26 hLeaveRural == 829200
-- provenance: statute (Decree 1566-N pt. 2(2), l.21)
#guard Y2026.Pit.childcareBenefit26 hLeave == 450000
-- provenance: statute (Decree 1566-N pt. 2(1), l.20; HO-154-N art. 28.3(1)(3) 9 months)
#guard Y2026.Pit.childcareBenefit26 hBaby == 284400

/- School-age textbook credit range 6-17 (model rule; HO-160-N text not held): boundary pins only. -/
-- provenance: property (boundaries of the documented 6-17 range; statute text not held)
#guard Y2026.Pit.isSchoolChild 17 && !Y2026.Pit.isSchoolChild 18 && Y2026.Pit.isSchoolChild 6 && !Y2026.Pit.isSchoolChild 5

end AmGlobal.PinsO8b
