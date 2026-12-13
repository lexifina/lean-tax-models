import SbGlobal.Model
import SbGlobal.Y2026.Model
/-! Exact-value pins (O4C, 13 Dec 2026). Expected values are worked out by hand from the held texts in `sb/law/`
(ARCHIVE_INDEX): Income Tax Act (Cap. 123) reprint as in force 5 Feb 2024 (s 28(1), s 33, Fifth and Sixth Schedules,
as quoted in SbTax/Basic.lean and SbGlobal/Corporate.lean; IRD 2008 Income Tax Guide), Stamp Duties Act (Cap. 126)
reprint 5 Feb 2024 (`sb_stamp_duties_cap126_reprint20240205.pdf.txt`, Schedule items 8 and 11), Sales Tax Act
(Cap. 125) 2024 (`sb_sales_tax_cap125_2024.pdf`, s 3(1) "10 cents in the dollar"), NPF Act (Cap. 109) Second
Schedule. The same texts are in force for the 2026 key (no amendment in the held reprints). -/
namespace SbGlobal.Pins
open TaxKernel TaxKernel.Global

-- provenance: statute (Cap. 123 s 28(1) "personal exemption ... $30,080.00"; Fifth Schedule 11 % / 23 % / 35 %: wages 87 654 - 30 080 = 57 574; 15 000 x 11 % = 1 650 + 15 000 x 23 % = 3 450 + 27 574 x 35 % = 9 650.9; total 14 750.9 -> 14 750)
#guard (SbTax.out { id := "x", year := 2026, adults := [{ wages := 87654 }] }).incomeTax == 14750
-- provenance: statute (Cap. 123 s 28(1) and Fifth Schedule "$1 to $15,000.00 | $0.11": 41 234 - 30 080 = 11 154 x 11 % = 1 226.94 -> 1 226)
#guard (SbTax.out { id := "x", year := 2026, adults := [{ wages := 41234 }] }).incomeTax == 1226
-- provenance: statute (Cap. 109 Second Schedule employee "five cents in respect of each complete dollar" of the month's wages: 87 654 / 12 = 7 304.50 a month -> 7 304 complete dollars x 0.05 = 365.20; x 12 = 4 382.40 -> 4 382)
#guard (SbTax.out { id := "x", year := 2026, adults := [{ wages := 87654 }] }).employeeSocial == 4382
-- provenance: statute (Fifth Schedule graduated, IRD 2008 Guide "$15 001 to $30 000 $1650 + 23% of excess ... $60 000 and over $15600 + 40% of excess": 22 222 -> 1 650 + 7 222 x 23 % = 1 661.06 -> 3 311; 45 678 -> 5 100 + 15 678 x 35 % = 5 487.3 -> 10 587; 71 234 -> 15 600 + 11 234 x 40 % = 4 493.6 -> 20 093)
#guard [22222, 45678, 71234].map (SbTax.sched.tax Rule.unitDown) == [3311, 10587, 20093]
-- provenance: statute (Cap. 126 Schedule item 11 "exceeds $10,000 but does not exceed $25,000 ... 2% ... exceed $25,000 but does not exceed $50,000 ... 3% ... exceeds $50,000 ... 4%": 12 345 x 2 % = 246.9 -> 246; 25 001 x 3 % = 750.03 -> 750; 50 001 x 4 % = 2 000.04 -> 2 000; 10 000 -> 0; shares "$100": 101 x 2 % = 2.02 -> 2, 100 -> 0)
#guard [SbGlobal.Property.sbDuty 10000 12345, SbGlobal.Property.sbDuty 10000 25001, SbGlobal.Property.sbDuty 10000 50001,
        SbGlobal.Property.sbDuty 10000 10000, SbGlobal.Property.sbDuty 100 101, SbGlobal.Property.sbDuty 100 100] == [246, 750, 2000, 0, 2, 0]
-- provenance: statute (Cap. 126 Schedule item 8(1) annual rental "exceeds $200 but does not exceed $1,000 ... 1.75% ... exceeds $1,000 but does not exceed $10,000 ... 2.25% ... over $10,000 ... 2.75%")
#guard [200, 201, 1000, 1001, 10000, 10001].map SbGlobal.Property.leaseRentRateBp == [0, 175, 175, 225, 225, 275]
-- provenance: statute (Cap. 126 Schedule item 8(2) premium "exceeds $5,000 but does not exceed $20,000 ... 2.25% ... exceeds $20,000 but does not exceed $50,000 ... 3.25% ... exceeds $50,000 ... 4.25%")
#guard [5000, 5001, 20000, 20001, 50000, 50001].map SbGlobal.Property.leasePremiumRateBp == [0, 225, 225, 325, 325, 425]
-- provenance: statute (Cap. 125 s 3(1), Schedule One items 1-2 "10 cents in the dollar", tax inside a tax-inclusive price: 12 347 x 10 / 110 = 1 122.45 -> 1 122)
#guard SbGlobal.Consumption.vat.embedded { good := .restaurants, amount := 12347 } == 1122
-- provenance: statute (Cap. 123 s 33(1) "30 cents in the dollar": 123 457 x 30 % = 37 037.1 -> 37 037)
#guard SbGlobal.Corporate.cit.citTax { profit := 123457 } == 37037
-- provenance: statute (Cap. 123 s 34, Sixth Schedule, IRD 2008 Guide table: services 20 % of 12 347 = 2 469.4 -> 2 469; royalties 15 % = 1 852.05 -> 1 852; dividends s 36(1)(b) 30 % = 3 704.1 -> 3 704; interest 15 % -> 1 852)
#guard [IncomeKind.services, .royalty, .dividend, .interest].map (fun k => SbGlobal.Corporate.wht.amount { kind := k, amount := 12347 }) == [2469, 1852, 3704, 1852]

end SbGlobal.Pins
