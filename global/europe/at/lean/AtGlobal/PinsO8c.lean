import AtGlobal.Y2026.Other
import AtGlobal.Y2026.Tobacco

/-! # AT pins (O8C): exact-value tests of 2026 literal sites; expected values from the statute and hand arithmetic
(vehicle amounts in whole euro a year, cents truncated as the model books them; tobacco in euro).
Law texts: at/law/versstg_2026-07-01_20261211.txt (RIS VersStG 1953, Fassung 01.07.2026, sha8 9b1a2938),
at/law/tabstg_2026-07-01_20261211.txt (RIS Tabaksteuergesetz 2022, Fassung 01.07.2026, sha8 c5d94f57).
Unread here: the § 4 (3) TabStG minimum 181,8214 EUR/1000 (derived from the published weighted average price, not
written in the statute); the tests below use inputs where the ordinary tax exceeds it. -/

namespace AtGlobal.PinsO8c
open TaxKernel TaxKernel.Global AtGlobal.Y2026.Other

-- provenance: statute (VersStG § 6 (1) Z 2 lit. c sublit. bb, cc, sha8 9b1a2938: «0,72 Euro je Kilowatt», Abzugsbetrag table column 2026: 59 kW, 97 g/km: petrol, first registration 2026, 137 kW, 163 g: (137 - 59 = 78) + (163 - 97 = 66) = 144 x 0,72 x 12 = 1 244,16 -> 1 244)
#guard first veh26 2026 { vCar26 with engineKw := 137, co2GKm := 163 } == some 1244
-- provenance: statute (same, sublit. aa, cc: weighted combined CO2 deduction 2026 «24» g/km: plug-in hybrid 2026, 83 kW, 41 g: (83 - 59 = 24) + (41 - 24 = 17) = 41 x 8,64 = 354,24 -> 354)
#guard first veh26 2026 { vPhev26 with engineKw := 83, co2GKm := 41 } == some 354
-- provenance: statute (lit. a: «um 45 Kilowatt verringerten», «ersten 35 Kilowatt 0,25», «nächsten 25 Kilowatt 0,35», «darüber hinausgehenden Kilowatt 0,45»; «um 900 Kilogramm verringerten», «ersten 500 Kilogramm 0,015», «nächsten 700 Kilogramm 0,030», «darüber hinausgehenden Kilogramm 0,045»: 123 kW, 2 345 kg: kW 78 -> 35 x 0,25 + 25 x 0,35 + 18 x 0,45 = 25,60; kg 1 445 -> 7,50 + 21,00 + 245 x 0,045 = 39,525; 65,125 x 12 = 781,50 -> 781)
#guard first veh26 2026 { vEv with engineKw := 123, massKg := 2345 } == some 781
-- provenance: statute (lit. b: «um 24 Kilowatt verringerten», «ersten 66 Kilowatt 0,62», «weiteren 20 Kilowatt 0,66», «darüber hinausgehenden Kilowatt 0,75»: diesel 2015, 150 kW: 126 -> 66 x 0,62 + 20 x 0,66 + 40 x 0,75 = 40,92 + 13,20 + 30,00 = 84,12 x 12 = 1 009,44 -> 1 009)
#guard first veh26 2026 { vOld with engineKw := 150 } == some 1009

-- provenance: statute (TabStG § 4 (1) Z 1, sha8 c5d94f57: «nach dem 31. Jänner 2026 und vor dem 1. Februar 2027 entsteht, 32% des Kleinverkaufspreises und 85,50 Euro je 1 000 Stück»: 7 654,321 cigarettes for 2 345 EUR: 0,32 x 2 345 = 750,40 + 7,654321 x 85,50 = 654,444 -> 1 404,84 -> 1 404; minimum 7,654321 x 181,8214 = 1 391,7 lower)
#guard AtGlobal.Y2026.Tobacco.cigaretteDue26 { good := .cigarettes, amount := 2345, quantity := 7654321 } false == 1404
-- provenance: statute (same: «nach dem 31. März 2025 und vor dem 1. Februar 2026 entsteht, 32% des Kleinverkaufspreises und 83,50 Euro je 1 000 Stück»: 750,40 + 7,654321 x 83,50 = 639,136 -> 1 389,54 -> 1 389; minimum 7,654321 x 175,2828 = 1 341,7 lower)
#guard AtGlobal.Y2026.Tobacco.cigaretteDue26 { good := .cigarettes, amount := 2345, quantity := 7654321 } true == 1389

end AtGlobal.PinsO8c
