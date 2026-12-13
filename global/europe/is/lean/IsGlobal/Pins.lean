import IsGlobal.Model
import IsGlobal.Y2026.Model
import IsGlobal.Anchors
/-! Exact-value pins (O4C, 13 Dec 2026). Expected values are worked out by hand from the provisions named in each
provenance line (lög nr. 90/2003 um tekjuskatt; lög nr. 125/1999 (framkvæmdasjóður aldraðra); lög nr. 39/1988 um
bifreiðagjald; kílómetragjald 2026; áfengisgjald, lög nr. 96/1995) with the rates already quoted in the model's
Params and statute strings. Inputs are large and non-round; arithmetic beside each guard. -/
namespace IsGlobal.Pins
open TaxKernel TaxKernel.Global IsTax26 Lean

private def gl (s : String) : CanonGlobal :=
  match Json.parse s with
  | .ok j => match parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default

private def veh (m : Nat) : CanonGlobal :=
  gl s!"\{\"id\":\"k\",\"year\":2026,\"date\":\"2026-06-01\",\"household\":\{\"id\":\"k\",\"adults\":[\{\"age\":40}]},\"assets\":[\{\"kind\":\"vehicle\",\"value\":1000000,\"fuel\":\"petrol\",\"km\":12345,\"vehicleKind\":\"car\",\"massKg\":{m}}]}"

-- provenance: statute (lög 90/2003 30. gr. A-liður 7. tölul.: gift deduction at least 10 000 kr., at most 350 000 kr.; 9 999 -> 0, 10 000 -> 10 000, 123 457 -> 123 457, 350 001 -> 350 000)
#guard [9999, 10000, 123457, 350001].map giftDed == [0, 10000, 123457, 350000]
-- provenance: statute (lög 125/1999 10. gr.: levy 22 200 kr. on persons aged 16-69 with income above 2 617 618 kr.; ages 15/16/69/70 at the floor and age 40 one krona below)
#guard [((15 : Nat), (2617618 : Int)), (16, 2617618), (69, 2617618), (70, 2617618), (40, 2617617)].map (fun (a, i) => levyDue 22200 2617618 a i) == [0, 22200, 22200, 0, 0]
-- provenance: statute (lög 90/2003 66. gr. 2026 brackets, 4 % pension contribution deducted, personal credit 68 691 kr. a month: base 1234567*0.96 = 1 185 184.32; 472 005*31.49 % = 148 634.37 + 713 179.32*37.99 % = 270 936.82 -> 419 571; minus 68 691 = 350 880)
#guard withholdMonth 1234567 0 100 0 == (1185184, 419571, 350880)
-- provenance: statute (same, crossing 1 325 127 kr. at 46.29 %: base 2000003*0.96 = 1 920 002.88; 148 634.37 + 853 122*37.99 % = 324 101.05 + 594 875.88*46.29 % = 275 368.05 -> 748 103; minus 68 691 = 679 412)
#guard withholdMonth 2000003 0 100 0 == (1920002, 748103, 679412)
-- provenance: statute (lög 90/2003 8. gr. / 66. gr. 7. mgr.: interest up to 300 000 kr. exempt; rental income of individuals taxed at 75 %: 0 + 1000003 - 250 000 = 750 003; interest 400 001 -> 100 001 + 750 003 = 850 004)
#guard capBaseY yp2026 { interest := 123457, rent := 1000003 } capExemption == 750003
#guard capBaseY yp2026 { interest := 400001, rent := 1000003 } capExemption == 850004
-- provenance: statute (lög 90/2003 66. gr. annual 2026 brackets 16.55 % / 23.05 % / 31.35 %: 5 977 470*16.55 % = 989 271.29 + 10 803 927*23.05 % = 2 490 305.17 + 3 218 606*31.35 % = 1 009 032.98 = 4 488 609.44 -> 4 488 609)
#guard stateTaxY yp2026 20000003 == 4488609
-- provenance: statute (lög 90/2003 68. gr. barnabætur 2026: single parent, 2 children, 1 under 7: excess over 5 844 000 = 1 156 003*4 % = 46 240; 2*514 500 - 46 240 + 130 000 - 46 240 = 1 066 520; couple, 1 child, income 20 000 001 -> 12 520; 20 200 001 -> 0 (amounts below 5 000 dropped))
#guard barnabaeturY yp2026 false 2 1 7000003 == 1066520
#guard barnabaeturY yp2026 true 1 0 20000001 == 12520 && barnabaeturY yp2026 true 1 0 20200001 == 0
-- provenance: statute (kílómetragjald frá 1.1.2026 eftir leyfðri heildarþyngd: 0-3500 kg 6,95; 3501-5000 9,85; -6000 10,44; -7000 11,06; -8000 11,73; -9000 12,43; -10000 13,18 kr á km; 12 345 km: 85 797.75, 121 598.25, 128 881.8, 136 535.7, 144 806.85, 153 448.35, 162 707.1; above 10 t not priced by this family)
#guard [3500, 3501, 5000, 5001, 6000, 6001, 7000, 7001, 8000, 8001, 9000, 9001, 10000, 10001].map (fun m => IsGlobal.K3Km6.dues IsGlobal.K3Km6.family26 (veh m)) == [[85797], [121598], [121598], [128881], [128881], [136535], [136535], [144806], [144806], [153448], [153448], [162707], [162707], []]
-- provenance: statute (lög 96/1995 áfengisgjald 2025 per cl of pure alcohol above 2.25 %: beer 12 345 ml at 5.23 % -> 12345*298*15085/1e7 = 5 549.6 -> 5 549; wine 750 ml 12.5 % -> 1 056; 15.01 % -> 2 093; spirits 1 l 40 % -> 7 438; beer at 2.25 % -> 0, 2.26 % -> 18)
#guard (IsGlobal.Consumption.alcoholCharges25 (gl "{\"id\":\"i\",\"year\":2025,\"household\":{\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"beer\",\"amount\":10000,\"quantity\":12345,\"abvBp\":523},{\"good\":\"wine\",\"sub\":\"unfortified\",\"amount\":5000,\"quantity\":750,\"abvBp\":1250},{\"good\":\"wine\",\"sub\":\"unfortified\",\"amount\":5000,\"quantity\":750,\"abvBp\":1501},{\"good\":\"spirits\",\"amount\":5000,\"quantity\":1000,\"abvBp\":4000},{\"good\":\"beer\",\"amount\":10000,\"quantity\":12345,\"abvBp\":225},{\"good\":\"beer\",\"amount\":10000,\"quantity\":12345,\"abvBp\":226}]}")).map (·.due) == [5549, 1056, 2093, 7438, 0, 18]
-- provenance: statute (lög 96/1995 áfengisgjald 2026 rates: beer 12 345 ml at 2.25 % -> 0, at 2.26 % -> 19; unfortified wine 750 ml at 15.00 % -> 1 362, at 15.01 % (higher band) -> 2 171)
#guard (IsGlobal.Y2026.AlcoholRead.charges (gl "{\"id\":\"i\",\"year\":2026,\"household\":{\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"beer\",\"amount\":10000,\"quantity\":12345,\"abvBp\":225},{\"good\":\"beer\",\"amount\":10000,\"quantity\":12345,\"abvBp\":226},{\"good\":\"wine\",\"sub\":\"unfortified\",\"amount\":5000,\"quantity\":750,\"abvBp\":1500},{\"good\":\"wine\",\"sub\":\"unfortified\",\"amount\":5000,\"quantity\":750,\"abvBp\":1501}]}")).map (·.due) == [0, 19, 1362, 2171]

open IsGlobal.Y2026.Other in
-- provenance: statute (lög 39/1988 bifreiðagjald 2026, held law/bifreidagjald_l39_1988_utg156b_wb20251130.txt: petrol car CO2 200 g/km, 3 500 kg -> 54 552; 5 001 kg -> 147 590 + 1 501*6.20 = 156 896.2 -> 156 896; 20 000 kg -> 230 920 (cap))
#guard [isDue26 p13isVeh26 2026 { kind := "car", fuel := .petrol, co2GKm := 200, firstRegYear := 2015, massKg := 3500 },
        isDue26 p13isVeh26 2026 { kind := "car", fuel := .petrol, co2GKm := 200, firstRegYear := 2015, massKg := 5001 },
        isDue26 p13isVeh26 2026 { kind := "car", fuel := .petrol, co2GKm := 200, firstRegYear := 2015, massKg := 20000 }] == [54552, 156896, 230920]

end IsGlobal.Pins
