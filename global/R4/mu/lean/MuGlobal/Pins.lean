import MuGlobal.Model
import MuGlobal.Y2026.Model
import MuGlobal.Cover
/-! Exact-value pins (O4C, 13 Dec 2026). Expected values are worked out by hand from the held texts
(law/mu_excise_act_mra_20261001.txt, First Schedule; law/mu_mra_csg_social_contributions_20261127.txt, SCSBA 2021 s. 4;
law/mra_contributions.txt, NSF cap 29,710 from 1 July 2026; law/mu_vat_act_mra_to_fa2026.txt s. 53N) and the WTO IDB
rows quoted in Customs.lean / Y2026/Customs.lean. Inputs are large and non-round; arithmetic beside each guard. -/
namespace MuGlobal.Pins
open TaxKernel TaxKernel.Global Lean

private def ex (g : Good) (q abv : Int) : List Int :=
  (R4.exciseCharges MuGlobal.excises [{ good := g, amount := 99999999, quantity := q, abvBp := abv }]).map (·.due)

-- provenance: statute (Excise Act First Schedule 2203.00.19 "Rs 58.10 per litre" up to 9 % vol; 2203.00.99 Rs 80.65 above; 12 345.678 l: 12345.678*58.10 = 717 283.89 -> 717 283; *80.65 = 995 678.93 -> 995 678)
#guard ex .beer 12345678 900 == [717283] && ex .beer 12345678 901 == [995678]
-- provenance: statute (Excise Act First Schedule 2208.30.90 "Rs 2,705.70 per litre absolute alcohol"; 1 000 l at 43.21 % = 432.1 l * 2705.70 = 1 169 132.97 -> 1 169 132)
#guard ex .spirits 1000000 4321 == [1169132]
-- provenance: statute (Excise Act First Schedule 2402.20.00 "Rs 8,237 per thousand"; 1 234 567 sticks ml-encoded: 1234567*8237/1e6 = 10 169.13 -> 10 169)
#guard ex .cigarettes 1234567 0 == [10169]
-- provenance: statute (Excise Act First Schedule 2710.19.50 gas oil "Rs 4.22 per litre": 12345.678*4.22 = 52 098.76 -> 52 098; 2710.19.19 Mogas Rs 9.87: 121 851.84 -> 121 851)
#guard ex .diesel 12345678 0 == [52098] && ex .petrol 12345678 0 == [121851]

-- provenance: statute (SCSBA 2021 s. 4 (1) (d)-(f): month's net income <= 10,000: Rs 150; <= 50,000: 1.35 % (at least 150); above: 2.7 %; 10001*1.35 % = 135.01 -> 150; 12345 -> 166.65 -> 166; 50000 -> 675; 50001 -> 1350.03 -> 1350; 123457 -> 3333.34 -> 3333)
#guard [10000, 10001, 12345, 50000, 50001, 123457].map MuGlobal.Y2026.csgSelfMonthly == [150, 150, 166, 675, 1350, 3333]
-- provenance: statute (SCSBA 2021 s. 4 (1) (f), annual 1 234 567 / 12 = 102 880 (down); 2.7 % = 2 777.76 -> 2 777; *12 = 33 324)
#guard (match Json.parse "{\"id\":\"t\",\"year\":2026,\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40,\"selfEmployment\":1234567}]}}" with
  | .ok j => (match parseGlobal j with | .ok g => (MuGlobal.Y2026.csgSelf26.run [] g []).map (·.due) | .error _ => [-1]) | .error _ => [-2]) == [33324]

-- provenance: statute (NSF Act First Schedule item 2 (c): 1 % of basic wage capped at Rs 29,710 a month (MRA, from 1 July 2026), nearest rupee: 29749 -> 297.10 -> 297; 12345 -> 123.45 -> 123; 29650 -> 296.50 -> 297)
#guard [29749, 12345, 29650].map MuTax26.nsfMonthly == [297, 123, 297]
-- provenance: statute (NSF Act s. 2, ages 18 to below 65; wages 600 000 -> 50 000 a month: CSG 1.5 % = 750 * 12 = 9 000; NSF min(50000, 29710) * 1 % = 297 * 12 = 3 564; total 12 564 at 18 and 64, 9 000 at 17 and 65)
#guard [17, 18, 64, 65].map (fun a => (MuTax26.out { id := "a", adults := [{ age := a, wages := 600000 }] }).employeeSocial) == [9000, 12564, 12564, 9000]

-- provenance: statute (VAT Act s. 53N as amended by FA 2026: 5 % of chargeable income above Rs 24 million: 24 000 001 * 5 % = 1 200 000.05 -> 1 200 000; 24 000 000 -> nil)
#guard MuGlobal.Y2026.Fsc.due MuGlobal.Y2026.Fsc.fsc26 (MuGlobal.Y2026.Fsc.co 1 24000001) == [1200000] &&
  MuGlobal.Y2026.Fsc.due MuGlobal.Y2026.Fsc.fsc26 (MuGlobal.Y2026.Fsc.co 1 24000000) == []
-- provenance: statute (VAT Act ss. 53N(1), 53P(7) 2025 text: supplies and chargeable income above Rs 24 million, 5 % on 6/12 = 2.5 %: 24 000 001 * 2.5 % = 600 000.03 -> 600 000; 30 000 000 -> 750 000; supplies 24 000 000 -> nil)
#guard MuGlobal.Y2026.Fsc.due MuGlobal.fsc (MuGlobal.Y2026.Fsc.co 24000001 24000001) == [600000] &&
  MuGlobal.Y2026.Fsc.due MuGlobal.fsc (MuGlobal.Y2026.Fsc.co 24000000 30000000) == [] &&
  MuGlobal.Y2026.Fsc.due MuGlobal.fsc (MuGlobal.Y2026.Fsc.co 24000001 30000000) == [750000]

-- provenance: statute (ITA 1995 s. 2, Income Tax Regulations 1996 reg. 73A partial exemption: 80 % of specified income exempt; profit 10 000 000 - 0.8 * 1 234 567 (= 987 653.6 -> 987 654) = 9 012 346)
#guard (match Json.parse "{\"id\":\"t\",\"year\":2026,\"entity\":\"company\",\"company\":{\"profit\":10000000,\"partialExemptIncome\":1234567}}" with
  | .ok j => (match parseGlobal j with | .ok g => (MuGlobal.Cover.adjust g).company.profit | .error _ => -1) | .error _ => -2) == 9012346

private def cu (t : TariffRule) (hs o : String) : List Int :=
  (t.charges (MuGlobal.custT ("{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"spirits\",\"amount\":2469000,\"hs\":\"" ++ hs ++ "\",\"origin\":\"" ++ o ++ "\",\"customsValue\":1234567}]}"))).map (·.due)
-- provenance: independent (WTO IDB applied tariff notified by Mauritius 2025, rows quoted in Customs.lean; customs value 1 234 567: COMESA II 1701.99 10 % = 123 456; 2202.10.11 1.5 % = 18 518; 2208.30 3 % = 37 037; CN 2204.21.11 3 % = 37 037; CN 2208.30 6 % = 74 074; AE 2204.21.11 7.5 % = 92 592; AE 2204.21.13 12 % = 148 148; AE 2208.30 24 % = 296 296, all down)
#guard [cu MuGlobal.tariff "170199" "ER", cu MuGlobal.tariff "22021011" "ET", cu MuGlobal.tariff "220830" "ER", cu MuGlobal.tariff "22042111" "CN", cu MuGlobal.tariff "220830" "CN", cu MuGlobal.tariff "22042111" "AE", cu MuGlobal.tariff "22042113" "AE", cu MuGlobal.tariff "220830" "AE"] ==
  [[123456], [18518], [37037], [37037], [74074], [92592], [148148], [296296]]
-- provenance: independent (WTO IDB 2026 notification C480 as quoted in Y2026/Customs.lean: CN wines 0 %; AE 2208.30 18 % = 222 222; AE 2204.21.13 9 % = 111 111; COMESA II 1701.99 10 % unchanged = 123 456)
#guard [cu MuGlobal.Y2026.tariff26 "22042111" "CN", cu MuGlobal.Y2026.tariff26 "220830" "AE", cu MuGlobal.Y2026.tariff26 "22042113" "AE", cu MuGlobal.Y2026.tariff26 "170199" "ER"] ==
  [[0], [222222], [111111], [123456]]

end MuGlobal.Pins
