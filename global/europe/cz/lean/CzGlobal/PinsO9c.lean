import CzGlobal.Y2026.Model
import CzGlobal.Y2026.Consumption
import CzGlobal.EmployerMonthly

/-! # Pins of probe survivor sites (agent O9C, 13 Dec 2026)

Přídavek na dítě for 2026 months 1-6 (`pridavekLastMonth2026 = 6`): zákon 152/2025 Sb. čl. XIV bod 1
(law/zm152-2025_gl_20251001.txt, sha8 cae826e4, in force 2025-10-01): «se vyplácí příjemci ve stejné výši, a to
a) do 30. června 2026». The amounts are those of zákon 117/1995 Sb. § 18 (law/zssp117_gl_20250701.txt, sha8 4090b0af,
version 2025-07-01): odst. 1 «a) do 6 let 830 Kč, b) od 6 do 15 let 970 Kč, c) od 15 do 26 let 1 080 Kč»;
odst. 3 (raised) «a) do 6 let 1 330 Kč, b) od 6 do 15 let 1 470 Kč, c) od 15 do 26 let 1 580 Kč».
Ages 5, 14 and 15 sit at the bands' edges, so the age-15 boundary literal is pinned as well.
-/

namespace CzPinsO9c
open CzTax26

-- provenance: statute (ZSSP 117/1995 § 18 odst. 1 a) «do 6 let 830 Kč»; zm. 152/2025 čl. XIV bod 1)
#guard (yearP 2026).pridavek false 5 == 830
-- provenance: statute (ZSSP 117/1995 § 18 odst. 1 b) «od 6 do 15 let 970 Kč»; age 14 < 15)
#guard (yearP 2026).pridavek false 14 == 970
-- provenance: statute (ZSSP 117/1995 § 18 odst. 1 c) «od 15 do 26 let 1 080 Kč»; age 15)
#guard (yearP 2026).pridavek false 15 == 1080
-- provenance: statute (ZSSP 117/1995 § 18 odst. 3 a) «do 6 let 1 330 Kč»)
#guard (yearP 2026).pridavek true 5 == 1330
-- provenance: statute (ZSSP 117/1995 § 18 odst. 3 b) «od 6 do 15 let 1 470 Kč»)
#guard (yearP 2026).pridavek true 14 == 1470
-- provenance: statute (ZSSP 117/1995 § 18 odst. 3 c) «od 15 do 26 let 1 580 Kč»)
#guard (yearP 2026).pridavek true 15 == 1580
-- provenance: statute (same quotes; the direct tables of Params l161-162)
#guard pridavekBasic 5 == 830 && pridavekBasic 14 == 970 && pridavekBasic 15 == 1080
-- provenance: statute (ZSSP 117/1995 § 18 odst. 3 a)-c))
#guard pridavekRaised 5 == 1330 && pridavekRaised 14 == 1470 && pridavekRaised 15 == 1580


/-! ## Excise 2026, cigarettes and spirits (Y2026/Consumption.lean l44-63)
zákon 353/2003 Sb. as in force 2026-01-01 (law/spd_gl_20260101.txt, sha8 62535194): § 104 (1) «cigarety | 30 % |
2,39 Kč/kus | celkem nejméně však 4,66 Kč/kus»; § 69 «množství lihu menší než 0,005 hl etanolu se zaokrouhluje na
3 desetinná místa»; § 70 (1) «41 050 Kč/hl etanolu»; § 67 (1) «více než 1,2 % objemových etanolu»;
daňový řád § 146 (1) «Daň se zaokrouhluje na celé koruny nahoru». Model units: cigarette quantity in 1/1000 piece,
spirits quantity in ml, abvBp in 1/100 %. -/
private def o9g (s : String) : TaxKernel.Global.CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => match TaxKernel.Global.parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default

/- Cigarettes, 416 pieces at 2 448 Kč: 0,3·2448 + 2,39·416 = 734,40 + 994,24 = 1 728,64; minimum 4,66·416 = 1 938,56
   -> 1 939. 550 pieces at 8 435 Kč: 2 530,50 + 1 314,50 = 3 845,00 (minimum 2 563) -> 3 845. 585 pieces at 8 104 Kč:
   2 431,20 + 1 398,15 = 3 829,35 (minimum 2 726,10) -> 3 830. -/
-- provenance: statute (zákon 353/2003 Sb. § 104 (1), (3), (7); daňový řád § 146 (1))
#guard CzGlobal.Y2026.Consumption.cigaretteDue2026 { good := .cigarettes, amount := 2448, quantity := 416000 } == 1939
-- provenance: statute (zákon 353/2003 Sb. § 104 (1), (3); daňový řád § 146 (1))
#guard CzGlobal.Y2026.Consumption.cigaretteDue2026 { good := .cigarettes, amount := 8435, quantity := 550000 } == 3845
-- provenance: statute (zákon 353/2003 Sb. § 104 (1), (3); daňový řád § 146 (1))
#guard CzGlobal.Y2026.Consumption.cigaretteDue2026 { good := .cigarettes, amount := 8104, quantity := 585000 } == 3830

/- Spirits (hl ethanol = ml · abv% / 10^7):
   72 333 ml at 1,21 %: 0,008752293 hl (≥ 0,005, no rounding) · 41 050 = 359,28 -> 360 (pins the 1,2 % limit).
   800 ml at 31,25 %: 0,0025 hl -> 0,003 hl · 41 050 = 123,15 -> 124.
   7 109 ml at 2,11 %: 0,001499999 hl -> 0,001 hl · 41 050 = 41,05 -> 42.
   657 433 ml at 25,81 %: 1,696834573 hl · 41 050 = 69 655,06 -> 69 656.
   729 930 ml at 18,42 %: 1,34453106 hl · 41 050 = 55 193,000013 -> 55 194.
   127 ml at 39,37 %: 0,000499999 hl -> 0,000 hl -> 0 (pins the half-step of the § 69 rounding). -/
-- provenance: statute (zákon 353/2003 Sb. § 67 (1), § 70 (1); daňový řád § 146 (1))
#guard (CzGlobal.Y2026.Consumption.spiritsCharges (o9g "{\"id\":\"s\",\"year\":2026,\"household\":{\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"spirits\",\"quantity\":72333,\"abvBp\":121},{\"good\":\"spirits\",\"quantity\":800,\"abvBp\":3125},{\"good\":\"spirits\",\"quantity\":7109,\"abvBp\":211},{\"good\":\"spirits\",\"quantity\":657433,\"abvBp\":2581},{\"good\":\"spirits\",\"quantity\":729930,\"abvBp\":1842},{\"good\":\"spirits\",\"quantity\":127,\"abvBp\":3937}]}")).map (·.due) == [360, 124, 42, 69656, 55194, 0]

/-! ## Doplňkové penzijní spoření state contribution (Y2026/Pit/Household.lean l495)
zákon 427/2011 Sb. (law/dpsz427_gl_20260801.txt, sha8 6194c0ba; § 14 unchanged in the version in force 2026-08-01)
§ 14 (1) «zaplatil příspěvek ve výši alespoň 500 Kč»; (2) «a) 500 až 1 699 Kč, činí výše měsíčního státního příspěvku
20 % z částky měsíčního příspěvku účastníka, b) 1 700 a více Kč, činí výše měsíčního státního příspěvku částku 340 Kč»;
(3) the monthly average of a longer payment; (4) «se výše příspěvku účastníka zaokrouhluje na celé koruny dolů».
Household with one employee (wages 1 234 567 Kč, no children, no pension), year 2026; the difference of the benefits
with and without the flag is the yearly state contribution:
  contributions 6 007 Kč/yr -> 500 Kč/mo (6 007/12 = 500,58, down) -> 20 % = 100 -> 1 200 Kč/yr;
  5 999 Kč/yr -> 499 Kč/mo < 500 -> 0;
  14 827 Kč/yr -> 1 235 Kč/mo -> 247 -> 2 964 Kč/yr;
  23 999 Kč/yr -> 1 999 Kč/mo ≥ 1 700 -> 340 -> 4 080 Kč/yr.
The 1 700 limit itself is an equivalent site (20 % of 1 700 is 340, so 1 700 vs 1 701 gives the same amount). -/
private def o9dps (c : Int) (flag : Bool) : Int :=
  let h : CzTax26.Household :=
    { year := 2026, adults := [{ wages := 1234567 }], pensionContributions := c, dpsStateBonus := flag }
  (CzTax26.compute h).benefits
-- provenance: statute (zákon 427/2011 Sb. § 14 odst. 1, 2 a), 4)
#guard o9dps 6007 true - o9dps 6007 false == 1200
-- provenance: statute (zákon 427/2011 Sb. § 14 odst. 1)
#guard o9dps 5999 true - o9dps 5999 false == 0
-- provenance: statute (zákon 427/2011 Sb. § 14 odst. 2 a))
#guard o9dps 14827 true - o9dps 14827 false == 2964
-- provenance: statute (zákon 427/2011 Sb. § 14 odst. 2 b))
#guard o9dps 23999 true - o9dps 23999 false == 4080

/-! ## Spolupracující manžel (Y2026/Pit/Household.lean l190-191)
zákon 586/1992 Sb. (ZDP) § 13 odst. 3 (law/zdp_gl_20260101.txt, sha8 c3e0eaac, l1154-1160): «a) podíl příjmů a výdajů
připadající na manžela nečinil více než 50 % a b) ... 1. za zdaňovací období nejvýše 540 000 Kč».
Married couple, adult 0 with § 7 profit p (standard regime), year 2026; share = min(p·min(pct,50)/100, 540 000):
  p 2 345 678, pct 50: 1 172 839 > 540 000 -> 540 000 (cap);
  p 987 654, pct 60: pct capped at 50 -> 493 827 (< 540 000);
  p 987 654, pct 40: 395 061,6 -> 395 061. -/
private def o9coop (p pct : Int) : Int :=
  let h : CzTax26.Household :=
    { year := 2026, married := true, adults := [{ selfEmployment := p }, {}], coopPct := pct }
  (CzTax26.coopShare h).1
-- provenance: statute (ZDP § 13 odst. 3 písm. b) bod 1)
#guard o9coop 2345678 50 == 540000
-- provenance: statute (ZDP § 13 odst. 3 písm. a))
#guard o9coop 987654 60 == 493827
-- provenance: statute (ZDP § 13 odst. 3 písm. a))
#guard o9coop 987654 40 == 395061

/-! ## Paušální režim, first band, 2026 (Y2026/Pit/Household.lean l361: 3500 and 11500)
zákon 589/1992 Sb. § 14 odst. 3 písm. a) (law/zpsz589_wb.txt, sha8 f2835909, l277): «první pásmo paušálního režimu
částku nejnižšího měsíčního vyměřovacího základu podle odstavce 5 věty první zvýšeného o 15 %»; § 14 odst. 5 as
amended by zákon 90/2026 Sb. čl. I (law/zak90-2026_gl_20260701.txt, sha8 0f1eacb5, l22): «nahrazují slovy „35 %
průměrné mzdy“», with čl. II bod 2 refunding the excess for the period from 1 January 2026; § 14 odst. 13: the base is
rounded up to whole Kč. Average wage 2026: NV 365/2025 § 1 (law/nv365-2025_gl_20260101.txt, sha8 bffd7eac, l24, l26)
«46 278 Kč», «1,0581»: 46 278 × 1,0581 = 48 966,75 -> 48 967.
One adult in the paušální režim, band 1, receipts 876 543 Kč (60 % expense rate), no other income, year 2026:
  35 % × 48 967 = 17 138,45 -> 17 139; × 1,15 = 19 709,85 -> 19 710 Kč/mo;
  social: 12 × 19 710 × 29,2 % = 69 063,84 -> 69 064 (§ 5b odst. 3, § 7);
  (+1 on 3500: 17 144 -> 19 716; +1 on 11500: 19 712, both change the result.) -/
private def o9paus : Int :=
  let h : CzTax26.Household :=
    { year := 2026, adults := [{ age := 40, regime := .pausal, selfReceipts := 876543, expenseRate := 60 }] }
  ((CzTax26.compute h).persons.map (·.social)).headD 0
-- provenance: statute (zákon 589/1992 Sb. § 14 odst. 3 písm. a), 5, 13 as amended by 90/2026 Sb.; NV 365/2025 § 1)
#guard o9paus == 69064

/-! ## Dávka státní sociální pomoci 2026: bonus na dítě and pracovní bonus (Y2026/Pit/Household.lean l514-527)
zákon 151/2025 Sb. (law/sdp151-2025_gl_20251001.txt, sha8 4f71f1d6), in force from 2025-10-01:
§ 38 «b) rozhodný příjem domácnosti nepřesahuje čtyřnásobek částky životního minima domácnosti»;
§ 39 odst. 2 «a) mezi ... trojnásobku ... a ... čtyřnásobku ... součinem částky 1 000 Kč a koeficientu, který je roven
rozdílu mezi číslem 4 a podílu rozhodného příjmu a částky životního minima domácnosti, b) mezi částkou vyšší než
1,43násobek ... a ... nižší než trojnásobek ... 1 000 Kč, c) do ... 1,43násobku ... 500 Kč; jsou-li všichni členové
domácnosti zranitelnými osobami, ... 1 000 Kč»; § 41 odst. 1 «do 1,6násobku ... 40 % z příjmu zohledňovaného pro
pracovní bonus», odst. 2 «a) částkou 40 % kladného rozdílu ... b) částkou 30 % kladného rozdílu»; § 18 odst. 2 the sum
«se zaokrouhluje na celé koruny nahoru». Životní minimum: NV 361/2025 Sb. (Jan-Sep 2026: first person 4 470, child
6-15 3 050, under 6 2 480) and 152/2025 čl. XLVIII (Oct-Dec 2026: first person 5 000), anchored in CzGlobal/Anchors.lean.
Single adult in the paušální režim (band 1, 60 % expenses, social 69 064 and health 39 664, tax 1 200: 109 928 Kč/yr),
no přídavek months, the dávka for all 12 months. Rozhodný příjem netM = (0,4·R − 109 928)/12, rounded down.
(1) R 876 543, child 3 (all members vulnerable): profit 350 618, net 240 690, netM 20 057.
  Jan-Sep zm 6 950: 1,43·zm < netM < 3·zm -> child 1 000; work 0,4·(1,6·zm) − 0,3·(netM − 1,6·zm) = 4 448 − 2 681,1 =
  1 766,9; sum 2 766,9 -> 2 767. Oct-Dec zm 7 480: 1 000 + (4 787,2 − 2 426,7) = 3 360,5 -> 3 361.
  Year: 9·2 767 + 3·3 361 = 34 986.
(2) R 598 523, child 8 (adult not vulnerable): profit 239 410, net 129 482, netM 10 790.
  Jan-Sep zm 7 520: 1,43·zm = 10 753,6 < netM < 3·zm -> 1 000; netM ≤ 1,6·zm -> work 40 % = 4 316; 5 316.
  Oct-Dec zm 8 050: netM ≤ 1,43·zm = 11 511,5 -> 500; work 4 316; 4 816. Year: 9·5 316 + 3·4 816 = 62 292.
(3) R 978 500, child 3: profit 391 400, net 281 472, netM 23 456.
  Jan-Sep zm 6 950: 3·zm ≤ netM ≤ 4·zm -> 1 000·(4 − 23 456/6 950) = 625,04; work 4 448 − 3 700,8 = 747,2; 1 372,24 -> 1 373.
  Oct-Dec zm 7 480: 1 000·(29 920 − 23 456)/7 480 = 864,17; work 4 787,2 − 3 446,4 = 1 340,8; 2 204,97 -> 2 205.
  Year: 9·1 373 + 3·2 205 = 18 972. -/
private def o9sdp (r age : Int) : Int :=
  let h : CzTax26.Household :=
    { year := 2026, pridavekMonths := 0, children := [{ age := age }],
      adults := [{ age := 30, regime := .pausal, selfReceipts := r, expenseRate := 60 }] }
  (CzTax26.compute h).benefits
-- provenance: statute (zákon 151/2025 Sb. § 18 odst. 2, § 39 odst. 2 písm. b), § 41 odst. 2)
#guard o9sdp 876543 3 == 34986
-- provenance: statute (zákon 151/2025 Sb. § 39 odst. 2 písm. b), c), § 41 odst. 1)
#guard o9sdp 598523 8 == 62292
-- provenance: statute (zákon 151/2025 Sb. § 38 písm. b), § 39 odst. 2 písm. a), § 41 odst. 2)
#guard o9sdp 978500 3 == 18972

/-! Employer social-security premium, 2026 (CzGlobal.EmployerMonthly). Zákon 589/1992 Sb. as in force 2026-01-01
(law/zpsz_gl_20260101.txt, sha256 70b010c7c35c4dbd): § 7 odst. 1 «a) u zaměstnavatele 24,8 % z vyměřovacího základu»;
§ 7 odst. 3 «Pojistné se zaokrouhluje na celé koruny směrem nahoru» (each calendar month); § 15a odst. 1 «částka ve výši
čtyřicetiosminásobku průměrné mzdy»; průměrná mzda 2026 = 48 967 (NV 365/2025 Sb. § 1: 46 278 × 1,0581 rounded up).
Cap = 48 × 48 967 = 2 350 416.
(1) Monthly base 345 678: months 1-6 full (6 × 345 678 = 2 074 068), month 7 gets the rest 2 350 416 − 2 074 068 =
  276 348, months 8-12 nothing. 24,8 % × 345 678 = 85 728,144 -> 85 729; × 6 = 514 374. 24,8 % × 276 348 =
  68 534,304 -> 68 535. Year 514 374 + 68 535 = 582 909.
(2) Monthly base 123 457 (12 × = 1 481 484 below the cap): 24,8 % × 123 457 = 30 617,336 -> 30 618; × 12 = 367 416.
-/
-- provenance: statute (zákon 589/1992 Sb. § 7 odst. 1 písm. a), § 7 odst. 3, § 15a odst. 1; NV 365/2025 Sb. § 1)
#guard CzGlobal.EmployerMonthly.average 2026 == 48967
-- provenance: statute (zákon 589/1992 Sb. § 7 odst. 1 písm. a), § 7 odst. 3, § 15a odst. 1; NV 365/2025 Sb. § 1)
#guard CzGlobal.EmployerMonthly.monthlyGross 2026 345678 == 582909
-- provenance: statute (zákon 589/1992 Sb. § 7 odst. 1 písm. a), § 7 odst. 3)
#guard CzGlobal.EmployerMonthly.monthlyGross 2026 123457 == 367416

/-! Beer and electricity excise 2026 (CzGlobal/Consumption.lean l173-209), law/spd_gl_20260101.txt (sha8 62535194,
in force 2026-01-01): § 81 (1) «obsahující více než 0,5 % objemových alkoholu»; § 85 (1) table «2203, 2206 | 32,00 Kč»
(per hl and each whole degree Plato); § 85 (2) «Ke zlomkům procent (desetinným místům) extraktu původní mladiny se
nepřihlíží»; daňový řád § 146 (1) rounds up to the crown. Electricity: zákon 261/2007 Sb. část 47 čl. 74 § 6 (2)
«Sazba daně činí 28,30 Kč/MWh» (owners/CZ/ENERGY_LAW.md quotes, 2025/2026). Units: ml; electricity in Wh.
  Beer 987 654 ml, 4,80 %, 12,87 °P -> 12: 9,87654 hl · 12 · 32 = 3 792,59 -> 3 793.
  Beer 45 678 ml, 0,51 %, 14,99 °P -> 14: 0,45678 · 14 · 32 = 204,64 -> 205 (0,51 % > 0,5 %).
  Beer 500 000 ml at 0,50 % exactly: not above 0,5 % -> 0.
  Electricity 3 456 789 012 Wh = 3 456,789012 MWh · 28,30 = 97 827,13 -> 97 828. -/
-- provenance: statute (zákon 353/2003 Sb. § 81 (1), § 85 (1), (2); daňový řád § 146 (1))
#guard (CzGlobal.Consumption.beerCharges (o9g "{\"id\":\"b\",\"year\":2026,\"household\":{\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"beer\",\"quantity\":987654,\"abvBp\":480,\"platoBp\":1287},{\"good\":\"beer\",\"quantity\":45678,\"abvBp\":51,\"platoBp\":1499},{\"good\":\"beer\",\"quantity\":500000,\"abvBp\":50,\"platoBp\":1100}]}")).map (·.due) == [3793, 205, 0]
-- provenance: statute (zákon 261/2007 Sb. část 47 čl. 74 § 6 (2), § 7; daňový řád § 146 (1))
#guard (CzGlobal.Consumption.electricityCharges (o9g "{\"id\":\"b\",\"year\":2026,\"household\":{\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"electricity\",\"quantity\":3456789012}]}")).map (·.due) == [97828]
/- VAT pro-rata coefficient, zákon 235/2004 Sb. in force 2026-01-01 (law/dph_gl_20260101.txt): § 76 (3) «Vypočtený
   koeficient se zaokrouhlí na celé procento nahoru» (step 100 bp); § 76 (5) «roven nebo vyšší než 95 %, považuje se za
   roven 100 %» (9 500 bp). -/
-- provenance: statute (zákon 235/2004 Sb. § 76 odst. 3 a 5)
#guard CzGlobal.Consumption.vat.proRataFullFromBp == 9500 && CzGlobal.Consumption.vat.proRataStepBp == 100

end CzPinsO9c
