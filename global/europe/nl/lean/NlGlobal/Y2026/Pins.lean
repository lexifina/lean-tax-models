import NlGlobal.Y2026.Model
import NlGlobal.Y2026.Pit.Household

/-! # NL 2026: exact-value pins for the 2026 literals (O3D, wrong-number detection, step 2)
Large non-round inputs, so that a one-unit change in any pinned literal changes the result. Expected values are
worked out by hand from the 2026 texts quoted in the docstrings of `Y2026/Pit/Years.lean` (`y2026`), `Property.lean`,
`Transfers.lean`, `Social.lean`, `Other.lean` and `Consumption.lean`; arithmetic in each comment. -/

namespace NlGlobal.Y2026.Pins
open TaxKernel TaxKernel.Global NLTax26

/- Wet IB 2001 art. 2.10 lid 1 (2026): "€ 38.883 | € 78.426 | € 3.149 | 37,56%", 8,10 %, 49,50 %, kolom III 18.001.
 34 567,89: 3 456 789 c x 8,10 % = 279 999,9 -> 279 999 c; 65 432,10: 314 900 + 37,56 % x (6 543 210 - 3 888 300)
 = 314 900 + 997 184,2 -> 1 312 084 c; 123 456,78: 1 800 100 + 49,50 % x (12 345 678 - 7 842 600) = 4 029 123,6 -> 4 029 123 c. -/
-- provenance: statute (Wet IB 2001 art. 2.10 lid 1, 2026 text, quoted in Y2026/Pit/Years.lean y2026)
#guard [3456789, 6543210, 12345678].map (box1Tax y2026.t210 false) == [279999, 1312084, 4029123]
/- art. 2.10a (2026): first band to 41.123, kolom III 3.330 / 17.341. 45 000 is above 41 123, so band 2: 333 000 + 37,56 % x (4 500 000 - 4 112 300) = 478 620 c;
 90 000: 1 734 100 + 49,50 % x (9 000 000 - 7 842 600) = 2 307 013 c. -/
-- provenance: statute (Wet IB 2001 art. 2.10a, 2026 text, quoted in Y2026/Pit/Years.lean y2026)
#guard [4500000, 9000000].map (box1Tax y2026.t210a false) == [478620, 2307013]
/- art. 2.10 lid 2 (2026): 11,94 % on posten in the top band: x 80 000, posten 1 234,57: min(123 457, 8 000 000 + 123 457
 - 7 842 600) = 123 457; x 11,94 % = 14 740,7 -> 14 740 c. -/
-- provenance: statute (Wet IB 2001 art. 2.10 lid 2, 2026 text)
#guard grondslagExtra 8000000 123457 y2026 == 14740
/- art. 2.12 (2026): 24,5 % to 68.843, then 31 % (kolom III 16.866). 54 321,09 -> 5 432 109 x 24,5 % = 1 330 866,7 ->
 1 330 866 c; 98 765,43 -> 1 686 600 + 31 % x (9 876 543 - 6 884 300) = 2 614 195,3 -> 2 614 195 c. -/
-- provenance: statute (Wet IB 2001 art. 2.12, 2026 text)
#guard [5432109, 9876543].map (fun x => box2Ticks x y2026 / 10000) == [1330866, 2614195]
/- Premies 2026 (AOW 17,90 + Anw 0,10 + Wlz 9,65 = 27,65 %) on premie-inkomen up to 38.883: 34 567,89 -> 955 802,7 ->
 955 802 c; 45 678,90 capped at 3 888 300 -> 1 075 114,9 -> 1 075 114 c; AOW-aged: 9,75 % x 3 456 789 = 337 036 c. -/
-- provenance: statute (Wfsv art. 10 lid 2; premiepercentages 2026; cap art. 2.10 kolom II 38.883)
#guard (premie false false 3456789 y2026, premie false false 4567890 y2026, premie true false 3456789 y2026) == (955802, 1075114, 337036)
/- art. 8.10 (2026): 3.115 - 6,398 % x (45 678,90 - 29.736) = 311 500 - 102 002,8 = 209 497,2 -> 209 497 c. -/
-- provenance: statute (Wet IB 2001 art. 8.10 lid 2, 2026 text)
#guard ofPcm (ahkNum 4567890 y2026) == 209497
/- art. 8.11 (2026): 8,324 % to max 996; + 31,009 % above 11.965 to max 5.300; + 1,950 % above 25.845 to max 5.685;
 - 6,51 % above 45.592. 10 123,45: 8,324 % = 84 267,0 c; 20 123,45: 99 600 + 31,009 % x 815 845 = 352 585,4;
 34 567,89: min(99 600 + 31,009 % x 2 260 289 = 800 503 -> 530 000) + 1,950 % x 872 289 = 547 009,6;
 65 432,10: 568 500 - 6,51 % x 1 984 010 = 439 340,9 (cents). -/
-- provenance: statute (Wet IB 2001 art. 8.11 lid 2, 2026 text)
#guard [1012345, 2012345, 3456789, 6543210].map (fun x => ofPcm (akNum x y2026)) == [84267, 352585, 547009, 439340]
/- art. 8.14a (2026): 11,45 % above 6.239, max 3.032: 23 456,78 -> 11,45 % x 1 721 778 = 197 143,6 -> 197 143 c;
 40 000 -> 386 720 > 303 200. -/
-- provenance: statute (Wet IB 2001 art. 8.14a lid 2, 2026 text)
#guard (ofPcm (iackNum 2345678 y2026), ofPcm (iackNum 4000000 y2026)) == (197143, 303200)
/- art. 8.17 (2026): 2.067 - 15 % x (47 123,45 - 46.002) = 206 700 - 16 821,75 = 189 878,25 -> 189 878 c; art. 8.18: 540. -/
-- provenance: statute (Wet IB 2001 art. 8.17 lid 2, 8.18, 2026 text)
#guard (ofPcm (okNum 4712345 y2026), y2026.aokAmount) == (189878, 54000)
/- art. 5.2 / 5.3 / 5.5 (2026, bank 1,28 % provisional, other 6,00 %, debts 2,70 %, schuldendrempel 3.800, heffingvrij
 59.357): bank 123 456,78, other 345 678,90, no debts: rg 46 913 568 c, rendement 128 x 12 345 678 + 600 x 34 567 890
 = 22 320 960 784; grondslag 46 913 568 - 5 935 700 = 40 977 868; voordeel 22 320 960 784 x 40 977 868 / (46 913 568 x
 10 000) = 1 949 683,4 -> 1 949 683 c. With debts 12 345,67: d = 1 234 567 - 380 000 = 854 567, rg 46 059 001,
 rendement 22 320 960 784 - 270 x 854 567 = 22 090 227 694, grondslag 40 123 301 -> 1 924 344 c. -/
-- provenance: statute (Wet IB 2001 art. 5.2 lid 2, 5.3 lid 3, 5.5, 2026; bank rate the published provisional 1,28 %)
#guard ((box3New 12345678 34567890 0 1 y2026).voordeel, (box3New 12345678 34567890 1234567 1 y2026).voordeel) == (1949683, 1924344)
/- AKW art. 12 lid 3 (2026): children 4, 9 and 15: 2 x (295,07 + 358,30 + 421,53) + 2 x (298,40 + 362,35 + 426,29)
 = 2 149,80 + 2 174,08 = 4 323,88. -/
-- provenance: statute (AKW art. 12 lid 3, amounts from 1.1.2026 and 1.7.2026)
#guard kinderbijslag [4, 9, 15] y2026 == 432388
/- Wkb art. 2 (2026): kids 13 and 16, single, toets 0: 2 x 2.580 + 724 + 964 + 3.416 = 10 264 euro. Wealth limits
 art. 1 lid 4: 146.011 / 184.633 (above: nil). -/
-- provenance: statute (Wet op het kindgebonden budget art. 1 lid 4, art. 2, 2026 text)
#guard (kgb [13, 16] false 0 0 y2026, kgb [13, 16] false 0 14601100 y2026, kgb [13, 16] false 0 14601101 y2026,
    kgb [13, 16] true 0 18463300 y2026, kgb [13, 16] true 0 18463301 y2026) == (1026400, 1026400, 0, 684800, 0)
/- Zvw 2026 (Belastingdienst): 4,85 %, maximum 79.409. -/
-- provenance: statute (Zvw art. 43, 2026 percentage and maximum)
#guard (y2026.zvwRate * 7654321 / 10000, min 8765432 y2026.zvwMax) == (371234, 7940900)

/- WBR art. 14 lid 2 (2026): 8 %: 437 913 -> 35 033,04 -> 35 033; art. 14 lid 3 2 %: 437 913 -> 8 758; art. 15 p
 startersgrens 555.000: 555 001 at 2 % = 11 100; art. 14 lid 1 10,4 %: 1 234 561 -> 128 394,3 -> 128 394. -/
-- provenance: statute (Wet op belastingen van rechtsverkeer art. 14 lid 1-3, art. 15 lid 1 p, 2026 text)
#guard (NlGlobal.Y2026.Property.d0_26.amount { kind := .home, price := 437913, additionalHome := true },
    NlGlobal.Y2026.Property.d0_26.amount { kind := .home, price := 437913 },
    NlGlobal.Y2026.Property.d0_26.amount { kind := .home, price := 555001, firstHome := true },
    NlGlobal.Property.d1.amount { kind := .realEstate, price := 1234561 }) == (35033, 8758, 11100, 128394)

/- Successiewet art. 24 lid 1 / art. 32 (2026): child 987 651: 961 421 taxable; 10 % x 158 669 + 20 % x 802 752 =
 15 866,9 + 160 550,4 = 176 417,3; partner 1 234 561: 406 526 -> 15 866,9 + 49 571,4 = 65 438,3; grandchild 345 671:
 319 441 -> 18 % x 158 669 + 36 % x 160 772 = 28 560,42 + 57 877,92 = 86 438,34; parent 345 671: 283 561 -> 47 600,7 +
 49 956,8 = 97 557,5; other 345 671: 342 902 -> 47 600,7 + 73 693,2 = 121 293,9. Rounded down. -/
-- provenance: statute (Successiewet 1956 art. 24 lid 1, art. 32 lid 1 onderdeel 4, 2026 text)
#guard [(987651, Relation.child), (1234561, .spouse), (345671, .grandchild), (345671, .parent), (345671, .unrelated)].map
    (fun (v, r) => NlGlobal.Y2026.Transfers.erfbelasting26.tax { kind := .inheritance, value := v, relation := r })
  == [176417, 65438, 86438, 97557, 121293]
/- art. 35b (2026): 2 345 678 business value: 1 543 500 + 75 % x 802 178 = 1 543 500 + 601 633,5 -> 2 145 133. -/
-- provenance: statute (Successiewet 1956 art. 35b lid 1, 2026 text)
#guard NlGlobal.Y2026.Transfers.borExempt 2345678 == 2145133

/- Employer contributions 2026 (Social.lean docstring): Zvw 6,10 %, AWf laag 2,74 %, Aof hoog 7,63 %, kinderopvang
 0,50 %, all to 79.409; AWf hoog 7,74 %, Aof laag 6,27 %. Wage 61 234: 3 735,27 / 1 677,81 / 4 672,15 / 306,17 ->
 3 735 / 1 677 / 4 672 / 306; wage 87 654 capped at 79 409: 4 843,94 / 2 175,80 / 6 058,90 / 397,04 -> 4 843 / 2 175 /
 6 058 / 397; 61 234 x 7,74 % = 4 739,5 and x 6,27 % = 3 839,3. -/
-- provenance: statute (Zvw art. 42-43, Wfsv art. 27, 36, Wet kinderopvang art. 1.10, Stcrt. 2025, 42324 art. III, IV, VI)
#guard [61234, 87654].map (fun w => [NlGlobal.Y2026.Social.c0, NlGlobal.Y2026.Social.c1, NlGlobal.Y2026.Social.c2,
    NlGlobal.Y2026.Social.c3].map (·.amount w)) == [[3735, 1677, 4672, 306], [4843, 2175, 6058, 397]]
#guard (61234 * NlGlobal.Y2026.Social.awfHighBp / 10000, 61234 * NlGlobal.Y2026.Social.aofLowBp / 10000) == (4739, 3839)

/- Wet MRB 1994 art. 23 (2026, per three months, x 4 per year, cents): mass 2 345 kg is in the 2 300 band (2 251-2 350):
 base 64,24 + 14 x 17,27 = 306,02 -> 122 408; diesel lid 2 a 153,00 + 14 x 16,57 = 384,98 -> 153 992; other fuels lid 2 b
 172,08 + 14 x 18,22 = 427,16 -> 170 864; CNG lid 3 19,05 + 14 x 19,05 = 285,75 -> 114 300; mass 3 456 kg (3 500 band):
 474,12 + 2 x 12,00 = 498,12 -> 199 248. -/
-- provenance: statute (Wet op de motorrijtuigenbelasting 1994 art. 23 lid 1-3, 2026 text)
#guard [(NlGlobal.Other.p10nlYear NlGlobal.Y2026.Other.base26).amount 2345, (NlGlobal.Other.p10nlYear NlGlobal.Y2026.Other.diesel26).amount 2345,
    (NlGlobal.Other.p10nlYear NlGlobal.Y2026.Other.other26).amount 2345, (NlGlobal.Other.p10nlYear NlGlobal.Y2026.Other.gas26).amount 2345,
    (NlGlobal.Other.p10nlYear NlGlobal.Y2026.Other.base26).amount 3456] == [122408, 153992, 170864, 114300, 199248]
/- Wet BPM 1992 art. 9 lid 1 (2026): petrol 123 g/km: 687 + 2 x 77 + 82 x 23 + 181 x 23 = 6 890 (= 2 727 + 181 x 23);
 147 g/km: 9 786 + 297 x 8 = 12 162; 163 g/km: 14 538 + 594 x 8 = 19 290; diesel 123 g/km: 6 890 + 114,83 x 54 = 6 890 +
 6 200,82 -> 13 090. -/
-- provenance: statute (Wet BPM 1992 art. 9 lid 1, version 2026-01-01)
#guard [((NlGlobal.Y2026.Other.bpmVeh26[0]!).amount 2026 { kind := "car", co2GKm := 123, fuel := .petrol, firstRegYear := 2026, newReg := true }),
    ((NlGlobal.Y2026.Other.bpmVeh26[0]!).amount 2026 { kind := "car", co2GKm := 147, fuel := .petrol, firstRegYear := 2026, newReg := true }),
    ((NlGlobal.Y2026.Other.bpmVeh26[0]!).amount 2026 { kind := "car", co2GKm := 163, fuel := .petrol, firstRegYear := 2026, newReg := true }),
    ((NlGlobal.Y2026.Other.bpmVeh26[1]!).amount 2026 { kind := "car", co2GKm := 123, fuel := .diesel, firstRegYear := 2026, newReg := true })]
  == [6890, 12162, 19290, 13090]

/- Wet op de accijns art. 27 lid 1 (from 1.1.2026): petrol 844,69 and gas oil 552,29 per 1 000 L. 123 456,789 L:
 104 282,7 -> 104 282; 68 183,9 -> 68 183. -/
-- provenance: statute (Wet op de accijns art. 27 lid 1 a, b, in force from 1.1.2026)
#guard (NlGlobal.Y2026.Consumption.excise26.duty { good := .petrol, amount := 170000, quantity := 123456789 },
    NlGlobal.Y2026.Consumption.excise26.duty { good := .diesel, amount := 160000, quantity := 123456789 }) == (104282, 68183)

/- Wet Vpb 1969 art. 22 (2026 text, law/vpb_bwb_2026-01-01_0.txt sha256 f5b933a6...0895): "– | € 200.000 | – | 19%" and
 "€ 200.000 | – | € 38.000 | 25,8%". Profit 345 500: 38 000 + 25,8 % x 145 500 = 38 000 + 37 539 = 75 539. -/
-- provenance: statute (Wet Vpb 1969 art. 22, 2026 text)
#guard NlGlobal.Corporate.cit.citTax { profit := 345500, turnover := 10000000 } == 75539
/- art. 20 lid 2 (2026 text): "verrekening in een jaar slechts plaats tot een bedrag van € 1.000.000 vermeerderd met 50% van
 de belastbare winst ... nadat die winst ... is verminderd met een bedrag van € 1.000.000". Profit 3 459 000, losses 9 876 543:
 offset 1 000 000 + 50 % x 2 459 000 = 2 229 500; taxable 1 229 500; 38 000 + 25,8 % x 1 029 500 = 38 000 + 265 611 = 303 611. -/
-- provenance: statute (Wet Vpb 1969 art. 20 lid 2 and art. 22, 2026 text)
#guard NlGlobal.Corporate.cit.citTax { profit := 3459000, lossesForward := 9876543, turnover := 10000000 } == 303611
/- art. 15b lid 1 (2026 text): "komt het saldo aan renten niet in aftrek voor zover dat meer bedraagt dan het hoogste van
 ... a. 24,5% van de gecorrigeerde winst; b. € 1.000.000". (a) profit 4 544 000, interest 3 456 000: gecorrigeerde winst
 8 000 000 x 24,5 % = 1 960 000 > 1 000 000; disallowed 1 496 000; taxable 6 040 000; 38 000 + 25,8 % x 5 840 000 =
 38 000 + 1 506 720 = 1 544 720. (b) profit 1 000 000, interest 1 234 500: 24,5 % x 2 234 500 = 547 452 < 1 000 000;
 disallowed 234 500; taxable 1 234 500; 38 000 + 25,8 % x 1 034 500 = 38 000 + 266 901 = 304 901.
 Not modelled here: art. 15b lid 5 carry-forward, entity-specific profiles (see Corporate.lean). -/
-- provenance: statute (Wet Vpb 1969 art. 15b lid 1 and art. 22, 2026 text)
#guard [NlGlobal.Corporate.cit.citTax { profit := 4544000, interestExpense := 3456000, turnover := 10000000 },
    NlGlobal.Corporate.cit.citTax { profit := 1000000, interestExpense := 1234500, turnover := 10000000 }] == [1544720, 304901]
/- Wet op de dividendbelasting 1965 art. 5 (law/divbel1965_art5_gl_20261212.md, sha256 4cd33608...1551; art. 5 last changed
 2007-01-01, so in force 2026): "De belasting bedraagt 15% van de opbrengst." 1 234 560 x 15 % = 185 184. -/
-- provenance: statute (Wet op de dividendbelasting 1965 art. 5, in force 2026)
#guard NlGlobal.Corporate.wht.amount { kind := .dividend, amount := 1234560, toCompany := true, stakeBp := 0 } == 185184
/- Wet bronbelasting 2021 art. 4.1 (version from 2026-01-01, law/bronbel2021_art4_1_gl_20261213.md): "De belasting bedraagt
 het hoogste percentage, bedoeld in artikel 22 van de Wet op de vennootschapsbelasting 1969" = 25,8 % (art. 22, 2026 text).
 Interest 1 234 500 to a related (60 %) body in a low-tax jurisdiction: 1 234 500 x 25,8 % = 318 501. -/
-- provenance: statute (Wet bronbelasting 2021 art. 4.1 with Wet Vpb 1969 art. 22, 2026 text)
#guard (NlGlobal.Corporate.p10nlSw.chargeOf { kind := .interest, amount := 1234500, toCompany := true, stakeBp := 6000 }
    { lowTax := some true } 0).due == 318501

/- Ufo 2026 (Stcrt. 2025, 42324 art. V "is voor het jaar 2026 0,68%", art. III maximum "€ 79.409"):
 61 234 x 0,68 % = 416,39 -> 416; 87 654 capped at 79 409: 79 409 x 0,68 % = 539,98 -> 539.
 2025 (Stcrt. 2024, 38722): cap 75 864 x 0,68 % = 515,87 -> 515. -/
-- provenance: statute (Wfsv art. 29-31; Stcrt. 2025, 42324 art. III, V; Stcrt. 2024, 38722 art. III, V)
#guard ([61234, 87654].map (NlGlobal.Social.ufoContrib 2026).amount, (NlGlobal.Social.ufoContrib 2025).amount 87654) == ([416, 539], 515)

/- Successiewet 1956 art. 33 (2026): "5°. door een kind van de ouders, tot een bedrag van € 6.908"; "7°. in alle andere
 gevallen: € 2.769"; rates art. 24 lid 1 (2026, band € 158.669). Gift 345 671:
 child: 345 671 - 6 908 = 338 763 -> 10 % x 158 669 = 15 866,9 + 20 % x 180 094 = 36 018,8 -> 51 885,7 -> 51 885;
 unrelated/parent (tarief II): 342 902 -> 30 % x 158 669 = 47 600,7 + 40 % x 184 233 = 73 693,2 -> 121 293;
 spouse (tarief I): 15 866,9 + 20 % x 184 233 = 36 846,6 -> 52 713; grandchild (tarief I + 80 %): 28 560,42 + 36 % x
 184 233 = 66 323,88 -> 94 884. -/
-- provenance: statute (Successiewet 1956 art. 24 lid 1, art. 33 onderdelen 5 and 7, 2026 text)
#guard [(345671, Relation.child), (345671, .unrelated), (345671, .spouse), (345671, .grandchild), (345671, .parent)].map
    (fun (v, r) => NlGlobal.Y2026.Transfers.schenkbelasting26.tax { kind := .gift, value := v, relation := r })
  == [51885, 121293, 52713, 94884, 121293]

/- Wet MRB 1994 (2026 text, law/mrb_bwb_2026-01-01_0_20261211.txt): art. 23b lid 1 "voor het jaar 2026: 70%"; art. 23
 lid 4 "fijnstoftoeslag van 19 percent", lid 5 first admission "voor 1 september 2009" deemed over the limit (behoudens
 tegenbewijs). Mass 2 345 kg, annual euros: base 1 224,08 (above); electric 1 224,08 x 70 % = 856,85 -> 856; diesel
 first admitted 2012: 1 224,08 + 1 539,92 = 2 764,00 -> 2 764; diesel 2007: 2 764,00 x 1,19 = 3 289,16 -> 3 289. -/
-- provenance: statute (Wet op de motorrijtuigenbelasting 1994 art. 23 lid 2, 4, 5 and art. 23b lid 1, 2026 text)
#guard [(NlGlobal.Y2026.Other.veh26[0]!).amount 2026 { kind := "car", massKg := 2345, fuel := .electric, firstRegYear := 2021 },
    (NlGlobal.Y2026.Other.veh26[2]!).amount 2026 { kind := "car", massKg := 2345, fuel := .diesel, firstRegYear := 2007 },
    (NlGlobal.Y2026.Other.veh26[3]!).amount 2026 { kind := "car", massKg := 2345, fuel := .diesel, firstRegYear := 2012 }]
  == [856, 3289, 2764]

end NlGlobal.Y2026.Pins
