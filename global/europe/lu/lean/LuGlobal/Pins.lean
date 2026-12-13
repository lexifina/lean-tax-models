import LuGlobal.Y2026.Model
/-!
# Pins of 2026 PIT literals (O9C, 13 Dec 2026)
Sources: `law/LIR_2026-01-01_ver08052026.txt` (sha256 791c341e…, texte coordonné en vigueur au 1er janvier 2026,
impotsdirects.public.lu, actualisation 08/05/2026); `law/css_consolide_20260101.txt` (sha256 55777847…, Code de la
sécurité sociale, legilux, version 1.1.2026). Year in force: 2026. Expected values worked out by hand from the texts.
-/
namespace LuTax26.Pins
open LuTax26

/-! Class 1a (art. 120bis): "application du tarif au revenu imposable ajusté réduit d'un quart de son complément à
79 380 euros, sous réserve que le taux d'accroissement maximal ne puisse pas dépasser 39 pour cent ... entre 51 804
euros et 117 450 euros, 40 ... entre 117 450 et 176 160, 41 ... entre 176 160 et 234 870 et 42 pour cent ... dépassant
234 870 euros". Tarif art. 118 (0 % < 13 230; 8 % 13 230-15 435; 9 %; 10 %; 11 %; 12 % to 24 255; 14 % to 26 550;
16 % to 28 845; 18 % to 31 140; 20 % to 33 435; 22 % to 35 730; 24 % to 38 025; 26 % to 40 320; 28 % to 42 615;
30 % to 44 910; 32 % to 47 205; 34 % to 49 500; 36 % to 51 795; 38 % to 54 090; 39 % ...).
Ticks = euros × basis points. Below 51 804 the expected value is the art. 118 tarif at y = (5x − 79 380)/4, e.g.
x = 27 113: y = 14 046,25; tax = 8 % × (14 046,25 − 13 230) = 65,30 € → 653 000 ticks.
x = 41 389: y = 31 891,25; tarif(31 140) = 176,40+198,45+220,50+242,55+264,60+321,30+367,20+413,10 = 2 204,10 €,
+ 20 % × 751,25 = 150,25 → 2 354,35 € → 23 543 500 ticks.
Above 51 804: y(51 804) = (259 020 − 79 380)/4 = 44 910, tarif(44 910) = 5 646,60 €; then 39 % up to 117 450,
40 % to 176 160, 41 % to 234 870, 42 % above.
x = 98 317: 5 646,60 + 39 % × 46 513 = 18 140,07 → 23 786,67 € → 237 866 700 ticks.
x = 312 767: 5 646,60 + 39 % × 65 646 + 40 % × 58 710 + 41 % × 58 710 + 42 % × 77 897 = 111 520,38 € -/
-- provenance: statute (LIR art. 118 and 120bis, en vigueur 1.1.2026; values by hand, one point per class-1a band)
#guard tarif1a.ticks 27113 == 653000
#guard tarif1a.ticks 28901 == 2525625
#guard tarif1a.ticks 30577 == 4484750
#guard tarif1a.ticks 32419 == 6870625
#guard tarif1a.ticks 34287 == 9535500
#guard tarif1a.ticks 36093 == 12447750
#guard tarif1a.ticks 37781 == 15568000
#guard tarif1a.ticks 39517 == 19181250
#guard tarif1a.ticks 41389 == 23543500
#guard tarif1a.ticks 43207 == 28234250
#guard tarif1a.ticks 45031 == 33393000
#guard tarif1a.ticks 46883 == 39095750
#guard tarif1a.ticks 48719 == 45209500
#guard tarif1a.ticks 50513 == 51624750
#guard tarif1a.ticks 51001 == 53454750
#guard tarif1a.ticks 52777 == 60260700
#guard tarif1a.ticks 98317 == 237866700
#guard tarif1a.ticks 143911 == 418329400
#guard tarif1a.ticks 201433 == 650944700
#guard tarif1a.ticks 312767 == 1115203800
-- provenance: statute (LIR art. 120bis: marginal 39/40/41/42 % on each side of 117 450, 176 160, 234 870)
#guard tarif1a.ticks 117451 - tarif1a.ticks 117450 == 4000
#guard tarif1a.ticks 117450 - tarif1a.ticks 117449 == 3900
#guard tarif1a.ticks 176161 - tarif1a.ticks 176160 == 4100
#guard tarif1a.ticks 176160 - tarif1a.ticks 176159 == 4000
#guard tarif1a.ticks 234871 - tarif1a.ticks 234870 == 4200
#guard tarif1a.ticks 234870 - tarif1a.ticks 234869 == 4100

/-! CIP, LIR art. 154quinquies (2): "de 300 à 935 euros, le CIP s'élève à 300 euros par an"; CI-CO2 pensionné: "de 300
euros à 40.000 euros, le CI-CO2 pensionné s'élève à 216 euros par an". A pension of 300 €: 300 + 216 = 516 € = 51 600
cents; 299 €: nil. -/
-- provenance: statute (LIR art. 154quinquies (2), en vigueur 1.1.2026)
#guard cipC 300 == 30000
#guard cipC 299 == 0
#guard ({ pension := 300 } : Person).creditsC == 51600
#guard ({ pension := 299 } : Person).creditsC == 0
#guard ({ pension := 935 } : Person).creditsC == 51600

/-! Allocation familiale, CSS art. 271 (1): "due à partir du mois de naissance jusqu'à l'âge de dix-huit ans"; art. 272:
31,75 € per child (index 100), + 5,99 € from 12. Index 968,04 (Jan-May, 5 months) and 992,24 (June-Dec, 7 months):
base 3175 × 9,6804 = 307,35; × 9,9224 = 315,04; supplement 599 × 9,6804 = 57,99; × 9,9224 = 59,44 (cents, half up).
Age 17: 5 × (30 735 + 5 799) + 7 × (31 504 + 5 944) = 182 670 + 262 136 = 444 806 cents. Age 18: nil. -/
-- provenance: statute (CSS art. 271 (1), 272, version 1.1.2026; arithmetic above)
#guard afYearC 17 == 444806
#guard afYearC 18 == 0
/-! Transitional amounts (CSS, loi du 23.7.2016, table, version 1.1.2026, in euros at index 100): group 2 = 35,61,
3 = 41,26, 4 = 44,09, 5 = 45,78, 6 = 46,91, 7 = 47,72, 8 = 48,32, 9 = 48,79, 10 = 49,17, 11 = 49,48, 12 = 49,73,
13 = 49,95, 14 = 50,14, 15 = 50,30, 16 = 50,44, 17 = 50,56, 18 = 50,67, 19 = 50,77, 20 = 50,86, 21 = 50,94,
22 = 51,01, 23 = 51,08, 24 = 51,14, 25 (and more) = 51,20. -/
-- provenance: statute (CSS transitional table of the loi du 23 juillet 2016, version 1.1.2026)
#guard afBaseFor true 4 == 4409
#guard afBaseFor true 5 == 4578
#guard afBaseFor true 6 == 4691
#guard afBaseFor true 7 == 4772
#guard afBaseFor true 8 == 4832
#guard afBaseFor true 9 == 4879
#guard afBaseFor true 10 == 4917
#guard afBaseFor true 11 == 4948
#guard afBaseFor true 12 == 4973
#guard afBaseFor true 13 == 4995
#guard afBaseFor true 14 == 5014
#guard afBaseFor true 15 == 5030
#guard afBaseFor true 16 == 5044
#guard afBaseFor true 17 == 5056
#guard afBaseFor true 18 == 5067
#guard afBaseFor true 19 == 5077
#guard afBaseFor true 20 == 5086
#guard afBaseFor true 21 == 5094
#guard afBaseFor true 22 == 5101
#guard afBaseFor true 23 == 5108
#guard afBaseFor true 24 == 5114
#guard afBaseFor true 25 == 5120
#guard afBaseFor true 26 == 5120
#guard afBaseFor true 30 == 5120
/-! Group 25, age 17: 5120 × 9,6804 = 495,64; × 9,9224 = 508,03; 5 × (49 564 + 5 799) + 7 × (50 803 + 5 944)
= 276 815 + 397 229 = 674 044 cents; age 18: nil (art. 271 (1)). -/
-- provenance: statute (CSS art. 271 (1), 272 and the 2016 transitional table; arithmetic above)
#guard afYearCYB 5120 2026 17 == 674044
#guard afYearCYB 5120 2026 18 == 0

/-! LIR art. 119 (2) c): class 1a for "les personnes ayant terminé leur 64e année au début de l'année d'imposition";
the model's age is at year end, so age 65 at year end, not 64. -/
-- provenance: statute (LIR art. 119 (2) c), en vigueur 1.1.2026)
#guard classOf { age := 65 } false == .c1a
#guard classOf { age := 64 } false == .c1
#guard classOf { age := 40 } true == .c1a

/-! Output euros from cents, half up (model convention). -/
-- provenance: property (rounding of reported cents to euros, half up)
#guard eur 149 == 1 && eur 150 == 2 && eur 250 == 3

end LuTax26.Pins
