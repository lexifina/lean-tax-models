import ItGlobal.Y2026.Pit.Irpef

/-!
# Exact-value pins for the 2026 IRPEF detrazioni (TUIR artt. 12 c. 1 a)-b), 13 cc. 1, 1.1, 3, 3-bis, 5, 5-ter;
L. 207/2024 art. 1 c. 6). Expected values are worked by hand from the statute text (arithmetic in each docstring;
ratios truncated to four decimals per art. 13 c. 6, products to the cent half up). Inputs are cents of reddito
complessivo. Each guard sits where one band limit, divisor or amount of the 2026 text changes the result.
-/

namespace ITTax26
open TaxKernel

/- Art. 13 c. 1 b), 2026, R = 1500050 cents: q = trunc4((2800000 - 1500050) / 1300000) = 9999; 119000 x 9999 / 10000 = 118988.1 -> 118988 (half up); + 191000 = 309988 = 309988. "1.910 euro, aumentata del prodotto tra 1.190 euro e ... (28.000 - R) / 13.000"; c) "1.910 euro ... (50.000 - R) / 22.000". -/
-- provenance: statute (TUIR art. 13, normattiva AKN vigenza 2026-12-01, law/tuir917_akn20261201.xml sha256 ee3275d0)
#guard detrDip 1500050 2026 = 309988

/- Art. 13 c. 1 b), 2026, R = 2345678 cents: q = trunc4((2800000 - 2345678) / 1300000) = 3494; 119000 x 3494 / 10000 = 41578.6 -> 41579 (half up); + 191000 = 232579 = 232579. "1.910 euro, aumentata del prodotto tra 1.190 euro e ... (28.000 - R) / 13.000"; c) "1.910 euro ... (50.000 - R) / 22.000". -/
-- provenance: statute (TUIR art. 13, normattiva AKN vigenza 2026-12-01, law/tuir917_akn20261201.xml sha256 ee3275d0)
#guard detrDip 2345678 2026 = 232579

/- Art. 13 c. 1 b), 2026, R = 2600025 cents: q = trunc4((2800000 - 2600025) / 1300000) = 1538; 119000 x 1538 / 10000 = 18302.2 -> 18302 (half up); + 191000 = 209302 ; c. 1.1 bonus 65 euro (25.000 < R <= 35.000): + 6500 = 215802. "1.910 euro, aumentata del prodotto tra 1.190 euro e ... (28.000 - R) / 13.000"; c) "1.910 euro ... (50.000 - R) / 22.000". -/
-- provenance: statute (TUIR art. 13, normattiva AKN vigenza 2026-12-01, law/tuir917_akn20261201.xml sha256 ee3275d0)
#guard detrDip 2600025 2026 = 215802

/- Art. 13 c. 1 b), 2026, R = 2500050 cents: q = trunc4((2800000 - 2500050) / 1300000) = 2307; 119000 x 2307 / 10000 = 27453.3 -> 27453 (half up); + 191000 = 218453 ; c. 1.1 bonus 65 euro (25.000 < R <= 35.000): + 6500 = 224953. "1.910 euro, aumentata del prodotto tra 1.190 euro e ... (28.000 - R) / 13.000"; c) "1.910 euro ... (50.000 - R) / 22.000". -/
-- provenance: statute (TUIR art. 13, normattiva AKN vigenza 2026-12-01, law/tuir917_akn20261201.xml sha256 ee3275d0)
#guard detrDip 2500050 2026 = 224953

/- Art. 13 c. 1 c), 2026, R = 3500050 cents: q = trunc4((5000000 - 3500050) / 2200000) = 6817; 191000 x 6817 / 10000 = 130204.7 -> 130205 (half up); + 0 = 130205 = 130205. "1.910 euro, aumentata del prodotto tra 1.190 euro e ... (28.000 - R) / 13.000"; c) "1.910 euro ... (50.000 - R) / 22.000". -/
-- provenance: statute (TUIR art. 13, normattiva AKN vigenza 2026-12-01, law/tuir917_akn20261201.xml sha256 ee3275d0)
#guard detrDip 3500050 2026 = 130205

/- Art. 13 c. 1 c), 2026, R = 4158254 cents: q = trunc4((5000000 - 4158254) / 2200000) = 3826; 191000 x 3826 / 10000 = 73076.6 -> 73077 (half up); + 0 = 73077 = 73077. "1.910 euro, aumentata del prodotto tra 1.190 euro e ... (28.000 - R) / 13.000"; c) "1.910 euro ... (50.000 - R) / 22.000". -/
-- provenance: statute (TUIR art. 13, normattiva AKN vigenza 2026-12-01, law/tuir917_akn20261201.xml sha256 ee3275d0)
#guard detrDip 4158254 2026 = 73077

/- Art. 13 c. 1 d): R = 50.000,50 > 50.000 gives no detrazione = 0. -/
-- provenance: statute (TUIR art. 13, normattiva AKN vigenza 2026-12-01, law/tuir917_akn20261201.xml sha256 ee3275d0)
#guard detrDip 5000050 2026 = 0

/- Art. 13 c. 1 a): R = 12.345,67 <= 15.000: "1.955 euro" = 195500. -/
-- provenance: statute (TUIR art. 13, normattiva AKN vigenza 2026-12-01, law/tuir917_akn20261201.xml sha256 ee3275d0)
#guard detrDip 1234567 2026 = 195500

/- Art. 13 c. 3, 2026, R = 850050 cents: q = trunc4((2800000 - 850050) / 1950000) = 9999; 125500 x 9999 / 10000 = 125487.45 -> 125487 (half up); + 70000 = 195487 = 195487. "700 euro, aumentata del prodotto fra 1.255 euro e ... (28.000 - R) / 19.500"; c) "700 euro ... (50.000 - R) / 22.000". -/
-- provenance: statute (TUIR art. 13, normattiva AKN vigenza 2026-12-01, law/tuir917_akn20261201.xml sha256 ee3275d0)
#guard detrPen 850050 = 195487

/- Art. 13 c. 3, 2026, R = 1616906 cents: q = trunc4((2800000 - 1616906) / 1950000) = 6067; 125500 x 6067 / 10000 = 76140.85 -> 76141 (half up); + 70000 = 146141 = 146141. "700 euro, aumentata del prodotto fra 1.255 euro e ... (28.000 - R) / 19.500"; c) "700 euro ... (50.000 - R) / 22.000". -/
-- provenance: statute (TUIR art. 13, normattiva AKN vigenza 2026-12-01, law/tuir917_akn20261201.xml sha256 ee3275d0)
#guard detrPen 1616906 = 146141

/- Art. 13 c. 3, 2026, R = 1987654 cents: q = trunc4((2800000 - 1987654) / 1950000) = 4165; 125500 x 4165 / 10000 = 52270.75 -> 52271 (half up); + 70000 = 122271 = 122271. "700 euro, aumentata del prodotto fra 1.255 euro e ... (28.000 - R) / 19.500"; c) "700 euro ... (50.000 - R) / 22.000". -/
-- provenance: statute (TUIR art. 13, normattiva AKN vigenza 2026-12-01, law/tuir917_akn20261201.xml sha256 ee3275d0)
#guard detrPen 1987654 = 122271

/- Art. 13 c. 3, 2026, R = 2500050 cents: q = trunc4((2800000 - 2500050) / 1950000) = 1538; 125500 x 1538 / 10000 = 19301.9 -> 19302 (half up); + 70000 = 89302 ; c. 3-bis + 50 euro (25.000 < R <= 29.000): + 5000 = 94302. "700 euro, aumentata del prodotto fra 1.255 euro e ... (28.000 - R) / 19.500"; c) "700 euro ... (50.000 - R) / 22.000". -/
-- provenance: statute (TUIR art. 13, normattiva AKN vigenza 2026-12-01, law/tuir917_akn20261201.xml sha256 ee3275d0)
#guard detrPen 2500050 = 94302

/- Art. 13 c. 3, 2026, R = 2900050 cents: q = trunc4((5000000 - 2900050) / 2200000) = 9545; 70000 x 9545 / 10000 = 66815.0 -> 66815 (half up); + 0 = 66815 = 66815. "700 euro, aumentata del prodotto fra 1.255 euro e ... (28.000 - R) / 19.500"; c) "700 euro ... (50.000 - R) / 22.000". -/
-- provenance: statute (TUIR art. 13, normattiva AKN vigenza 2026-12-01, law/tuir917_akn20261201.xml sha256 ee3275d0)
#guard detrPen 2900050 = 66815

/- Art. 13 c. 3, 2026, R = 4123457 cents: q = trunc4((5000000 - 4123457) / 2200000) = 3984; 70000 x 3984 / 10000 = 27888.0 -> 27888 (half up); + 0 = 27888 = 27888. "700 euro, aumentata del prodotto fra 1.255 euro e ... (28.000 - R) / 19.500"; c) "700 euro ... (50.000 - R) / 22.000". -/
-- provenance: statute (TUIR art. 13, normattiva AKN vigenza 2026-12-01, law/tuir917_akn20261201.xml sha256 ee3275d0)
#guard detrPen 4123457 = 27888

/- Art. 13 c. 3 a): R = 8.499,50 <= 8.500: "1.955 euro" = 195500. -/
-- provenance: statute (TUIR art. 13, normattiva AKN vigenza 2026-12-01, law/tuir917_akn20261201.xml sha256 ee3275d0)
#guard detrPen 849950 = 195500

/- Art. 13 c. 5, 2026, R = 550050 cents: q = trunc4((2800000 - 550050) / 2250000) = 9999; 76500 x 9999 / 10000 = 76492.35 -> 76492 (half up); + 50000 = 126492 = 126492. "500 euro, aumentata del prodotto fra 765 euro e ... (28.000 - R) / 22.500"; b-bis) "500 euro ... (50.000 - R) / 22.000". -/
-- provenance: statute (TUIR art. 13, normattiva AKN vigenza 2026-12-01, law/tuir917_akn20261201.xml sha256 ee3275d0)
#guard detrAut 550050 = 126492

/- Art. 13 c. 5, 2026, R = 1100050 cents: q = trunc4((2800000 - 1100050) / 2250000) = 7555; 76500 x 7555 / 10000 = 57795.75 -> 57796 (half up); + 50000 = 107796 ; c. 5-ter + 50 euro (11.000 < R <= 17.000): + 5000 = 112796. "500 euro, aumentata del prodotto fra 765 euro e ... (28.000 - R) / 22.500"; b-bis) "500 euro ... (50.000 - R) / 22.000". -/
-- provenance: statute (TUIR art. 13, normattiva AKN vigenza 2026-12-01, law/tuir917_akn20261201.xml sha256 ee3275d0)
#guard detrAut 1100050 = 112796

/- Art. 13 c. 5, 2026, R = 1700050 cents: q = trunc4((2800000 - 1700050) / 2250000) = 4888; 76500 x 4888 / 10000 = 37393.2 -> 37393 (half up); + 50000 = 87393 = 87393. "500 euro, aumentata del prodotto fra 765 euro e ... (28.000 - R) / 22.500"; b-bis) "500 euro ... (50.000 - R) / 22.000". -/
-- provenance: statute (TUIR art. 13, normattiva AKN vigenza 2026-12-01, law/tuir917_akn20261201.xml sha256 ee3275d0)
#guard detrAut 1700050 = 87393

/- Art. 13 c. 5, 2026, R = 1600000 cents: q = trunc4((2800000 - 1600000) / 2250000) = 5333; 76500 x 5333 / 10000 = 40797.45 -> 40797 (half up); + 50000 = 90797 ; c. 5-ter + 50 euro (11.000 < R <= 17.000): + 5000 = 95797. "500 euro, aumentata del prodotto fra 765 euro e ... (28.000 - R) / 22.500"; b-bis) "500 euro ... (50.000 - R) / 22.000". -/
-- provenance: statute (TUIR art. 13, normattiva AKN vigenza 2026-12-01, law/tuir917_akn20261201.xml sha256 ee3275d0)
#guard detrAut 1600000 = 95797

/- Art. 13 c. 5, 2026, R = 2800050 cents: q = trunc4((5000000 - 2800050) / 2200000) = 9999; 50000 x 9999 / 10000 = 49995.0 -> 49995 (half up); + 0 = 49995 = 49995. "500 euro, aumentata del prodotto fra 765 euro e ... (28.000 - R) / 22.500"; b-bis) "500 euro ... (50.000 - R) / 22.000". -/
-- provenance: statute (TUIR art. 13, normattiva AKN vigenza 2026-12-01, law/tuir917_akn20261201.xml sha256 ee3275d0)
#guard detrAut 2800050 = 49995

/- Art. 13 c. 5, 2026, R = 3043266 cents: q = trunc4((5000000 - 3043266) / 2200000) = 8894; 50000 x 8894 / 10000 = 44470.0 -> 44470 (half up); + 0 = 44470 = 44470. "500 euro, aumentata del prodotto fra 765 euro e ... (28.000 - R) / 22.500"; b-bis) "500 euro ... (50.000 - R) / 22.000". -/
-- provenance: statute (TUIR art. 13, normattiva AKN vigenza 2026-12-01, law/tuir917_akn20261201.xml sha256 ee3275d0)
#guard detrAut 3043266 = 44470

/- Art. 13 c. 5, 2026, R = 4123457 cents: q = trunc4((5000000 - 4123457) / 2200000) = 3984; 50000 x 3984 / 10000 = 19920.0 -> 19920 (half up); + 0 = 19920 = 19920. "500 euro, aumentata del prodotto fra 765 euro e ... (28.000 - R) / 22.500"; b-bis) "500 euro ... (50.000 - R) / 22.000". -/
-- provenance: statute (TUIR art. 13, normattiva AKN vigenza 2026-12-01, law/tuir917_akn20261201.xml sha256 ee3275d0)
#guard detrAut 4123457 = 19920

/- Art. 13 c. 5 a): R = 5.499,50 <= 5.500: "1.265 euro" = 126500. -/
-- provenance: statute (TUIR art. 13, normattiva AKN vigenza 2026-12-01, law/tuir917_akn20261201.xml sha256 ee3275d0)
#guard detrAut 549950 = 126500

/- Art. 12 c. 1 a) 1), 2026, R = 1234567: q = trunc4(1234567/1500000) = 8230; 11000 x 8230/10000 = 9053.0 -> 9053; 80000 - 9053 = 70947. "800 euro, diminuiti del prodotto tra 110 euro e ... reddito complessivo e 15.000 euro". -/
-- provenance: statute (TUIR art. 12, normattiva AKN vigenza 2026-12-01, law/tuir917_akn20261201.xml sha256 ee3275d0)
#guard detrConiuge 1234567 = 70947

/- Art. 12 c. 1 a) 2): 15.000 < R = 15.000,50 <= 40.000: "690 euro" = 69000 (no c. 1 b) supplement below 29.000). -/
-- provenance: statute (TUIR art. 12, normattiva AKN vigenza 2026-12-01, law/tuir917_akn20261201.xml sha256 ee3275d0)
#guard detrConiuge 1500050 = 69000

/- Art. 12 c. 1 a) 2) + b) 2): R = 29.876,54 in (29.200, 34.700]: 69000 + 2000 = 71000. -/
-- provenance: statute (TUIR art. 12, normattiva AKN vigenza 2026-12-01, law/tuir917_akn20261201.xml sha256 ee3275d0)
#guard detrConiuge 2987654 = 71000

/- Art. 12 c. 1 a) 3), 2026: "690 euro ... (80.000 - R) / 40.000", R = 4000050: q = trunc4((8000000 - 4000050) / 4000000) = 9999; 69000 x 9999 / 10000 = 68993.1 -> 68993 (half up); + 0 = 68993 = 68993. -/
-- provenance: statute (TUIR art. 12, normattiva AKN vigenza 2026-12-01, law/tuir917_akn20261201.xml sha256 ee3275d0)
#guard detrConiuge 4000050 = 68993

/- Art. 12 c. 1 a) 3), 2026: "690 euro ... (80.000 - R) / 40.000", R = 4247928: q = trunc4((8000000 - 4247928) / 4000000) = 9380; 69000 x 9380 / 10000 = 64722.0 -> 64722 (half up); + 0 = 64722 = 64722. -/
-- provenance: statute (TUIR art. 12, normattiva AKN vigenza 2026-12-01, law/tuir917_akn20261201.xml sha256 ee3275d0)
#guard detrConiuge 4247928 = 64722

/- Art. 12 c. 1 a) 3), 2026: "690 euro ... (80.000 - R) / 40.000", R = 6543219: q = trunc4((8000000 - 6543219) / 4000000) = 3641; 69000 x 3641 / 10000 = 25122.9 -> 25123 (half up); + 0 = 25123 = 25123. -/
-- provenance: statute (TUIR art. 12, normattiva AKN vigenza 2026-12-01, law/tuir917_akn20261201.xml sha256 ee3275d0)
#guard detrConiuge 6543219 = 25123

/- Art. 12 c. 1 a): R = 80.000,50 > 80.000: no detrazione = 0. -/
-- provenance: statute (TUIR art. 12, normattiva AKN vigenza 2026-12-01, law/tuir917_akn20261201.xml sha256 ee3275d0)
#guard detrConiuge 8000050 = 0

/- L. 207/2024 c. 6: R = 20.000,00 is not "superiore a 20.000 euro": 0. -/
-- provenance: statute (L. 207/2024 art. 1 c. 6, normattiva vigenza 2026-12-01, law/l207_2024_vig20261201.html)
#guard ulteriore 2000000 = 0

/- L. 207/2024 c. 6 a): 20.000 < R = 20.000,50 <= 32.000: "1.000 euro" = 100000. -/
-- provenance: statute (L. 207/2024 art. 1 c. 6, normattiva vigenza 2026-12-01, law/l207_2024_vig20261201.html)
#guard ulteriore 2000050 = 100000

/- L. 207/2024 c. 6 b): "1.000 euro e ... (40.000 - R) / 8.000", exact: 100000 x (4000000-3200050) / 800000 = 99993.75 -> 99994 (half up). -/
-- provenance: statute (L. 207/2024 art. 1 c. 6, normattiva vigenza 2026-12-01, law/l207_2024_vig20261201.html)
#guard ulteriore 3200050 = 99994

/- L. 207/2024 c. 6 b): "1.000 euro e ... (40.000 - R) / 8.000", exact: 100000 x (4000000-3654321) / 800000 = 43209.875 -> 43210 (half up). -/
-- provenance: statute (L. 207/2024 art. 1 c. 6, normattiva vigenza 2026-12-01, law/l207_2024_vig20261201.html)
#guard ulteriore 3654321 = 43210

/- L. 207/2024 c. 6 b): "1.000 euro e ... (40.000 - R) / 8.000", exact: 100000 x (4000000-3999950) / 800000 = 6.25 -> 6 (half up). -/
-- provenance: statute (L. 207/2024 art. 1 c. 6, normattiva vigenza 2026-12-01, law/l207_2024_vig20261201.html)
#guard ulteriore 3999950 = 6

/- L. 207/2024 c. 6: R = 40.000,50 > 40.000: 0. -/
-- provenance: statute (L. 207/2024 art. 1 c. 6, normattiva vigenza 2026-12-01, law/l207_2024_vig20261201.html)
#guard ulteriore 4000050 = 0

end ITTax26
