import DzTax.Basic
import DzGlobal.Y2026.Req80WhtSurcharge
import DzGlobal.Y2026.Model
/-!
Exact-value pins (ltm-o7c, 13 Dec 2026) for literals of the 2026 computation path.
Expected values are worked out by hand from the law texts saved under `law/` (see ARCHIVE_INDEX.tsv):
- CIDTA (DGI 2023 FR) art. 104: law/dz_dgi_cidta_2023_fr_a22.txt; 2026: LF 2026 art. 11 (law/dz_lf2026_art-011_gl_20261212.md).
- Employer contribution: décret exécutif 06-339, law/dz_jo_F2006060.txt lines 922 and 929.
- CTCA 2025 (DGI, AR) pp. 17 and 21: law/dgi_ctca_2025_ar.pdf; 2026 "sans changement": LF 2026 art. 54 and 56
  (law/dz_lf2026_art-054_gl_20261213.md, law/dz_lf2026_art-056_gl_20261213.md).
-/
namespace DzGlobal.Pins
open TaxKernel TaxKernel.Global Lean DzTax
open DzGlobal.Y2026.Req80WhtSurcharge

-- provenance: statute (CIDTA art. 104-II-4-b: "1%, libératoire ... inférieure ou égale à 50.000 DA" and "10 %, pour la fraction ... supérieure à 50.000 DA"; 50000 x 1 % = 500, (123457 - 50000) x 10 % = 7345.7 -> 7345; total 7845)
#guard statutoryWht26 .art60 123457 true "savings" == 7845
-- provenance: statute (CIDTA art. 104-II-4-b: 50 % "titres anonymes ou au porteur"; 123457 x 50 % = 61728.5 -> 61728)
#guard statutoryWht26 .art60 123457 true "bearer" == 61728
-- provenance: statute (CIDTA art. 104-II-4-b: 10 % on interest; 123457 x 10 % = 12345.7 -> 12345)
#guard statutoryWht26 .art60 123457 true "" == 12345
-- provenance: statute (CIDTA art. 104-III: "24%, pour les revenus énumérés à l'article 33"; 123457 x 24 % = 29629.68 -> 29629)
#guard statutoryWht26 .art33 123457 false "" == 29629
-- provenance: statute (LF 2026 art. 11, CIDTA art. 104-II-4-a: dividends 10 %; 123457 x 10 % = 12345.7 -> 12345)
#guard statutoryWht26 .art54Div 123457 true "" == 12345
-- provenance: statute (CIDTA art. 104-III, non-resident dividends 15 %; 123457 x 15 % = 18518.55 -> 18518)
#guard statutoryWht26 .art54Div 123457 false "" == 18518

/- provenance: statute (CIDTA art. 104-II-3-a, retired workers 30.000-42.500 DA: IRG = IRG(t1) x 93/61 - 81 213/41.
   At 30240: scale IRG(t1) = (30240-20000) x 23 % = 2355.2, abatement 40 % = 942.08 < 1000 -> 1000; t1 = 1355.2 -> afterFirst;
   1355.2 x 93/61 = 2066.13; 81213/41 = 1980.80; 2066.13 - 1980.80 = 85.3 -> 85) -/
#guard monthlyIRG true 30240 == 85
-- provenance: statute (CIDTA art. 104-II-3-a: the retired formula stops below 42.500 DA; at 42500 the scale applies: 20000 x 23 % + 2500 x 27 % = 5275, abatement 40 % = 2110 capped at 1500 -> 3775)
#guard monthlyIRG true 42500 == 3775
-- provenance: statute (CIDTA art. 104-II-3-a, salaried 30.000-35.000: IRG x 137/51 - 27 925/8; at 30240: 1355.2 x 137/51 = 3640.39 - 3490.625 = 149.77 -> 149)
#guard monthlyIRG false 30240 == 149
-- provenance: statute (CIDTA art. 104-II-3-a: exemption up to 30.000 DA a month; 30001 -> (10001 x 23 % = 2300.23 - 1000) = 1300.23; x 137/51 = 3492.77 - 3490.625 = 2.1 -> 2)
#guard monthlyIRG false 30001 == 2
-- provenance: statute (annual 360006 = 12 x 30000.5 DA: monthly scale 10000.5 x 23 % = 2300.115 - 1000 = 1300.115; x 137/51 = 3492.47 - 3490.625 = 1.84 -> 1 a month; x 12 = 12)
#guard wageIRG 360006 == 12

-- provenance: statute (décret exécutif 06-339: "25% de l'assiette ... à la charge de l'employeur" + "0,5% ... Fonds des œuvres sociales" = 25,5 %; 1234567 x 25,5 % = 314814.585 -> 314814)
#guard (DzGlobal.social.run default ({ id := "h", household := { id := "h", adults := [{ wages := 1234567 }] } } : CanonGlobal) default).map (·.due) == [314814]

def exciseG (lines : List Spend) (subs : List String) : CanonGlobal :=
  { id := "h", household := { id := "h" }, consumption := lines,
    raw := Json.mkObj [("consumption", Json.arr (subs.map fun s => Json.mkObj [("sub", Json.str s)]).toArray)] }

/- provenance: statute (CTCA art. 25 (2025 DGI ed. p. 17; LF 2026 art. 54 "sans changement"): beer <= 5 % 4368 DA/hl, above 5 % 5560 DA/hl;
   CTCA art. 28 bis (p. 21; LF 2026 art. 56): premium petrol 1600, ordinary/unleaded 1700, diesel 900 DA/hl.
   Quantity 123457 thousandths of a litre = 1.23457 hl: x4368 = 5392.6 -> 5392 (abv 4.80 % and 5.00 %), x5560 = 6864.2 -> 6864 (5.01 %),
   x1600 = 1975.3 -> 1975, x1700 = 2098.7 -> 2098, x900 = 1111.1 -> 1111; abv 100.01 % is not beer: no charge) -/
#guard (DzGlobal.Y2026.exciseCharges26 (exciseG
  [{ good := .beer, amount := 1000, quantity := 123457, abvBp := 480 }, { good := .beer, amount := 1000, quantity := 123457, abvBp := 500 },
   { good := .beer, amount := 1000, quantity := 123457, abvBp := 501 }, { good := .beer, amount := 1000, quantity := 123457, abvBp := 10001 },
   { good := .petrol, amount := 1000, quantity := 123457 }, { good := .petrol, amount := 1000, quantity := 123457 },
   { good := .diesel, amount := 1000, quantity := 123457 }]
  ["", "", "", "", "premium", "", ""])).map (·.due) == [5392, 5392, 6864, 1975, 2098, 1111]

end DzGlobal.Pins
