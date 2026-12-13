import PtGlobal.Model
import PtGlobal.Y2026.Pit.Legacy
import TaxKernel.Keys

/-! # Portugal 2026: the PIT line (the 1.x model copied by y2026/tools/pit_copy.py; 2026 parameters patched in
`Y2026/Pit/Years.lean` (`y2026`, `ypFor 2026`) by build/b2/pt_patch26.py)

`copyLine` is `PtGlobal.pitLine` on the copy, with the year the line gives (for every year but 2026 byte-identical to
`PtGlobal.pitLine`); `pitLine26` the 2026 model's PIT (tax year 2026 whatever the line says). -/

namespace PtGlobal.Y2026
open TaxKernel TaxKernel.Global Lean

def origLine (args : List String) (j : Json) : Json := PtGlobal.pitLine args j

def copyLine (args : List String) (j : Json) : Json :=
  match parseCanon j with
  | .error e => Json.mkObj [("error", Json.str e)]
  | .ok c => PTTax26R.outJson (PTTax26.country.computeWith args c)

/-- The line as of tax year 2026. A company line without a household has no PIT line (`HouseholdLine.raw` = `null`): it is
passed on unchanged (fix reviewer 2026-11-22, y2026/build/at26fix: `setObjVal!` panicked on it; the panic's value was
that same `null`, so no output changes). -/
def at2026 (j : Json) : Json :=
  match j with
  | .obj _ => j.setObjVal! TaxKernel.K.«year».name (toJson (2026 : Int))
  | _ => j
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard at2026 Json.null == Json.null
#guard (at2026 (Json.mkObj [("id", "a")])).getObjValD TaxKernel.K.«year».name == toJson (2026 : Int)

def pitLine26 (args : List String) (j : Json) : Json := copyLine args (at2026 j)

/-! Guards (PATTERN.md § 7): an employee aged 40 by annual wages (IRS Jovem not applicable), 2026 against 2025. -/
def hh (w : Nat) : Json := Json.mkObj [("id", "a"), ("adults", Json.arr #[Json.mkObj [("age", (40 : Nat)), ("wages", w)]])]
-- art. 68.º taxa média at 12 587: (8 342 x 12,2 + 4 245 x 15,2) / 12 587 = 13,212 %
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (PTTax26.y2026.rows.take 2) == [(8342, 15200, 12200), (12587, 20700, 13212)]
-- top-up (build/b2/pt_patch26_ias.py): IAS 537,13 -> deducao especifica 4 587,09 (2025: 4 462,15) and minimo de
-- existencia 12 880 (2025: 12 180): 30 000 pays 124,94 x 30,6 % = 38 less; 15 000 gets the larger art. 70.º abatimento
#guard [15000, 30000, 60000, 150000].map (fun w => jsonIncomeTax (pitLine26 [] (hh w))) == [1151, 4700, 15203, 53859]
#guard PTTax26.y2026.dedEsp == 458709 && PTTax26.y2026.meRef == 1288000 && PTTax26.y2025.meRef == 1218000
#guard [15000, 30000, 60000, 150000].map (fun w => jsonIncomeTax (origLine [] (hh w))) == [1404, 5007, 15722, 54478]
#guard jsonIncomeTax (pitLine26 [] (hh 0)) == jsonIncomeTax (origLine [] (hh 0))

/-! ## B12 exact checks (expected values computed by hand from the held 2026 law texts, not from the model) -/
-- art. 68.º n.º 1 (DL 212/2026; law/ cirs68, AT portal 2026-12-11): taxa normal / média; coleta = limite x média + excess x normal,
-- cents, half up. E.g. 15 432,10: 12 587 x 13,212 % + 2 845,10 x 20,70 % = 1 662,99 + 588,94 = 2 251,93;
-- 61 234,57: 46 566 x 26,103 % + 14 668,57 x 44,60 % = 12 155,12 + 6 542,18 = 18 697,31;
-- 123 456,79: 86 634 x 34,658 % + 36 822,79 x 48 % = 30 025,61 + 17 674,94 = 47 700,55; n.º 3 (art. 69): joint 98 765,43
-- on half 49 382,715: (46 566 x 26,103 % + 2 816,715 x 44,60 %) x 2 = 26 822,76
-- provenance: statute (CIRS art. 68.º n.º 1 and art. 69.º, via anchor anchor_PTTax26_y2026_art68)
#guard [765432, 1098765, 1543210, 2011111, 2678901, 3876543, 4512345, 6123457, 12345679].map
    (fun x => divR .halfUp (PTTax26.art68ScaledY PTTax26.y2026 1 x) 100000)
  == [93383, 141986, 225193, 328636, 512129, 916086, 1153344, 1869731, 4770055]
#guard divR .halfUp (PTTax26.art68ScaledY PTTax26.y2026 2 9876543) 100000 == 2682276
-- art. 68.º-A n.º 1 "De mais de 80 000 até 250 000 ... 2,5", "Superior a 250 000 ... 5"; n.º 3 joint on the half x 2:
-- 123 456,78 -> 43 456,78 x 2,5 % = 1 086,42; 312 345,67 -> 170 000 x 2,5 % + 62 345,67 x 5 % = 4 250 + 3 117,28 = 7 367,28;
-- joint 345 678,90: half 172 839,45 -> 92 839,45 x 2,5 % = 2 320,99 (2 320,98625) x 2 = 4 641,97 (half up of 4 641,9725)
-- provenance: statute (CIRS art. 68.º-A n.ºs 1 and 3, via anchor anchor_PTTax26_solidarity)
#guard [PTTax26.solidarityCents 1 12345678, PTTax26.solidarityCents 1 31234567, PTTax26.solidarityCents 2 34567890]
  == [108642, 736728, 464197]
-- art. 70.º n.º 3: G = 250 / 12,2 % = 2 049,18 (cents half up); n.º 1 VR = max(12 880, 1,5 x 14 x IAS 537,13 = 11 279,73)
-- = 12 880; n.º 2 b) 2,60, c) 1,35; de = 4 587,09 (art. 25.º: 8,54 x IAS). 11 000: 12 880 - 4 587,09 - 2 049,18 = 6 243,73;
-- 13 500: 6 243,73 - 2,60 x 620 = 4 631,73; 14 321,09: 6 243,73 - 2,60 x 1 441,09 = 2 496,90 (2 496,896); L = 14 628,0055:
-- 15 012,34 by c): abatimento 1 180,06; 16 000: 0
-- provenance: statute (CIRS art. 70.º n.ºs 1-3 and art. 25.º, via anchor anchor_PTTax26_y2026_art70)
#guard PTTax26.meGY PTTax26.y2026 == 204918
#guard [1100000, 1350000, 1432109, 1501234, 1600000].map (fun rb => PTTax26.meAbateY PTTax26.y2026 rb 458709)
  == [624373, 463173, 249690, 118006, 0]
-- art. 78.º-A n.ºs 1-4: ages 9, 5, 2 -> 600 + (600 + 300) + (600 + max(126, 300)) = 2 400 €
-- provenance: statute (CIRS art. 78.º-A, via anchor anchor_PTTax26_y2026_art78A)
#guard PTTax26.dependentsDeduction [2, 5, 9] PTTax26.y2026 == 240000
-- art. 78.º-B n.º 1 "35 %" cap "€ 250"; n.º 9 "45 %" cap "(euro) 335"; CRC art. 53.º 11 %:
-- 1 234,56 x 35 % = 432,10 -> 250; 543,21 x 35 % = 190,12; mono 876,54 x 45 % = 394,44 -> 335; 543,21 x 45 % = 244,44;
-- 34 567,89 x 11 % = 3 802,47 (3 802,4679)
-- provenance: statute (CIRS art. 78.º-B n.ºs 1 and 9; Código Contributivo art. 53.º, via anchor anchor_PTTax26_y2026_art78B)
#guard [PTTax26.despesasGeraisDed 123456 1 false, PTTax26.despesasGeraisDed 54321 1 false,
    PTTax26.despesasGeraisDed 87654 1 true, PTTax26.despesasGeraisDed 54321 1 true, PTTax26.ssEmployee 3456789]
  == [25000, 19012, 33500, 24444, 380247]
-- Full line, employee aged 40: art. 25.º dedução = max(4 587,09, contributions 11 %). 34 567: 3 802,37 < 4 587,09, rc = 34 567 - 4 587,09
-- = 29 979,91, coleta 29 397 x 20,136 % + 582,91 x 34,60 % = 6 121,07. 98 765: rc = 87 900,85, coleta 30 633,70 +
-- solidarity 197,52; 123 457: rc = 109 876,73, coleta 41 182,12 + solidarity 746,92. jsonIncomeTax sums the PIT
-- charges each in whole euros (half up): 6 121; 30 634 + 198 = 30 832; 41 182 + 747 = 41 929
-- provenance: statute (CIRS arts. 25.º, 68.º, 68.º-A, via anchor anchor_PTTax26_y2026_art68)
#guard [34567, 98765, 123457].map (fun w => jsonIncomeTax (pitLine26 [] (hh w))) == [6121, 30832, 41929]

end PtGlobal.Y2026
