import BoGlobal.Model
import BoGlobal.Y2026.Pit.Basic

/-! # Bolivia 2026: the PIT line (the 1.x model into, namespace
`BoTax26`; 2026 patched)

bo pit (RESEARCH_ERRATA 2026-11-23): SIN Ley 843 Texto Ordenado al 31.10.2026: art. 26 I (minimum of 2 SMN)
and art. 30 (13 %) unchanged; D.S. 21531 art. 8 c) 2 as modified by D.S. 5383 (1.5.2025): the employees' presumed IVA
credit is 13 % of ONE SMN; SMN 2026 Bs 3 300 (D.S. 5516 of 13.1.2026, from 1.1.2026). The SIP 60-SMN cap moves with it.

`origLine` is the 1.x line (`BoTax.country`: 2 SMN, Bs 2 750); `pit25` the 2025 global PIT (`BoGlobal.country25`: 2 SMN
January-April 2025, 1 SMN from May); `copyLine` the copy with the year the line gives (for every year but 2026 the 1.x);
`pitLine26` the 2026 model's PIT (tax year 2026 whatever the line says). -/

namespace BoGlobal.Y2026
open TaxKernel TaxKernel.Global Lean

def origLine (args : List String) (j : Json) : Json :=
  match parseCanon j with
  | .error e => Json.mkObj [("error", Json.str e)]
  | .ok c => (BoTax.country.computeWith args c).toJson

/-- The 2025 global PIT (2025 fix, D.S. 5383 from May 2025). -/
def pit25 (args : List String) (j : Json) : Json :=
  match parseCanon j with
  | .error e => Json.mkObj [("error", Json.str e)]
  | .ok c => (BoGlobal.country25.computeWith args c).toJson

/-- The patched copy (2026 amounts, whatever the line's year). -/
def copy26 (args : List String) (j : Json) : Json :=
  match parseCanon j with
  | .error e => Json.mkObj [("error", Json.str e)]
  | .ok c => (BoTax26.country.computeWith args c).toJson

/-- The copy is a 2026-only module (year-less constants in the 1.x): 2026 lines to it, every other year to the 1.x. -/
def copyLine (args : List String) (j : Json) : Json :=
  match parseCanon j with
  | .error e => Json.mkObj [("error", Json.str e)]
  | .ok c => if c.year == 2026 then copy26 args j else origLine args j

/-- The line as of tax year 2026; a non-object (a company line without a household) is passed on unchanged. -/
def at2026 (j : Json) : Json :=
  match j with
  | .obj _ => j.setObjVal! "year" (toJson (2026 : Int))
  | _ => j
#guard at2026 Json.null == Json.null
#guard (at2026 (Json.mkObj [("id", "a")])).getObjValD "year" == toJson (2026 : Int)

def pitLine26 (args : List String) (j : Json) : Json := copyLine args (at2026 j)

def hh (w : Nat) : Json := Json.mkObj [("id", "a"), ("adults", Json.arr #[Json.mkObj [("age", (40 : Nat)), ("wages", w)]])]
def se (x : Nat) : Json := Json.mkObj [("id", "a"), ("adults", Json.arr #[Json.mkObj [("age", (40 : Nat)), ("selfEmployment", x)]])]
/-! Guards. Employee aged 40, SIP contributions computed (12,71 % + ANS). -/
-- 20 000 a month (SIP 2 623): base 20 000 - 2 612 - 2 SMN; 2026: 13 % of 10 777 x 12 = 16 812 less 12 x 429 = 11 664;
-- 2025 global: 13 % of 11 877 x 12 = 18 528 less 4 x 715 + 8 x 358 = 12 804; 1.x (2 SMN credit all year): 9 948
#guard jsonIncomeTax (pitLine26 [] (hh 240000)) == 11664
#guard jsonIncomeTax (pit25 [] (hh 240000)) == 12804
#guard jsonIncomeTax (origLine [] (hh 240000)) == 9948
-- the credit: 12 x 13 % of 1 SMN = 5 148 in 2026 (2025 global 5 724, 1.x 8 580)
#guard ((pitLine26 [] (hh 240000)).getObjValD "detail").getObjValD "credit13pct2SMN" == toJson (5148 : Int)
#guard ((pit25 [] (hh 240000)).getObjValD "detail").getObjValD "credit13pct2SMN" == toJson (5724 : Int)
-- the 60-SMN cap of the SIP base: 200 000 a month: 2026 cap 198 000 (56 304 a month), 2025 cap 165 000 (52 110)
#guard (pitLine26 [] (hh 2400000)).getObjValD "employeeSocial" == toJson (675648 : Int)
#guard (pit25 [] (hh 2400000)).getObjValD "employeeSocial" == toJson (625320 : Int)
-- nothing changed: self-employment 13 % of gross (art. 19 g) in both years
#guard jsonIncomeTax (pitLine26 [] (se 100000)) == 13000 && jsonIncomeTax (pit25 [] (se 100000)) == 13000
-- the copy answers every other year as the 1.x
#guard copyLine [] (hh 240000) == origLine [] (hh 240000)

end BoGlobal.Y2026
