import UyGlobal.Model
import UyGlobal.Y2026.Pit.Basic
import TaxKernel.Keys

-- input (L024, reviewer D2, 2026-12-11): global/americas/uy/lean/UyGlobal/Y2026/Pit/COPIED_FROM.sha256 (sha256 of every copied source module); the vendored 1.x modules. Hashes are of the files today: the generator did not record the version it read.
/-! # Uruguay 2026: the PIT line (the 1.x model copied by y2026/tools/pit_copy.py into `Y2026/Pit/`, namespace
`UyTax26`; 2026 patched by y2026/build/bB3/uy_patch26.py, builder B3)

`origLine` is the 1.x line (`UyTax.country`); `copyLine` the copy with the year the line gives (for every year but
2026 byte-identical to `origLine`); `pitLine26` the 2026 model's PIT (tax year 2026 whatever the line says). -/

namespace UyGlobal.Y2026
open TaxKernel TaxKernel.Global Lean

def origLine (args : List String) (j : Json) : Json :=
  match parseCanon j with
  | .error e => Json.mkObj [("error", Json.str e)]
  | .ok c => (UyTax.country.computeWith args c).toJson

/-- The patched copy (2026 amounts, whatever the line's year). -/
def copy26 (args : List String) (j : Json) : Json :=
  match parseCanon j with
  | .error e => Json.mkObj [("error", Json.str e)]
  | .ok c => (UyTax26.country.computeWith args c).toJson

/-- The copy is a 2026-only module (year-less constants in the 1.x): 2026 lines to it, every other year to the 1.x. -/
def copyLine (args : List String) (j : Json) : Json :=
  match parseCanon j with
  | .error e => Json.mkObj [("error", Json.str e)]
  | .ok c => if c.year == 2026 then copy26 args j else origLine args j

/-- The line as of tax year 2026; a non-object (a company line without a household) is passed on unchanged. -/
def at2026 (j : Json) : Json :=
  match j with
  | .obj _ => j.setObjVal! TaxKernel.K.«year».name (toJson (2026 : Int))
  | _ => j
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard at2026 Json.null == Json.null
#guard (at2026 (Json.mkObj [("id", "a")])).getObjValD TaxKernel.K.«year».name == toJson (2026 : Int)

-- Titulo 7 arts. 46-48 govern the annual 2026 assessment as in 2025;
-- Decreto 148/007 art. 60 monthly advances are confined to the legacy endpoint.
def pitLine26 (args : List String) (j : Json) : Json :=
  match parseCanon (at2026 j) with
  | .error e => Json.mkObj [("error", Json.str e)]
  | .ok c => (UyTax.annualCountry.computeWith args c).toJson

def hh (w : Nat) : Json := Json.mkObj [("id", "a"), ("adults", Json.arr #[Json.mkObj [("age", (40 : Nat)), ("wages", w)]])]
/-! Guards (builder B3): employee aged 40 by annual wage. Every peso bracket, the FONASA 2,5 BPC limit, the 20 BPC child
deduction and the 180 BPC deduction-rate limit move with the BPC (6.576 -> 6.864). -/
-- scale: 1 200 000 a year pays 48 230 in 2026 (67 958 in 2025); 4 000 000: 702 531 (713 469)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard [1200000, 4000000].map (fun w => jsonIncomeTax (pitLine26 [] (hh w))) == [48230, 709134]
#guard [1200000, 4000000].map (fun w => jsonIncomeTax (origLine [] (hh w))) == [85238, 787209]
-- FONASA: 200 000 a year (16 666 a month) is above 2,5 BPC in 2025 (16 440: 4,5 %), at most 2,5 BPC in 2026 (17 160: 3 %)
#guard (pitLine26 [] (hh 200000)).getObjValD TaxKernel.K.«employeeSocial».name == toJson (36200 : Int)
#guard (origLine [] (hh 200000)).getObjValD TaxKernel.K.«employeeSocial».name == toJson (39200 : Int)
-- child deduction (20 BPC per child): 1 500 000 with two children: 102 677 in 2026, 112 411 in 2025
def kid : Json := Json.mkObj [("id", "a"), ("adults", Json.arr #[Json.mkObj [("age", (40 : Nat)), ("wages", (1500000 : Nat))]]),
  ("children", Json.arr #[Json.mkObj [("age", (5 : Nat))], Json.mkObj [("age", (8 : Nat))]])]
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (jsonIncomeTax (pitLine26 [] kid), jsonIncomeTax (origLine [] kid)) == (102677, 134011)
-- nothing changed: dividends 7 % (art. 37 B) in both years
def dv : Json := Json.mkObj [("id", "a"), ("adults", Json.arr #[Json.mkObj [("age", (40 : Nat))]]), ("dividends", (1000000 : Nat))]
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard jsonIncomeTax (pitLine26 [] dv) == 70000 && jsonIncomeTax (origLine [] dv) == 70000
-- the copy answers every other year as the 1.x
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard copyLine [] (hh 1200000) == origLine [] (hh 1200000)

-- X-278bbbd2: the sent 2026 annual tax is 20,162.57 UYU; integer components
-- can differ by one peso. This guard checks the independent reported amount.
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard Int.natAbs (jsonIncomeTax (pitLine26 [] (hh 970987)) - 20163) ≤ 1

end UyGlobal.Y2026
