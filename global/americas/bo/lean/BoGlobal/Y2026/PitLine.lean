import BoGlobal.Model
import BoGlobal.Y2026.Pit.Basic
import TaxKernel.Keys

-- input (L024, reviewer D2, 2026-12-11): global/americas/bo/lean/BoGlobal/Y2026/Pit/COPIED_FROM.sha256 (sha256 of every copied source module); the vendored 1.x modules. Hashes are of the files today: the generator did not record the version it read.
/-! # Bolivia 2026: the PIT line (the 1.x model copied by y2026/tools/pit_copy.py into `Y2026/Pit/`, namespace
`BoTax26`; 2026 patched by y2026/build/bB5/bo_patch26.py, builder B5)

Reviewer R4 bo pit (RESEARCH_ERRATA 2026-11-23, A): SIN Ley 843 Texto Ordenado al 31.10.2026: art. 26 I (minimum of 2 SMN)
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
  | .obj _ => j.setObjVal! TaxKernel.K.«year».name (toJson (2026 : Int))
  | _ => j
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard at2026 Json.null == Json.null
#guard (at2026 (Json.mkObj [("id", "a")])).getObjValD TaxKernel.K.«year».name == toJson (2026 : Int)

def pitLine26 (args : List String) (j : Json) : Json := copyLine args (at2026 j)

def hh (w : Nat) : Json := Json.mkObj [("id", "a"), ("adults", Json.arr #[Json.mkObj [("age", (40 : Nat)), ("wages", w)]])]
def se (x : Nat) : Json := Json.mkObj [("id", "a"), ("adults", Json.arr #[Json.mkObj [("age", (40 : Nat)), ("selfEmployment", x)]])]
/-! Guards (builder B5). Employee aged 40, SIP contributions computed (12,71 % + ANS). -/
-- D.S. 778 art. 6 II/annex, Ley 1582 art. 2 II: annual contribution 31 470
-- on annual wages 240 000, retaining percentage precision. D.S. 21531 art. 8 a)-c):
-- 2026 base129330, rounded tax16813 less credit5148; 2025 base142530,
-- rounded tax18529 less credit5720. Ordinary tax remains on wages above the deduction.
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard jsonIncomeTax (pitLine26 [] (hh 240000)) == 11665
#guard jsonIncomeTax (pit25 [] (hh 240000)) == 12809
#guard jsonIncomeTax (origLine [] (hh 240000)) == 9948
-- the credit: 12 x 13 % of 1 SMN = 5 148 in 2026 (2025 global 5 720, 1.x 8 580)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((pitLine26 [] (hh 240000)).getObjValD TaxKernel.K.«detail».name).getObjValD TaxKernel.K.«credit13pct2SMN».name == toJson (5148 : Int)
#guard ((pit25 [] (hh 240000)).getObjValD TaxKernel.K.«detail».name).getObjValD TaxKernel.K.«credit13pct2SMN».name == toJson (5720 : Int)
-- Ley065 Glossary/DS778 art6III: 60-SMN cap for ordinary base, uncapped ANS.
-- Annual wage2400000: 2026 contribution675640, 2025 contribution625308, rounded once.
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (pitLine26 [] (hh 2400000)).getObjValD TaxKernel.K.«employeeSocial».name == toJson (675640 : Int)
#guard (pit25 [] (hh 2400000)).getObjValD TaxKernel.K.«employeeSocial».name == toJson (625308 : Int)
-- D.S. 21531 art. 9 b), c) 2: "trece por ciento (13%)" and "dos (2)
-- Salarios Mínimos Nacionales, por cada mes". Annual income100000: before13000;
-- statutory declarer credit8580 in2025 and10296 in2026 (same source clauses).
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard jsonIncomeTax (pitLine26 [] (se 100000)) == 2704 && jsonIncomeTax (pit25 [] (se 100000)) == 4420
-- the copy answers every other year as the 1.x
#guard copyLine [] (hh 240000) == origLine [] (hh 240000)

-- Bono Juancito Pinto (2026: Bs 300/year per school-age child 6-17 in fiscal/convenio schools;
-- D.S. 28899 arts. 1-2, Ley 070 arts. 13-14, MINEDU 26.10.2026). 2025 unchanged.
def hhChildren (w : Nat) (ages : List Nat) (extra : List (String × Json) := []) : Json :=
  Json.mkObj ([("id", Json.str "a"),
    ("adults", Json.arr #[Json.mkObj [("age", toJson (35 : Nat)), ("wages", toJson w)]]),
    ("children", Json.arr ((ages.map fun a => Json.mkObj [("age", toJson a)]).toArray))] ++ extra)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (pitLine26 [] (hhChildren 60000 [])).getObjValD TaxKernel.K.«benefits».name == toJson (0 : Int)
#guard (pitLine26 [] (hhChildren 60000 [6, 10, 15])).getObjValD TaxKernel.K.«benefits».name == toJson (900 : Int)
#guard ((pitLine26 [] (hhChildren 60000 [6, 10, 15])).getObjValD TaxKernel.K.«detail».name).getObjValD TaxKernel.K.«bonoJuancitoPinto».name == toJson (900 : Int)
#guard (pitLine26 [] (hhChildren 60000 [3, 5, 18])).getObjValD TaxKernel.K.«benefits».name == toJson (0 : Int)
#guard (pitLine26 [] (hhChildren 60000 [6, 10, 15] [("boPrivateSchool", Json.bool true)])).getObjValD TaxKernel.K.«benefits».name == toJson (0 : Int)
#guard (pitLine26 [] (hhChildren 60000 [6, 10, 15] [("nonResident", Json.bool true)])).getObjValD TaxKernel.K.«benefits».name == toJson (0 : Int)
#guard (pit25 [] (hhChildren 60000 [6, 10, 15])).getObjValD TaxKernel.K.«benefits».name == toJson (0 : Int)
#guard ((pitLine26 [] (hhChildren 60000 [6, 10, 15])).getObjValD TaxKernel.K.«detail».name).getObjValD TaxKernel.K.«bjpEligibleChildren».name == toJson (3 : Int)

end BoGlobal.Y2026
