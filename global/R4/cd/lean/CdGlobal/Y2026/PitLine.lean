import CdGlobal.Model
import CdGlobal.Y2026.Pit.Basic
import TaxKernel.Keys

/-! # DR Congo 2026: the PIT line, the IRPP (the 1.x IPR model copied by y2026/tools/pit_copy.py into `Y2026/Pit/`,
namespace `CdTax26`; 2026 patched by y2026/build/bB5/cd_patch26.py, builder B5)

Reviewer R4 cd pit (RESEARCH_ERRATA 2026-11-23, A): Loi 23/053 du 30 novembre 2023 (IS-IRPP; JO n. special 29.12.2023;
DGI PDF, OCR `y2026/research/src/cd/r4/loi23053_ocr.txt`) "entre en vigueur après vingt-quatre mois à compter du 31
décembre de l'année de sa promulgation" (art. 153): the IRPP replaces the cedular IPR and impôt mobilier for income 2026.
Art. 118 keeps the IPR bands and the 30 % cap on the global net income rounded down to the thousand FC; arts. 70-71 deduct
pension contributions from wages; arts. 72, 81 add dividends and interest (gross); arts. 120-121: 20 % withheld at source
and credited; art. 122: the minimum concerns business income only; art. 123: 2 % per dependant (max 9), none on the tax
of the income above the third bracket.

`origLine` is the 1.x line (`CdTax.country`, the IPR); `copyLine` the copy with the year the line gives (for every year
but 2026 the 1.x); `pitLine26` the 2026 model's PIT (tax year 2026 whatever the line says). -/

namespace CdGlobal.Y2026
open TaxKernel TaxKernel.Global Lean

def origLine (args : List String) (j : Json) : Json :=
  match parseCanon j with
  | .error e => Json.mkObj [("error", Json.str e)]
  | .ok c => (CdTax.country.computeWith args c).toJson

/-- The patched copy (the 2026 IRPP, whatever the line's year). -/
def copy26 (args : List String) (j : Json) : Json :=
  match parseCanon j with
  | .error e => Json.mkObj [("error", Json.str e)]
  | .ok c => (CdTax26.country.computeWith args c).toJson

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
def hhk (w : Nat) (k : Nat) : Json := Json.mkObj [("id", "a"), ("adults", Json.arr #[Json.mkObj [("age", (40 : Nat)), ("wages", w)]]),
  ("children", Json.arr ((List.replicate k (Json.mkObj [("age", (5 : Nat))])).toArray))]
def hhc (w : Nat) (key : String) (x : Nat) : Json :=
  Json.mkObj [("id", "a"), ("adults", Json.arr #[Json.mkObj [("age", (40 : Nat)), ("wages", w)]]), (key, toJson x)]
/-! Guards (builder B5). Employee aged 40; CNSS worker 5 % deducted (Décret 18/041 art. 3; Loi 23/053 art. 71). -/
-- Article 150: 12 000 000 (net 11 400 000): IRPP 1 476 700; 2025 IPR 1 476 720
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard jsonIncomeTax (pitLine26 [] (hh 12000000)) == 1476700 && jsonIncomeTax (origLine [] (hh 12000000)) == 1476720
-- Law23/053 arts118,122,153: no wage minimum in2026; 600000 (net570000):17100.
-- The2025 comparison uses30000: LF23/056 art35, art84§4 « 2.500,00 ... par mois ».
#guard jsonIncomeTax (pitLine26 [] (hh 600000)) == 17100 && jsonIncomeTax (origLine [] (hh 600000)) == 30000
-- art. 123: 60 000 000 (net 57 000 000) with 3 children: 14 437 500 after article 150 (IPR, 2 % on the whole tax: 14 106 317)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard jsonIncomeTax (pitLine26 [] (hhk 60000000 3)) == 14437500 && jsonIncomeTax (origLine [] (hhk 60000000 3)) == 14106317
-- Base rounded down to the thousand, tax to the hundred: 5 264 106 (net 5 000 901): 516 700 (IPR, nearest 10: 516 855)
#guard jsonIncomeTax (pitLine26 [] (hh 5264106)) == 516700 && jsonIncomeTax (origLine [] (hh 5264106)) == 516855
-- dividends or interest of 10 000 000 in the global income: 2 976 700 (the IPR line does not tax them: 1 476 720)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard jsonIncomeTax (pitLine26 [] (hhc 12000000 "dividends" 10000000)) == 2976700
#guard jsonIncomeTax (pitLine26 [] (hhc 12000000 "interest" 10000000)) == 2976700
#guard jsonIncomeTax (origLine [] (hhc 12000000 "dividends" 10000000)) == 1476720
-- the copy answers every other year as the 1.x
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard copyLine [] (hhk 60000000 3) == origLine [] (hhk 60000000 3)

end CdGlobal.Y2026
