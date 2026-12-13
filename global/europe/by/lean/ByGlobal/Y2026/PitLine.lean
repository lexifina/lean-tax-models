import ByGlobal.Pit
import ByGlobal.Y2026.Pit.Basic
import TaxKernel.Keys

-- input (L024, reviewer D2, 2026-12-11): global/europe/by/lean/ByGlobal/Y2026/Pit/COPIED_FROM.sha256 (sha256 of every copied source module); the vendored 1.x modules. Hashes are of the files today: the generator did not record the version it read.
/-! # Belarus 2026: the PIT line (builder B4, reviewer R3 by pit, A)

A copy of the 1.x model by y2026/tools/pit_copy.py in `Y2026/Pit/` (namespace ByTax26; copy check diff=0 on 280 lines
before patching), patched by build/bB4/by_patch26.py with a tax-year-2026 branch (`out26`; every other year `out25`, the
1.x code): Закон № 127-З (30.12.2025, pravo.by official PDF) ст. 2 п. 98 (НК ст. 214 п. 1.2, 1.3; п. 8 deleted):
13 %, 25 % on wages above 350 000 to 600 000 BYN, 30 % above 600 000 BYN, dividends 25 % above 350 000 BYN counted
apart; п. 93 (ст. 209 п. 1.1, 1.2): 216 BYN a month to an income of 1 308 BYN, 63 / 120 BYN a child; ст. 6: from
1.1.2026. -/

namespace ByGlobal.Y2026
open TaxKernel TaxKernel.Global Lean

def origLine (args : List String) (j : Json) : Json :=
  match parseCanon j with
  | .error e => Json.mkObj [("error", Json.str e)]
  | .ok c => (ByTax.country.computeWith args c).toJson

def copyLine (args : List String) (j : Json) : Json :=
  match parseCanon j with
  | .error e => Json.mkObj [("error", Json.str e)]
  | .ok c => (ByTax26.country.computeWith args c).toJson

/-- The line as of tax year 2026; a non-object (a company line without a household: `HouseholdLine.raw` = `null`) is passed
on unchanged (PATTERN, fix reviewer 2026-11-22). -/
def at2026 (j : Json) : Json :=
  match j with
  | .obj _ => j.setObjVal! TaxKernel.K.«year».name (toJson (2026 : Int))
  | _ => j
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard at2026 Json.null == Json.null
#guard (at2026 (Json.mkObj [("id", "a")])).getObjValD TaxKernel.K.«year».name == toJson (2026 : Int)

def pitLine26 (args : List String) (j : Json) : Json := copyLine args (at2026 j)

def P (s : String) : Json := (Json.parse s).toOption.getD Json.null
def hh (w : Nat) (kids : Nat := 0) (div : Nat := 0) : Json :=
  P ("{\"id\":\"a\",\"year\":2025,\"adults\":[{\"age\":40,\"wages\":" ++ toString w ++ "}],\"dividends\":" ++ toString div
    ++ ",\"children\":[" ++ ",".intercalate ((List.replicate kids "{\"age\":5}")) ++ "]}")
def t25 (j : Json) : Int := jsonIncomeTax (origLine [] j)
def t26 (j : Json) : Int := jsonIncomeTax (pitLine26 [] j)

-- wages 400 000: 13 % x 350 000 + 25 % x 50 000 = 58 000 (2025: 13 % x 220 000 + 25 % x 180 000 = 73 600)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (t26 (hh 400000), t25 (hh 400000)) == (58000, 73600)
-- wages 700 000: 45 500 + 25 % x 250 000 + 30 % x 100 000 = 138 000 (2025: 28 600 + 25 % x 480 000 = 148 600)
#guard (t26 (hh 700000), t25 (hh 700000)) == (138000, 148600)
-- the 350 000 and 600 000 limits: 13 % up to 350 000, 25 % from there; 30 % only above 600 000
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (t26 (hh 350000), t26 (hh 350100), t26 (hh 600000), t26 (hh 600100)) == (45500, 45525, 108000, 108030)
-- dividends 400 000 alone: 25 % above 350 000 counted apart = 58 000 (2025: 73 600); with wages 300 000 the two are
-- not added: 39 000 + 58 000 = 97 000 (2025: 25 % on 700 000 - 220 000 = 148 600)
#guard (t26 (hh 0 0 400000), t25 (hh 0 0 400000)) == (58000, 73600)
#guard (t26 (hh 300000 0 400000), t25 (hh 300000 0 400000)) == (97000, 148600)
-- standard deduction: 1 300 a month (<= 1 308): 13 % x (15 600 - 12 x 216) = 1 691; 2025 (> 1 164): 2 028
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (t26 (hh 15600), t25 (hh 15600)) == (1691, 2028)
-- one child, 1 100 a month: 13 % x (13 200 - 12 x (216 + 63)) = 1 281 (2025: 12 x (192 + 56): 1 329); two: 120 each
-- (12 x (216 + 240): 1 005; 2025 12 x (192 + 214): 1 083)
#guard (t26 (hh 13200 1), t25 (hh 13200 1)) == (1281, 1329)
#guard (t26 (hh 13200 2), t25 (hh 13200 2)) == (1005, 1083)
-- nothing changed: wages 200 000 (no deduction, below both limits): 26 000 in both years
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (t26 (hh 200000), t25 (hh 200000)) == (26000, 26000)

end ByGlobal.Y2026
