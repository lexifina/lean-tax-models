import SeGlobal.Model
import SeGlobal.Y2026.Pit.Legacy

/-! # Sweden 2026: the PIT line (the 1.x model; 2026 parameters patched in
(`yearParams` 2026))

`copyLine` is `SeGlobal.pitLine` on the copy, with the year the line gives (for every year but 2026 byte-identical to
`SeGlobal.pitLine`); `pitLine26` the 2026 model's PIT (tax year 2026 whatever the line says). -/

namespace SeGlobal.Y2026
open TaxKernel TaxKernel.Global Lean

def origLine (args : List String) (j : Json) : Json := SeGlobal.pitLine args j

/-- The EUROMOD fallback is sourced only through 2025; explicit inputs are separate. -/
def euromod2026RateNotes (c : Canon) : List String :=
  (if (c.int? "seKommunBp").isNone then ["1100: 2026 EUROMOD municipal-rate fallback carries a 2025 figure; the local tax and total are provisional (incomplete)."] else []) ++
  (if (c.int? "seBegravningBp").isNone && (c.int? "seBegravning100k").isNone then ["1100: 2026 EUROMOD burial-rate fallback carries a 2025 figure; the fee and total are provisional (incomplete)."] else [])

def copyLine (args : List String) (j : Json) : Json :=
  match parseCanon j with
  | .error e => Json.mkObj [("error", Json.str e)]
  | .ok c =>
    let b := if args.contains "--oecd" then SETax26.p2025oecd else SETax26.p2025
    let k := SETax26.country b (args.contains "--state-first") (args.contains "--oecd")
    if args.contains "--euromod" then
      let o := k.compute (SETax26R.euromodCanon c)
      ({ o with detail := o.detail ++ [TaxKernel.Out.dStr "convention2" "EUROMOD (--euromod): CR SE 2.6.6 Table 2.28"],
                unsupported := o.unsupported ++ (if c.year == 2026 then euromod2026RateNotes c else []) }).toJson
    else (k.computeWith args c).toJson

/-- The line as of tax year 2026. A company line without a household has no PIT line (`Canon.raw` = `null`): it is
passed on unchanged (`setObjVal!` panicked on it; the panic's value was
that same `null`, so no output changes). -/
def at2026 (j : Json) : Json :=
  match j with
  | .obj _ => j.setObjVal! "year" (toJson (2026 : Int))
  | _ => j
#guard at2026 Json.null == Json.null
#guard (at2026 (Json.mkObj [("id", "a")])).getObjValD "year" == toJson (2026 : Int)

def pitLine26 (args : List String) (j : Json) : Json := copyLine args (at2026 j)

/-! Guards (PATTERN.md § 7): an employee aged 40 in Stockholm by annual wages, inkomstår 2026 against 2025. -/
def hh (w : Nat) : Json := Json.mkObj [("id", "a"), ("adults", Json.arr #[Json.mkObj [("age", (40 : Nat)), ("wages", w)]])]
-- skiktgräns 625 800 -> 643 000 (state tax 3 440 less above it), pbb 59 200 (grundavdrag, jobbskatteavdrag), ibb 83 400
#guard [300000, 600000, 800000, 1200000].map (fun w => jsonIncomeTax (pitLine26 [] (hh w))) == [29435, 86646, 170706, 373186]
#guard [300000, 600000, 800000, 1200000].map (fun w => jsonIncomeTax (origLine [] (hh w))) == [31447, 91808, 181028, 383708]
-- top-up (build/b2/se_patch26_jsa.py): JSA 67 kap. 7 sec. 25,1 % / 3,027 pbb, Stockholm 30,55 %, PS cap 1,42 ibb; at 800 000:
-- JSA = (3,027 x 59 200 - GA 17 400) x 30,55 % = 49 429, public service 1 % x 1,42 x 83 400 = 1 184
#guard ((pitLine26 [] (hh 800000)).getObjValD "surtaxes").getObjValD "publicServiceAvgift" == toJson (1184 : Int)
-- aged 70 (66+): 63 kap. 3 a sec. 2026 rows; 2025 values through the 2025 line
def hh70 (w : Nat) : Json := Json.mkObj [("id", "a"), ("adults", Json.arr #[Json.mkObj [("age", (70 : Nat)), ("wages", w)]])]
#guard [300000, 600000].map (fun w => jsonIncomeTax (pitLine26 [] (hh70 w))) == [1298, 49308]
#guard [300000, 600000].map (fun w => jsonIncomeTax (origLine [] (hh70 w))) == [1367, 54743]
-- no income: equal in both years
#guard jsonIncomeTax (pitLine26 [] (hh 0)) == jsonIncomeTax (origLine [] (hh 0))

end SeGlobal.Y2026
