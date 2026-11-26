import ItGlobal.Pit
import ItGlobal.Y2026.Pit.Legacy

/-! # Italy 2026: the PIT line (the 1.x model, 2026 parameters patched in
IRPEF 33 % band, INPS band and massimale 2026)

`copyLine` reads the year from the line (for every year but 2026 byte-identical to `ItGlobal.pitLine`);
`pitLine26` is the 2026 model's PIT: tax year 2026 whatever the line says. -/

namespace ItGlobal.Y2026
open TaxKernel TaxKernel.Global Lean

def copyLine (args : List String) (j : Json) : Json :=
  match parseCanon j with
  | .error e => Json.mkObj [("error", Json.str e)]
  | .ok c => if args.contains "--euro" then (ITTax26.country.computeWith args c).toJson
             else ITTax26.toJsonCents (ITTax26.out args c)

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

/-- The 2026 income tax of a household (for stacking). -/
def pitOf26 (args : List String) (c : Canon) : Int := jsonIncomeTax (pitLine26 args c.raw)

/-! Lazio addizionale regionale 2026 (RESEARCH_ERRATA it): scale unchanged, the 60 EUR
detrazione now only for bases 28 001 - 30 000 (2025: to 35 000). Base 32 000: 15 000 x 1,73 % + 17 000 x 3,33 % = 825,60
(2025: less 60 = 765,60); 29 500 keeps the detrazione in both years; 36 000 has none in either. -/
#guard [29500, 32000, 36000].map (fun b => ITTax26.lazioY 2026 false (ITTax26.eur b)) == [68235, 82560, 95880]
#guard [29500, 32000, 36000].map (fun b => ITTax26.lazioY 2025 false (ITTax26.eur b)) == [68235, 76560, 95880]
-- Roma Capitale 2026: 0,9 %, exemption 14 000 as in 2025 (no 2026 delibera; RESEARCH_ERRATA it)
#guard ITTax26.romaY 2026 (ITTax26.eur 20000) == ITTax26.romaY 2025 (ITTax26.eur 20000)

end ItGlobal.Y2026
