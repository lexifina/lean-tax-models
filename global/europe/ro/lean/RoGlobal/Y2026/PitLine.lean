import RoGlobal.Model

/-! # Romania 2026: the PIT line. The native country model applies monthly wage law
(HG 1506/2024, HG 146/2026; OUG 89/2025 art. III), and 16% dividends distributed in 2026.
`at2026` supplies the year and default dividend year; null company lines stay null.
Rendered from global/owners/RO/pitline26.wage.json by generate_pitline26.py. -/

namespace RoGlobal.Y2026
open TaxKernel TaxKernel.Global Lean

def origLine (args : List String) (j : Json) : Json :=
  match parseCanon j with
  | .error e => Json.mkObj [("error", Json.str e)]
  | .ok c => (RoTax.country.computeWith args c).toJson

/-- The line as of tax year 2026. A company line without a household has no PIT line (`Canon.raw` = `null`): it is
passed on unchanged (`setObjVal!` panicked on it; the panic's value was
that same `null`, so no output changes). -/
def at2026 (j : Json) : Json :=
  match j with
  | .obj _ =>
    let j := j.setObjVal! "year" (toJson (2026 : Int))
    match j.getObjVal? "roDividendYear" with
    | .ok _ => j
    | _ => j.setObjVal! "roDividendYear" (toJson (2026 : Int))
  | _ => j
#guard at2026 Json.null == Json.null
#guard (at2026 (Json.mkObj [("id", "a")])).getObjValD "year" == toJson (2026 : Int)

def note26 (o : Json) : Json :=
  match o.getObjVal? "unsupported" with
  | .ok (.arr a) => o.setObjVal! "unsupported" (Json.arr (a.push (Json.str "2026: ordinary child allowance remains at the 2025 amounts; its 2026 statutory continuation has not been verified here.")))
  | _ => o

def pitLine26 (args : List String) (j : Json) : Json := note26 (origLine args (at2026 j))

def hh (w d : Nat) : Json := Json.mkObj [("id", "a"), ("dividends", d), ("adults", Json.arr #[Json.mkObj [("age", (40 : Nat)), ("wages", w)]])]

-- dividends 10 000 lei: 16 % = 1 600 in 2026 (2025: 10 % = 1 000); CASS on dividends not counted in incomeTax
#guard jsonIncomeTax (pitLine26 [] (hh 0 10000)) - jsonIncomeTax (origLine [] (hh 0 0)) == 1600
#guard jsonIncomeTax (origLine [] (hh 0 10000)) - jsonIncomeTax (origLine [] (hh 0 0)) == 1000
-- wages only: equal in both years
#guard jsonIncomeTax (pitLine26 [] (hh 80000 0)) == jsonIncomeTax (origLine [] (hh 80000 0))

end RoGlobal.Y2026
