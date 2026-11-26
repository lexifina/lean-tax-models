import RoGlobal.Model

/-! # Romania 2026: the PIT line. Codul fiscal: 10 % flat unchanged; dividends distributed from 2026 at 16 % (TEDB 2026,
pit), which the 1.x has as `dividendRate2026` (`roDividendYear` 2026): `pitLine26` is the 1.x line
with the year 2026 and, unless the line says otherwise, `roDividendYear` 2026. The wage law stays the 1.x 2025 one
(minimum wage 4 050 lei; the 4 325 lei of 1.7.2026 and the 2026 child allowance not read: flagged). -/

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
  | .ok (.arr a) => o.setObjVal! "unsupported" (Json.arr (a.push (Json.str "2026: wage law, minimum wage (4 325 lei from 1.7.2026 not applied) and child allowance at the 1.x 2025 values (not read for 2026)")))
  | _ => o

def pitLine26 (args : List String) (j : Json) : Json := note26 (origLine args (at2026 j))

def hh (w d : Nat) : Json := Json.mkObj [("id", "a"), ("dividends", d), ("adults", Json.arr #[Json.mkObj [("age", (40 : Nat)), ("wages", w)]])]

-- dividends 10 000 lei: 16 % = 1 600 in 2026 (2025: 10 % = 1 000); CASS on dividends not counted in incomeTax
#guard jsonIncomeTax (pitLine26 [] (hh 0 10000)) - jsonIncomeTax (origLine [] (hh 0 0)) == 1600
#guard jsonIncomeTax (origLine [] (hh 0 10000)) - jsonIncomeTax (origLine [] (hh 0 0)) == 1000
-- wages only: equal in both years
#guard jsonIncomeTax (pitLine26 [] (hh 80000 0)) == jsonIncomeTax (origLine [] (hh 80000 0))

end RoGlobal.Y2026
