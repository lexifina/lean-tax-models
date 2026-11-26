import NlGlobal.Pit
import NlGlobal.Y2026.Pit.Household

/-! # Netherlands 2026: the PIT line (the 1.x model; 2026 parameters patched by
(`y2026`, `ypFor 2026`)
(zelfstandigenaftrek 1 200)).

`copyLine` is the copy with the year the line gives (for every year but 2026 byte-identical to `NlGlobal.pitLine`);
`pitLine26` the 2026 model's PIT. -/

namespace NlGlobal.Y2026
open TaxKernel TaxKernel.Global Lean

def opts26 (o : NLTax.Opts) : NLTax26.Opts :=
  { oecd := o.oecd, bandSum := o.bandSum, splitHalf := o.splitHalf, year := o.year, june30 := o.june30 }

def copyLine (args : List String) (j : Json) : Json :=
  match parseCanon j with
  | .error e => Json.mkObj [("error", Json.str e)]
  | .ok c => NLTax26.outJson (opts26 (_root_.optsOf args)) c

/-- The line with `"year": 2026` (whatever it said). -/
/- The line as of tax year 2026. A company line without a household has no PIT line (`Canon.raw` = `null`): it is
passed on unchanged (`setObjVal!` panicked on it; the panic's value was
that same `null`, so no output changes). -/
def at2026 (j : Json) : Json :=
  match j with
  | .obj _ => j.setObjVal! "year" (toJson (2026 : Int))
  | _ => j
#guard at2026 Json.null == Json.null
#guard (at2026 (Json.mkObj [("id", "a")])).getObjValD "year" == toJson (2026 : Int)

def pitLine26 (args : List String) (j : Json) : Json := copyLine args (at2026 j)

end NlGlobal.Y2026
