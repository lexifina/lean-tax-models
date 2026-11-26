import DeGlobal.Basic
import DeGlobal.Y2026.Pit.Legacy

/-! # Germany 2026: the PIT line (the 1.x model, 2026 parameters patched in
`y2026`, `ypFor 2026`)

`origLine` is the 1.x line as the 2025 model prints it (`DeGlobal.fullModel_pit`); `copyLine` the copy with the year
the line gives (for every year but 2026 byte-identical to `origLine`); `pitLine26` the 2026 model's PIT. -/

namespace DeGlobal.Y2026
open TaxKernel TaxKernel.Global Lean

def origLine (args : List String) (j : Json) : Json := _root_.runHousehold (deOpts args) j

def opts26 (o : DeTax.Opts) : DeTax26.Opts :=
  { kistBp := o.kistBp, joint := o.joint, perChild := o.perChild, opt32d6 := o.opt32d6, g := o.g,
    gTariff := o.gTariff, gVors := o.gVors, gAlte := o.gAlte, gSv := o.gSv }

def copyLine (args : List String) (j : Json) : Json := DeTax26R.runHousehold (opts26 (deOpts args)) j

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

end DeGlobal.Y2026
