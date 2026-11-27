import EsGlobal.Model
import EsGlobal.Y2026.Pit.Legacy

/-! # Spain 2026: the PIT line (the 1.x model; 2026 parameters patched in
(`yp2026`, `ypFor 2026`) (solidaridad 2026))

`copyLine` is `EsGlobal.pitLine` on the copy, with the year the line gives (for every year but 2026 byte-identical to
`EsGlobal.pitLine`); `pitLine26` the 2026 model's PIT (tax year 2026 whatever the line says). -/

namespace EsGlobal.Y2026
open TaxKernel TaxKernel.Global Lean

def origLine (args : List String) (j : Json) : Json := EsGlobal.pitLine args j

def copyLine (args : List String) (j : Json) : Json :=
  let force := if args.contains "--separate" then some ESTax26.Filing.separate
    else if args.contains "--joint" then some ESTax26.Filing.joint else none
  match parseCanon (EsGlobal.withResidentialRent j) with
  | .error e => Json.mkObj [("error", Json.str e)]
  | .ok c =>
    let f := match force with
      | some f => some f
      | none => match c.str? "filing" with
        | some "joint" => some ESTax26.Filing.joint
        | some "separate" => some ESTax26.Filing.separate
        | _ => none
    ESTax26.compute f c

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

/-! Guards (PATTERN.md § 7): an employee aged 40 (Madrid) by annual wages, ejercicio 2026 against 2025. -/
def hh (w : Nat) : Json := Json.mkObj [("id", "a"), ("adults", Json.arr #[Json.mkObj [("age", (40 : Nat)), ("wages", w)]])]
def ss (j : Json) : String := (j.getObjValD "employeeSocial").compress
-- MEI 0,13 -> 0,15 %: 6,50 % of 30 000 = 1 950 (2025: 6,48 % = 1 944)
#guard ss (pitLine26 [] (hh 30000)) == "1950" && ss (origLine [] (hh 30000)) == "1944"
-- tope 4 909,50 -> 5 101,20 a month: 60 000 is above the 2025 tope (58 914) and below the 2026 one (61 214,40)
#guard ss (pitLine26 [] (hh 60000)) == "3900" && ss (origLine [] (hh 60000)) == "3819.26"
-- solidaridad 2026: 61 214,40 x 6,5 % + 6 121,44 x 0,19 % + 2 664,16 x 0,21 % = 3 996,15 (each part rounded)
#guard ss (pitLine26 [] (hh 70000)) == "3996.15" && ss (origLine [] (hh 70000)) == "3835.3"
-- the IRPF follows only through the SS deduction (escalas unchanged)
#guard [30000, 60000, 100000].map (fun w => jsonIncomeTax (pitLine26 [] (hh w))) == [4598, 13916, 30711]
#guard [30000, 60000, 100000].map (fun w => jsonIncomeTax (origLine [] (hh w))) == [4600, 13945, 30786]
#guard jsonIncomeTax (pitLine26 [] (hh 0)) == jsonIncomeTax (origLine [] (hh 0))

end EsGlobal.Y2026
