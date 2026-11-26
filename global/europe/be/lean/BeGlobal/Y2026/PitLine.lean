import BeGlobal.Pit
import BeGlobal.Y2026.Pit.Basic

/-! # Belgium income year 2026 (AI 2027): the PIT line (the 1.x model into;
2026 patched there)

`origLine` is the 1.x line (`BETax.country`); `copyLine` the copy with the year the line gives (for every year but 2026
byte-identical to `origLine`); `pitLine26` the 2026 model's PIT (income year 2026 whatever the line says). -/

namespace BeGlobal.Y2026
open TaxKernel TaxKernel.Global Lean

def origLine (args : List String) (j : Json) : Json :=
  match parseCanon j with
  | .error e => Json.mkObj [("error", Json.str e)]
  | .ok c => (BETax.country.computeWith args c).toJson

def copyLine (args : List String) (j : Json) : Json :=
  match parseCanon j with
  | .error e => Json.mkObj [("error", Json.str e)]
  | .ok c => (BETax26.country.computeWith args c).toJson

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

/-! Guards (PATTERN.md § 7): income year 2026 (`pitLine26`) against 2025 (`origLine`), City of Brussels residents. -/
def P (s : String) : Json := (Json.parse s).toOption.getD Json.null
def t26 (s : String) : Int := jsonIncomeTax (pitLine26 [] (P s))
def t25 (s : String) : Int := jsonIncomeTax (origLine [] (P s))
#guard BETax26.p2026.exemptBase == 1155000 && BETax26.p2025.exemptBase == 1091000 && (BETax26.yearP 2026).year == 2026
-- derived AI 2027 amounts (B): forfait cap 6.070, quotient cap 13.800, art. 133 supplement 1.320
#guard (BETax26.p2026.forfaitCap, BETax26.p2026.quotientCap, BETax26.p2026.spExtraFull) == (607000, 1380000, 132000)
-- single employee, 40 000: quotité 11.550, tranches and forfait cap 6.070
#guard (t26 "{\"id\":\"e\",\"year\":2025,\"adults\":[{\"age\":40,\"wages\":40000}],\"married\":false,\"children\":[]}",
        t25 "{\"id\":\"e\",\"year\":2025,\"adults\":[{\"age\":40,\"wages\":40000}],\"married\":false,\"children\":[]}") == (6352, 6641)
-- couple, two children, 60 000: child supplements frozen, quotité and tranches indexed
#guard t26 "{\"id\":\"k\",\"year\":2025,\"adults\":[{\"age\":40,\"wages\":60000}],\"married\":true,\"children\":[{\"age\":5},{\"age\":9}]}" == 12066
-- one-earner couple, 80 000: quotient conjugal cap 13.800 (2025: 13.460)
#guard (t26 "{\"id\":\"q\",\"year\":2025,\"adults\":[{\"age\":40,\"wages\":80000},{\"age\":40,\"wages\":0}],\"married\":true,\"children\":[]}",
        t25 "{\"id\":\"q\",\"year\":2025,\"adults\":[{\"age\":40,\"wages\":80000},{\"age\":40,\"wages\":0}],\"married\":true,\"children\":[]}") == (16747, 17334)
-- nothing changed: 15 000 (work bonus credit, no tax)
#guard t26 "{\"id\":\"l\",\"year\":2025,\"adults\":[{\"age\":40,\"wages\":15000}],\"married\":false,\"children\":[]}" == -750

-- Famiris, five children born before 01/12/2019 (16, 13, 17, 10, 14) and one born later (6 at the end of 2026;
-- theory2026 finding): the five keep their transitional amounts ranked among themselves (footnote (3)), the sixth gets
-- the Brussels amount. Household income 120 000 / 50 000: transitional; 30 000: the Brussels amounts are higher.
#guard BETax26.famiris 12000000 [16, 13, 17, 10, 14, 6] false false BETax26.p2026 == (2159990, true)
#guard BETax26.famiris 5000000 [16, 13, 17, 10, 14, 6] false false BETax26.p2026 == (2267239, true)
#guard BETax26.famiris 3000000 [16, 13, 17, 10, 14, 6] false false BETax26.p2026 == (2400860, false)
#guard BETax26.famiris 12000000 [16, 13, 17, 10, 14] false false BETax26.p2026 == (1932814, true)
-- years before 2026 keep the 1.x reading (copy check: only 2026 differs), also with a child born after 2019 in 2025
#guard [3000000, 5000000, 12000000].all fun i => BETax26.famiris i [16, 13, 17, 10, 14, 5] false false BETax26.p2025 == BETax.famiris i [16, 13, 17, 10, 14, 5] false false BETax.p2025
#guard BETax26.famiris 3000000 [9, 3] true false BETax26.p2026 == (676555, false)

end BeGlobal.Y2026
