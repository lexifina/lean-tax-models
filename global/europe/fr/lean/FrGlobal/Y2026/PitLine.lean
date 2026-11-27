import FrGlobal.Pit
import FrGlobal.Y2026.Pit.CompareFr

/-! # France 2026: the PIT line (the 1.x `FrTax` and `Compare/Fr.lean` copied, income-2026 parameters patched)

`copyLine` reads the year from the line (for every year but 2026 byte-identical to `FrGlobal.pitLine`); `pitLine26`
is the 2026 model's PIT: income year 2026 whatever the line says. -/

namespace FrGlobal.Y2026
open TaxKernel TaxKernel.Global Lean

def copyLine (args : List String) (j : Json) : Json :=
  match Compare.parseCanon j with
  | .error e => Json.mkObj [("error", Json.str e)]
  | .ok c => reportedPit (fun h => withAfResourceBases j h
      (if args.contains "--june30" then Compare.Fr26.bmafMonthsJune30 h.year else Compare.Fr26.bmafMonths h.year)
      (fun b r n k => Compare.Fr26.monthC (Compare.Fr26.ceil1For h.year n) (Compare.Fr26.ceil2For h.year n) b r n k)
      (Compare.Fr26.out h ("fr" :: args))) c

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

/-! Guards (CDHR 2026): a single person with 50 000 € wages and 1 000 000 € dividends, with and without
20 000 € of gifts (art. 200). For 2026 the imputed gift reduction (4 162 €, the reductions being capped by the tax on the
scale) is added back to the tax compared (CGI art. 224 IV A 2°, loi 2026-103): the CDHR no longer takes the gift
back. For 2025 (copy, year 2025) it does. -/
def hhCdhr (g : Nat) : Json := Json.mkObj [("id", "a"), ("charitable", g), ("dividends", (1000000 : Nat)),
  ("adults", Json.arr #[Json.mkObj [("age", (40 : Nat)), ("wages", (50000 : Nat))]])]
def cdhrOf (j : Json) : String := ((j.getObjValD "surtaxes").getObjValD "CDHR").compress
#guard cdhrOf (pitLine26 [] (hhCdhr 20000)) == cdhrOf (pitLine26 [] (hhCdhr 0))
#guard (cdhrOf (pitLine26 [] (hhCdhr 20000)), jsonIncomeTax (pitLine26 [] (hhCdhr 20000))) == ("46236", 389210)
#guard (cdhrOf (copyLine [] (hhCdhr 20000)), jsonIncomeTax (copyLine [] (hhCdhr 20000))) == ("50399", 379374)

/-! Guards (S4 finding): allocations familiales 2026, two children aged 6 and 11. Resources
40 000: 3 x 32 % x 474,37 + 9 x 32 % x 478,16 = 1 832 (2025: 1 814). Resources 79 000: under the 2026 first ceiling
79 980 (2 children), above the 2025 one 78 565: full rate in 2026 (1 832), reduced in 2025 (1 379). -/
#guard (Compare.Fr26.allocationsY 2026 40000 [6, 11], Compare.Fr26.allocationsY 2025 40000 [6, 11]) == (1832, 1814)
#guard (Compare.Fr26.allocationsY 2026 79000 [6, 11], Compare.Fr26.allocationsY 2025 79000 [6, 11]) == (1832, 1379)
#guard (Compare.Fr26.allocationsY 2026 105000 [6, 11], Compare.Fr26.allocationsY 2025 105000 [6, 11]) == (916, 626)

end FrGlobal.Y2026
