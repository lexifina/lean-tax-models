import LuGlobal.Model
import LuGlobal.Y2026.Pit.Basic

/-! # Luxembourg 2026: the PIT line (the 1.x model into, namespace
`LuTax26`; 2026 patched)

`origLine` is the 1.x line (`LuTax.country`); `copyLine` the copy with the year the line gives (for every year but
2026 byte-identical to `origLine`); `pitLine26` the 2026 model's PIT (tax year 2026 whatever the line says). -/

namespace LuGlobal.Y2026
open TaxKernel TaxKernel.Global Lean

def origLine (args : List String) (j : Json) : Json :=
  match parseCanon j with
  | .error e => Json.mkObj [("error", Json.str e)]
  | .ok c => (LuTax.country.computeWith args c).toJson

/-- The patched copy (2026 amounts, whatever the line's year). -/
def copy26 (args : List String) (j : Json) : Json :=
  match parseCanon j with
  | .error e => Json.mkObj [("error", Json.str e)]
  | .ok c => (LuTax26.country.computeWith args c).toJson

/-- The copy's 2025 path carries the 2026 parameters: 2026 lines to it, every other year to the 1.x. -/
def copyLine (args : List String) (j : Json) : Json :=
  match parseCanon j with
  | .error e => Json.mkObj [("error", Json.str e)]
  | .ok c => if c.year == 2026 then copy26 args j else origLine args j

/-- The line as of tax year 2026; a non-object (a company line without a household) is passed on unchanged. -/
def at2026 (j : Json) : Json :=
  match j with
  | .obj _ => j.setObjVal! "year" (toJson (2026 : Int))
  | _ => j
#guard at2026 Json.null == Json.null
#guard (at2026 (Json.mkObj [("id", "a")])).getObjValD "year" == toJson (2026 : Int)

/-! ## Non-resident adult (gfr1c, 2026-11-30)
LIR (texte coordonné en vigueur au 1er janvier 2025, legilux) art. 156: "Sont considérés comme revenus indigènes des
contribuables non résidents : ... 6. les revenus de capitaux mobiliers au sens de l'article 97, alinéa 1er, numéros 1,
2 et 3, lorsque le débiteur est ... une collectivité de droit privé qui a son siège statutaire ou son administration
centrale dans le Grand-Duché" (interest, n° 3, only for profit-sharing bonds); "7. les revenus de la location de biens
... lorsque les immeubles sont situés au Grand-Duché". Art. 157 (3): "Les revenus soumis à la retenue d'impôt ... sur
les revenus de capitaux ... ne sont pas soumis à l'imposition par voie d'assiette et la retenue ... vaut ... imposition
définitive de ces revenus dans le chef des contribuables non résidents"; art. 148 (1): "Le taux de la retenue est fixé
à 15%." So a single adult declared non-resident (`resident` or `taxResident` false): `dividends` (taken as paid by a
Luxembourg company) leave the assessed base and bear the final 15 % withholding, added to incomeTax; ordinary
`interest` is not domestic income, so no RELIBI (levied on residents' interest); wages and rent stay assessed in class 1
(art. 157bis (4)), as for a resident single. The dependence contribution on property income is left out through the model's own
`luPropertyTaxResident` switch (CSS art. 378). Not computed: the 15 % minimum rate on rent (art. 157bis (6)), the
art. 157ter option, couples (the class of non-resident spouses), dividends of a foreign company (not domestic income),
dividends and interest given as `incomes` items. -/

def adultNonresidentLu (a : Json) : Bool :=
  (a.getObjValAs? Bool "resident").toOption == some false ||
    (a.getObjValAs? Bool "taxResident").toOption == some false

def centsOfNumLu (j : Json) : Int :=
  match j with
  | .num n => if n.exponent ≤ 2 then n.mantissa * (10 : Int) ^ (2 - n.exponent)
              else n.mantissa / (10 : Int) ^ (n.exponent - 2)
  | _ => 0

def nrLineLu (args : List String) (j : Json) : Json :=
  let adults := ((j.getObjValD "adults").getArr?.toOption.getD #[]).toList
  if adults.length != 1 || !adults.all adultNonresidentLu then copyLine args (at2026 j) else
  match j with
  | .obj _ =>
    let dv := max (centsOfNumLu (j.getObjValD "dividends")) 0
    let it0 := centsOfNumLu (j.getObjValD "interest")
    -- the model's own switch `luPropertyTaxResident: false` keeps a non-resident out of the dependence contribution
    -- on property income (CSS art. 378, LuTax/PropertyDependence.lean), unless the line states it
    let j1 := (j.setObjVal! "dividends" (toJson (0 : Int))).setObjVal! "interest" (toJson (0 : Int))
    let j' := match j.getObjVal? "luPropertyTaxResident" with
      | .ok _ => j1
      | _ => j1.setObjVal! "luPropertyTaxResident" (Json.bool false)
    let out := copyLine args (at2026 j')
    if dv == 0 && it0 == 0 then out else
    match out with
    | .obj _ =>
      let wht := dv * 1500 / 10000
      let it := centsOfNumLu (out.getObjValD "incomeTax")
      let notes := match out.getObjVal? "unsupported" with | .ok (.arr a) => a | _ => #[]
      (out.setObjVal! "incomeTax" (Json.num ⟨it + wht, 2⟩)).setObjVal! "unsupported" (Json.arr (notes.push (Json.str
        s!"non-resident adult (LIR art. 156 n° 6, 157 (3), 148 (1)): dividends {dv / 100} taxed by the final 15 % retenue ({wht / 100}, in incomeTax), not assessed; interest not domestic income (no RELIBI); art. 157bis (6) minimum rate on rent not computed")))
    | _ => out
  | _ => copyLine args (at2026 j)

def pitLine26 (args : List String) (j : Json) : Json := nrLineLu args j

def hh (w : Nat) : Json := Json.mkObj [("id", "a"), ("adults", Json.arr #[Json.mkObj [("age", (40 : Nat)), ("wages", w)]])]
/-! Guards: employee aged 40 by annual wage; employeeSocial = pension + health + cash (8,5 / 8 % +
2,80 % + 0,25 % on the capped base) + dependance 1,4 % above a quarter of the SSM. -/
def f3 (j : Json) : List Json := ["incomeTax", "employeeSocial", "benefits"].map j.getObjValD
-- 60 000 (below the ceiling): 7 655 social in 2026 (11,55 %), 7 357 in 2025 (11,05 %); income tax 7 676 vs 7 802 (2026 CI-CO2 at 216 euros)
#guard f3 (pitLine26 [] (hh 60000)) == [toJson (7676 : Int), toJson (7655 : Int), toJson (0 : Int)]
#guard f3 (origLine [] (hh 60000)) == [toJson (7802 : Int), toJson (7357 : Int), toJson (0 : Int)]
-- 200 000 (above both years' ceilings): base 164 589,81 in 2026 (5 x 13 518,68 + 7 x 13 856,63), 160 905,28 in 2025
#guard f3 (pitLine26 [] (hh 200000)) == [toJson (58607 : Int), toJson (21695 : Int), toJson (0 : Int)]
#guard f3 (origLine [] (hh 200000)) == [toJson (59099 : Int), toJson (20467 : Int), toJson (0 : Int)]
-- allocations familiales (index 968,04 Jan-May, 992,24 Jun-Dec in 2026): one child aged 8, 4 140 vs 4 050
def kid : Json := Json.mkObj [("id", "a"), ("adults", Json.arr #[Json.mkObj [("age", (40 : Nat)), ("wages", (60000 : Nat))]]),
  ("children", Json.arr #[Json.mkObj [("age", (8 : Nat))]])]
#guard (f3 (pitLine26 [] kid)).getD 2 Json.null == toJson (4140 : Int) && (f3 (origLine [] kid)).getD 2 Json.null == toJson (4050 : Int)
-- nothing changed: dividends only (no contribution in the model, barème unchanged)
def dv : Json := Json.mkObj [("id", "a"), ("adults", Json.arr #[Json.mkObj [("age", (40 : Nat))]]), ("dividends", (100000 : Nat))]
#guard f3 (pitLine26 [] dv) == f3 (origLine [] dv) && jsonIncomeTax (origLine [] dv) > 0
-- the copy answers every other year as the 1.x
#guard copyLine [] (hh 60000) == origLine [] (hh 60000)

end LuGlobal.Y2026
