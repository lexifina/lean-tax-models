import UsGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# New York alcoholic beverages tax on cider, and the New York City alcoholic beverages tax, 2026 (N.Y. Tax Law art.
18; N.Y.C. Admin. Code) 

The excise parameter engine (`ExciseParams26.pNY`) prices beer ($0.14/gal), wine ($0.30/gal up to 24 % ABV) and liquor
($0.67/l up to 24 %, $1.70/l above) on consumption lines; it has no cider and no New York City rates. This module adds
them on stated quantities.

Official text read: N.Y. Department of Taxation and Finance, "Alcoholic beverages tax" (tax.ny.gov/bus/bev/abt.htm,
sha256 72f9272cfad98bb3, read 4 Dec 2026 from the laptop route): "The alcoholic beverages tax on liquor is calculated
on whole liters. The alcoholic beverages tax on wine, beer, and cider is calculated on whole gallons. New York State
alcoholic beverages tax rates ... Liquor and wine containing more than 24% alcohol by volume (ABV) $1.70 Liquor
containing more than 2%, but not more than 24% ABV $0.67 Wine containing 24% ABV or less $0.30 Beer $0.14 Cider
$0.0379 New York City alcoholic beverages tax rates ... Liquor and wine containing more than 24% ABV $0.264 Beer
$0.12".

Input (household, line or company): `nyAlcoholExtra` {`ciderGallons` (cider taxed by New York State), `nycBeerGallons`,
`nycLiquorLiters` (liquor and wine above 24 % ABV sold in New York City)}; quantities in whole gallons / liters.
-/
namespace UsGlobal.NewYorkCiderNycAlcohol
open TaxKernel TaxKernel.Global AmerCommon UsGlobal Lean

def has (j : Json) (k : String) : Bool :=
  match j.getObjVal? k with
  | .ok .null => false
  | .ok _ => true
  | .error _ => false

def inputByName (g : CanonGlobal) (k : String) : Option Json :=
  if has g.household.raw k then some (g.household.raw.getObjValD k)
  else if has g.raw k then some (g.raw.getObjValD k)
  else
    let c := g.raw.getObjValD TaxKernel.K.«company».name
    if has c k then some (c.getObjValD k) else none

/-- `inputByName` on a declared key of kind `object` (kind-checked; `inputByName` is for keys computed at run time). -/
def input (g : CanonGlobal) (key : TaxKernel.InputKey) (_h : key.kind ∈ TaxKernel.objKinds := by decide) :
    Option Json :=
  inputByName g key.name

def charges (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«nyAlcoholExtra» with
  | none => []
  | some o =>
    if g.year != 2026 then [] else
    let cider := pos (TaxKernel.K.«ciderGallons».int o)
    let nycBeer := pos (TaxKernel.K.«nycBeerGallons».int o)
    let nycLiq := pos (TaxKernel.K.«nycLiquorLiters».int o)
    (if cider == 0 then [] else
      [charge .other "New York alcoholic beverages tax on cider" cider id (fun x => divR .halfUp (x * 379) 10000) (level := .state)
        (statute := s!"N.Y. Tax Law art. 18; DTF Alcoholic beverages tax rates: cider $0.0379 per gallon x {cider}; 2026")]) ++
    (if nycBeer + nycLiq == 0 then [] else
      [charge .other "New York City alcoholic beverages tax" (nycBeer + nycLiq) id
        (fun _ => divR .halfUp (nycBeer * 1200 + nycLiq * 2640) 10000) (level := .local)
        (statute := s!"N.Y.C. alcoholic beverages tax (DTF rates): beer $0.12 per gallon x {nycBeer}, liquor and wine above 24 % ABV $0.264 per liter x {nycLiq}; 2026")])

def family : Family :=
  { name := "1342 New York cider and New York City alcoholic beverages taxes 2026",
    covers := [],
    run := fun _ g _ => charges g }

def families : List Family := [family]

end UsGlobal.NewYorkCiderNycAlcohol
