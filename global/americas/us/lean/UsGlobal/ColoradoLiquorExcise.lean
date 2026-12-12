import UsGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Colorado liquor excise taxes and the wine development fee, 2026 (C.R.S. § 44-3-503)


Official text read: Colorado Department of Revenue, Alcohol Beverages Tax Return DR 0442 (12/08/25), the return filed
for 2026 periods (tax.colorado.gov/sites/default/files/documents/DR0442_2025.pdf, sha256 227dfd3da229c4d9, read 4 Dec
2026 from the laptop route; leg.colorado.gov answers with a challenge): line 15 "Tax rate" for "Vinous Liquor Spirituous
Liquor Hard Cider Malt Liquor": "$ .0733 $ .6026 $ .08 $ .08" (vinous and spirituous per liter, hard cider and malt per
gallon); line 17 "Wine development fee, line 14 multiplied by $.01". The Colorado winery surcharge (DR 0450, Colorado
wine only) and the $10 per ton grape fee are not modelled.

Input (household, line or company): `coLiquorExcise` {`wineLiters`, `spiritsLiters`, `hardCiderGallons`,
`maltGallons`} (taxable quantities sold by the manufacturer or wholesaler in Colorado).
-/
namespace UsGlobal.ColoradoLiquorExcise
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
  match input g TaxKernel.K.«coLiquorExcise» with
  | none => []
  | some o =>
    if g.year != 2026 then [] else
    let wine := pos (TaxKernel.K.«wineLiters».int o)
    let spirits := pos (TaxKernel.K.«spiritsLiters».int o)
    let cider := pos (TaxKernel.K.«hardCiderGallons».int o)
    let malt := pos (TaxKernel.K.«maltGallons».int o)
    -- rates in 1/10000 dollar
    let excise := wine * 733 + spirits * 6026 + cider * 800 + malt * 800
    let fee := wine * 100
    if excise + fee == 0 then [] else
    [charge .other "Colorado liquor excise tax" (wine + spirits + cider + malt) id (fun _ => divR .halfUp excise 10000) (level := .state)
      (statute := s!"C.R.S. § 44-3-503; CDOR DR 0442 (12/08/25) line 15: vinous $.0733/l x {wine}, spirituous $.6026/l x {spirits}, hard cider $.08/gal x {cider}, malt $.08/gal x {malt}; 2026")] ++
    (if fee == 0 then [] else
    [charge .other "Colorado liquor excise tax: wine development fee" wine id (fun _ => divR .halfUp fee 10000) (level := .state)
      (statute := s!"CDOR DR 0442 (12/08/25) line 17: $.01 per liter of vinous liquor x {wine}; 2026")])

def family : Family :=
  { name := "1339 Colorado liquor excise taxes 2026",
    covers := [],
    run := fun _ g _ => charges g }

def families : List Family := [family]

end UsGlobal.ColoradoLiquorExcise
