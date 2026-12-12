import UsGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Colorado retail delivery fee, calendar year 2026 (C.R.S. § 43-4-218) 

Official text read: Colorado Department of Revenue, Retail Delivery Fee pages (tax.colorado.gov/retail-delivery-fee and
/retail-delivery-fee-rates, read 4 Dec 2026 in the laptop browser):
- "Colorado imposes a Retail Delivery Fee on deliveries by motor vehicle to a location in Colorado with at least one item
  of tangible personal property subject to state Sales or Use Tax"; the retailer or marketplace facilitator that collects
  the sales or use tax remits it.
- Rates table: "Total Retail Delivery Fee $0.28 [July 2023 to June 2024] $0.29 [July 2024 to June 2025] $0.28 [July 2025
  to June 2026] $0.31 [July 2026 to June 2027]" (six component fees).
- "A 'qualified business' is a business whose retail sales of tangible personal property, commodities, or services in
  Colorado in the previous year totaled $500,000 or less" and is exempt.

Input (company or line): `coRetailDeliveries` {`deliveriesJanJun`, `deliveriesJulDec` (retail deliveries in Colorado in
each half of 2026), `priorYearColoradoRetailSales` (exempt when stated and at most $500,000)}.
-/
namespace UsGlobal.ColoradoRetailDelivery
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
  match input g TaxKernel.K.«coRetailDeliveries» with
  | none => []
  | some o =>
    if g.year != 2026 then [] else
    if TaxKernel.K.«priorYearColoradoRetailSales».has o && TaxKernel.K.«priorYearColoradoRetailSales».int o ≤ 500000 then [] else
    let h1 := pos (TaxKernel.K.«deliveriesJanJun».int o)
    let h2 := pos (TaxKernel.K.«deliveriesJulDec».int o)
    if h1 + h2 == 0 then [] else
    let cents := h1 * 28 + h2 * 31
    [charge .other "Colorado retail delivery fee" (h1 + h2) id (fun _ => divR .halfUp cents 100) (level := .state)
      (statute := s!"C.R.S. § 43-4-218; CDOR Retail Delivery Fee Rates: $0.28 per delivery July 2025-June 2026 ({h1}) and $0.31 July 2026-June 2027 ({h2}); 2026")]

def family : Family :=
  { name := "1338 Colorado retail delivery fee 2026",
    covers := [],
    run := fun _ g _ => charges g }

def families : List Family := [family]

end UsGlobal.ColoradoRetailDelivery
