import UsGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Minnesota state general property tax, taxes payable 2026 (Minn. Stat. § 275.025) 

Official text read: Minnesota Department of Revenue, "Property Tax Calculation Workbook For Taxes Payable 2026"
(revenue.state.mn.us/sites/default/files/2026-02/property-tax-calculation-workbook-payable-2026.pdf, sha256
7da53d6c75313c7b, read 4 Dec 2026 from the laptop route; the build server meets a captcha, not passed): "The Department of Revenue
calculates and certifies the rates to be used for this tax. For taxes payable in 2026, the final rates are: For
commercial/industrial properties: 28.313% For seasonal residential recreational properties: 9.203%"; "State NTC x State
Tax Rate = State Tax Amount"; "Commercial-industrial tax capacity is the tax capacity of all taxable property classified
as class 3 or class 5(1), excluding: 1. The first $150,000 of market value of each parcel of class 3 property ... The
rates for class 3a property for state net tax capacity are: 0.00% for the first $150,000 of taxable market value 2.00%
over $150,000 of taxable market value".

Input (household, line or company): `commercialPropertyTaxCapacity` (state net tax capacity of commercial-industrial
property) or `commercialMarketValue` (taxable market value of one class 3a parcel: state NTC 2 % of the value over
$150,000); `seasonalRecreationalTaxCapacity` (state net tax capacity of seasonal residential recreational property).
-/
namespace UsGlobal.MinnesotaStateGeneralTax
open TaxKernel TaxKernel.Global AmerCommon UsGlobal Lean

def has (j : Json) (k : String) : Bool :=
  match j.getObjVal? k with
  | .ok .null => false
  | .ok _ => true
  | .error _ => false

def holder (g : CanonGlobal) : Option Json :=
  let ks := ["commercialPropertyTaxCapacity", "commercialMarketValue", "seasonalRecreationalTaxCapacity"]
  let c := g.raw.getObjValD TaxKernel.K.«company».name
  if ks.any (has g.household.raw) then some g.household.raw
  else if ks.any (has c) then some c
  else if ks.any (has g.raw) then some g.raw
  else none

/-- State net tax capacity of a class 3a parcel from its taxable market value. -/
def ciNtc (emv : Int) : Int := divR .halfUp (pos (emv - 150000) * 2) 100

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ciNtc 314000 == 3280
#guard ciNtc 150000 == 0

def charges (g : CanonGlobal) : List Charge :=
  match holder g with
  | none => []
  | some o =>
    if g.year != 2026 then [] else
    let ci := if TaxKernel.K.«commercialPropertyTaxCapacity».has o then pos (TaxKernel.K.«commercialPropertyTaxCapacity».int o)
      else ciNtc (TaxKernel.K.«commercialMarketValue».int o)
    let srr := pos (TaxKernel.K.«seasonalRecreationalTaxCapacity».int o)
    (if ci == 0 then [] else
      [charge .propertyRecurrent "Minnesota state general property tax (commercial-industrial)" ci id
        (fun x => divR .halfUp (x * 28313) 100000) (level := .state)
        (statute := s!"Minn. Stat. § 275.025; DOR payable 2026 certified rate 28.313 % x commercial-industrial state net tax capacity {ci}; 2026")]) ++
    (if srr == 0 then [] else
      [charge .propertyRecurrent "Minnesota state general property tax (seasonal recreational)" srr id
        (fun x => divR .halfUp (x * 9203) 100000) (level := .state)
        (statute := s!"Minn. Stat. § 275.025; DOR payable 2026 certified rate 9.203 % x seasonal residential recreational state net tax capacity {srr}; 2026")])

def family : Family :=
  { name := "1345 Minnesota state general property tax payable 2026",
    covers := [],
    run := fun _ g _ => charges g }

def families : List Family := [family]

end UsGlobal.MinnesotaStateGeneralTax
