import UsGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead
import UsGlobal.ChargeIds

/-!
# Shared pool states: rules added by snippet writer slot usb9g (30 Nov 2026)

Rows from uscov/TODO.tsv, written as one small rule each and assembled by
uscov/assemble.py after a compile, a kept build and a case check. Every rule charges only when its input key is
present on the household, the line or the company, so lines without the key are unchanged.
-/
namespace UsGlobal.Usb9gTaxes
open TaxKernel TaxKernel.Global AmerCommon UsGlobal Lean

def has (j : Json) (k : String) : Bool :=
  match j.getObjVal? k with
  | .ok .null => false
  | .ok _ => true
  | .error _ => false

def arr (j : Json) : List Json := match j with | .arr a => a.toList | _ => []

def yearOk (g : CanonGlobal) : Bool := g.year == 2025 || g.year == 2026

/-- The object under `k`: household first, then the line's top level, then the company record. -/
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

/-- `x` times a rate in basis points (100 = 1 %), rounded half up; negative bases count as 0. -/
def bpOf (x r : Int) : Int := divR .halfUp (pos x * r) 10000

/-! ## Rules: assembled by uscov/assemble.py; snippets in rowtasks/usb9g/ -/

-- snippet 06d6595c
-- USC-HI-06d6595c | HRS § 235-71(e)
def r_06d6595c (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«hiElectiveCorpGrossSales» with
  | none => []
  | some o =>
    if !yearOk g || !TaxKernel.K.«noPropertyInState».bool o then [] else
    let sales := pos (TaxKernel.K.«grossSalesHI».int o)
    if sales == 0 || sales > 100000 then [] else
    [charge .cit s!"Hawaii elective corporate gross sales tax" sales id (fun x => bpOf x 50)
       (level := .state) (statute := s!"HRS § 235-71(e): 0.5% gross sales tax election for <=$100k HI sales; {g.year}")]

-- snippet 1cad1e64
-- USC-NM-1cad1e64 | NMSA 1978 § 7-13A-3(A)-(C)
def r_1cad1e64 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«nmPetroleumLoadingFee» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"New Mexico petroleum products loading fee" (pos (TaxKernel.K.«loads».int o)) id (fun x => x * 150)
       (level := .state) (statute := s!"NMSA 1978 § 7-13A-3(A)-(C): $150 per 8,000-gallon load; {g.year}")]

-- snippet 1ff3286a
-- USC-DE-1ff3286a | 30 Del. C. § 4302(a)
def r_1ff3286a (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«deEquipmentLeaseUse» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Delaware equipment lease use tax" (pos (TaxKernel.K.«leasePayments».int o)) id (fun x => x * 19914 / 1000000)
       (level := .state) (statute := s!"30 Del. C. § 4302(a): 1.9914% use tax on tangible personal property leases; {g.year}")]

-- snippet 25924b60
-- USC-NM-25924b60 | NMSA 1978 § 7-14-4
def r_25924b60 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«nmMotorVehicleExcise» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let netPrice := pos (pos (TaxKernel.K.«vehiclePrice».int o) - pos (TaxKernel.K.«tradeInValue».int o))
    [charge .excise s!"New Mexico motor vehicle excise tax" netPrice id (fun x => bpOf x 400)
       (level := .state) (statute := s!"NMSA 1978 § 7-14-4: 4% of purchase price less trade-in; {g.year}")]

-- snippet 273d3d20
-- USC-DE-273d3d20 | 30 Del. C. § 4302(b)
def r_273d3d20 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«deVehicleLeaseUse» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Delaware motor vehicle lease use tax" (pos (TaxKernel.K.«leasePayments».int o)) id (fun x => x * 19914 / 1000000)
       (level := .state) (statute := s!"30 Del. C. § 4302(b): 1.9914% use tax on motor vehicle leases; {g.year}")]

-- snippet 2a3c94d5
-- USC-DE-2a3c94d5 | 30 Del. C. §§ 5401(5), 5402(d)
def r_2a3c94d5 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«deLongTermLeaseTransfer» with
  | none => []
  | some o =>
    if !yearOk g || TaxKernel.K.«leaseTermYears».int o <= 5 then [] else
    let rateBp := if TaxKernel.K.«hasLocalRtt».bool o then 250 else 300
    [charge .transactions s!"Delaware long-term lease realty transfer tax" (pos (TaxKernel.K.«annualRent».int o)) id (fun x => bpOf x rateBp)
       (level := .state) (statute := s!"30 Del. C. §§ 5401(5), 5402(d): 3%/2.5% realty transfer tax on leases over 5 years; {g.year}")]

-- snippet 30b435f8
-- USC-NM-30b435f8 | NMSA 1978 § 7-12A-3(A)-(E)
def r_30b435f8 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«nmTobaccoProducts» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let prod := pos (TaxKernel.K.«productValue».int o)
    let cigVal := pos (TaxKernel.K.«cigarValue».int o)
    let cigs := pos (TaxKernel.K.«cigars».int o)
    let cigTaxBp := if cigs > 0 then min (cigVal * 2500) (cigs * 5000) else cigVal * 2500
    let eliq := pos (TaxKernel.K.«eLiquidValue».int o)
    let pods := pos (TaxKernel.K.«closedPods».int o)
    let totalBp := prod * 2500 + cigTaxBp + eliq * 1250 + pods * 5000
    [charge .excise s!"New Mexico tobacco products tax" (prod + cigVal + eliq + pods) id (fun _ => totalBp / 10000)
       (level := .state) (statute := s!"NMSA 1978 § 7-12A-3(A)-(E): 25% tobacco value, cigars capped $0.50, 12.5% e-liquid, $0.50 pod; {g.year}")]

-- snippet 30b58c8b
-- USC-DE-30b58c8b | 30 Del. C. §§ 5401(8), 5402(a)
def r_30b58c8b (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«deEntityRealtyTransfer» with
  | none => []
  | some o =>
    if !yearOk g || TaxKernel.K.«publiclyTraded».bool o || TaxKernel.K.«retainedBeneficialPct».int o >= 80 then [] else
    let rateBp := if TaxKernel.K.«hasLocalRtt».bool o then 250 else 300
    [charge .transactions s!"Delaware indirect entity realty transfer tax" (pos (TaxKernel.K.«price».int o)) id (fun x => bpOf x rateBp)
       (level := .state) (statute := s!"30 Del. C. §§ 5401(8), 5402(a): 2.5%/3% RTT on entity interest transfer (<80% retained); {g.year}")]

-- snippet 324d7145
-- USC-OR-324d7145 | ORS 320.405; OR DMV Handbook
def r_324d7145 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«orVehiclePrivilege» with
  | none => []
  | some o =>
    if !yearOk g || TaxKernel.K.«miles».int o > 7500 || TaxKernel.K.«gvwr».int o > 26000 then [] else
    [charge .excise s!"Oregon vehicle privilege tax" (pos (TaxKernel.K.«retailPrice».int o)) id (fun x => bpOf x 50)
       (level := .state) (statute := s!"ORS 320.405: 0.5% vehicle privilege tax; {g.year}")]

-- snippet 486f1c9a
-- USC-OR-486f1c9a | Or. Laws 2025, ch. 474 (HB 2072)
def r_486f1c9a (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«orForestProductsHarvest» with
  | none => []
  | some o =>
    if !yearOk g || g.year < 2026 then [] else
    [charge .excise s!"Oregon forest products harvest tax" (pos (TaxKernel.K.«mbf».int o)) id (fun x => x * 37644 / 10000)
       (level := .state) (statute := s!"Or. Laws 2025, ch. 474 (HB 2072): $3.7644 per MBF; {g.year}")]

-- snippet 4b517c63
-- USC-NM-4b517c63 | NMSA 1978 §§ 7-29-4(A), 7-30-4(A), 7-31-4(A)
def r_4b517c63 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«nmOilSeverance» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"New Mexico oil and gas severance, conservation, and emergency school tax" (pos (TaxKernel.K.«oilTaxableValue».int o)) id (fun x => bpOf x 709)
       (level := .state) (statute := s!"NMSA 1978 §§ 7-29-4(A) (3.75%), 7-30-4(A) (0.19%), 7-31-4(A) (3.15%); {g.year}")]

-- snippet 4bbfca43
-- USC-HI-4bbfca43 | HRS § 237-13(1)-(10)
def r_4bbfca43 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«hiGeneralExcise» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let retail := pos (TaxKernel.K.«grossReceiptsRetail».int o)
    let wholesale := pos (TaxKernel.K.«grossReceiptsWholesale».int o)
    let insComm := pos (TaxKernel.K.«insuranceCommissions».int o)
    let totalBase := retail + wholesale + insComm
    if totalBase == 0 then [] else
    [charge .salesTax s!"Hawaii general excise tax" totalBase id (fun _ => bpOf retail 400 + bpOf wholesale 50 + bpOf insComm 15)
       (level := .state) (statute := s!"HRS § 237-13(1)-(10): 4% retail/services/rentals, 0.5% wholesale/mfg, 0.15% insurance commissions; {g.year}")]

-- snippet 56185600
-- USC-NM-56185600 | NMSA 1978 § 7-25-4(A); § 7-25-5(A)
def r_56185600 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«nmResourcesExcise» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let gen := pos (TaxKernel.K.«generalMineralValue».int o)
    let timber := pos (TaxKernel.K.«timberProcessedValue».int o)
    let potRes := pos (TaxKernel.K.«potashResourceValue».int o)
    let potProc := pos (TaxKernel.K.«potashProcessedValue».int o)
    let moly := pos (TaxKernel.K.«molybdenumValue».int o)
    let num := gen * 750 + timber * 375 + potRes * 500 + potProc * 125 + moly * 125
    [charge .excise s!"New Mexico resources excise tax" (gen + timber + potRes + potProc + moly) id (fun _ => num / 100000)
       (level := .state) (statute := s!"NMSA 1978 §§ 7-25-4(A), 7-25-5(A): 0.75% general minerals; {g.year}")]

-- snippet 59545975
-- USC-OR-59545975 | Or. Laws 2025, ch. 13 (HB 3940)
def r_59545975 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«orFphtFireSuppression» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Oregon forest products harvest fire suppression tax" (pos (TaxKernel.K.«mbf».int o)) id (fun x => if g.year == 2025 then x * 625 / 1000 else x)
       (level := .state) (statute := s!"Or. Laws 2025, ch. 13 (HB 3940): fire suppression $0.625/MBF (2025), $1.00/MBF (2026); {g.year}")]

-- snippet 612025ca
-- USC-NM-612025ca | NMSA 1978 § 7-17-5(A)(1)-(9)
def r_612025ca (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«nmLiquorExcise» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let spirits := pos (TaxKernel.K.«spiritLiters».int o)
    let beer := pos (TaxKernel.K.«beerGallons».int o)
    let wine := pos (TaxKernel.K.«wineLiters».int o)
    let fort := pos (TaxKernel.K.«fortifiedWineLiters».int o)
    let cents := spirits * 160 + beer * 41 + wine * 45 + fort * 150
    [charge .excise s!"New Mexico liquor excise tax" (spirits + beer + wine + fort) id (fun _ => cents / 100)
       (level := .state) (statute := s!"NMSA 1978 § 7-17-5(A)(1)-(9): spirits $1.60/L, beer $0.41/gal, wine $0.45/L, fortified $1.50/L; {g.year}")]

-- snippet 6257726e
-- USC-DE-6257726e | 30 Del. C. §§ 1902(a), (b)(8)-(9), 1903(a)(2)h.-i., (b)(6), 1904(a)-(f)
def r_6257726e (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«deCorporateIncome» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    if g.year == 2026 && TaxKernel.K.«sCorp».bool o then
      [charge .cit s!"Delaware corporate income tax" 0 id (fun _ => 0)
         (level := .state) (statute := s!"30 Del. C. § 1902(b)(9): federal S corporation exempt from 8.7% corporate income tax (no minimum CIT); {g.year}")]
    else if g.year == 2026 && (TaxKernel.K.«intangibleHoldingCompany».bool o || TaxKernel.K.«delawareHolding».bool o) then
      [charge .cit s!"Delaware corporate income tax" 0 id (fun _ => 0)
         (level := .state) (statute := s!"30 Del. C. § 1902(b)(8); § 1904(f): intangible holding company exempt from 8.7% corporate income tax; {g.year}")]
    else if g.year == 2026 then
      -- 30 Del. C. § 1903(a)(2)h.-i.: NOL carryback capped at $30,000; carryforward limited to federal deduction
      -- 30 Del. C. § 1903(b)(6)a.5., b.3.: single-sales-factor apportionment when totalSales > 0
      -- 30 Del. C. § 1904(a)-(e): separate-entity filing (consolidated returns prohibited; affiliate losses excluded)
      let nolCb := min 30000 (pos (TaxKernel.K.«nolCarryback».int o))
      let nolCfRaw := pos (TaxKernel.K.«nolCarryforward».int o)
      let nolCf := if TaxKernel.K.«federalNolCarryforward».has o then min nolCfRaw (pos (TaxKernel.K.«federalNolCarryforward».int o)) else nolCfRaw
      let netInc := pos (pos (TaxKernel.K.«taxableIncome».int o) - nolCb - nolCf)
      let totSales := pos (TaxKernel.K.«totalSales».int o)
      let base :=
        if totSales > 0 then
          let deSales := min totSales (pos (TaxKernel.K.«deSales».int o))
          divR .halfUp (netInc * deSales) totSales
        else netInc
      [charge .cit s!"Delaware corporate income tax" base id (fun x => bpOf x 870)
         (level := .state) (statute := s!"30 Del. C. §§ 1902(a), 1903(a)(2)h.-i., 1903(b)(6), 1904(a)-(e): 8.7% corporate income tax (separate filing, $30k NOL carryback cap, single-sales-factor apportionment); {g.year}")]
    else
      [charge .cit s!"Delaware corporate income tax" (pos (TaxKernel.K.«taxableIncome».int o)) id (fun x => bpOf x 870)
         (level := .state) (statute := s!"30 Del. C. § 1902(a): 8.7% corporate income tax; {g.year}")]

-- snippet 667ee21a
-- USC-HI-667ee21a | HRS § 237-8.6, § 46-16.8
def r_667ee21a (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«hiCountyGetSurcharge» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Hawaii county GET surcharge (Honolulu, Kauai, Hawaii, Maui)" (pos (TaxKernel.K.«grossReceiptsRetail».int o)) id (fun x => bpOf x 50)
       (level := .local) (statute := s!"HRS § 237-8.6, § 46-16.8: 0.5% county GET surcharge (all 4 counties); {g.year}")]

-- snippet 6d4512b8
-- USC-NM-6d4512b8 | NMSA 1978 § 7-14A-3(A); § 7-14A-3.1(A)
def r_6d4512b8 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«nmLeasedVehicle» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let receipts := pos (TaxKernel.K.«leaseReceipts».int o)
    let days := pos (TaxKernel.K.«leaseDays».int o)
    [charge .excise s!"New Mexico leased vehicle gross receipts tax and surcharge" receipts id (fun x => bpOf x 500 + days * 2)
       (level := .state) (statute := s!"NMSA 1978 §§ 7-14A-3(A) (5%), 7-14A-3.1(A) ($2/day); {g.year}")]

-- snippet 72db56a3
-- USC-DE-72db56a3 | 30 Del. C. ch. 21-29; §§ 2902(c), 2905(b), 2906(c), 2908(c)
def r_72db56a3 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«deGrossReceipts» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let retail := pos (TaxKernel.K.«retailReceipts».int o)
    let wholesale := pos (TaxKernel.K.«wholesaleReceipts».int o)
    let restaurant := pos (TaxKernel.K.«restaurantReceipts».int o)
    let grocery := pos (TaxKernel.K.«groceryReceipts».int o)
    let total := retail + wholesale + restaurant + grocery
    if total == 0 then [] else
    let tax := (retail * 7468 + wholesale * 3983 + restaurant * 6472 + grocery * 3267) / 1000000
    [charge .salesTax s!"Delaware gross receipts tax" total id (fun _ => tax)
       (level := .state) (statute := s!"30 Del. C. §§ 2902(c), 2905(b), 2906(c), 2908(c): seller gross receipts tax; {g.year}")]

-- snippet 7313751c
-- USC-HI-7313751c | HRS § 46-16.8, § 237-8.6
def r_7313751c (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«hiFourCountyGetSurcharge» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Hawaii four-county GET surcharge (Honolulu, Kauai, Hawaii, Maui)" (pos (TaxKernel.K.«grossReceiptsRetail».int o)) id (fun x => bpOf x 50)
       (level := .local) (statute := s!"HRS § 46-16.8, § 237-8.6: 0.5% county GET surcharge in Honolulu, Kauai, Hawaii, and Maui counties; {g.year}")]

-- snippet 75293e85
-- USC-DE-75293e85 | 30 Del. C. §§ 5401(9), 5402(f)
def r_75293e85 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«deConstructionRtt» with
  | none => []
  | some o =>
    if !yearOk g || !TaxKernel.K.«withinOneYearOfLandTransfer».bool o then [] else
    let price := pos (TaxKernel.K.«price».int o)
    if price <= 10000 then [] else
    -- 30 Del. C. § 5402 (f): "the rate of tax on documents described in § 5401(9) of this title shall be 2% on
    -- amounts exceeding $10,000" (Delaware Code Online, current); Division of Revenue Form RTT-BPA line 3 (a)
    -- "Subtract $10,000 from the amount entered in Line 2", (c) "Multiply the amount entered in Line 3(a) by 2%":
    -- the tax is on the part of the contract price above $10,000, not on the whole price.
    [charge .transactions s!"Delaware construction contract realty transfer tax" price id (fun x => bpOf (x - 10000) 200)
       (level := .state) (statute := s!"30 Del. C. §§ 5401(9), 5402(f): 2% RTT on the construction contract amount exceeding $10,000, within 1 year of the land transfer; {g.year}")]

-- snippet 7e0de1c5
-- USC-NM-7e0de1c5 | NMSA 1978 § 7-42-3(B)-(C)
def r_7e0de1c5 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«nmCannabisExcise» with
  | none => []
  | some o =>
    if !yearOk g || TaxKernel.K.«medical».bool o then [] else
    let secondHalf := TaxKernel.K.«secondHalf».bool o || TaxKernel.K.«month».int o >= 7
    let rateBp := if g.year == 2025 then (if secondHalf then 1300 else 1200) else (if secondHalf then 1400 else 1300)
    [charge .excise s!"New Mexico cannabis excise tax" (pos (TaxKernel.K.«salePrice».int o)) id (fun x => bpOf x rateBp)
       (level := .state) (statute := s!"NMSA 1978 § 7-42-3(B)-(C): cannabis excise tax; {g.year}")]

-- snippet 879b3b25
-- USC-OR-879b3b25 | Or. Laws 2025, ch. 4 (HB 2010)
def r_879b3b25 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«orHospitalAssessment» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Oregon hospital net patient revenue assessment" (pos (TaxKernel.K.«netPatientRevenue».int o)) id (fun x => bpOf x 600)
       (level := .state) (statute := s!"Or. Laws 2025, ch. 4 (HB 2010): 6% of hospital net patient revenue; {g.year}")]

-- snippet 95456d3b
-- USC-NM-95456d3b | NMSA 1978 § 7-16A-3(B)
def r_95456d3b (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«nmSpecialFuelExcise» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"New Mexico special fuel excise tax" (pos (TaxKernel.K.«gallons».int o)) id (fun x => x * 21 / 100)
       (level := .state) (statute := s!"NMSA 1978 § 7-16A-3(B): $0.21 per gallon; {g.year}")]

-- snippet 96b47587
-- USC-DE-96b47587 | 30 Del. C. § 3002(a), (c)
def r_96b47587 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«deVehDocFee3002» with
  | none => []
  | some o =>
    if !yearOk g || TaxKernel.K.«forResale».bool o || TaxKernel.K.«sameOwnerRenewal».bool o || TaxKernel.K.«outOfStateTaxPaidWithin90Days».bool o then [] else
    let price := pos (TaxKernel.K.«price».int o)
    if price == 0 then [] else
    let fee :=
      if price < 400 then 8
      else if price <= 500 then 13
      -- A9, 11 Dec 2026: 30 Del. C. § 3002(c)(3) "rounded to the nearest dollar" (was truncated), as in r_24b28815
      else (1375 + ((price - 500 + 99) / 100) * 525 + 50) / 100
    [charge .excise s!"Delaware motor vehicle document fee" price id (fun _ => fee)
       (level := .state) (statute := s!"30 Del. C. § 3002(a), (c): $8 (<$400), $13.75 ($400-$500), +$5.25/$100 over $500; {g.year}")]

-- snippet 9c6e2950
-- USC-OR-9c6e2950 | Or. Laws 2025, ch. 13 (HB 3940)
def r_9c6e2950 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«orOralNicotine» with
  | none => []
  | some o =>
    if !yearOk g || g.year < 2026 then [] else
    let extra := max (pos (TaxKernel.K.«unitsPerContainer».int o) - 20) 0
    [charge .excise s!"Oregon oral nicotine tax" (pos (TaxKernel.K.«containers».int o)) id (fun x => x * (6500 + extra * 325) / 10000)
       (level := .state) (statute := s!"Or. Laws 2025, ch. 13 (HB 3940): $0.65 per container <=20 units plus $0.0325 per unit >20; {g.year}")]

-- snippet 9ca9417f
-- USC-OR-9ca9417f | Or. Laws 2025, ch. 13 (HB 3940); ORS 477.277
def r_9ca9417f (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«orForestlandFireSurcharge» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let imp := pos (TaxKernel.K.«improvedLots».int o)
    let minL := pos (TaxKernel.K.«minLots».int o)
    let graz := pos (TaxKernel.K.«grazingAcres».int o)
    let cents := imp * (if g.year == 2025 then 4750 else 5800) + minL * (if g.year == 2025 then 1875 else 2000) + graz * 30
    [charge .excise s!"Oregon forestland fire protection surcharge" (imp + minL + graz) id (fun _ => cents / 100)
       (level := .state) (statute := s!"ORS 477.277; Or. Laws 2025, ch. 13 (HB 3940); {g.year}")]

-- snippet a299c1ef
-- USC-DE-a299c1ef | 30 Del. C. § 1909(b)-(c)
def r_a299c1ef (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«deNonresidentCorpRealty» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .cit s!"Delaware nonresident corporate realty gain tax" (pos (TaxKernel.K.«nonresidentRealtyGain».int o)) id (fun x => bpOf x 870)
       (level := .state) (statute := s!"30 Del. C. § 1909(b)-(c): 8.7% estimated gain tax at deed recording; {g.year}")]

-- snippet b5864b8b
-- USC-OR-b5864b8b | ORS 320.410; OR DMV Handbook; OR DOR
def r_b5864b8b (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«orVehicleUse» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Oregon vehicle consumer use tax" (pos (TaxKernel.K.«purchasePrice».int o)) id (fun x => bpOf x 50)
       (level := .state) (statute := s!"ORS 320.410: 0.5% vehicle consumer use tax; {g.year}")]

-- snippet c380ae4b
-- USC-OR-c380ae4b | Or. Laws 2025, ch. 4 (HB 2010)
def r_c380ae4b (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«orHealthInsurerAssessment» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Oregon health insurer assessment" (pos (TaxKernel.K.«grossPremiums».int o)) id (fun x => bpOf x 200)
       (level := .state) (statute := s!"Or. Laws 2025, ch. 4 (HB 2010): 2% of gross premiums; {g.year}")]

-- snippet c70ff929
-- USC-HI-c70ff929 | HRS § 235-71(a)-(d)
def r_c70ff929 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«hiCorporateIncome» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .cit s!"Hawaii corporate income tax" (pos (TaxKernel.K.«taxableIncome».int o)) id
       (fun x =>
         let b1 := min x 25000
         let b2 := min (max (x - 25000) 0) 75000
         let b3 := max (x - 100000) 0
         bpOf b1 440 + bpOf b2 540 + bpOf b3 640)
       (level := .state) (statute := s!"HRS § 235-71(a)-(d): 4.4% <=$25k, 5.4% <=$100k, 6.4% >$100k; {g.year}")]

-- snippet d4918092
-- USC-HI-d4918092 | HRS § 235-71.5
def r_d4918092 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«hiCorpCapitalGainAlt» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let rateBp := if TaxKernel.K.«pre1987».bool o then 308 else 400
    [charge .cit s!"Hawaii corporate capital gains alternative tax" (pos (TaxKernel.K.«longTermCapitalGains».int o)) id (fun x => bpOf x rateBp)
       (level := .state) (statute := s!"HRS § 235-71.5: corporate alternative tax on net capital gain (3.08% pre-1987 / 4%); {g.year}")]

-- snippet e258342e
-- USC-DE-e258342e | 30 Del. C. §§ 1905, 1158(a), 1102(a)(14)
def r_e258342e (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«deSCorpNonresidentShareTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .pit s!"Delaware S corporation nonresident shareholder tax" (pos (TaxKernel.K.«nonresidentShareholderIncome».int o)) id (fun x => bpOf x 660)
       (level := .state) (statute := s!"30 Del. C. §§ 1905, 1158(a), 1102(a)(14): 6.6% estimated PIT on nonresident shares; {g.year}")]

-- snippet e57def79
-- USC-NM-e57def79 | NMSA 1978 § 7-15-3.1
def r_e57def79 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«nmCommercialTripTax» with
  | none => []
  | some o =>
    let gvw := pos (TaxKernel.K.«gvw».int o)
    let miles := pos (TaxKernel.K.«nmMiles».int o)
    if !yearOk g || gvw <= 12000 || miles == 0 then [] else
    let rateCents :=
      if gvw <= 26000 then 7
      else if gvw <= 54000 then 12
      else if gvw <= 72000 then 15
      else 16
    let raw := miles * rateCents / 100
    let tax := if TaxKernel.K.«prepaidPermit».bool o then max 50 raw else raw
    [charge .excise s!"New Mexico commercial motor carrier trip tax" miles id (fun _ => tax)
       (level := .state) (statute := s!"NMSA 1978 § 7-15-3.1(B),(D): $0.07-$0.16/mi trip tax (>12,000 lbs); {g.year}")]

-- snippet ebc1ea48
-- USC-NM-ebc1ea48 | NMSA 1978 § 7-13-3(B)
def r_ebc1ea48 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«nmGasolineExcise» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"New Mexico gasoline excise tax" (pos (TaxKernel.K.«gallons».int o)) id (fun x => x * 17 / 100)
       (level := .state) (statute := s!"NMSA 1978 § 7-13-3(B): $0.17 per gallon; {g.year}")]

-- snippet f0ecac40
-- USC-DE-f0ecac40 | 30 Del. C. §§ 3004(a), 3005(a)
def r_f0ecac40 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«deVehicleDealerFee» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let lic := if TaxKernel.K.«motorVehicleDealer».bool o then 100 else 0
    let sold := pos (TaxKernel.K.«vehiclesSold».int o)
    if sold == 0 && lic == 0 then [] else
    [charge .other s!"Delaware motor vehicle dealer fee" (max sold 1) id (fun _ => sold * 2 + lic)
       (level := .state) (statute := s!"30 Del. C. §§ 3004(a), 3005(a): $2 handling fee per vehicle sold and $100 annual dealer license fee; {g.year}")]

-- snippet f8ca43ef
-- USC-HI-f8ca43ef | HRS § 237-9
def r_f8ca43ef (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«hiGetLicenseFee» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let regs := max (pos (TaxKernel.K.«registrations».int o)) (if TaxKernel.K.«businessRegistration».bool o then 1 else 0)
    if regs == 0 then [] else
    [charge .other s!"Hawaii GET license registration fee" regs id (fun x => x * 20)
       (level := .state) (statute := s!"HRS § 237-9: one-time $20 GET license registration fee; {g.year}")]

-- snippet ffe191fc
-- USC-DE-ffe191fc | 30 Del. C. § 4305(b)
def r_ffe191fc (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«deVehicleLessorGrt» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let taxable := max (pos (TaxKernel.K.«quarterlyGrossReceipts».int o) - 300000) 0
    if taxable == 0 then [] else
    [charge .salesTax s!"Delaware motor vehicle lessor gross receipts tax" taxable id (fun x => x * 2987 / 1000000)
       (level := .state) (statute := s!"30 Del. C. § 4305(b): 0.2987% over $300,000 quarterly exclusion; {g.year}")]

-- snippet 06f7a1e7
-- USC-UT-06f7a1e7 | Utah Form TC-40 Line 31
def r_06f7a1e7 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«utIndividualUseTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let purchases := pos (TaxKernel.K.«untaxedPurchases».int o)
    let grocery := pos (TaxKernel.K.«groceryPurchases».int o)
    let rawRate := TaxKernel.K.«rateBp».int o
    let rateBp := if rawRate > 0 then rawRate else 845
    let credit := pos (TaxKernel.K.«otherStateTaxPaid».int o)
    let gross := bpOf purchases rateBp + bpOf grocery 300
    let tax := max (gross - credit) 0
    if purchases == 0 && grocery == 0 then [] else
    [charge .salesTax s!"Utah individual use tax" (purchases + grocery) id (fun _ => tax)
       (level := .state) (statute := s!"Utah Form TC-40 Line 31 (6.35%-10.05%, SLC 8.45%; 3% grocery); {g.year}")]

def family : Family :=
  { name := "1200 usb9g rules (stated amounts)",
    covers := [],
    run := fun _ g _ => r_06d6595c g ++ r_1cad1e64 g ++ r_1ff3286a g ++ r_25924b60 g ++ r_273d3d20 g ++ r_2a3c94d5 g ++ r_30b435f8 g ++ r_30b58c8b g ++ r_324d7145 g ++ r_486f1c9a g ++ r_4b517c63 g ++ r_4bbfca43 g ++ r_56185600 g ++ r_59545975 g ++ r_612025ca g ++ r_6257726e g ++ r_667ee21a g ++ r_6d4512b8 g ++ r_72db56a3 g ++ r_7313751c g ++ r_75293e85 g ++ r_7e0de1c5 g ++ r_879b3b25 g ++ r_95456d3b g ++ r_96b47587 g ++ r_9c6e2950 g ++ r_9ca9417f g ++ r_a299c1ef g ++ r_b5864b8b g ++ r_c380ae4b g ++ r_c70ff929 g ++ r_d4918092 g ++ r_e258342e g ++ r_e57def79 g ++ r_ebc1ea48 g ++ r_f0ecac40 g ++ r_f8ca43ef g ++ r_ffe191fc g ++ r_06f7a1e7 g }


/-! ## Montana Class 4 Property Rules (2025 SB 542, MCA §§ 15-6-134, 15-6-402) -/
namespace MtProperty

def strF (j : Json) (k : String) : String :=
  match j.getObjVal? k with
  | .ok (.str s) => s
  | _ => ""

def isMtObj (j : Json) : Bool :=
  strF j "usState" == "MT" || strF j "state" == "MT"

/-- Returns `(obj, isExplicitWrapper)`. Explicit wrapper keys take precedence;
    otherwise returns household/top-level/company object when `usState == "MT"`. -/
def mtSource (g : CanonGlobal) (wrapper : String) : Option (Json × Bool) :=
  match inputByName g wrapper with
  | some o => some (o, true)
  | none =>
    if isMtObj g.household.raw then some (g.household.raw, false)
    else if isMtObj g.raw then some (g.raw, false)
    else
      let c := g.raw.getObjValD TaxKernel.K.«company».name
      if isMtObj c then some (c, false) else none

def slice (v lo hi : Int) : Int :=
  if v <= lo then 0 else min v hi - lo

/-- USC-MT-2684bf84: TY2025 Class 4 residential graduated tax rates.
    Source: 2025 SB 542 §§ 14, 28(1), 29(1) (amending Mont. Code Ann. § 15-6-134(3)(a)-(b), eff. TY2025 only).
    Rates: 0.76% ($0-$50k), 0.95% (-$500k), 1.15% (-$750k), 1.2% (-$1M), 1.4% (-$1.5M),
    1.89% (-$2M), 2.2% (>$2M; affordable multifamily <=150% FMR capped at 1.89%). -/
def r_mt_2684bf84 (g : CanonGlobal) : List Charge :=
  if g.year != 2025 then [] else
  match mtSource g "mtProperty2025" with
  | none => []
  | some (o, isWrap) =>
    let v :=
      if TaxKernel.K.«homeValue».int o > 0 then TaxKernel.K.«homeValue».int o
      else if TaxKernel.K.«residentialMarketValue».int o > 0 then TaxKernel.K.«residentialMarketValue».int o
      else if isWrap then pos (TaxKernel.K.«marketValue».int o)
      else 0
    if v <= 0 then [] else
    let topBp : Int := if TaxKernel.K.«affordableMultifamily».bool o then 189 else 220
    let totalBp :=
      slice v 0 50000 * 76
      + slice v 50000 500000 * 95
      + slice v 500000 750000 * 115
      + slice v 750000 1000000 * 120
      + slice v 1000000 1500000 * 140
      + slice v 1500000 2000000 * 189
      + pos (v - 2000000) * topBp
    let tv := divR .halfUp totalBp 10000
    [charge .propertyRecurrent "Montana Class 4 residential property taxable value (2025)" v id (fun _ => tv)
       (level := .state)
       (statute := "Mont. Code Ann. § 15-6-134(3)(a)-(b) (2025 SB 542 § 14): TY2025 graduated residential rates 0.76%-2.2% (affordable multifamily capped at 1.89%)")]

/-- USC-MT-c34792a9: TY2025 $400 property tax rebate on 2024 principal-residence property taxes
    and TY2026+ missed-homestead property tax refund.
    Source: 2025 SB 542 §§ 1-3, 22, 24, 28-29; 2025 HB 231 § 29.
    2025 rebate: "$400 or the amount of total property taxes paid, whichever is less, for tax year 2024"
    (occupied >=7 months in 2024, non-entity unless revocable grantor trust or deceased estate).
    2026+ missed-homestead refund (SB 542 § 24, file by May 31): tax paid minus homestead-rate tax. -/
def r_mt_c34792a9 (g : CanonGlobal) : List Charge :=
  if g.year == 2025 then
    match mtSource g "mtPropertyRebate" with
    | none => []
    | some (o, isWrap) =>
      let paid :=
        if TaxKernel.K.«principalResidencePropertyTaxPaid2024».int o > 0 then TaxKernel.K.«principalResidencePropertyTaxPaid2024».int o
        else if isWrap then pos (TaxKernel.K.«propertyTaxPaid2024».int o)
        else 0
      if paid <= 0 then [] else
      let months := if TaxKernel.K.«monthsOccupied2024».has o then TaxKernel.K.«monthsOccupied2024».int o else 12
      let disqualified := TaxKernel.K.«entityOwned».bool o && !(TaxKernel.K.«revocableGrantorTrust».bool o || TaxKernel.K.«deceasedEstate».bool o)
      if months < 7 || disqualified then [] else
      let rebate := min 400 paid
      [charge .propertyRecurrent "Montana property tax rebate (2025)" paid id (fun _ => 0)
         (credit := rebate) (refundable := true) (level := .state)
         (statute := "2025 SB 542 §§ 1-3, 22, 29(2); HB 231 § 29: TY2025 rebate of $400 or 2024 principal-residence property tax paid, whichever is less")]
  else if g.year >= 2026 then
    let src := match mtSource g "mtMissedHomesteadRefund" with
      | some x => some x
      | none => mtSource g "mtPropertyRebate"
    match src with
    | none => []
    | some (o, _) =>
      let paid := pos (TaxKernel.K.«priorYearPropertyTaxesPaid».int o)
      let hsTax := pos (TaxKernel.K.«priorYearHomesteadPropertyTax».int o)
      if paid <= 0 || paid <= hsTax then [] else
      let refund := paid - hsTax
      [charge .propertyRecurrent "Montana missed-homestead property tax refund" paid id (fun _ => 0)
         (credit := refund) (refundable := true) (level := .state)
         (statute := "2025 SB 542 § 24 (eff. Jan 1, 2026): refund of difference between property tax paid and homestead-rate tax")]
  else []

/-- USC-MT-66164448: TY2026+ Class 4 residential homestead and long-term rental tiered tax rates.
    Source: Mont. Code Ann. §§ 15-6-134(3)(a)-(c), 15-6-402 (2025 SB 542 §§ 5-7, 15, 28(2));
    Montana DOR 2026 statewide median residential value = $378,000
    (revenue.mt.gov/property/property-tax-changes/2026-property-tax-information).
    Homestead/LTR tiers: 0.76% ($0-$378k), 0.90% ($378k-$756k), 1.10% ($756k-$1,512k), 1.90% (>$1,512k).
    Multifamily LTR: flat 1.10%. Non-qualifying residential: flat 1.90% (1.35% on qualified ag parcel). -/
def r_mt_66164448 (g : CanonGlobal) : List Charge :=
  if g.year < 2026 then [] else
  match mtSource g "mtHomestead2026" with
  | none => []
  | some (o, isWrap) =>
    let v :=
      if TaxKernel.K.«principalResidenceValue».int o > 0 then TaxKernel.K.«principalResidenceValue».int o
      else if TaxKernel.K.«residentialMarketValue».int o > 0 then TaxKernel.K.«residentialMarketValue».int o
      else if TaxKernel.K.«homeValue».int o > 0 then TaxKernel.K.«homeValue».int o
      else if isWrap then pos (TaxKernel.K.«marketValue».int o)
      else 0
    if v <= 0 then [] else
    let isMultiLtr := TaxKernel.K.«multifamilyLongTermRental».bool o
    let isAg := TaxKernel.K.«qualifiedAgParcel».bool o
    let isLtr := TaxKernel.K.«longTermRental».bool o
    let monthsRented := if TaxKernel.K.«monthsRented».has o then TaxKernel.K.«monthsRented».int o else 12
    let minLease := if TaxKernel.K.«minLeaseDays».has o then TaxKernel.K.«minLeaseDays».int o else 28
    let ltrQual := isLtr && monthsRented >= 7 && minLease >= 28
    let monthsOcc := if TaxKernel.K.«monthsOccupied».has o then TaxKernel.K.«monthsOccupied».int o else 12
    let entityBad := TaxKernel.K.«entityOwned».bool o && !(TaxKernel.K.«revocableGrantorTrust».bool o)
    let hsQual := !isLtr && monthsOcc >= 7 && !entityBad
    let tv :=
      if isMultiLtr then bpOf v 110
      else if hsQual || ltrQual then
        let m : Int := 378000
        let totalBp :=
          slice v 0 m * 76
          + slice v m (2 * m) * 90
          + slice v (2 * m) (4 * m) * 110
          + pos (v - 4 * m) * 190
        divR .halfUp totalBp 10000
      else if isAg then bpOf v 135
      else bpOf v 190
    [charge .propertyRecurrent "Montana Class 4 residential property taxable value (2026)" v id (fun _ => tv)
       (level := .state)
       (statute := s!"Mont. Code Ann. §§ 15-6-134(3)(a)-(c), 15-6-402 (2025 SB 542 § 15); MT DOR 2026 median=$378,000; {g.year}")]

/-- USC-MT-f95ac9aa: TY2026+ Class 4 commercial and industrial two-tier tax rates.
    Source: Mont. Code Ann. § 15-6-134(3)(d)-(e) (2025 SB 542 §§ 15, 28(2));
    Montana DOR 2026 statewide median commercial/industrial value = $379,000 (6x median = $2,274,000).
    Rates: 1.50% under $2,274,000; 1.90% at/above $2,274,000; golf courses one-half rate (§ 15-6-134(3)(e)). -/
def r_mt_f95ac9aa (g : CanonGlobal) : List Charge :=
  if g.year < 2026 then [] else
  match mtSource g "mtCommercial2026" with
  | none => []
  | some (o, isWrap) =>
    let v :=
      if TaxKernel.K.«commercialPropertyValue».int o > 0 then TaxKernel.K.«commercialPropertyValue».int o
      else if isWrap then pos (TaxKernel.K.«marketValue».int o)
      else 0
    if v <= 0 then [] else
    let thr : Int := 2274000
    let rawBp := min v thr * 150 + pos (v - thr) * 190
    let tv := if TaxKernel.K.«golfCourse».bool o then divR .halfUp rawBp 20000 else divR .halfUp rawBp 10000
    [charge .propertyRecurrent "Montana Class 4 commercial property taxable value (2026)" v id (fun _ => tv)
       (level := .state)
       (statute := s!"Mont. Code Ann. § 15-6-134(3)(d)-(e) (2025 SB 542 § 15); MT DOR 2026 6x median=$2,274,000; {g.year}")]

def family : Family :=
  { name := "MT Class 4 property rules (2025 SB 542)",
    covers := [],
    run := fun _ g _ => r_mt_2684bf84 g ++ r_mt_c34792a9 g ++ r_mt_66164448 g ++ r_mt_f95ac9aa g }

end MtProperty


namespace MtTaxes

private def strF (j : Json) (k : String) : String :=
  match j.getObjVal? k with
  | .ok (.str s) => s
  | _ => ""

private def isMtObj (j : Json) : Bool :=
  strF j "usState" == "MT" || strF j "state" == "MT"

private def mtSource (g : CanonGlobal) (wrapper : String) : Option (Json × Bool) :=
  match inputByName g wrapper with
  | some o => some (o, true)
  | none =>
    if isMtObj g.household.raw then some (g.household.raw, false)
    else if isMtObj g.raw then some (g.raw, false)
    else
      let c := g.raw.getObjValD TaxKernel.K.«company».name
      if isMtObj c then some (c, false) else none

private def prevMtPit (prev : List Charge) : Int :=
  prev.foldl (fun acc c => if c.isId (UsGlobal.ChargeIds.statePit .MT) then acc + c.due else acc) 0

/-- USC-MT-2391750f: Montana uniform tax penalties (TY2026).
    Source: Mont. Code Ann. § 15-1-216(1)-(6), (8) (MCA 2025, in force 2026;
    archive.legmt.gov/.../0150-0010-0020-0160.html).
    - (1) Late filing: max($50, 5%/mo up to 25% of net tax due after withholding/estimated/credits).
    - (2)(a)(i) General late payment: 0.5%/mo up to 12% (accrues daily per (2)(c); waived if paid
      within 30 days of first notice, >=90% paid when due, or reasonable cause per (2)(a)(ii),(2)(d)).
    - (2)(b)(i) Withholding / ch. 53, 65, 68 / Title 53 ch. 19 part 3 late payment: 1.5%/mo up to 15%.
    - (3)(a)-(b) Substantial understatement: 20% of understatement exceeding max(10% tax required, $3,000)
      for individual income tax (Title 15 ch. 30 except part 33), or > min(10% if >$10,000, $500,000) for
      other covered taxes, reduced for substantial authority or adequate disclosure.
    - (4)(a)-(b) Purposely/knowingly fail to file: 15%/mo up to 75% ($1,000 for ch. 30 part 33).
    - (5)(a)-(b) Fraudulent return or credit claim: 75% of fraudulent underpayment or credit.
    - (6) Frivolous return: $2,500.
    - (8)(b) Excludes property taxes and Title 15 ch. 70 fuel taxes. -/
def r_mt_2391750f (g : CanonGlobal) (prev : List Charge) : List Charge :=
  if g.year != 2026 then [] else
  match mtSource g "mtPenalty" with
  | none => []
  | some (o, _) =>
    if TaxKernel.K.«isPropertyTax».bool o || TaxKernel.K.«isFuelTax».bool o then [] else
    let daysLate := pos (TaxKernel.K.«daysLate».int o)
    let monthsLateIn := pos (TaxKernel.K.«monthsLate».int o)
    let trig :=
      daysLate > 0 || monthsLateIn > 0
      || TaxKernel.K.«lateFile».bool o || TaxKernel.K.«latePay».bool o
      || TaxKernel.K.«understatement».int o > 0
      || TaxKernel.K.«willfulFailureToFile».bool o
      || TaxKernel.K.«fraudulentUnderpayment».int o > 0
      || TaxKernel.K.«fraudulentCredit».int o > 0
      || TaxKernel.K.«frivolousReturn».bool o
    if !trig then [] else
    let paidPrior := pos (TaxKernel.K.«withholding@amount».int o) + pos (TaxKernel.K.«estimatedPayments».int o) + pos (TaxKernel.K.«taxPaid».int o)
    let netDue :=
      if TaxKernel.K.«taxDue».has o then pos (TaxKernel.K.«taxDue».int o)
      else if TaxKernel.K.«unpaidTax».has o then pos (TaxKernel.K.«unpaidTax».int o)
      else pos (prevMtPit prev - paidPrior)
    let months :=
      if TaxKernel.K.«monthsLate».has o then monthsLateIn
      else if daysLate > 0 then (daysLate + 29) / 30
      else 0
    -- (1) Late filing penalty
    let doLateFile := (TaxKernel.K.«lateFile».bool o || ((daysLate > 0 || monthsLateIn > 0) && !TaxKernel.K.«filedOnTime».bool o))
    let lateFilePen :=
      if doLateFile && months > 0 && netDue > 0 then
        max 50 (bpOf netDue (min 2500 (months * 500)))
      else 0
    -- (2) Late payment penalty (daily accrual per (2)(c))
    let doLatePay :=
      (TaxKernel.K.«latePay».bool o || ((daysLate > 0 || monthsLateIn > 0) && !TaxKernel.K.«paidOnTime».bool o))
      && netDue > 0
      && !TaxKernel.K.«reasonableCause».bool o
      && !TaxKernel.K.«paidWithin30DaysOfNotice».bool o
    let latePayPen :=
      if !doLatePay then 0
      else if TaxKernel.K.«isWithholdingOrSpecial».bool o then
        if daysLate > 0 && !TaxKernel.K.«monthsLate».has o then
          min (bpOf netDue 1500) (divR .halfUp (netDue * daysLate * 150) 300000)
        else bpOf netDue (min 1500 (months * 150))
      else if TaxKernel.K.«paid90PctByDueDate».bool o then 0
      else
        if daysLate > 0 && !TaxKernel.K.«monthsLate».has o then
          min (bpOf netDue 1200) (divR .halfUp (netDue * daysLate * 50) 300000)
        else bpOf netDue (min 1200 (months * 50))
    -- (3) Substantial understatement penalty
    let under0 := pos (TaxKernel.K.«understatement».int o)
    let underRed := pos (TaxKernel.K.«substantialAuthorityReduction».int o) + pos (TaxKernel.K.«adequatelyDisclosedReduction».int o)
    let under := pos (under0 - underRed)
    let taxReq := if TaxKernel.K.«taxRequired».has o then pos (TaxKernel.K.«taxRequired».int o) else netDue
    let underQual :=
      if under <= 0 then false
      else if TaxKernel.K.«isOtherTax».bool o then
        under > 500000 || (under > 10000 && under > bpOf taxReq 1000)
      else
        under > max (bpOf taxReq 1000) 3000
    let underPen := if underQual then bpOf under 2000 else 0
    -- (4) Purposely or knowingly fail to file
    let willfulPen :=
      if !TaxKernel.K.«willfulFailureToFile».bool o then 0
      else if TaxKernel.K.«isPtetOrPart33».bool o then 1000
      else if months > 0 && netDue > 0 then bpOf netDue (min 7500 (months * 1500))
      else 0
    -- (5) Fraudulent return or credit claim
    let fraudBase := pos (TaxKernel.K.«fraudulentUnderpayment».int o) + pos (TaxKernel.K.«fraudulentCredit».int o)
    let fraudPen := if fraudBase > 0 then bpOf fraudBase 7500 else 0
    -- (6) Frivolous return
    let frivPen := if TaxKernel.K.«frivolousReturn».bool o then 2500 else 0
    let totalPen := lateFilePen + latePayPen + underPen + willfulPen + fraudPen + frivPen
    if totalPen <= 0 then [] else
    [charge .pit "Montana tax penalty (MCA 15-1-216)" netDue id (fun _ => totalPen)
       (level := .state)
       (statute := s!"Mont. Code Ann. § 15-1-216(1)-(6): lateFile={lateFilePen}, latePay={latePayPen}, under={underPen}, willful={willfulPen}, fraud={fraudPen}, frivolous={frivPen}; 2026")]

/-- USC-MT-f0c41447: Montana wage withholding reciprocity with North Dakota and 30-day
    nonresident de minimis compensation exclusion (TY2026).
    Source: Mont. Code Ann. §§ 15-30-2502, 15-30-2621, 15-30-2106, 15-30-2513 (MCA 2025, in force 2026);
    N.D.C.C. § 57-38-59.1 (ND-MT reciprocal wage agreement). -/
def r_mt_f0c41447 (g : CanonGlobal) (prev : List Charge) : List Charge :=
  if g.year != 2026 then [] else
  match mtSource g "mtWithholding" with
  | none => []
  | some (o, _) =>
    let isNdRecip := TaxKernel.K.«ndResident».bool o || strF o "residentState" == "ND"
    let hasDays := TaxKernel.K.«mtWorkDays».has o
    let mtDays := TaxKernel.K.«mtWorkDays».int o
    let multiState := if TaxKernel.K.«workedMultiState».has o then TaxKernel.K.«workedMultiState».bool o else true
    let homeRecip := if TaxKernel.K.«homeStateReciprocalOrNoIit».has o then TaxKernel.K.«homeStateReciprocalOrNoIit».bool o else true
    let is30DayExcl :=
      TaxKernel.K.«nonresident».bool o && hasDays && mtDays >= 0 && mtDays <= 30
      && multiState && homeRecip
      && !TaxKernel.K.«excludedProfession».bool o && !TaxKernel.K.«keyEmployee».bool o
    if !isNdRecip && !is30DayExcl then [] else
    let mtPit := prevMtPit prev
    if mtPit <= 0 then [] else
    let wages := g.household.adults.foldl (fun acc a => acc + pos a.wages) 0
    let nonWage :=
      g.household.adults.foldl (fun acc a => acc + pos a.selfEmployment + pos a.pension) 0
      + pos g.household.interest + pos g.household.dividends
      + pos g.household.capitalGains + pos g.household.rentalIncome
    let exempt :=
      if wages <= 0 then 0
      else if nonWage == 0 then mtPit
      else divR .halfUp (mtPit * wages) (wages + nonWage)
    if exempt <= 0 then [] else
    if isNdRecip then
      [flatCharge .pit "Montana income tax — North Dakota reciprocal wage exemption" (0 - exempt)
         (level := .state) (base := wages)
         (statute := "Mont. Code Ann. §§ 15-30-2502, 15-30-2621; N.D.C.C. § 57-38-59.1 (ND resident wage reciprocity); 2026")]
    else
      [flatCharge .pit "Montana income tax — nonresident 30-day wage exclusion" (0 - exempt)
         (level := .state) (base := wages)
         (statute := s!"Mont. Code Ann. §§ 15-30-2106, 15-30-2513 (nonresident <=30 days in MT, mtWorkDays={mtDays}); 2026")]

/-- USC-MT-376e88bb: Montana elective pass-through entity tax (TY2026).
    Source: Mont. Code Ann. §§ 15-30-3325 to 15-30-3327, 15-30-2103 (2025 HB 337 §§ 1, 6, 7).
    Rate equals the highest marginal tax rate under § 15-30-2103: 5.65% for TY2026
    (5.9% for TY2025, 5.4% for TY2027+). -/
def r_mt_376e88bb (g : CanonGlobal) : List Charge :=
  if g.year != 2026 then [] else
  match mtSource g "mtPtet" with
  | none => []
  | some (o, isWrap) =>
    let elected := if TaxKernel.K.«electsPtet».has o then TaxKernel.K.«electsPtet».bool o else isWrap
    let inc :=
      if TaxKernel.K.«ptetIncome».int o > 0 then TaxKernel.K.«ptetIncome».int o
      else if isWrap then pos (TaxKernel.K.«mtSourceIncome».int o)
      else 0
    if !elected || inc <= 0 then [] else
    [charge .cit "Montana pass-through entity tax" inc id (fun x => bpOf x 565)
       (level := .state)
       (statute := "Mont. Code Ann. §§ 15-30-3325, 15-30-3326(1), 15-30-2103 (2025 HB 337 §§ 1, 6, 7): 5.65% elective PTET for TY2026")]

/-- USC-MT-4fffbdae: Montana local resort tax (TY2026).
    Source: Mont. Code Ann. § 7-6-1503(1)-(2) (MCA 2025, in force 2026).
    Up to 3% base resort tax on retail value of covered goods/services/luxuries (excluding sales for resale)
    plus up to 1% additional infrastructure levy (4% max total). -/
def r_mt_4fffbdae (g : CanonGlobal) : List Charge :=
  if g.year != 2026 then [] else
  match mtSource g "mtResortTax" with
  | none => []
  | some (o, isWrap) =>
    let sales :=
      if TaxKernel.K.«resortTaxSales».int o > 0 then TaxKernel.K.«resortTaxSales».int o
      else if isWrap then pos (TaxKernel.K.«retailSales».int o)
      else 0
    let covered := if TaxKernel.K.«coveredEstablishmentOrLuxury».has o then TaxKernel.K.«coveredEstablishmentOrLuxury».bool o else true
    if sales <= 0 || TaxKernel.K.«forResale».bool o || !covered then [] else
    let baseBp := min 300 (pos (if TaxKernel.K.«resortRateBp».has o then TaxKernel.K.«resortRateBp».int o else 300))
    let infraAllowed := !(TaxKernel.K.«exceedsPopulationLimit».bool o && !TaxKernel.K.«establishedBefore2025».bool o)
    let infraBp := if infraAllowed then min 100 (pos (TaxKernel.K.«infrastructureRateBp».int o)) else 0
    let totBp := min 400 (baseBp + infraBp)
    if totBp <= 0 then [] else
    [charge .salesTax "Montana local resort tax" sales id (fun x => bpOf x totBp)
       (level := .local)
       (statute := s!"Mont. Code Ann. § 7-6-1503(1)-(2): local resort tax base={baseBp}bp + infrastructure={infraBp}bp (max 300+100bp); 2026")]

/-- USC-MT-897384c9: Montana local property mill levy under statutory floating cap (TY2026).
    Source: Mont. Code Ann. § 15-10-420(1)(a)-(c); 2025 HB 231 § 29 (amending 2025 SB 542 § 4(3)).
    - Standard entity (§ 15-10-420(1)(a)): max revenue = prior-year assessed taxes * (1 + min(3-yr avg CPI, 4%)),
      divided by (current taxable value - 75% of newly taxable Class 4 value - other § 15-10-420(1)(b) exclusions).
    - Charter fixed-limit entity (HB 231 § 29 / SB 542 § 4(3)): FY2026 levy capped at mills generating
      FY2025 assessed property taxes. -/
def r_mt_897384c9 (g : CanonGlobal) : List Charge :=
  if g.year != 2026 then [] else
  match input g TaxKernel.K.«mtLocalMillLevy» with
  | none => []
  | some o =>
    let tv := pos (TaxKernel.K.«taxableValue».int o)
    let priorRev := pos (TaxKernel.K.«priorYearTaxAssessed».int o)
    let curBase := pos (TaxKernel.K.«currentTaxableValue».int o)
    if tv <= 0 || priorRev <= 0 || curBase <= 0 then [] else
    let charterFixed := TaxKernel.K.«charterFixedLimit».bool o
    let allowedRev :=
      if charterFixed then priorRev
      else
        let inflBp := min 400 (pos (TaxKernel.K.«avgInflationBp».int o))
        priorRev + bpOf priorRev inflBp
    let adjBase :=
      if charterFixed then curBase
      else
        let newC4 := pos (TaxKernel.K.«newClass4TaxableValue».int o)
        let otherExcl := pos (TaxKernel.K.«otherExcludedNewTaxableValue».int o)
        pos (curBase - bpOf newC4 7500 - otherExcl)
    if adjBase <= 0 then [] else
    let cappedTax := divR .halfUp (tv * allowedRev) adjBase
    let imposedMills := pos (TaxKernel.K.«imposedMills».int o)
    let baseTax :=
      if imposedMills > 0 then min cappedTax (divR .halfUp (tv * imposedMills) 1000)
      else cappedTax
    let extraMills := pos (TaxKernel.K.«votedMills».int o) + pos (TaxKernel.K.«carryforwardMills».int o)
    let extraTax := if extraMills > 0 then divR .halfUp (tv * extraMills) 1000 else 0
    let totTax := baseTax + extraTax
    [charge .propertyRecurrent "Montana local property mill levy (floating cap)" tv id (fun _ => totTax)
       (level := .local)
       (statute := s!"Mont. Code Ann. § 15-10-420(1)(a)-(c); 2025 HB 231 § 29 (SB 542 § 4(3)): charterFixed={charterFixed}, allowedRev={allowedRev}, adjBase={adjBase}; 2026")]

def family : Family :=
  { name := "MT penalties, reciprocity, PTET, resort tax, and local mill levy cap (2026)",
    covers := [],
    run := fun _ g prev =>
      r_mt_2391750f g prev ++ r_mt_f0c41447 g prev ++ r_mt_376e88bb g ++ r_mt_4fffbdae g ++ r_mt_897384c9 g }

end MtTaxes

namespace AlLocalProp
/-!
# Alabama: Local general sales & use tax (ONE SPOT), local food sales & use tax, and ad valorem property tax (2026)


Official sources read (all verified 2026-12-04):
1. Ala. Code §§ 40-23-2, 40-23-40, 40-23-61, 40-23-62 as amended by 2025 HB 386 Enrolled (eff. June 1, 2025; state food rate 2% eff. Sept 1, 2025):
   URL: https://alison.legislature.state.al.us/files/pdf/searchableinstruments/2025rs/hb386-enr.pdf
   Held: exchange/law/US/al_us_hb386.body (SHA256 ef24d4559c098186eb0c4274c7bb6c2c925484f2544872ab458b82866f200a34).
   - § 40-23-40(a): "For purposes of county and municipal sales and use taxes, the sales tax rate on food shall be established as
     the general or retail sales tax rate in effect in the county or municipality on June 15, 2023, unless otherwise provided by law...
     no additional county or municipal sales and use taxes on food may be levied."
   - § 40-23-40(b) (as amended by HB 386, eff. June 1, 2025): "to eliminate the restriction on the amount of rate cut and remove the
     growth requirement"; local governing body may reduce local food sales/use tax by ordinance/resolution adopted at least 60 days
     prior, effective October 1 following adoption.
   - § 40-23-40(c): "may subsequently increase the rate on food not to exceed the rate in effect in the county or municipality on June 15, 2023".
2. ALDOR Sales Tax & ONE SPOT pages:
   - https://www.revenue.alabama.gov/tax-types/sales-tax/ (fetched 2026-12-04, SHA256 ebf1c3db9f76169b2e07ed2e8df084ee101f87d42d4b482e2d9a9a9473410b57):
     "Sections 40-23-1 through 40-23-39, Code of Ala. 1975. 4% of gross proceeds of sale of tangible personal property. 2% of gross
     proceeds of sale of food, as defined in 7 U.S.C. § 2011... In addition to the above, counties and municipalities may levy local
     sales taxes ranging in rate between .10% to 5%."
   - https://www.revenue.alabama.gov/sales-use/one-spot/ (fetched 2026-12-04, SHA256 e3cef1e5ad7dec84037f3b7d66cb3b723e5790f0ad55e83a20852ee6684b60fe):
     "Act 2012-279 required the Alabama Department of Revenue to develop and make available to taxpayers an electronic single-point
     of filing for state, county and/or municipal sales, use, and rental taxes" (state-administered and non-state-administered local taxes).
3. ALDOR Property Tax Assessment & Homestead Exemptions pages (Ala. Code §§ 40-8-1, 40-9-19 to 40-9-21; Act 2013-295):
   - https://www.revenue.alabama.gov/property-tax/property-tax-assessment/ (fetched 2026-12-04, SHA256 9ceaab71f6e726dc7a31c38819a8cffd0f0f3af7b407578d4a1b76c61e0a67ed):
     "Appraised Value x Property Classification = Assessed Value"; Class I (utilities) 30%, Class II (all other) 20%, Class III
     (agricultural, forest, single-family owner-occupied residential, historic) 10%, Class IV (private passenger autos/pickups) 15%;
     "Assessed Value X Millage Rate = Unadjusted Tax Bill" (1 mill = $0.001); "Unadjusted Tax Bill - Exemptions = Adjusted Tax Bill".
   - https://www.revenue.alabama.gov/property-tax/homestead-exemptions/ (fetched 2026-12-04, SHA256 7a3896984cfc6307940d4b0817b57b08cab77fab39021abab32e6f092d735db3):
     Homestead <= 160 acres single-family owner-occupied dwelling: H-1 ($4,000 state, $2,000 county assessed value; local option up to $4,000),
     H-2 (age 65+ AL AGI < $12,000 or blind: exempt state, up to $5,000 county, no county school tax), H-3 (age 65+ federal combined taxable
     income <= $12,000 or permanently & totally disabled: exempt all ad valorem taxes), H-4 (age 65+ AL AGI > $12,000: exempt state, regular
     $2,000 / local option up to $4,000 county).

Conditions check:
- All rules guarded strictly to tax year 2026 (`g.year == 2026`) and triggered only when their dedicated input object is supplied
  (`alLocalSalesUse`, `alLocalFoodSales`, `alPropertyTax`), so existing rows without those keys are completely unchanged.
- Local rates and millage rates vary by county/municipality and are taken as explicit input flags (not hardcoded).
- Property lien date (Oct 1) and ordinance adoption timing (>=60 days before Oct 1) are outside single-year valuation unless flagged.
-/

def alLocalSalesCharges (g : CanonGlobal) : List Charge :=
  if g.year != 2026 then [] else
  match input g TaxKernel.K.«alLocalSalesUse» with
  | none => []
  | some o =>
    let price :=
      if TaxKernel.K.«price».has o then pos (TaxKernel.K.«price».int o)
      else if TaxKernel.K.«grossSales».has o then pos (TaxKernel.K.«grossSales».int o)
      else pos (TaxKernel.K.«taxableSales».int o)
    if price <= 0 then [] else
    let countyBp := pos (TaxKernel.K.«countyRateBp».int o)
    let muniBp := pos (TaxKernel.K.«municipalRateBp».int o)
    let localBp := if countyBp + muniBp > 0 then countyBp + muniBp else pos (TaxKernel.K.«localRateBp».int o)
    let includeState := if TaxKernel.K.«includeStateTax».has o then TaxKernel.K.«includeStateTax».bool o else true
    let isUse := TaxKernel.K.«isUseTax».bool o
    let kindLbl := if isUse then "use" else "sales"
    let stCh :=
      if includeState then
        [charge .salesTax (s!"Alabama state general {kindLbl} tax (4%)") price id
          (fun b => divR .halfUp (b * 400) 10000)
          (level := .state)
          (statute := "Ala. Code §§ 40-23-2(1), 40-23-61(a) (4% general state rate, 2026)")]
      else []
    let locCh :=
      if localBp > 0 then
        [charge .salesTax (s!"Alabama local county/municipal general {kindLbl} tax (ONE SPOT)") price id
          (fun b => divR .halfUp (b * localBp) 10000)
          (level := .local)
          (statute := s!"Ala. Code §§ 40-23-2, 40-23-61; Act 2012-279 ONE SPOT (local {localBp} bp, 2026)")]
      else []
    stCh ++ locCh

def alLocalFoodEffBp (o : Json) : Int :=
  let cap := pos (TaxKernel.K.«june2023LocalRateBp».int o)
  let desired :=
    if TaxKernel.K.«localFoodRateBp».has o then pos (TaxKernel.K.«localFoodRateBp».int o)
    else if TaxKernel.K.«reductionBp».has o then pos (cap - pos (TaxKernel.K.«reductionBp».int o))
    else cap
  if cap > 0 then min desired cap else desired

def alLocalFoodCharges (g : CanonGlobal) : List Charge :=
  if g.year != 2026 then [] else
  match input g TaxKernel.K.«alLocalFoodSales» with
  | none => []
  | some o =>
    let sales := if TaxKernel.K.«foodSales».has o then pos (TaxKernel.K.«foodSales».int o) else pos (TaxKernel.K.«price».int o)
    if sales <= 0 then [] else
    let effLocalBp := alLocalFoodEffBp o
    let includeState := if TaxKernel.K.«includeStateFoodTax».has o then TaxKernel.K.«includeStateFoodTax».bool o else true
    let isUse := TaxKernel.K.«isUseTax».bool o
    let kindLbl := if isUse then "use" else "sales"
    let stCh :=
      if includeState then
        [charge .salesTax (s!"Alabama state food {kindLbl} tax (2%)") sales id
          (fun b => divR .halfUp (b * 200) 10000)
          (level := .state)
          (statute := "Ala. Code §§ 40-23-2(7), 40-23-61(f) as amended by 2025 HB 386 (2% state food rate, 2026)")]
      else []
    let locCh :=
      if effLocalBp > 0 then
        [charge .salesTax (s!"Alabama local food {kindLbl} tax (capped at June 15, 2023 rate)") sales id
          (fun b => divR .halfUp (b * effLocalBp) 10000)
          (level := .local)
          (statute := s!"Ala. Code § 40-23-40 as amended by 2025 HB 386 eff. June 1, 2025 (local food {effLocalBp} bp, 2026)")]
      else []
    stCh ++ locCh

def alAssessPct (cls : Int) : Int :=
  match cls with
  | 1 => 30
  | 2 => 20
  | 3 => 10
  | 4 => 15
  | _ => 0

def alPropertyCalc (o : Json) : Int × Int × Int :=
  let appraised := pos (TaxKernel.K.«appraisedValue».int o)
  let cls := if TaxKernel.K.«propertyClass».has o then TaxKernel.K.«propertyClass».int o else 3
  let pct := alAssessPct cls
  let assessed := divR .halfUp (appraised * pct) 100
  let stMills := pos (TaxKernel.K.«stateMillsHundredths».int o)
  let ctyMills := pos (TaxKernel.K.«countyMillsHundredths».int o)
  let schMills := pos (TaxKernel.K.«countySchoolMillsHundredths».int o)
  let munMills := pos (TaxKernel.K.«municipalMillsHundredths».int o)
  let acresOk := !TaxKernel.K.«acres».has o || TaxKernel.K.«acres».int o <= 160
  let hType := if cls == 3 && acresOk then (strField o TaxKernel.K.«homesteadType».name).toUpper else "NONE"
  let cLim :=
    if TaxKernel.K.«countyHomesteadLimit».has o then min 4000 (pos (TaxKernel.K.«countyHomesteadLimit».int o)) else 2000
  let (stBase, ctyBase, schBase, munBase) :=
    match hType with
    | "H3" | "H-3" => (0, 0, 0, 0)
    | "H2" | "H-2" => (0, pos (assessed - 5000), 0, assessed)
    | "H4" | "H-4" => (0, pos (assessed - cLim), assessed, assessed)
    | "H1" | "H-1" => (pos (assessed - 4000), pos (assessed - cLim), assessed, assessed)
    | _ => (assessed, assessed, assessed, assessed)
  let stTax := divR .halfUp (stBase * stMills) 100000
  let locTax := divR .halfUp (ctyBase * ctyMills + schBase * schMills + munBase * munMills) 100000
  (assessed, stTax, locTax)

def alPropertyCharges (g : CanonGlobal) : List Charge :=
  if g.year != 2026 then [] else
  match input g TaxKernel.K.«alPropertyTax» with
  | none => []
  | some o =>
    let appraised := pos (TaxKernel.K.«appraisedValue».int o)
    if appraised <= 0 then [] else
    let (assessed, stTax, locTax) := alPropertyCalc o
    let stCh :=
      if pos (TaxKernel.K.«stateMillsHundredths».int o) > 0 then
        [charge .propertyRecurrent "Alabama state ad valorem property tax" assessed id (fun _ => stTax)
          (level := .state)
          (statute := "Ala. Code §§ 40-8-1, 40-9-19 to 40-9-21 (assessment ratios & homestead exemptions, 2026)")]
      else []
    let locCh :=
      if pos (TaxKernel.K.«countyMillsHundredths».int o) + pos (TaxKernel.K.«countySchoolMillsHundredths».int o) + pos (TaxKernel.K.«municipalMillsHundredths».int o) > 0 then
        [charge .propertyRecurrent "Alabama local ad valorem property tax" assessed id (fun _ => locTax)
          (level := .local)
          (statute := "Ala. Code §§ 40-8-1, 40-9-19 to 40-9-21 (county/municipal/school millage & homestead, 2026)")]
      else []
    stCh ++ locCh

-- Hand-checked 2026 guards
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard alLocalFoodEffBp (Json.mkObj [("june2023LocalRateBp", toJson (400 : Int)), ("reductionBp", toJson (200 : Int))]) == 200
#guard alLocalFoodEffBp (Json.mkObj [("june2023LocalRateBp", toJson (300 : Int)), ("localFoodRateBp", toJson (450 : Int))]) == 300
#guard alPropertyCalc (Json.mkObj [("appraisedValue", toJson (200000 : Int)), ("propertyClass", toJson (3 : Int)), ("homesteadType", toJson "H1"), ("stateMillsHundredths", toJson (650 : Int)), ("countyMillsHundredths", toJson (2000 : Int)), ("countySchoolMillsHundredths", toJson (1000 : Int)), ("municipalMillsHundredths", toJson (1500 : Int))]) == (20000, 104, 860)
#guard alPropertyCalc (Json.mkObj [("appraisedValue", toJson (300000 : Int)), ("propertyClass", toJson (2 : Int)), ("stateMillsHundredths", toJson (650 : Int)), ("countyMillsHundredths", toJson (2500 : Int))]) == (60000, 390, 1500)
#guard alPropertyCalc (Json.mkObj [("appraisedValue", toJson (200000 : Int)), ("propertyClass", toJson (3 : Int)), ("homesteadType", toJson "H3"), ("stateMillsHundredths", toJson (650 : Int)), ("countyMillsHundredths", toJson (2000 : Int))]) == (20000, 0, 0)

def family : Family :=
  { name := "AL local sales/use, local food sales/use, and ad valorem property tax (2026)",
    covers := [],
    run := fun _ g _ => alLocalSalesCharges g ++ alLocalFoodCharges g ++ alPropertyCharges g }

end AlLocalProp


namespace VtLandGains

/-- Vermont Land Gains Tax (32 V.S.A. Ch. 236, §§ 10001-10003; as amended by H.541 of 2019,
effective Jan. 1, 2020, in force for tax year 2026).
Official Vermont Department of Taxes sources fetched 2026-12-04:
- Form LGT-178 Instructions (https://tax.vermont.gov/instructions/form-LGT-178,
  sha256 f1778e9fc741b025a795a36748b8e5e3805372e7345672e05bd6b02545d44f39):
  Line I2: "Divide Line I1 by Line H4 and round to the next highest whole number."
  Line I4 Table: Gain, as a Percentage of Basis (0%-99% / 100%-199% / 200% or More):
    Less than 4 months:              60% / 70%   / 80%
    4 months, but less than 8 months: 35% / 52.5% / 70%
    8 months, but less than 1 year:  30% / 45%   / 60%
    1 year, but less than 2 years:   25% / 37.5% / 50%
    2 years, but less than 3 years:  20% / 30%   / 40%
    3 years, but less than 4 years:  15% / 22.5% / 30%
    4 years, but less than 5 years:  10% / 15%   / 20%
    5 years, but less than 6 years:   5% /  7.5% / 10%
  Line I5: "Multiply Line I3 by Line I4 to calculate the Land Gains Tax Due for this transfer."
- Form LGT-178 (https://tax.vermont.gov/sites/tax/files/documents/LGT-178.pdf,
  sha256 a93c4c39eeef1190aa0de0557bf4a51f49a89a03b1df246519ba907e3671f5f1):
  "NOTE: H.541 of the 2019 Legislative Session changed the definition of 'land' subject to the Land
  Gains Tax to encompass only Vermont land that has been purchased and subdivided by the transferor
  within six years prior to the sale or exchange of the land, or timber or rights to timber when
  sold within six years of their purchase, provided the underlying land is also sold within six
  years."
- Pub. GB-1294 (Rev. Aug. 2024, https://tax.vermont.gov/sites/tax/files/documents/GB-1294.pdf,
  sha256 4eabd64f4aed73245b0198df81ea8da6d74bf9a4ae02d1ab13e719b8a14a91b1):
  "A Land Gains Tax return is not required if the land being sold has not been subdivided even if
  owned fewer than six years."

Conditions:
- Holding period < 6 years (72 months): modelled (`holdingMonths` or `holdingYears * 12`).
- Purchased & subdivided by transferor (or timber with underlying land sold within 6 years):
  input flags (`subdivided`, default true inside explicit `vtLandGains` object; `timberWithUnderlyingLand`).
- Exemptions (E1 codes 01-08: principal residence up to 10/25 acres, builder, agricultural,
  affordable housing, other): input flags (`exempt`, `totalAcres`, `exemptAcres`, `affordableHousingHalf`).
- Building/land gain allocation (Schedule LGT-179 Section A): input flag (`landShareBp`, default 10000).
- Foreclosure basis (Schedule LGT-181) and buyer 10% withholding (Form LGT-177): not modelled separately.
Guarded strictly to tax year 2026 and explicit `vtLandGains` input key. -/

def vtLandGainsRateBp (holdingMonths : Int) (gainPct : Int) : Int :=
  if holdingMonths < 0 || holdingMonths >= 72 then 0
  else
    let col : Int :=
      if gainPct >= 200 then 2
      else if gainPct >= 100 then 1
      else 0
    if holdingMonths < 4 then
      if col == 0 then 6000 else if col == 1 then 7000 else 8000
    else if holdingMonths < 8 then
      if col == 0 then 3500 else if col == 1 then 5250 else 7000
    else if holdingMonths < 12 then
      if col == 0 then 3000 else if col == 1 then 4500 else 6000
    else if holdingMonths < 24 then
      if col == 0 then 2500 else if col == 1 then 3750 else 5000
    else if holdingMonths < 36 then
      if col == 0 then 2000 else if col == 1 then 3000 else 4000
    else if holdingMonths < 48 then
      if col == 0 then 1500 else if col == 1 then 2250 else 3000
    else if holdingMonths < 60 then
      if col == 0 then 1000 else if col == 1 then 1500 else 2000
    else
      if col == 0 then 500 else if col == 1 then 750 else 1000

def vtLandGainsCalc (salePrice sellingExpenses basis gainOv : Int)
    (holdingMonths : Int) (subdivided timberWithLand exempt affordableHalf : Bool)
    (landShareBp totalAcres exemptAcres : Int) : Int × Int × Int :=
  if holdingMonths < 0 || holdingMonths >= 72 then (0, 0, 0)
  else if !subdivided && !timberWithLand then (0, 0, 0)
  else
    let totalGain :=
      if gainOv > 0 then gainOv
      else pos (salePrice - pos sellingExpenses - pos basis)
    if totalGain <= 0 then (0, 0, 0)
    else
      -- Line I2: "Divide Line I1 by Line H4 and round to the next highest whole number."
      let gainPct : Int :=
        if basis <= 0 then 200
        else (totalGain * 100 + basis - 1) / basis
      let landGain :=
        if landShareBp <= 0 then 0
        else if landShareBp >= 10000 then totalGain
        else divR .halfUp (totalGain * landShareBp) 10000
      let taxableGain :=
        if exempt then 0
        else if totalAcres > 0 && exemptAcres > 0 then
          if exemptAcres >= totalAcres then 0
          else divR .halfUp (landGain * (totalAcres - exemptAcres)) totalAcres
        else landGain
      let rateBp := vtLandGainsRateBp holdingMonths gainPct
      let rawTax := bpOf taxableGain rateBp
      let finalTax := if affordableHalf then divR .halfUp rawTax 2 else rawTax
      (taxableGain, rateBp, finalTax)

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard vtLandGainsRateBp 2 250 == 8000
#guard vtLandGainsRateBp 3 99 == 6000
#guard vtLandGainsRateBp 4 100 == 5250
#guard vtLandGainsRateBp 8 150 == 4500
#guard vtLandGainsRateBp 12 200 == 5000
#guard vtLandGainsRateBp 35 50 == 2000
#guard vtLandGainsRateBp 48 199 == 1500
#guard vtLandGainsRateBp 66 120 == 750
#guard vtLandGainsRateBp 72 250 == 0
#guard (vtLandGainsCalc 350000 0 100000 0 2 true false false false 10000 0 0) == (250000, 8000, 200000)
#guard (vtLandGainsCalc 250000 0 100000 0 6 true false false false 10000 0 0) == (150000, 5250, 78750)
#guard (vtLandGainsCalc 360000 10000 200000 0 18 true false false false 10000 0 0) == (150000, 2500, 37500)

def r_vt_16d903e2 (g : CanonGlobal) : List Charge :=
  if g.year != 2026 then [] else
  match input g TaxKernel.K.«vtLandGains» with
  | none => []
  | some o =>
    let st := strField o TaxKernel.K.«state».name
    if st != "" && st != "VT" then [] else
    let salePrice := pos (TaxKernel.K.«salePrice».int o)
    let sellingExpenses := pos (TaxKernel.K.«sellingExpenses».int o)
    let basis := pos (TaxKernel.K.«basis@amount».int o)
    let gainOv := pos (TaxKernel.K.«gain».int o)
    let holdingMonths :=
      if TaxKernel.K.«holdingMonths».has o then TaxKernel.K.«holdingMonths».int o
      else if TaxKernel.K.«holdingYears».has o then TaxKernel.K.«holdingYears».int o * 12
      else 0
    let subdivided := if TaxKernel.K.«subdivided».has o then TaxKernel.K.«subdivided».bool o else true
    let timberWithLand := TaxKernel.K.«timberWithUnderlyingLand».bool o
    let exempt := TaxKernel.K.«exempt».bool o
    let affordableHalf := TaxKernel.K.«affordableHousingHalf».bool o
    let landShareBp := if TaxKernel.K.«landShareBp».has o then TaxKernel.K.«landShareBp».int o else 10000
    let totalAcres := pos (TaxKernel.K.«totalAcres».int o)
    let exemptAcres := pos (TaxKernel.K.«exemptAcres».int o)
    let (taxableGain, rateBp, tax) :=
      vtLandGainsCalc salePrice sellingExpenses basis gainOv holdingMonths
        subdivided timberWithLand exempt affordableHalf landShareBp totalAcres exemptAcres
    if tax <= 0 then [] else
    [charge .transactions "Vermont Land Gains Tax" taxableGain id (fun _ => tax)
       (level := .state)
       (statute := s!"32 V.S.A. Ch. 236 (§§ 10001-10003; H.541 of 2019): months={holdingMonths}, rateBp={rateBp}; 2026")]

def family : Family :=
  { name := "VT Land Gains Tax (2026)",
    covers := [],
    run := fun _ g _ => r_vt_16d903e2 g }

end VtLandGains

namespace IlRules

private def strField (o : Json) (k : String) : String :=
  match o.getObjVal? k with
  | .ok (.str s) => s
  | _ => ""

private def ilSlice (x lo hi : Int) : Int := max 0 (min x hi - lo)

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- L057 (reviewer D16 2026-12-12): reading the household / company state with the declared key's typed reader is the
former read by its name text (`strField o "usState"`), for every record. -/
theorem usStateRead_eq (o : Json) : TaxKernel.K.«usState».str o = strField o TaxKernel.K.«usState».name := rfl

/-!
### Illinois Estate Tax (35 ILCS 405/2(b), 405/2(b-1), 405/3(b)-(c))
Rows: USC-IL-a3174d8b, USC-IL-4d40fc66, USC-IL-7353e6a1, USC-IL-fb2fc9b6.
Official sources:
- 35 ILCS 405/2(b), (b-1) (ilga.gov via an archived copy): "full credit calculable under Section 2011 or
  Section 2604 of the Internal Revenue Code as the credit would have been computed and allowed under the Internal
  Revenue Code as in effect on December 31, 2001 ... recognizing the exclusion amount of only ... (iii) $4,000,000
  for persons dying on or after January 1, 2013, and with reduction to the adjusted taxable estate for any qualified
  terminable interest property election as defined in subsection (b-1)".
- 35 ILCS 405/3(c): nonresident/out-of-state situs apportionment = credit * (ilSitusGross / totalGross).
- Official IL Attorney General Estate Tax Calculator (CalcHtm.js, illinoisattorneygeneral.gov, fetched 2026-12-04):
  interrelated IRC § 2011(b) 20-bracket table (0.8%-16%) with $60,000 adjustment and 40% interrelated federal cliff
  cap where (fedt - T - 4,000,000) * 40% < T => T = 2 * (fedt - 4,000,000) / 7.
  Fixed $4,000,000 exclusion per decedent with no federal DSUE portability.
-/

private def ilEstateBrackets : List (Int × Int × Int × Int) :=
  [ (0,        40000,    0,       0),
    (40000,    90000,    0,       80),
    (90000,    140000,   400,     160),
    (140000,   240000,   1200,    240),
    (240000,   440000,   3600,    320),
    (440000,   640000,   10000,   400),
    (640000,   840000,   18000,   480),
    (840000,   1040000,  27600,   560),
    (1040000,  1540000,  38800,   640),
    (1540000,  2040000,  70800,   720),
    (2040000,  2540000,  106800,  800),
    (2540000,  3040000,  146800,  880),
    (3040000,  3540000,  190800,  960),
    (3540000,  4040000,  238800,  1040),
    (4040000,  5040000,  290800,  1120),
    (5040000,  6040000,  402800,  1200),
    (6040000,  7040000,  522800,  1280),
    (7040000,  8040000,  650800,  1360),
    (8040000,  9040000,  786800,  1440),
    (9040000,  10040000, 930800,  1520),
    (10040000, 0,        1082800, 1600) ]

private def solveIl2011 (ilt : Int) : Int × Int :=
  let rec go : List (Int × Int × Int × Int) → Int × Int
    | [] => (0, 1)
    | (e, hi, c, r) :: rest =>
      let num := 10000 * c + r * (ilt - 60000 - e)
      let den := 10000 + r
      let zNum := (ilt - 60000) * den - num
      let loOk := zNum >= e * den
      let hiOk := hi == 0 || zNum < hi * den
      if loOk && hiOk then (max 0 num, den) else go rest
  go ilEstateBrackets

private def ilEstateTaxCalc (ilt fedt : Int) : Int :=
  if fedt <= 4000000 || ilt <= 0 then 0
  else
    let (tNum, tDen) := solveIl2011 ilt
    -- Cliff cap: (fedt - T - 4,000,000) * 40% < T  <=>  40 * (fedt - 4,000,000) * tDen < 140 * tNum
    if 40 * (fedt - 4000000) * tDen < 140 * tNum then
      divR .halfUp (2 * (fedt - 4000000)) 7
    else
      divR .halfUp tNum tDen

def r_il_estate (g : CanonGlobal) : List Charge :=
  if g.year != 2026 then [] else
  match input g TaxKernel.K.«ilEstateTax» with
  | none => []
  | some o =>
    let rawTte :=
      if TaxKernel.K.«tentativeTaxableEstate».has o then pos (TaxKernel.K.«tentativeTaxableEstate».int o)
      else
        pos (TaxKernel.K.«grossEstate».int o
             - pos (TaxKernel.K.«deductions».int o)
             - pos (TaxKernel.K.«maritalDeduction».int o)
             - pos (TaxKernel.K.«charitableDeduction».int o))
    -- 35 ILCS 405/2(b-1): IL-only QTIP deduction (IRC § 2056(b)(7)) and surviving spouse inclusion (IRC § 2044)
    let qtipDed := pos (TaxKernel.K.«ilQtipElection».int o)
    let qtipInc := pos (TaxKernel.K.«ilQtipInclusion2044».int o)
    let ilt := pos (rawTte - qtipDed + qtipInc)
    let adjGifts := pos (TaxKernel.K.«adjustedTaxableGifts».int o)
    let fedt := ilt + adjGifts
    -- 35 ILCS 405/2(b): fixed $4,000,000 exclusion per decedent; federalDsue (portability) is not recognized
    let baseTax := ilEstateTaxCalc ilt fedt
    let ilSitus := pos (TaxKernel.K.«ilSitusGross».int o)
    let totGross := pos (TaxKernel.K.«totalGross».int o)
    let finalTax :=
      if ilSitus > 0 && totGross > 0 && ilSitus < totGross then
        divR .halfUp (baseTax * ilSitus) totGross
      else baseTax
    [charge .estate "Illinois estate tax" ilt id (fun _ => finalTax)
       (level := .state)
       (statute := s!"35 ILCS 405/2(b), 405/2(b-1), 405/3(b)-(c); {g.year}")]

/-!
### Illinois Utility Excise Taxes (35 ILCS 640/2-4, 615/2, 173/5-10)
Row: USC-IL-f3bb35ec.
Official sources (ilga.gov via an archived copy):
- 35 ILCS 640/2-4(a) Electricity Excise Tax: 10 monthly kWh tiers from 0.330 cents/kWh (first 2,000 kWh) down to
  0.202 cents/kWh (over 20,000,000 kWh); "in lieu of the foregoing rates, the tax is imposed on a self-assessing
  purchaser at the rate of 5.1% of the self-assessing purchaser's purchase price".
- 35 ILCS 615/2 Gas Revenue Tax: lesser of 2.4 cents per therm or 5% of gross receipts per billing period.
- 35 ILCS 173/5-10 Gas Use Tax: self-assessing purchaser lesser of 2.4 cents/therm or 5% of purchase price;
  alternate rate via delivering supplier 2.4 cents/therm.
-/

private def ilElecMicroUsd (kwh : Int) : Int :=
  ilSlice kwh 0 2000 * 3300
  + ilSlice kwh 2000 50000 * 3190
  + ilSlice kwh 50000 100000 * 3030
  + ilSlice kwh 100000 500000 * 2970
  + ilSlice kwh 500000 1000000 * 2860
  + ilSlice kwh 1000000 3000000 * 2700
  + ilSlice kwh 3000000 5000000 * 2540
  + ilSlice kwh 5000000 10000000 * 2330
  + ilSlice kwh 10000000 20000000 * 2070
  + pos (kwh - 20000000) * 2020

def r_il_utility (g : CanonGlobal) : List Charge :=
  if g.year != 2026 then [] else
  match input g TaxKernel.K.«ilUtilityExcise» with
  | none => []
  | some o =>
    let months := let m := TaxKernel.K.«months».int o; if m > 0 then m else 1
    let elecKwh := pos (TaxKernel.K.«electricityKwh».int o)
    let elecPrice := pos (TaxKernel.K.«electricityPurchasePrice».int o)
    let elecSelf := TaxKernel.K.«selfAssessingElectricity».bool o
    let elecCharges :=
      if elecSelf && elecPrice > 0 then
        let tax := bpOf (elecPrice * months) 510
        [charge .excise "Illinois electricity excise tax" (elecPrice * months) id (fun _ => tax)
           (level := .state) (statute := s!"35 ILCS 640/2-4(a) (self-assessing 5.1%); {g.year}")]
      else if elecKwh > 0 then
        let tax := divR .halfUp (ilElecMicroUsd elecKwh * months) 1000000
        [charge .excise "Illinois electricity excise tax" (elecKwh * months) id (fun _ => tax)
           (level := .state) (statute := s!"35 ILCS 640/2-4(a) (10-tier kWh schedule); {g.year}")]
      else []
    let grTherms := pos (TaxKernel.K.«gasRevenueTherms».int o)
    let grReceipts := pos (TaxKernel.K.«gasRevenueGrossReceipts».int o)
    let grExempt := TaxKernel.K.«subjectToGasUseTax».bool o
    let grCharges :=
      if grTherms > 0 || grReceipts > 0 then
        let tax :=
          if grExempt then 0
          else
            let byTherm := divR .halfUp (grTherms * 24) 1000
            let byPct := bpOf grReceipts 500
            if grTherms > 0 && grReceipts > 0 then min byTherm byPct
            else if grTherms > 0 then byTherm
            else byPct
        [charge .excise "Illinois gas revenue tax" (max grReceipts grTherms) id (fun _ => tax)
           (level := .state) (statute := s!"35 ILCS 615/2 (lesser of 2.4c/therm or 5% gross receipts); {g.year}")]
      else []
    let guTherms := pos (TaxKernel.K.«gasUseTherms».int o)
    let guPrice := pos (TaxKernel.K.«gasUsePurchasePrice».int o)
    let guAlt := TaxKernel.K.«alternateRate».bool o
    let guExempt := TaxKernel.K.«dceoCertified».bool o
    let guCharges :=
      if guTherms > 0 || guPrice > 0 then
        let tax :=
          if guExempt then 0
          else
            let byTherm := divR .halfUp (guTherms * 24) 1000
            let byPct := bpOf guPrice 500
            if guAlt || guPrice <= 0 then byTherm
            else if guTherms > 0 then min byTherm byPct
            else byPct
        [charge .excise "Illinois gas use tax" (max guPrice guTherms) id (fun _ => tax)
           (level := .state) (statute := s!"35 ILCS 173/5-10 (2.4c/therm or lesser of 2.4c/therm & 5%); {g.year}")]
      else []
    elecCharges ++ grCharges ++ guCharges

/-!
### Illinois ROT Sourcing & Equipment Exemptions (35 ILCS 120/2-12, 120/2-10, 120/2-5(2), (14))
Rows: USC-IL-a809b16b (origin vs destination sourcing), USC-IL-5673d3ab (manufacturing & farm machinery exemptions).
Official sources (ilga.gov via an archived copy):
- 35 ILCS 120/2-12 (P.A. 103-592 & P.A. 103-983 eff. Jan 1, 2025): Illinois retailers selling from an IL location use
  origin-based local sourcing; remote retailers (§ 2-12(6)), marketplace facilitators (§ 2-12(7)), and eff. Jan 1, 2025
  retailers fulfilling from outside IL (§ 2-12(8)) use destination-based local sourcing. State ROT is 6.25% (35 ILCS 120/2-10).
- 35 ILCS 120/2-5(14): 100% ROT exemption for machinery and equipment used primarily in manufacturing or assembling
  tangible personal property.
- 35 ILCS 120/2-5(2): 100% ROT exemption for farm machinery and equipment used primarily in production agriculture.
-/

def r_il_sourcing (g : CanonGlobal) : List Charge :=
  if g.year != 2026 then [] else
  match input g TaxKernel.K.«ilSalesSourcing» with
  | none => []
  | some o =>
    let sales := pos (TaxKernel.K.«grossReceipts».int o)
    if sales <= 0 then [] else
    let st := strField o TaxKernel.K.«sellerType».name
    let isDest :=
      TaxKernel.K.«destinationSourced».bool o
      || st == "remoteRetailer"
      || st == "marketplaceFacilitator"
      || st == "outOfStateFulfillment"
    let localBp :=
      if isDest then pos (TaxKernel.K.«destinationLocalRateBp».int o)
      else pos (TaxKernel.K.«originLocalRateBp».int o)
    let stateTax := bpOf sales 625
    let localTax := bpOf sales localBp
    [charge .salesTax "Illinois retailers occupation tax (state)" sales id (fun _ => stateTax)
       (level := .state) (statute := s!"35 ILCS 120/2-10, 120/2-12; {g.year}"),
     charge .salesTax "Illinois retailers occupation tax (local)" sales id (fun _ => localTax)
       (level := .local) (statute := s!"35 ILCS 120/2-12 (origin vs destination sourcing); {g.year}")]

def r_il_rot_exemption (g : CanonGlobal) : List Charge :=
  if g.year != 2026 then [] else
  match input g TaxKernel.K.«ilRotExemption» with
  | none => []
  | some o =>
    let price := pos (TaxKernel.K.«purchasePrice».int o)
    if price <= 0 then [] else
    let exemptMfg := TaxKernel.K.«manufacturingMachinery».bool o
    let exemptFarm := TaxKernel.K.«farmMachinery».bool o
    let localBp := pos (TaxKernel.K.«localRateBp».int o)
    let stateTax := if exemptMfg || exemptFarm then 0 else bpOf price 625
    let localTax := if exemptMfg || exemptFarm then 0 else bpOf price localBp
    let baseCharge :=
      charge .salesTax "Illinois retailers occupation tax (machinery)" price id (fun _ => stateTax)
        (level := .state) (statute := s!"35 ILCS 120/2-5(2), 120/2-5(14), 120/2-10; {g.year}")
    if localBp > 0 then
      [baseCharge,
       charge .salesTax "Illinois retailers occupation tax (machinery local)" price id (fun _ => localTax)
         (level := .local) (statute := s!"35 ILCS 120/2-5(2), 120/2-5(14); {g.year}")]
    else [baseCharge]

/-!
### Illinois Private-Party Vehicle Use Tax / RUT-50 (625 ILCS 5/3-1001)
Row: USC-IL-fdef469a.
Official source (ilga.gov via an archived copy eff. Jan 1, 2022 P.A. 102-353):
- Exempt transfers (surviving spouse estate gift, govt/charity, etc.): $0.
- Family / estate non-spouse / business reorganization transfer: $15.
- Motorcycle, motor driven cycle, or moped: $25.
- Selling price < $15,000 by years after model year: <=1:$465, 2:$365, 3:$290, 4:$240, 5:$190, 6:$165, 7:$155,
  8:$140, 9:$125, 10:$115, >10:$100.
- Selling price >= $15,000: <$20k:$850, <$25k:$1,100, <$30k:$1,350, <$50k:$1,600, <$100k:$2,600,
  <$1M:$5,100, >=$1M:$10,100.
-/

private def rut50Fee (price age : Int) (exempt family moto : Bool) : Int :=
  if exempt then 0
  else if family then 15
  else if moto then 25
  else if price < 15000 then
    if age <= 1 then 465
    else if age == 2 then 365
    else if age == 3 then 290
    else if age == 4 then 240
    else if age == 5 then 190
    else if age == 6 then 165
    else if age == 7 then 155
    else if age == 8 then 140
    else if age == 9 then 125
    else if age == 10 then 115
    else 100
  else if price < 20000 then 850
  else if price < 25000 then 1100
  else if price < 30000 then 1350
  else if price < 50000 then 1600
  else if price < 100000 then 2600
  else if price < 1000000 then 5100
  else 10100

def r_il_rut50 (g : CanonGlobal) : List Charge :=
  if g.year != 2026 then [] else
  match input g TaxKernel.K.«ilPrivateVehicleUseTax» with
  | none => []
  | some o =>
    let price := pos (TaxKernel.K.«sellingPrice».int o)
    let age :=
      if TaxKernel.K.«yearsAfterModelYear».has o then pos (TaxKernel.K.«yearsAfterModelYear».int o)
      else pos (TaxKernel.K.«vehicleAge».int o)
    let exempt := TaxKernel.K.«exempt».bool o
    let family := TaxKernel.K.«familyTransfer».bool o || TaxKernel.K.«specialTransfer».bool o
    let moto := TaxKernel.K.«motorcycle».bool o
    let fee := rut50Fee price age exempt family moto
    [charge .excise "Illinois private party vehicle use tax (RUT-50)" price id (fun _ => fee)
       (level := .state) (statute := s!"625 ILCS 5/3-1001 (P.A. 102-353); {g.year}")]

/-!
### Illinois 2026 Trust & Estate PIT + PPRT, Employer Withholding, and Employer UI Rules
- USC-IL-811ab599 | 35 ILCS 5/201(b)(5.4), (c), (d), 5/204(b) (ilga.gov held/an archived copy):
  - Trust & estate PIT: "an amount equal to 4.95% of the taxpayer's net income for the taxable year."
  - Trust PPRT: 1.5% of net income on every trust (estates exempt from PPRT under 5/201(c)).
  - Basic exemption under 5/204(b): $1,000 when computing from baseIncome; taxableIncome is net income.
- USC-IL-506c3a77 | 35 ILCS 5/701, 5/702, 5/704A; 2026 Booklet IL-700-T (R-12/25, eff. Jan 1, 2026):
  - Automated Payroll Formula: 4.95% * (Wages - ((Line 1 allowances * $2,925) + (Line 2 allowances * $1,000)) / payPeriods)
    + additional withholding.
- USC-IL-deaf97bd, USC-IL-3fd2c865, USC-IL-fa028409 | 820 ILCS 405/205(B)(3),(4),(6),(7), 211.2, 211.4(A)(1), 211.5,
  235(I)(A), 1500, 1506.1(E),(G), 1506.3(A); IDES Form EA-50 (11/2025, 2026 rates):
  - 2026 Wage Limitation: $14,250 per worker.
  - 2026 State Experience Factor: 102%; Fund Building Rate: 0.550%.
  - 2026 experience-rated min: 0.750%, max: 7.050%, new-employer entry: 3.350%.
  - Small-employer cap (820 ILCS 405/1506.1(G)): total quarterly wages < $50,000 and rate > 5.400% -> 5.400% (+ Sec. 1507.1(C) penalty).
  - Coverage thresholds: general ($1,500/qtr or 1+ worker 20+ wks), domestic ($1,000/qtr), agricultural ($20,000/qtr or 10+ workers 20+ wks),
    nonprofit (4+ workers 20+ wks).
-/

private def ilRecObj (g : CanonGlobal) : Json :=
  let h := g.household.raw
  if TaxKernel.K.«usState».str h != "" then h
  else
    let c := g.raw.getObjValD TaxKernel.K.«company».name
    if TaxKernel.K.«usState».str c != "" then c else g.raw

def r_il_fiduciary (g : CanonGlobal) : List Charge :=
  if g.year != 2026 then [] else
  let src := match input g TaxKernel.K.«ilFiduciary» with | some o => o | none => ilRecObj g
  let st := TaxKernel.K.«usState».str src
  let isIl := st == "IL" || (input g TaxKernel.K.«ilFiduciary»).isSome
  let ent := (strField src TaxKernel.K.«entityType».name).toLower
  if !isIl || (ent != "trust" && ent != "estate") then [] else
  let net :=
    if TaxKernel.K.«taxableIncome».has src || TaxKernel.K.«netIncome».has src then
      pos (TaxKernel.K.«taxableIncome».int src) + pos (TaxKernel.K.«netIncome».int src)
    else if TaxKernel.K.«baseIncome».has src then
      pos (pos (TaxKernel.K.«baseIncome».int src) - 1000)
    else 0
  if net == 0 then [] else
  let pit := divR .down (net * 495) 10000
  let pitCh := charge .pit "Illinois fiduciary income tax" net id (fun _ => pit)
    (level := .state) (statute := s!"35 ILCS 5/201(b)(5.4), 5/204(b): 4.95% {ent} net income tax; 2026")
  if ent == "trust" then
    let pprt := divR .down (net * 150) 10000
    [pitCh, charge .pit "Illinois fiduciary Personal Property Replacement Tax" net id (fun _ => pprt)
      (level := .state) (statute := "35 ILCS 5/201(c), (d): 1.5% trust Personal Property Replacement Tax (estates exempt); 2026")]
  else
    [pitCh]

def r_il_withholding (g : CanonGlobal) : List Charge :=
  if g.year != 2026 then [] else
  let o := ilRecObj g
  let src := match input g TaxKernel.K.«ilWithholding» with | some x => x | none => o
  let isIl := TaxKernel.K.«usState».str src == "IL" || TaxKernel.K.«usState».str o == "IL" || (input g TaxKernel.K.«ilWithholding»).isSome
  let triggered := (input g TaxKernel.K.«ilWithholding»).isSome || TaxKernel.K.«employer».bool o
  let wages := pos (TaxKernel.K.«wages».int src)
  if !isIl || !triggered || wages == 0 then [] else
  let line1 := pos (TaxKernel.K.«allowances».int src) + pos (TaxKernel.K.«line1Allowances».int src)
  let line2 := pos (TaxKernel.K.«line2Allowances».int src)
  let periods := if TaxKernel.K.«payPeriods».has src then max 1 (TaxKernel.K.«payPeriods».int src) else 1
  let addl := pos (TaxKernel.K.«additionalWithholding».int src)
  let annualEx := line1 * 2925 + line2 * 1000
  let num := pos (wages * periods - annualEx) * 495
  let wh := divR .halfUp num (10000 * periods) + addl
  [charge .pit "Illinois employer income tax withholding" wages (fun _ => pos (wages - divR .halfUp annualEx periods))
    (fun _ => wh) (level := .state)
    (statute := s!"35 ILCS 5/701, 5/702, 5/704A; 2026 Booklet IL-700-T (R-12/25): 4.95% withholding, Line 1=$2,925 ({line1}), Line 2=$1,000 ({line2}), periods={periods}; 2026")]

def r_il_ui_employer (g : CanonGlobal) : List Charge :=
  if g.year != 2026 then [] else
  let o := ilRecObj g
  let src := match input g TaxKernel.K.«ilUiEmployer» with | some x => x | none => o
  let isIl := TaxKernel.K.«usState».str src == "IL" || TaxKernel.K.«usState».str o == "IL" || (input g TaxKernel.K.«ilUiEmployer»).isSome
  let triggered := (input g TaxKernel.K.«ilUiEmployer»).isSome
    || TaxKernel.K.«employerType».has src
    || TaxKernel.K.«quarterlyPayroll».has src
    || TaxKernel.K.«quarterlyWages».has src
    || (TaxKernel.K.«employer».bool src && (TaxKernel.K.«payroll».has src || TaxKernel.K.«taxableWages».has src || TaxKernel.K.«uiRateBp».has src || TaxKernel.K.«benefitRatioBp».has src || TaxKernel.K.«rateTier».has src))
  if !isIl || !triggered then [] else
  let empType :=
    let t := (strField src TaxKernel.K.«employerType».name).toLower
    if t == "" then "general" else t
  let qWages := if TaxKernel.K.«quarterlyWages».has src then pos (TaxKernel.K.«quarterlyWages».int src) else pos (TaxKernel.K.«quarterlyPayroll».int src)
  let annPayroll := pos (TaxKernel.K.«payroll».int src)
  let effQWages := if qWages > 0 then qWages else if annPayroll > 0 then annPayroll / 4 else 0
  let employees := pos (TaxKernel.K.«employees».int src)
  let weeks := if TaxKernel.K.«weeks».has src then pos (TaxKernel.K.«weeks».int src) else if employees > 0 then 20 else 0
  let covered :=
    if empType == "domestic" then effQWages >= 1000
    else if empType == "agricultural" || empType == "ag" then effQWages >= 20000 || (employees >= 10 && weeks >= 20)
    else if empType == "nonprofit" || empType == "501c3" then employees >= 4 && weeks >= 20
    else effQWages >= 1500 || (employees >= 1 && weeks >= 20)
  if !covered then
    [charge .payroll "Illinois employer UI contribution" 0 id (fun _ => 0)
      (level := .state)
      (statute := s!"820 ILCS 405/205, 211.2, 211.4, 211.5: {empType} employer below UI coverage threshold (qWages={effQWages}, employees={employees}, weeks={weeks}); 2026")]
  else
    -- Rates in thousandths of 1% (denominator 100,000): min 750 (0.750%), entry 3350 (3.350%), cap 5400 (5.400%), max 7050 (7.050%)
    let rawRate : Int :=
      if TaxKernel.K.«uiRateThousandths».has src then
        min 7050 (max 750 (pos (TaxKernel.K.«uiRateThousandths».int src)))
      else if TaxKernel.K.«uiRateBp».has src then
        min 7050 (max 750 (pos (TaxKernel.K.«uiRateBp».int src) * 10))
      else if TaxKernel.K.«benefitRatioBp».has src then
        -- Benefit ratio (bp) * 102% rounded to nearest 0.1% (100 thousandths) + 0.550% fund building (550), clamped [750, 7050]
        let prodTenths := divR .halfUp (pos (TaxKernel.K.«benefitRatioBp».int src) * 102) 1000
        min 7050 (max 750 (prodTenths * 100 + 550))
      else
        let tier := (strField src TaxKernel.K.«rateTier».name).toLower
        if tier == "min" || tier == "minimum" then 750
        else if tier == "max" || tier == "maximum" then 7050
        else 3350
    let penalty := pos (TaxKernel.K.«penaltyRateBp».int src) * 10
    let smallCap := qWages > 0 && qWages < 50000 && rawRate > 5400
    let effRate := if smallCap then 5400 + penalty else rawRate + penalty
    let baseWages :=
      if TaxKernel.K.«taxableWages».has src then pos (TaxKernel.K.«taxableWages».int src)
      else if qWages > 0 then qWages
      else annPayroll
    let taxable :=
      if TaxKernel.K.«taxableWages».has src then baseWages
      else if employees > 0 then min baseWages (employees * 14250)
      else baseWages
    let due := divR .halfUp (taxable * effRate) 100000
    let capNote := if smallCap then "; small-employer 5.400% cap applied (820 ILCS 405/1506.1(G), qWages < $50,000)" else ""
    [charge .payroll "Illinois employer UI contribution" baseWages (fun _ => taxable) (fun _ => due)
      (level := .state)
      (statute := s!"820 ILCS 405/205, 235(I)(A), 1500, 1506.1(E),(G), 1506.3(A); IDES EA-50 (11/2025): 2026 wage base $14,250, rate {effRate}/1000% (min 0.750%, max 7.050%, fund building 0.550%){capNote}; 2026")]

def family : Family :=
  { name := "IL estate, utility excise, ROT sourcing/exemptions, RUT-50, fiduciary, withholding, and UI rules (2026)",
    covers := [],
    run := fun _ g _ =>
      r_il_estate g ++ r_il_utility g ++ r_il_sourcing g ++ r_il_rot_exemption g ++ r_il_rut50 g
        ++ r_il_fiduciary g ++ r_il_withholding g ++ r_il_ui_employer g }

end IlRules

def families : List Family := [family, MtProperty.family, MtTaxes.family, IlRules.family, VtLandGains.family, AlLocalProp.family]

end UsGlobal.Usb9gTaxes
