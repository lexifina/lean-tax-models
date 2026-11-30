import UsGlobal.Pit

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
def input (g : CanonGlobal) (k : String) : Option Json :=
  if has g.household.raw k then some (g.household.raw.getObjValD k)
  else if has g.raw k then some (g.raw.getObjValD k)
  else
    let c := g.raw.getObjValD "company"
    if has c k then some (c.getObjValD k) else none

/-- `x` times a rate in basis points (100 = 1 %), rounded half up; negative bases count as 0. -/
def bpOf (x r : Int) : Int := divR .halfUp (pos x * r) 10000

/-! ## Rules: assembled by uscov/assemble.py; snippets in rowtasks/usb9g/ -/

-- snippet 1cad1e64
-- USC-NM-1cad1e64 | NMSA 1978 § 7-13A-3(A)-(C)
def r_1cad1e64 (g : CanonGlobal) : List Charge :=
  match input g "nmPetroleumLoadingFee" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"New Mexico petroleum products loading fee" (pos (intField o "loads")) id (fun x => x * 150)
       (level := .state) (statute := s!"NMSA 1978 § 7-13A-3(A)-(C): $150 per 8,000-gallon load; {g.year}")]

-- snippet 25924b60
-- USC-NM-25924b60 | NMSA 1978 § 7-14-4
def r_25924b60 (g : CanonGlobal) : List Charge :=
  match input g "nmMotorVehicleExcise" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let netPrice := pos (pos (intField o "vehiclePrice") - pos (intField o "tradeInValue"))
    [charge .excise s!"New Mexico motor vehicle excise tax" netPrice id (fun x => bpOf x 400)
       (level := .state) (statute := s!"NMSA 1978 § 7-14-4: 4% of purchase price less trade-in; {g.year}")]

-- snippet 30b435f8
-- USC-NM-30b435f8 | NMSA 1978 § 7-12A-3(A)-(E)
def r_30b435f8 (g : CanonGlobal) : List Charge :=
  match input g "nmTobaccoProducts" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let prod := pos (intField o "productValue")
    let cigVal := pos (intField o "cigarValue")
    let cigs := pos (intField o "cigars")
    let cigTaxBp := if cigs > 0 then min (cigVal * 2500) (cigs * 5000) else cigVal * 2500
    let eliq := pos (intField o "eLiquidValue")
    let pods := pos (intField o "closedPods")
    let totalBp := prod * 2500 + cigTaxBp + eliq * 1250 + pods * 5000
    [charge .excise s!"New Mexico tobacco products tax" (prod + cigVal + eliq + pods) id (fun _ => totalBp / 10000)
       (level := .state) (statute := s!"NMSA 1978 § 7-12A-3(A)-(E): 25% tobacco value, cigars capped $0.50, 12.5% e-liquid, $0.50 pod; {g.year}")]

-- snippet 324d7145
-- USC-OR-324d7145 | ORS 320.405; OR DMV Handbook
def r_324d7145 (g : CanonGlobal) : List Charge :=
  match input g "orVehiclePrivilege" with
  | none => []
  | some o =>
    if !yearOk g || intField o "miles" > 7500 || intField o "gvwr" >= 26000 then [] else
    [charge .excise s!"Oregon vehicle privilege tax" (pos (intField o "retailPrice")) id (fun x => bpOf x 50)
       (level := .state) (statute := s!"ORS 320.405: 0.5% vehicle privilege tax; {g.year}")]

-- snippet 486f1c9a
-- USC-OR-486f1c9a | Or. Laws 2025, ch. 474 (HB 2072)
def r_486f1c9a (g : CanonGlobal) : List Charge :=
  match input g "orForestProductsHarvest" with
  | none => []
  | some o =>
    if !yearOk g || g.year < 2026 then [] else
    [charge .excise s!"Oregon forest products harvest tax" (pos (intField o "mbf")) id (fun x => x * 37644 / 10000)
       (level := .state) (statute := s!"Or. Laws 2025, ch. 474 (HB 2072): $3.7644 per MBF; {g.year}")]

-- snippet 4b517c63
-- USC-NM-4b517c63 | NMSA 1978 §§ 7-29-4(A), 7-30-4(A), 7-31-4(A)
def r_4b517c63 (g : CanonGlobal) : List Charge :=
  match input g "nmOilSeverance" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"New Mexico oil and gas severance, conservation, and emergency school tax" (pos (intField o "oilTaxableValue")) id (fun x => bpOf x 709)
       (level := .state) (statute := s!"NMSA 1978 §§ 7-29-4(A) (3.75%), 7-30-4(A) (0.19%), 7-31-4(A) (3.15%); {g.year}")]

-- snippet 56185600
-- USC-NM-56185600 | NMSA 1978 § 7-25-4(A); § 7-25-5(A)
def r_56185600 (g : CanonGlobal) : List Charge :=
  match input g "nmResourcesExcise" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let gen := pos (intField o "generalMineralValue")
    let timber := pos (intField o "timberProcessedValue")
    let potRes := pos (intField o "potashResourceValue")
    let potProc := pos (intField o "potashProcessedValue")
    let moly := pos (intField o "molybdenumValue")
    let num := gen * 750 + timber * 375 + potRes * 500 + potProc * 125 + moly * 125
    [charge .excise s!"New Mexico resources excise tax" (gen + timber + potRes + potProc + moly) id (fun _ => num / 100000)
       (level := .state) (statute := s!"NMSA 1978 §§ 7-25-4(A), 7-25-5(A): 0.75% general minerals; {g.year}")]

-- snippet 59545975
-- USC-OR-59545975 | Or. Laws 2025, ch. 13 (HB 3940)
def r_59545975 (g : CanonGlobal) : List Charge :=
  match input g "orFphtFireSuppression" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Oregon forest products harvest fire suppression tax" (pos (intField o "mbf")) id (fun x => if g.year == 2025 then x * 625 / 1000 else x)
       (level := .state) (statute := s!"Or. Laws 2025, ch. 13 (HB 3940): fire suppression $0.625/MBF (2025), $1.00/MBF (2026); {g.year}")]

-- snippet 612025ca
-- USC-NM-612025ca | NMSA 1978 § 7-17-5(A)(1)-(9)
def r_612025ca (g : CanonGlobal) : List Charge :=
  match input g "nmLiquorExcise" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let spirits := pos (intField o "spiritLiters")
    let beer := pos (intField o "beerGallons")
    let wine := pos (intField o "wineLiters")
    let fort := pos (intField o "fortifiedWineLiters")
    let cents := spirits * 160 + beer * 41 + wine * 45 + fort * 150
    [charge .excise s!"New Mexico liquor excise tax" (spirits + beer + wine + fort) id (fun _ => cents / 100)
       (level := .state) (statute := s!"NMSA 1978 § 7-17-5(A)(1)-(9): spirits $1.60/L, beer $0.41/gal, wine $0.45/L, fortified $1.50/L; {g.year}")]

-- snippet 7e0de1c5
-- USC-NM-7e0de1c5 | NMSA 1978 § 7-42-3(B)-(C)
def r_7e0de1c5 (g : CanonGlobal) : List Charge :=
  match input g "nmCannabisExcise" with
  | none => []
  | some o =>
    if !yearOk g || boolField o "medical" then [] else
    let secondHalf := boolField o "secondHalf" || intField o "month" >= 7
    let rateBp := if g.year == 2025 then (if secondHalf then 1300 else 1200) else (if secondHalf then 1400 else 1300)
    [charge .excise s!"New Mexico cannabis excise tax" (pos (intField o "salePrice")) id (fun x => bpOf x rateBp)
       (level := .state) (statute := s!"NMSA 1978 § 7-42-3(B)-(C): cannabis excise tax; {g.year}")]

-- snippet 879b3b25
-- USC-OR-879b3b25 | Or. Laws 2025, ch. 4 (HB 2010)
def r_879b3b25 (g : CanonGlobal) : List Charge :=
  match input g "orHospitalAssessment" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Oregon hospital net patient revenue assessment" (pos (intField o "netPatientRevenue")) id (fun x => bpOf x 600)
       (level := .state) (statute := s!"Or. Laws 2025, ch. 4 (HB 2010): 6% of hospital net patient revenue; {g.year}")]

-- snippet 95456d3b
-- USC-NM-95456d3b | NMSA 1978 § 7-16A-3(B)
def r_95456d3b (g : CanonGlobal) : List Charge :=
  match input g "nmSpecialFuelExcise" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"New Mexico special fuel excise tax" (pos (intField o "gallons")) id (fun x => x * 21 / 100)
       (level := .state) (statute := s!"NMSA 1978 § 7-16A-3(B): $0.21 per gallon; {g.year}")]

-- snippet 9c6e2950
-- USC-OR-9c6e2950 | Or. Laws 2025, ch. 13 (HB 3940)
def r_9c6e2950 (g : CanonGlobal) : List Charge :=
  match input g "orOralNicotine" with
  | none => []
  | some o =>
    if !yearOk g || g.year < 2026 then [] else
    let extra := max (pos (intField o "unitsPerContainer") - 20) 0
    [charge .excise s!"Oregon oral nicotine tax" (pos (intField o "containers")) id (fun x => x * (6500 + extra * 325) / 10000)
       (level := .state) (statute := s!"Or. Laws 2025, ch. 13 (HB 3940): $0.65 per container <=20 units plus $0.0325 per unit >20; {g.year}")]

-- snippet 9ca9417f
-- USC-OR-9ca9417f | Or. Laws 2025, ch. 13 (HB 3940); ORS 477.277
def r_9ca9417f (g : CanonGlobal) : List Charge :=
  match input g "orForestlandFireSurcharge" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let imp := pos (intField o "improvedLots")
    let minL := pos (intField o "minLots")
    let graz := pos (intField o "grazingAcres")
    let cents := imp * (if g.year == 2025 then 4750 else 5800) + minL * (if g.year == 2025 then 1875 else 2000) + graz * 30
    [charge .excise s!"Oregon forestland fire protection surcharge" (imp + minL + graz) id (fun _ => cents / 100)
       (level := .state) (statute := s!"ORS 477.277; Or. Laws 2025, ch. 13 (HB 3940); {g.year}")]

-- snippet b5864b8b
-- USC-OR-b5864b8b | ORS 320.410; OR DMV Handbook; OR DOR
def r_b5864b8b (g : CanonGlobal) : List Charge :=
  match input g "orVehicleUse" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Oregon vehicle consumer use tax" (pos (intField o "purchasePrice")) id (fun x => bpOf x 50)
       (level := .state) (statute := s!"ORS 320.410: 0.5% vehicle consumer use tax; {g.year}")]

-- snippet c380ae4b
-- USC-OR-c380ae4b | Or. Laws 2025, ch. 4 (HB 2010)
def r_c380ae4b (g : CanonGlobal) : List Charge :=
  match input g "orHealthInsurerAssessment" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Oregon health insurer assessment" (pos (intField o "grossPremiums")) id (fun x => bpOf x 200)
       (level := .state) (statute := s!"Or. Laws 2025, ch. 4 (HB 2010): 2% of gross premiums; {g.year}")]

-- snippet ebc1ea48
-- USC-NM-ebc1ea48 | NMSA 1978 § 7-13-3(B)
def r_ebc1ea48 (g : CanonGlobal) : List Charge :=
  match input g "nmGasolineExcise" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"New Mexico gasoline excise tax" (pos (intField o "gallons")) id (fun x => x * 17 / 100)
       (level := .state) (statute := s!"NMSA 1978 § 7-13-3(B): $0.17 per gallon; {g.year}")]

-- snippet 6d4512b8
-- USC-NM-6d4512b8 | NMSA 1978 § 7-14A-3(A); § 7-14A-3.1(A)
def r_6d4512b8 (g : CanonGlobal) : List Charge :=
  match input g "nmLeasedVehicle" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let receipts := pos (intField o "leaseReceipts")
    let days := pos (intField o "leaseDays")
    [charge .excise s!"New Mexico leased vehicle gross receipts tax and surcharge" receipts id (fun x => bpOf x 500 + days * 2)
       (level := .state) (statute := s!"NMSA 1978 §§ 7-14A-3(A) (5%), 7-14A-3.1(A) ($2/day); {g.year}")]

def family : Family :=
  { name := "1200 usb9g rules (stated amounts)",
    covers := [],
    run := fun _ g _ => r_1cad1e64 g ++ r_25924b60 g ++ r_30b435f8 g ++ r_324d7145 g ++ r_486f1c9a g ++ r_4b517c63 g ++ r_56185600 g ++ r_59545975 g ++ r_612025ca g ++ r_7e0de1c5 g ++ r_879b3b25 g ++ r_95456d3b g ++ r_9c6e2950 g ++ r_9ca9417f g ++ r_b5864b8b g ++ r_c380ae4b g ++ r_ebc1ea48 g ++ r_6d4512b8 g }

def families : List Family := [family]

end UsGlobal.Usb9gTaxes
