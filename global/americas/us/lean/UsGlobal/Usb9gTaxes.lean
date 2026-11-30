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

-- snippet 06d6595c
-- USC-HI-06d6595c | HRS § 235-71(e)
def r_06d6595c (g : CanonGlobal) : List Charge :=
  match input g "hiElectiveCorpGrossSales" with
  | none => []
  | some o =>
    if !yearOk g || !boolField o "noPropertyInState" then [] else
    let sales := pos (intField o "grossSalesHI")
    if sales == 0 || sales > 100000 then [] else
    [charge .cit s!"Hawaii elective corporate gross sales tax" sales id (fun x => bpOf x 50)
       (level := .state) (statute := s!"HRS § 235-71(e): 0.5% gross sales tax election for <=$100k HI sales; {g.year}")]

-- snippet 1cad1e64
-- USC-NM-1cad1e64 | NMSA 1978 § 7-13A-3(A)-(C)
def r_1cad1e64 (g : CanonGlobal) : List Charge :=
  match input g "nmPetroleumLoadingFee" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"New Mexico petroleum products loading fee" (pos (intField o "loads")) id (fun x => x * 150)
       (level := .state) (statute := s!"NMSA 1978 § 7-13A-3(A)-(C): $150 per 8,000-gallon load; {g.year}")]

-- snippet 1ff3286a
-- USC-DE-1ff3286a | 30 Del. C. § 4302(a)
def r_1ff3286a (g : CanonGlobal) : List Charge :=
  match input g "deEquipmentLeaseUse" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Delaware equipment lease use tax" (pos (intField o "leasePayments")) id (fun x => x * 19914 / 1000000)
       (level := .state) (statute := s!"30 Del. C. § 4302(a): 1.9914% use tax on tangible personal property leases; {g.year}")]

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

-- snippet 273d3d20
-- USC-DE-273d3d20 | 30 Del. C. § 4302(b)
def r_273d3d20 (g : CanonGlobal) : List Charge :=
  match input g "deVehicleLeaseUse" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Delaware motor vehicle lease use tax" (pos (intField o "leasePayments")) id (fun x => x * 19914 / 1000000)
       (level := .state) (statute := s!"30 Del. C. § 4302(b): 1.9914% use tax on motor vehicle leases; {g.year}")]

-- snippet 2a3c94d5
-- USC-DE-2a3c94d5 | 30 Del. C. §§ 5401(5), 5402(d)
def r_2a3c94d5 (g : CanonGlobal) : List Charge :=
  match input g "deLongTermLeaseTransfer" with
  | none => []
  | some o =>
    if !yearOk g || intField o "leaseTermYears" <= 5 then [] else
    let rateBp := if boolField o "hasLocalRtt" then 250 else 300
    [charge .transactions s!"Delaware long-term lease realty transfer tax" (pos (intField o "annualRent")) id (fun x => bpOf x rateBp)
       (level := .state) (statute := s!"30 Del. C. §§ 5401(5), 5402(d): 3%/2.5% realty transfer tax on leases over 5 years; {g.year}")]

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

-- snippet 30b58c8b
-- USC-DE-30b58c8b | 30 Del. C. §§ 5401(8), 5402(a)
def r_30b58c8b (g : CanonGlobal) : List Charge :=
  match input g "deEntityRealtyTransfer" with
  | none => []
  | some o =>
    if !yearOk g || boolField o "publiclyTraded" || intField o "retainedBeneficialPct" >= 80 then [] else
    let rateBp := if boolField o "hasLocalRtt" then 250 else 300
    [charge .transactions s!"Delaware indirect entity realty transfer tax" (pos (intField o "price")) id (fun x => bpOf x rateBp)
       (level := .state) (statute := s!"30 Del. C. §§ 5401(8), 5402(a): 2.5%/3% RTT on entity interest transfer (<80% retained); {g.year}")]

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

-- snippet 4bbfca43
-- USC-HI-4bbfca43 | HRS § 237-13(1)-(10)
def r_4bbfca43 (g : CanonGlobal) : List Charge :=
  match input g "hiGeneralExcise" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let retail := pos (intField o "grossReceiptsRetail")
    let wholesale := pos (intField o "grossReceiptsWholesale")
    let insComm := pos (intField o "insuranceCommissions")
    let totalBase := retail + wholesale + insComm
    if totalBase == 0 then [] else
    [charge .salesTax s!"Hawaii general excise tax" totalBase id (fun _ => bpOf retail 400 + bpOf wholesale 50 + bpOf insComm 15)
       (level := .state) (statute := s!"HRS § 237-13(1)-(10): 4% retail/services/rentals, 0.5% wholesale/mfg, 0.15% insurance commissions; {g.year}")]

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

-- snippet 6257726e
-- USC-DE-6257726e | 30 Del. C. § 1902(a)
def r_6257726e (g : CanonGlobal) : List Charge :=
  match input g "deCorporateIncome" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .cit s!"Delaware corporate income tax" (pos (intField o "taxableIncome")) id (fun x => bpOf x 870)
       (level := .state) (statute := s!"30 Del. C. § 1902(a): 8.7% corporate income tax; {g.year}")]

-- snippet 667ee21a
-- USC-HI-667ee21a | HRS § 237-8.6, § 46-16.8
def r_667ee21a (g : CanonGlobal) : List Charge :=
  match input g "hiCountyGetSurcharge" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Hawaii county GET surcharge (Honolulu, Kauai, Hawaii, Maui)" (pos (intField o "grossReceiptsRetail")) id (fun x => bpOf x 50)
       (level := .local) (statute := s!"HRS § 237-8.6, § 46-16.8: 0.5% county GET surcharge (all 4 counties); {g.year}")]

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

-- snippet 72db56a3
-- USC-DE-72db56a3 | 30 Del. C. ch. 21-29; §§ 2902(c), 2905(b), 2906(c), 2908(c)
def r_72db56a3 (g : CanonGlobal) : List Charge :=
  match input g "deGrossReceipts" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let retail := pos (intField o "retailReceipts")
    let wholesale := pos (intField o "wholesaleReceipts")
    let restaurant := pos (intField o "restaurantReceipts")
    let grocery := pos (intField o "groceryReceipts")
    let total := retail + wholesale + restaurant + grocery
    if total == 0 then [] else
    let tax := (retail * 7468 + wholesale * 3983 + restaurant * 6472 + grocery * 3267) / 1000000
    [charge .salesTax s!"Delaware gross receipts tax" total id (fun _ => tax)
       (level := .state) (statute := s!"30 Del. C. §§ 2902(c), 2905(b), 2906(c), 2908(c): seller gross receipts tax; {g.year}")]

-- snippet 7313751c
-- USC-HI-7313751c | HRS § 46-16.8, § 237-8.6
def r_7313751c (g : CanonGlobal) : List Charge :=
  match input g "hiFourCountyGetSurcharge" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Hawaii four-county GET surcharge (Honolulu, Kauai, Hawaii, Maui)" (pos (intField o "grossReceiptsRetail")) id (fun x => bpOf x 50)
       (level := .local) (statute := s!"HRS § 46-16.8, § 237-8.6: 0.5% county GET surcharge in Honolulu, Kauai, Hawaii, and Maui counties; {g.year}")]

-- snippet 75293e85
-- USC-DE-75293e85 | 30 Del. C. §§ 5401(9), 5402(f)
def r_75293e85 (g : CanonGlobal) : List Charge :=
  match input g "deConstructionRtt" with
  | none => []
  | some o =>
    if !yearOk g || !boolField o "withinOneYearOfLandTransfer" then [] else
    let price := pos (intField o "price")
    if price <= 10000 then [] else
    [charge .transactions s!"Delaware construction contract realty transfer tax" price id (fun x => bpOf x 200)
       (level := .state) (statute := s!"30 Del. C. §§ 5401(9), 5402(f): 2% RTT on construction contracts over $10,000 within 1 year; {g.year}")]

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

-- snippet 96b47587
-- USC-DE-96b47587 | 30 Del. C. § 3002(a), (c)
def r_96b47587 (g : CanonGlobal) : List Charge :=
  match input g "deVehDocFee3002" with
  | none => []
  | some o =>
    if !yearOk g || boolField o "forResale" || boolField o "sameOwnerRenewal" || boolField o "outOfStateTaxPaidWithin90Days" then [] else
    let price := pos (intField o "price")
    if price == 0 then [] else
    let fee :=
      if price < 400 then 8
      else if price <= 500 then 13
      else (1375 + ((price - 500 + 99) / 100) * 525) / 100
    [charge .excise s!"Delaware motor vehicle document fee" price id (fun _ => fee)
       (level := .state) (statute := s!"30 Del. C. § 3002(a), (c): $8 (<$400), $13.75 ($400-$500), +$5.25/$100 over $500; {g.year}")]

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

-- snippet a299c1ef
-- USC-DE-a299c1ef | 30 Del. C. § 1909(b)-(c)
def r_a299c1ef (g : CanonGlobal) : List Charge :=
  match input g "deNonresidentCorpRealty" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .cit s!"Delaware nonresident corporate realty gain tax" (pos (intField o "nonresidentRealtyGain")) id (fun x => bpOf x 870)
       (level := .state) (statute := s!"30 Del. C. § 1909(b)-(c): 8.7% estimated gain tax at deed recording; {g.year}")]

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

-- snippet c70ff929
-- USC-HI-c70ff929 | HRS § 235-71(a)-(d)
def r_c70ff929 (g : CanonGlobal) : List Charge :=
  match input g "hiCorporateIncome" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .cit s!"Hawaii corporate income tax" (pos (intField o "taxableIncome")) id
       (fun x =>
         let b1 := min x 25000
         let b2 := min (max (x - 25000) 0) 75000
         let b3 := max (x - 100000) 0
         bpOf b1 440 + bpOf b2 540 + bpOf b3 640)
       (level := .state) (statute := s!"HRS § 235-71(a)-(d): 4.4% <=$25k, 5.4% <=$100k, 6.4% >$100k; {g.year}")]

-- snippet d4918092
-- USC-HI-d4918092 | HRS § 235-71.5
def r_d4918092 (g : CanonGlobal) : List Charge :=
  match input g "hiCorpCapitalGainAlt" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let rateBp := if boolField o "pre1987" then 308 else 400
    [charge .cit s!"Hawaii corporate capital gains alternative tax" (pos (intField o "longTermCapitalGains")) id (fun x => bpOf x rateBp)
       (level := .state) (statute := s!"HRS § 235-71.5: corporate alternative tax on net capital gain (3.08% pre-1987 / 4%); {g.year}")]

-- snippet e258342e
-- USC-DE-e258342e | 30 Del. C. §§ 1905, 1158(a), 1102(a)(14)
def r_e258342e (g : CanonGlobal) : List Charge :=
  match input g "deSCorpNonresidentShareTax" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .pit s!"Delaware S corporation nonresident shareholder tax" (pos (intField o "nonresidentShareholderIncome")) id (fun x => bpOf x 660)
       (level := .state) (statute := s!"30 Del. C. §§ 1905, 1158(a), 1102(a)(14): 6.6% estimated PIT on nonresident shares; {g.year}")]

-- snippet e57def79
-- USC-NM-e57def79 | NMSA 1978 § 7-15-3.1
def r_e57def79 (g : CanonGlobal) : List Charge :=
  match input g "nmCommercialTripTax" with
  | none => []
  | some o =>
    let gvw := pos (intField o "gvw")
    let miles := pos (intField o "nmMiles")
    if !yearOk g || gvw <= 12000 || miles == 0 then [] else
    let rateCents :=
      if gvw <= 26000 then 7
      else if gvw <= 54000 then 12
      else if gvw <= 72000 then 15
      else 16
    let raw := miles * rateCents / 100
    let tax := if boolField o "prepaidPermit" then max 50 raw else raw
    [charge .excise s!"New Mexico commercial motor carrier trip tax" miles id (fun _ => tax)
       (level := .state) (statute := s!"NMSA 1978 § 7-15-3.1(B),(D): $0.07-$0.16/mi trip tax (>12,000 lbs); {g.year}")]

-- snippet ebc1ea48
-- USC-NM-ebc1ea48 | NMSA 1978 § 7-13-3(B)
def r_ebc1ea48 (g : CanonGlobal) : List Charge :=
  match input g "nmGasolineExcise" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"New Mexico gasoline excise tax" (pos (intField o "gallons")) id (fun x => x * 17 / 100)
       (level := .state) (statute := s!"NMSA 1978 § 7-13-3(B): $0.17 per gallon; {g.year}")]

-- snippet f0ecac40
-- USC-DE-f0ecac40 | 30 Del. C. §§ 3004(a), 3005(a)
def r_f0ecac40 (g : CanonGlobal) : List Charge :=
  match input g "deVehicleDealerFee" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let lic := if boolField o "motorVehicleDealer" then 100 else 0
    let sold := pos (intField o "vehiclesSold")
    if sold == 0 && lic == 0 then [] else
    [charge .other s!"Delaware motor vehicle dealer fee" (max sold 1) id (fun _ => sold * 2 + lic)
       (level := .state) (statute := s!"30 Del. C. §§ 3004(a), 3005(a): $2 handling fee per vehicle sold and $100 annual dealer license fee; {g.year}")]

-- snippet f8ca43ef
-- USC-HI-f8ca43ef | HRS § 237-9
def r_f8ca43ef (g : CanonGlobal) : List Charge :=
  match input g "hiGetLicenseFee" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let regs := max (pos (intField o "registrations")) (if boolField o "businessRegistration" then 1 else 0)
    if regs == 0 then [] else
    [charge .other s!"Hawaii GET license registration fee" regs id (fun x => x * 20)
       (level := .state) (statute := s!"HRS § 237-9: one-time $20 GET license registration fee; {g.year}")]

-- snippet ffe191fc
-- USC-DE-ffe191fc | 30 Del. C. § 4305(b)
def r_ffe191fc (g : CanonGlobal) : List Charge :=
  match input g "deVehicleLessorGrt" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let taxable := max (pos (intField o "quarterlyGrossReceipts") - 300000) 0
    if taxable == 0 then [] else
    [charge .salesTax s!"Delaware motor vehicle lessor gross receipts tax" taxable id (fun x => x * 2987 / 1000000)
       (level := .state) (statute := s!"30 Del. C. § 4305(b): 0.2987% over $300,000 quarterly exclusion; {g.year}")]

-- snippet 06f7a1e7
-- USC-UT-06f7a1e7 | Utah Form TC-40 Line 31
def r_06f7a1e7 (g : CanonGlobal) : List Charge :=
  match input g "utIndividualUseTax" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let purchases := pos (intField o "untaxedPurchases")
    let grocery := pos (intField o "groceryPurchases")
    let rawRate := intField o "rateBp"
    let rateBp := if rawRate > 0 then rawRate else 845
    let credit := pos (intField o "otherStateTaxPaid")
    let gross := bpOf purchases rateBp + bpOf grocery 300
    let tax := max (gross - credit) 0
    if purchases == 0 && grocery == 0 then [] else
    [charge .salesTax s!"Utah individual use tax" (purchases + grocery) id (fun _ => tax)
       (level := .state) (statute := s!"Utah Form TC-40 Line 31 (6.35%-10.05%, SLC 8.45%; 3% grocery); {g.year}")]

def family : Family :=
  { name := "1200 usb9g rules (stated amounts)",
    covers := [],
    run := fun _ g _ => r_06d6595c g ++ r_1cad1e64 g ++ r_1ff3286a g ++ r_25924b60 g ++ r_273d3d20 g ++ r_2a3c94d5 g ++ r_30b435f8 g ++ r_30b58c8b g ++ r_324d7145 g ++ r_486f1c9a g ++ r_4b517c63 g ++ r_4bbfca43 g ++ r_56185600 g ++ r_59545975 g ++ r_612025ca g ++ r_6257726e g ++ r_667ee21a g ++ r_6d4512b8 g ++ r_72db56a3 g ++ r_7313751c g ++ r_75293e85 g ++ r_7e0de1c5 g ++ r_879b3b25 g ++ r_95456d3b g ++ r_96b47587 g ++ r_9c6e2950 g ++ r_9ca9417f g ++ r_a299c1ef g ++ r_b5864b8b g ++ r_c380ae4b g ++ r_c70ff929 g ++ r_d4918092 g ++ r_e258342e g ++ r_e57def79 g ++ r_ebc1ea48 g ++ r_f0ecac40 g ++ r_f8ca43ef g ++ r_ffe191fc g ++ r_06f7a1e7 g }

def families : List Family := [family]

end UsGlobal.Usb9gTaxes
