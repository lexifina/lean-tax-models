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
  match input g wrapper with
  | some o => some (o, true)
  | none =>
    if isMtObj g.household.raw then some (g.household.raw, false)
    else if isMtObj g.raw then some (g.raw, false)
    else
      let c := g.raw.getObjValD "company"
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
      if intField o "homeValue" > 0 then intField o "homeValue"
      else if intField o "residentialMarketValue" > 0 then intField o "residentialMarketValue"
      else if isWrap then pos (intField o "marketValue")
      else 0
    if v <= 0 then [] else
    let topBp : Int := if boolField o "affordableMultifamily" then 189 else 220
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
        if intField o "principalResidencePropertyTaxPaid2024" > 0 then intField o "principalResidencePropertyTaxPaid2024"
        else if isWrap then pos (intField o "propertyTaxPaid2024")
        else 0
      if paid <= 0 then [] else
      let months := if has o "monthsOccupied2024" then intField o "monthsOccupied2024" else 12
      let disqualified := boolField o "entityOwned" && !(boolField o "revocableGrantorTrust" || boolField o "deceasedEstate")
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
      let paid := pos (intField o "priorYearPropertyTaxesPaid")
      let hsTax := pos (intField o "priorYearHomesteadPropertyTax")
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
      if intField o "principalResidenceValue" > 0 then intField o "principalResidenceValue"
      else if intField o "residentialMarketValue" > 0 then intField o "residentialMarketValue"
      else if intField o "homeValue" > 0 then intField o "homeValue"
      else if isWrap then pos (intField o "marketValue")
      else 0
    if v <= 0 then [] else
    let isMultiLtr := boolField o "multifamilyLongTermRental"
    let isAg := boolField o "qualifiedAgParcel"
    let isLtr := boolField o "longTermRental"
    let monthsRented := if has o "monthsRented" then intField o "monthsRented" else 12
    let minLease := if has o "minLeaseDays" then intField o "minLeaseDays" else 28
    let ltrQual := isLtr && monthsRented >= 7 && minLease >= 28
    let monthsOcc := if has o "monthsOccupied" then intField o "monthsOccupied" else 12
    let entityBad := boolField o "entityOwned" && !(boolField o "revocableGrantorTrust")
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
      if intField o "commercialPropertyValue" > 0 then intField o "commercialPropertyValue"
      else if isWrap then pos (intField o "marketValue")
      else 0
    if v <= 0 then [] else
    let thr : Int := 2274000
    let rawBp := min v thr * 150 + pos (v - thr) * 190
    let tv := if boolField o "golfCourse" then divR .halfUp rawBp 20000 else divR .halfUp rawBp 10000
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
  match input g wrapper with
  | some o => some (o, true)
  | none =>
    if isMtObj g.household.raw then some (g.household.raw, false)
    else if isMtObj g.raw then some (g.raw, false)
    else
      let c := g.raw.getObjValD "company"
      if isMtObj c then some (c, false) else none

private def prevMtPit (prev : List Charge) : Int :=
  prev.foldl (fun acc c => if c.tax == "Montana income tax" then acc + c.due else acc) 0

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
    if boolField o "isPropertyTax" || boolField o "isFuelTax" then [] else
    let daysLate := pos (intField o "daysLate")
    let monthsLateIn := pos (intField o "monthsLate")
    let trig :=
      daysLate > 0 || monthsLateIn > 0
      || boolField o "lateFile" || boolField o "latePay"
      || intField o "understatement" > 0
      || boolField o "willfulFailureToFile"
      || intField o "fraudulentUnderpayment" > 0
      || intField o "fraudulentCredit" > 0
      || boolField o "frivolousReturn"
    if !trig then [] else
    let paidPrior := pos (intField o "withholding") + pos (intField o "estimatedPayments") + pos (intField o "taxPaid")
    let netDue :=
      if has o "taxDue" then pos (intField o "taxDue")
      else if has o "unpaidTax" then pos (intField o "unpaidTax")
      else pos (prevMtPit prev - paidPrior)
    let months :=
      if has o "monthsLate" then monthsLateIn
      else if daysLate > 0 then (daysLate + 29) / 30
      else 0
    -- (1) Late filing penalty
    let doLateFile := (boolField o "lateFile" || ((daysLate > 0 || monthsLateIn > 0) && !boolField o "filedOnTime"))
    let lateFilePen :=
      if doLateFile && months > 0 && netDue > 0 then
        max 50 (bpOf netDue (min 2500 (months * 500)))
      else 0
    -- (2) Late payment penalty (daily accrual per (2)(c))
    let doLatePay :=
      (boolField o "latePay" || ((daysLate > 0 || monthsLateIn > 0) && !boolField o "paidOnTime"))
      && netDue > 0
      && !boolField o "reasonableCause"
      && !boolField o "paidWithin30DaysOfNotice"
    let latePayPen :=
      if !doLatePay then 0
      else if boolField o "isWithholdingOrSpecial" then
        if daysLate > 0 && !has o "monthsLate" then
          min (bpOf netDue 1500) (divR .halfUp (netDue * daysLate * 150) 300000)
        else bpOf netDue (min 1500 (months * 150))
      else if boolField o "paid90PctByDueDate" then 0
      else
        if daysLate > 0 && !has o "monthsLate" then
          min (bpOf netDue 1200) (divR .halfUp (netDue * daysLate * 50) 300000)
        else bpOf netDue (min 1200 (months * 50))
    -- (3) Substantial understatement penalty
    let under0 := pos (intField o "understatement")
    let underRed := pos (intField o "substantialAuthorityReduction") + pos (intField o "adequatelyDisclosedReduction")
    let under := pos (under0 - underRed)
    let taxReq := if has o "taxRequired" then pos (intField o "taxRequired") else netDue
    let underQual :=
      if under <= 0 then false
      else if boolField o "isOtherTax" then
        under > 500000 || (under > 10000 && under > bpOf taxReq 1000)
      else
        under > max (bpOf taxReq 1000) 3000
    let underPen := if underQual then bpOf under 2000 else 0
    -- (4) Purposely or knowingly fail to file
    let willfulPen :=
      if !boolField o "willfulFailureToFile" then 0
      else if boolField o "isPtetOrPart33" then 1000
      else if months > 0 && netDue > 0 then bpOf netDue (min 7500 (months * 1500))
      else 0
    -- (5) Fraudulent return or credit claim
    let fraudBase := pos (intField o "fraudulentUnderpayment") + pos (intField o "fraudulentCredit")
    let fraudPen := if fraudBase > 0 then bpOf fraudBase 7500 else 0
    -- (6) Frivolous return
    let frivPen := if boolField o "frivolousReturn" then 2500 else 0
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
    let isNdRecip := boolField o "ndResident" || strF o "residentState" == "ND"
    let hasDays := has o "mtWorkDays"
    let mtDays := intField o "mtWorkDays"
    let multiState := if has o "workedMultiState" then boolField o "workedMultiState" else true
    let homeRecip := if has o "homeStateReciprocalOrNoIit" then boolField o "homeStateReciprocalOrNoIit" else true
    let is30DayExcl :=
      boolField o "nonresident" && hasDays && mtDays >= 0 && mtDays <= 30
      && multiState && homeRecip
      && !boolField o "excludedProfession" && !boolField o "keyEmployee"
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
    let elected := if has o "electsPtet" then boolField o "electsPtet" else isWrap
    let inc :=
      if intField o "ptetIncome" > 0 then intField o "ptetIncome"
      else if isWrap then pos (intField o "mtSourceIncome")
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
      if intField o "resortTaxSales" > 0 then intField o "resortTaxSales"
      else if isWrap then pos (intField o "retailSales")
      else 0
    let covered := if has o "coveredEstablishmentOrLuxury" then boolField o "coveredEstablishmentOrLuxury" else true
    if sales <= 0 || boolField o "forResale" || !covered then [] else
    let baseBp := min 300 (pos (if has o "resortRateBp" then intField o "resortRateBp" else 300))
    let infraAllowed := !(boolField o "exceedsPopulationLimit" && !boolField o "establishedBefore2025")
    let infraBp := if infraAllowed then min 100 (pos (intField o "infrastructureRateBp")) else 0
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
  match input g "mtLocalMillLevy" with
  | none => []
  | some o =>
    let tv := pos (intField o "taxableValue")
    let priorRev := pos (intField o "priorYearTaxAssessed")
    let curBase := pos (intField o "currentTaxableValue")
    if tv <= 0 || priorRev <= 0 || curBase <= 0 then [] else
    let charterFixed := boolField o "charterFixedLimit"
    let allowedRev :=
      if charterFixed then priorRev
      else
        let inflBp := min 400 (pos (intField o "avgInflationBp"))
        priorRev + bpOf priorRev inflBp
    let adjBase :=
      if charterFixed then curBase
      else
        let newC4 := pos (intField o "newClass4TaxableValue")
        let otherExcl := pos (intField o "otherExcludedNewTaxableValue")
        pos (curBase - bpOf newC4 7500 - otherExcl)
    if adjBase <= 0 then [] else
    let cappedTax := divR .halfUp (tv * allowedRev) adjBase
    let imposedMills := pos (intField o "imposedMills")
    let baseTax :=
      if imposedMills > 0 then min cappedTax (divR .halfUp (tv * imposedMills) 1000)
      else cappedTax
    let extraMills := pos (intField o "votedMills") + pos (intField o "carryforwardMills")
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

def families : List Family := [family, MtProperty.family, MtTaxes.family]

end UsGlobal.Usb9gTaxes
