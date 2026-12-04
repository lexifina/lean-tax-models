import UsGlobal.Pit

/-!
# GA, VA, MI, AZ, IN: rules added (30 Nov 2026)

Rows from uscov/TODO.tsv. Every rule here charges only when its input key is present on the household, the
line or the company, so lines without the key are unchanged. Quote each provision in a comment above its rule.

| Key | Provision |
|---|---|
-/
namespace UsGlobal.Usb2gTaxes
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

/-! ## Rules: assembled by uscov/assemble.py; snippets in rowtasks/usb2g/ -/

-- snippet 00320039
-- USC-VA-00320039 | Va. Code Ann. § 58.1-3706(A)-(B)
def r_00320039 (g : CanonGlobal) : List Charge :=
  match input g "vaBpolLicense" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .other s!"Virginia local BPOL license tax" (pos (intField o "grossReceipts")) id
       (fun x =>
         let rate := if boolField o "contracting" then 16
           else if boolField o "financialProf" then 58
           else if boolField o "repair" then 36
           else 20
         x * rate / 10000)
       (level := .local) (statute := s!"Va. Code Ann. § 58.1-3706(A)-(B); {g.year}")]

-- snippet 01934b2c
-- USC-GA-01934b2c | O.C.G.A. § 48-8-3(57)
def r_01934b2c (g : CanonGlobal) : List Charge :=
  match input g "gaSalesFoodExempt" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Georgia state sales tax food exemption" (pos (intField o "retailSales" - intField o "exemptGroceries")) id (fun x => x * 400 / 10000)
       (level := .state) (statute := s!"O.C.G.A. § 48-8-3(57): 4% state sales tax with home food exemption; {g.year}")]

-- snippet 07426512
-- USC-AZ-07426512 | A.R.S. § 43-1111
def r_07426512 (g : CanonGlobal) : List Charge :=
  match input g "azCorporateMinimum" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .cit s!"Arizona corporate minimum tax" (pos (intField o "netIncome")) id (fun x => max (x * 490 / 10000) 50)
       (level := .state) (statute := s!"A.R.S. § 43-1111: $50 corporate minimum tax; {g.year}")]

-- snippet 07bb53a0
-- USC-AZ-07bb53a0 | A.R.S. § 28-5801(C)-(E)
def r_07bb53a0 (g : CanonGlobal) : List Charge :=
  match input g "azFlatVlt" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .propertyRecurrent s!"Arizona flat trailer and ATV license tax" (pos (intField o "weightLbs")) id (fun x =>
      if boolField o "isAtv" then (if x <= 2500 then 3 else 0)
      else if x <= 10000 then (if boolField o "initialRegistration" then 105 else 70)
      else if boolField o "initialRegistration" then 555
      else if intField o "ageYears" < 6 then 355 else 100)
       (level := .state) (statute := s!"A.R.S. § 28-5801(C)-(E): flat VLT for noncommercial trailers and ATVs; {g.year}")]

-- snippet 0adf8649
-- USC-SD-0adf8649 | S.D. Codified Laws ch. 10-52A
def r_0adf8649 (g : CanonGlobal) : List Charge :=
  match input g "sdMunicipalGrossReceiptsTax" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"South Dakota municipal gross receipts tax" (pos (intField o "price")) id
       (fun x => x * 100 / 10000)
       (level := .local) (statute := s!"S.D. Codified Laws ch. 10-52A; {g.year}")]

-- snippet 0d335b5b
-- USC-SD-0d335b5b | S.D. Codified Laws § 32-5B-1
def r_0d335b5b (g : CanonGlobal) : List Charge :=
  match input g "sdMotorVehicleExcise" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"South Dakota motor vehicle excise tax" (pos (intField o "price")) id
       (fun x => x * 400 / 10000)
       (level := .state) (statute := s!"S.D. Codified Laws § 32-5B-1; {g.year}")]

-- snippet 12a66952
-- USC-AZ-12a66952 | A.R.S. § 43-1111(5)
def r_12a66952 (g : CanonGlobal) : List Charge :=
  match input g "azCorporateIncome" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .cit s!"Arizona corporate income tax" (pos (intField o "netIncome")) id (fun x => x * 490 / 10000)
       (level := .state) (statute := s!"A.R.S. § 43-1111: 4.9% corporate income tax; {g.year}")]

-- snippet 1659ce54
-- USC-WY-1659ce54 | W.S. 39-15-105(a)(v)(E)
def r_1659ce54 (g : CanonGlobal) : List Charge :=
  match input g "wyAlternativeFuelSales" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Wyoming alternative fuel sales tax" (pos (intField o "price")) id
       (fun x => if g.year >= 2026 && !boolField o "beforeJuly2026" then 0 else x * 400 / 10000)
       (level := .state) (statute := s!"W.S. 39-15-105(a)(v)(E); {g.year}")]

-- snippet 16e42f2f
-- USC-AL-16e42f2f | Ala. Code § 40-23-61(a)
def r_16e42f2f (g : CanonGlobal) : List Charge :=
  match input g "alGeneralUseTax" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Alabama general state use tax" (pos (intField o "price")) id
       (fun x => x * 400 / 10000)
       (level := .state) (statute := s!"Ala. Code § 40-23-61(a); {g.year}")]

-- snippet 172e917b
-- USC-US-CNTY-172e917b | DeSoto County, MS Board Minutes Sep. 2, 2025 Item G.1.b
def r_172e917b (g : CanonGlobal) : List Charge :=
  match input g "msDesotoCountyLevy2025" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .propertyRecurrent s!"DeSoto County, MS FY2025-26 general ad valorem levy" (pos (intField o "assessedValue")) id (fun x => x * 3425 / 100000)
       (level := .local) (statute := s!"DeSoto County, MS Board Minutes Sep. 2, 2025 Item G.1.b; {g.year}")]

-- snippet 1b0b0099
-- USC-AL-1b0b0099 | Ala. Code § 40-23-2(6) (HB386)
def r_1b0b0099 (g : CanonGlobal) : List Charge :=
  match input g "alGroceryFoodSales" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Alabama grocery food sales tax" (pos (intField o "price")) id
       (fun x =>
         let rate := if g.year == 2025 && intField o "month" < 9 then 300 else 200
         x * rate / 10000)
       (level := .state) (statute := s!"Ala. Code § 40-23-2(6); {g.year}")]

-- snippet 1c1cf914
-- USC-WI-1c1cf914 | Wis. Stat. § 139.76
def r_1c1cf914 (g : CanonGlobal) : List Charge :=
  match input g "wiTobaccoTax" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Wisconsin tobacco products tax" (pos (intField o "tobaccoWholesaleDollars")) id
       (fun x => bpOf x (if boolField o "moistSnuff" then 10000 else 7100))
       (level := .state) (statute := s!"Wis. Stat. § 139.76(1); {g.year}")]

-- snippet 1cb7d160
-- USC-AZ-1cb7d160 | A.R.S. § 42-3052(4)
def r_1cb7d160 (g : CanonGlobal) : List Charge :=
  match input g "azMaltLiquorTax" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Arizona malt liquor luxury tax" (pos (intField o "gallons")) id (fun x => x * 16 / 100)
       (level := .state) (statute := s!"A.R.S. § 42-3052(4): $0.16/gal malt liquor or cider; {g.year}")]

-- snippet 1d1ce27b
-- USC-IN-1d1ce27b | IN BMV Excise Tax Information (Military Vehicles)
def r_1d1ce27b (g : CanonGlobal) : List Charge :=
  match input g "inMilitaryVehicleExcise" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Indiana military vehicle excise tax" (pos (intField o "vehicles")) id (fun x => x * 8)
       (level := .state) (statute := s!"IN BMV Excise Tax Information: $8.00 military vehicle flat annual excise tax; {g.year}")]

-- snippet 22361f17
-- USC-RI-22361f17 | R.I. Gen. Laws § 44-18-18
def r_22361f17 (g : CanonGlobal) : List Charge :=
  match input g "riSalesUse" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Rhode Island sales and use tax" (pos (intField o "taxablePurchases")) id (fun x => bpOf x 700)
       (level := .state) (statute := s!"R.I. Gen. Laws § 44-18-18: 7% sales and use tax; {g.year}")]

-- snippet 23c506e9
-- USC-IN-23c506e9 | DOR Rates, Fees & Penalties (Prepaid Wireless)
def r_23c506e9 (g : CanonGlobal) : List Charge :=
  match input g "inPrepaidWireless" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Indiana prepaid wireless charge" (pos (intField o "transactions")) id (fun x => x * 1)
       (level := .state) (statute := s!"IN DOR Rates, Fees & Penalties: $1.00 per prepaid wireless retail transaction; {g.year}")]

-- snippet 23c70b55
-- USC-GA-23c70b55 | O.C.G.A. § 48-9-3
def r_23c70b55 (g : CanonGlobal) : List Charge :=
  match input g "gaMotorFuel" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let gasRate := if g.year == 2025 then 331 else 333
    let dieselRate := if g.year == 2025 then 371 else 373
    [charge .excise s!"Georgia gasoline excise tax" (pos (intField o "gasolineGallons")) id (fun x => x * gasRate / 1000)
       (level := .state) (statute := s!"O.C.G.A. § 48-9-3: $0.{gasRate}/gal; {g.year}"),
     charge .excise s!"Georgia diesel excise tax" (pos (intField o "dieselGallons")) id (fun x => x * dieselRate / 1000)
       (level := .state) (statute := s!"O.C.G.A. § 48-9-3: $0.{dieselRate}/gal; {g.year}"),
     charge .excise s!"Georgia aviation gasoline excise tax" (pos (intField o "aviationGallons")) id (fun x => x / 100)
       (level := .state) (statute := s!"O.C.G.A. § 48-9-3: $0.010/gal; {g.year}"),
     charge .excise s!"Georgia LPG excise tax" (pos (intField o "lpgGallons")) id (fun x => x * gasRate / 1000)
       (level := .state) (statute := s!"O.C.G.A. § 48-9-3: $0.{gasRate}/gal; {g.year}")]

-- snippet 24b28815
-- USC-DE-24b28815 | 30 Del. C. § 3002(b)-(c)
def r_24b28815 (g : CanonGlobal) : List Charge :=
  match input g "deVehicleDocFee" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .transactions s!"Delaware motor vehicle document fee" (pos (intField o "price")) id
       (fun x =>
         if x < 400 then 8
         else if x <= 500 then 14
         else
           let rateCents := if boolField o "mobileHome" then 375 else 525
           (1375 + ((x - 500 + 99) / 100) * rateCents + 50) / 100)
       (level := .state) (statute := s!"30 Del. C. § 3002(c); {g.year}")]

-- snippet 257647af
-- USC-AZ-257647af | A.R.S. § 42-5010(A)(4)
def r_257647af (g : CanonGlobal) : List Charge :=
  match input g "azTptCommercialLease" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Arizona commercial lease TPT" (pos (intField o "grossIncome")) id (fun _ => 0)
       (level := .state) (statute := s!"A.R.S. § 42-5010(A)(4): 0% commercial lease TPT; {g.year}")]

-- snippet 259e150a
-- USC-SD-259e150a | S.D. Codified Laws § 10-46E-1
def r_259e150a (g : CanonGlobal) : List Charge :=
  match input g "sdFarmMachineryExcise" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"South Dakota farm machinery excise tax"
       (pos (intField o "price" - max (intField o "tradeInValue") 0)) id
       (fun x => x * 420 / 10000)
       (level := .state) (statute := s!"S.D. Codified Laws § 10-46E-1; {g.year}")]

-- snippet 28725cfa
-- USC-AL-28725cfa | Ala. Code § 40-23-62
def r_28725cfa (g : CanonGlobal) : List Charge :=
  match input g "alUseTaxExemptions" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let exempt := boolField o "salesTaxPaid" || boolField o "nonresidentTempUse" || boolField o "religiousPublication" || boolField o "exemptStatute"
    [charge .salesTax s!"Alabama use tax with exemptions" (pos (intField o "price")) id
       (fun x => if exempt then 0 else x * 400 / 10000)
       (level := .state) (statute := s!"Ala. Code § 40-23-62; {g.year}")]

-- snippet 30516870
-- USC-WY-30516870 | W.S. 39-15-203(a)(i), 39-15-204(a)(i)
def r_30516870 (g : CanonGlobal) : List Charge :=
  match input g "wyCountyGeneralSalesTax" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Wyoming county general purpose sales tax" (pos (intField o "price")) id (fun x => x * 100 / 10000)
       (level := .local) (statute := s!"W.S. 39-15-203(a)(i), 39-15-204(a)(i); {g.year}")]

-- snippet 341c22ea
-- USC-AZ-341c22ea | A.R.S. § 28-5801(B)(2)
def r_341c22ea (g : CanonGlobal) : List Charge :=
  match input g "azVltSubsequent" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .propertyRecurrent s!"Arizona vehicle license tax renewal" (pos (intField o "msrp")) id (fun x =>
      let k := min (max (intField o "vehicleYear" - 1) 1) 15
      let v0 := x * 60 / 100
      let v1 := if k >= 8 then (((((((v0 * 8375 / 10000) * 8375 / 10000) * 8375 / 10000) * 8375 / 10000) * 8375 / 10000) * 8375 / 10000) * 8375 / 10000) * 8375 / 10000 else v0
      let k1 := if k >= 8 then k - 8 else k
      let v2 := if k1 >= 4 then (((v1 * 8375 / 10000) * 8375 / 10000) * 8375 / 10000) * 8375 / 10000 else v1
      let k2 := if k1 >= 4 then k1 - 4 else k1
      let v3 := if k2 >= 2 then (v2 * 8375 / 10000) * 8375 / 10000 else v2
      let k3 := if k2 >= 2 then k2 - 2 else k2
      let v4 := if k3 >= 1 then v3 * 8375 / 10000 else v3
      max (v4 * 289 / 10000) 10)
       (level := .state) (statute := s!"A.R.S. § 28-5801(B)(2): 16.25% annual reduction at $2.89 per $100; {g.year}")]

-- snippet 35048821
-- USC-AL-35048821 | Ala. Code § 40-23-61(c)
def r_35048821 (g : CanonGlobal) : List Charge :=
  match input g "alVehicleUseTax" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Alabama automotive vehicle use tax" (pos (intField o "price")) id
       (fun x => x * 200 / 10000)
       (level := .state) (statute := s!"Ala. Code § 40-23-61(c); {g.year}")]

-- snippet 35453454
-- USC-AL-35453454 | Ala. Code § 40-23-61(b)
def r_35453454 (g : CanonGlobal) : List Charge :=
  match input g "alMachineryUseTax" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Alabama manufacturing machinery use tax" (pos (intField o "price")) id
       (fun x => x * 150 / 10000)
       (level := .state) (statute := s!"Ala. Code § 40-23-61(b); {g.year}")]

-- snippet 38d87882
-- USC-SD-38d87882 | S.D. Codified Laws § 10-43-4(6)
def r_38d87882 (g : CanonGlobal) : List Charge :=
  match input g "sdBankFranchiseTier6" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .cit s!"South Dakota bank franchise tax tier 6" (pos (intField o "netIncome")) id
       (fun x => (min (max (x - 500000000) 0) 100000000) * 100 / 10000)
       (level := .state) (statute := s!"S.D. Codified Laws § 10-43-4(6); {g.year}")]

-- snippet 3c60ed83
-- USC-WI-3c60ed83 | Wis. Stat. § 77.9972
def r_3c60ed83 (g : CanonGlobal) : List Charge :=
  match input g "wiEvChargingExcise" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Wisconsin EV charging tax" (pos (intField o "evChargingKwh")) id
       (fun x => if boolField o "isResidential" then 0 else x * 3 / 100)
       (level := .state) (statute := s!"Wis. Stat. § 77.9972(1): 3 cents/kWh; {g.year}")]

-- snippet 401c9328
-- USC-US-CNTY-401c9328 | Md. Code, Tax-Prop. § 9-105(n)(1)-(2)
def r_401c9328 (g : CanonGlobal) : List Charge :=
  match input g "mdHomesteadCreditRecapture" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .propertyRecurrent s!"Maryland county homestead credit recapture and penalty" (pos (intField o "creditAmount")) id
       (fun x => x + if boolField o "willful" then bpOf x 2500 else 0)
       (level := .local) (statute := s!"Md. Code, Tax-Prop. § 9-105(n)(1)-(2): 100% recapture plus 25% willful penalty; {g.year}")]

-- snippet 40e158c1
-- USC-SD-40e158c1 | S.D. Codified Laws § 10-43-4
def r_40e158c1 (g : CanonGlobal) : List Charge :=
  match input g "sdBankFranchiseMinimum" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .cit s!"South Dakota bank franchise minimum tax" (pos (intField o "returns")) id
       (fun x => if x <= 0 then 0 else max (x * 200) ((pos (intField o "netIncome")) * 600 / 10000))
       (level := .state) (statute := s!"S.D. Codified Laws § 10-43-4; {g.year}")]

-- snippet 4131d3f7
-- USC-OR-4131d3f7 | ORS 317.061; ORS 318.020
def r_4131d3f7 (g : CanonGlobal) : List Charge :=
  match input g "orCorporateIncome" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .cit s!"Oregon corporate excise and income tax" (pos (intField o "corpTaxableIncome")) id
       (fun x => bpOf (min x 1000000) 660 + bpOf (max (x - 1000000) 0) 760)
       (level := .state) (statute := s!"ORS 317.061; ORS 318.020; {g.year}")]

-- snippet 4134eca2
-- USC-DE-4134eca2 | 8 Del. C. § 503
def r_4134eca2 (g : CanonGlobal) : List Charge :=
  match input g "deCorpFranchise" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .cit s!"Delaware corporate franchise tax" (pos (intField o "authorizedShares")) id
       (fun x =>
         let authTax := if x <= 5000 then 175 else if x <= 10000 then 250 else min 200000 (250 + ((x - 1) / 10000) * 85)
         if has o "assumedParCapital" then
           let cap := max (intField o "assumedParCapital") 0
           let parTax := min 200000 (max 400 (((cap + 999999) / 1000000) * 400))
           min authTax parTax
         else authTax)
       (level := .state) (statute := s!"8 Del. C. § 503(a), (c); {g.year}")]

-- snippet 41e65a78
-- USC-GA-41e65a78 | O.C.G.A. § 48-5C-1(d)
def r_41e65a78 (g : CanonGlobal) : List Charge :=
  match input g "gaNewResidentTavt" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .transactions s!"Georgia new resident title ad valorem tax" (pos (intField o "vehicleFMV")) id (fun x => if boolField o "newGaResident" then x * 300 / 10000 else x * 700 / 10000)
       (level := .state) (statute := s!"O.C.G.A. § 48-5C-1(d): 3.0% new resident TAVT; {g.year}")]

-- snippet 453c432e
-- USC-OR-453c432e | ORS 323.030, 323.031
def r_453c432e (g : CanonGlobal) : List Charge :=
  match input g "orCigaretteExcise" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Oregon cigarette excise tax" (pos (intField o "cigarettePacks")) id (fun x => x * 333 / 100)
       (level := .state) (statute := s!"ORS 323.030, 323.031: $3.33 per pack; {g.year}")]

-- snippet 47a5dad7
-- USC-WY-47a5dad7 | W.S. 39-15-203(a)(vi), 39-15-204(a)(vii)
def r_47a5dad7 (g : CanonGlobal) : List Charge :=
  match input g "wyMunicipalSalesTax" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let req := if intField o "rateBp" > 0 then (intField o "rateBp" / 25) * 25 else 100
    let r := min req 100
    [charge .salesTax s!"Wyoming municipal sales tax" (pos (intField o "price")) id
       (fun x => x * r / 10000)
       (level := .local) (statute := s!"W.S. 39-15-203(a)(vi), 39-15-204(a)(vii); {g.year}")]

-- snippet 48d1c2d0
-- USC-GA-48d1c2d0 | O.C.G.A. § 48-7-21
def r_48d1c2d0 (g : CanonGlobal) : List Charge :=
  match input g "gaCorporateIncome" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .cit s!"Georgia corporate income tax" (pos (intField o "gaTaxableNetIncome")) id (fun x => x * 499 / 10000)
       (level := .state) (statute := s!"O.C.G.A. § 48-7-21: 4.99% corporate income tax; {g.year}")]

-- snippet 4972e175
-- USC-US-CNTY-4972e175 | Wake County, NC FY2027 Budget Ord. § 2(B); N.C. Gen. Stat. ch. 105, art. 40
def r_4972e175 (g : CanonGlobal) : List Charge :=
  match input g "ncWakeArt40SalesTax" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Wake County, NC Article 40 local sales and use tax" (pos (intField o "taxableSales")) id (fun x => bpOf x 50)
       (level := .local) (statute := s!"Wake County, NC FY2027 Budget Ord. § 2(B); N.C. Gen. Stat. ch. 105, art. 40; {g.year}")]

-- snippet 4c7a91a6
-- USC-US-CNTY-4c7a91a6 | DeSoto County, MS Board Minutes Sep. 2, 2025 Item G.1.b
def r_4c7a91a6 (g : CanonGlobal) : List Charge :=
  match input g "msDesotoEduLevy2025" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .propertyRecurrent s!"DeSoto County, MS FY2025-26 education mills levy" (pos (intField o "assessedValue")) id (fun x => x * 4649 / 100000)
       (level := .local) (statute := s!"DeSoto County, MS Board Minutes Sep. 2, 2025 Item G.1.b; {g.year}")]

-- snippet 4d0b1f5d
-- USC-SD-4d0b1f5d | S.D. Codified Laws §§ 10-46-69, 10-46-69.1, 10-46-69.2
def r_4d0b1f5d (g : CanonGlobal) : List Charge :=
  match input g "sdTelecomUseTax" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"South Dakota telecom use tax" (pos (intField o "price")) id
       (fun x => if boolField o "exempt" then 0 else x * 420 / 10000)
       (level := .state) (statute := s!"S.D. Codified Laws §§ 10-46-69, 10-46-69.1, 10-46-69.2; {g.year}")]

-- snippet 4e4a563b
-- USC-IN-4e4a563b | DOR Rates, Fees & Penalties (Waste Tire Fee)
def r_4e4a563b (g : CanonGlobal) : List Charge :=
  match input g "inWasteTireFee" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Indiana waste tire management fee" (pos (intField o "newTires")) id (fun x => x * 25 / 100)
       (level := .state) (statute := s!"IN DOR Rates, Fees & Penalties: $0.25 per new tire waste tire management fee; {g.year}")]

-- snippet 4e548cad
-- USC-AL-4e548cad | Ala. Code § 40-23-2(5)
def r_4e548cad (g : CanonGlobal) : List Charge :=
  match input g "alVendingFoodSales" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Alabama vending machine food sales tax" (pos (intField o "price")) id
       (fun x => x * 300 / 10000)
       (level := .state) (statute := s!"Ala. Code § 40-23-2(5); {g.year}")]

-- snippet 4ee4a41c
-- USC-VA-4ee4a41c | Va. Code Ann. § 58.1-803(A), (F)
def r_4ee4a41c (g : CanonGlobal) : List Charge :=
  match input g "vaMortgageRecordation" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .transactions s!"Virginia mortgage recordation tax" (pos (intField o "principal")) id
       (fun x =>
         let t1 := min x 10000000
         let t2 := min (max (x - 10000000) 0) 10000000
         let t3 := min (max (x - 20000000) 0) 10000000
         let t4 := min (max (x - 30000000) 0) 10000000
         let t5 := max (x - 40000000) 0
         (t1 * 25 + t2 * 22 + t3 * 19 + t4 * 16 + t5 * 13) / 10000)
       (level := .state) (statute := s!"Va. Code Ann. § 58.1-803(A), (F); {g.year}")]

-- snippet 4fa45807
-- USC-GA-4fa45807 | O.C.G.A. § 48-6-60 et seq.
def r_4fa45807 (g : CanonGlobal) : List Charge :=
  match input g "gaIntangibleRecording" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let term := intField o "termYears"
    let amt := if term > 0 then if term <= 3 then 0 else pos (intField o "noteAmount") else pos (intField o "noteAmount")
    [charge .transactions s!"Georgia intangible recording tax" amt id
       (fun x => if x > 0 then min (((x + 499) / 500) * 3 / 2) 25000 else 0)
       (level := .state) (statute := s!"O.C.G.A. § 48-6-60 et seq.: $1.50 per $500, $25,000 max; {g.year}")]

-- snippet 534df339
-- USC-WY-534df339 | W.S. 39-15-107(b)(xi)
def r_534df339 (g : CanonGlobal) : List Charge :=
  match input g "wyVendorSalesRemittance" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let paidDay := intField o "paidByDay"
    let timely := (paidDay > 0 && paidDay <= 15) || boolField o "timelyRemitted"
    [charge .salesTax s!"Wyoming vendor sales tax remittance" (pos (intField o "taxDue")) id
       (fun x =>
         let cred := if timely then min 500 (x * 195 / 10000) else 0
         max (x - cred) 0)
       (level := .state) (statute := s!"W.S. 39-15-107(b)(xi); {g.year}")]

-- snippet 586edd4f
-- USC-IN-586edd4f | DOR Rates, Fees & Penalties (Est. & Info Return Penalties)
def r_586edd4f (g : CanonGlobal) : List Charge :=
  match input g "inEstAndInfoPenalty" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .other s!"Indiana estimated and information return penalty"
       (pos (intField o "estimatedTaxUnderpaid") + pos (intField o "infoReturnsLate") + pos (intField o "zeroLiabilityDaysLate") + pos (intField o "lateK1Count")) id (fun b =>
      if b <= 0 then 0
      else
        pos (intField o "estimatedTaxUnderpaid") * 1000 / 10000 +
        min (pos (intField o "infoReturnsLate") * 10) 25000 +
        min (pos (intField o "zeroLiabilityDaysLate") * 10) 250 +
        pos (intField o "lateK1Count") * 10)
       (level := .state) (statute := s!"IN DOR Rates, Fees & Penalties: 10% estimated underpayment, $10/form info return, pass-through late penalties; {g.year}")]

-- snippet 59b3cd7e
-- USC-US-CNTY-59b3cd7e | Wake County, NC FY2027 Solid Waste Operating Fund Ord. § 1
def r_59b3cd7e (g : CanonGlobal) : List Charge :=
  match input g "ncWakeWasteFee" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .propertyRecurrent s!"Wake County, NC Residential Waste Reduction fee" (pos (intField o "households")) id (fun x => x * 20)
       (level := .local) (statute := s!"Wake County, NC FY2027 Solid Waste Operating Fund Ord. § 1; {g.year}")]

-- snippet 5a2201b0
-- USC-ND-5a2201b0 | N.D.C.C. Ch. 57-38.1
def r_5a2201b0 (g : CanonGlobal) : List Charge :=
  match input g "ndApportionedCorpIncome" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .cit s!"North Dakota apportioned corporate income tax" (pos (intField o "taxableIncome")) id
       (fun x =>
         let factorBp := if boolField o "singleSalesElection" then intField o "salesBp"
           else (intField o "propertyBp" + intField o "payrollBp" + intField o "salesBp") / 3
         let ndInc := bpOf x (max factorBp 0)
         ((min ndInc 25000) * 141 + (max ((min ndInc 50000) - 25000) 0) * 355 + (max (ndInc - 50000) 0) * 431) / 10000)
       (level := .state) (statute := s!"N.D.C.C. §§ 57-38.1-09(1), (4), 57-38-30; {g.year}")]

-- snippet 5b7441d8
-- USC-SD-5b7441d8 | S.D. Codified Laws § 10-43-4(3)
def r_5b7441d8 (g : CanonGlobal) : List Charge :=
  match input g "sdBankFranchiseTier3" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .cit s!"South Dakota bank franchise tax tier 3" (pos (intField o "netIncome")) id
       (fun x => (min (max (x - 425000000) 0) 25000000) * 400 / 10000)
       (level := .state) (statute := s!"S.D. Codified Laws § 10-43-4(3); {g.year}")]

-- snippet 5beab348
-- USC-AL-5beab348 | Ala. Code §§ 40-23-1(a)(20), 40-23-60 (HB479)
def r_5beab348 (g : CanonGlobal) : List Charge :=
  match input g "alSnapFoodGroceryTax" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Alabama SNAP-eligible food grocery tax" (pos (intField o "price")) id
       (fun x =>
         let suspended := g.year == 2026 && (intField o "month" == 5 || intField o "month" == 6)
         let rate :=
           if !boolField o "snapEligible" then 400
           else if suspended then 0
           else if g.year == 2025 && intField o "month" < 9 then 300
           else 200
         x * rate / 10000)
       (level := .state) (statute := s!"Ala. Code §§ 40-23-1(a)(20), 40-23-60; {g.year}")]

-- snippet 5d8aec68
-- USC-RI-5d8aec68 | R.I. Gen. Laws § 44-11-2
def r_5d8aec68 (g : CanonGlobal) : List Charge :=
  match input g "riBusinessCorpTax" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .cit s!"Rhode Island business corporation tax" (pos (intField o "corporateIncome")) id (fun x => max 400 (bpOf x 700))
       (level := .state) (statute := s!"R.I. Gen. Laws § 44-11-2(a), (e): 7% net income, $400 min; {g.year}")]

-- snippet 5f2bda7f
-- USC-ND-5f2bda7f | N.D.C.C. Ch. 57-34
def r_5f2bda7f (g : CanonGlobal) : List Charge :=
  match input g "ndTelecomTax" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"North Dakota telecommunications carrier tax" (pos (intField o "adjustedGrossReceipts")) id (fun x => bpOf x 250)
       (level := .state) (statute := s!"N.D.C.C. § 57-34-03(1): 2.5% of adjusted gross receipts; {g.year}")]

-- snippet 5f8247c2
-- USC-VA-5f8247c2 | Va. Code Ann. Title 58.1, Ch. 10 & Ch. 22
def r_5f8247c2 (g : CanonGlobal) : List Charge :=
  match input g "vaExcise" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let gasExcise := if g.year == 2025 then 317 else 326
    let gasWholesale := if g.year == 2025 then 93 else 96
    [charge .excise s!"Virginia cigarette excise tax" (pos (intField o "cigarettePacks")) id (fun x => x * 60 / 100)
       (level := .state) (statute := s!"Va. Code Ann. § 58.1-1001: $0.60/pack; {g.year}"),
     charge .excise s!"Virginia heated tobacco excise tax" (pos (intField o "heatedPacks")) id (fun x => x * 45 / 100)
       (level := .state) (statute := s!"Va. Code Ann. § 58.1-1001: $0.45/pack; {g.year}"),
     charge .excise s!"Virginia moist snuff excise tax" (pos (intField o "snuffOunces")) id (fun x => x * 36 / 100)
       (level := .state) (statute := s!"Va. Code Ann. § 58.1-1021.02: $0.36/oz; {g.year}"),
     charge .excise s!"Virginia other tobacco products excise tax" (pos (intField o "otpWholesale")) id (fun x => bpOf x 2000)
       (level := .state) (statute := s!"Va. Code Ann. § 58.1-1021.02: 20% wholesale; {g.year}"),
     charge .excise s!"Virginia liquid nicotine excise tax" (pos (intField o "vapeMl")) id (fun x => x * 11 / 100)
       (level := .state) (statute := s!"Va. Code Ann. § 58.1-1021.02: $0.11/mL; {g.year}"),
     charge .excise s!"Virginia motor fuel excise tax" (pos (intField o "gasGallons")) id (fun x => x * (gasExcise + gasWholesale) / 1000)
       (level := .state) (statute := s!"Va. Code Ann. §§ 58.1-2217, 58.1-2295; {g.year}")]

-- snippet 61ba9b27
-- USC-KS-61ba9b27 | K.S.A. 79-3310; 79-3408; 79-4101; 79-4217
def r_61ba9b27 (g : CanonGlobal) : List Charge :=
  match input g "ksExcise" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Kansas cigarette excise tax" (pos (intField o "cigarettePacks")) id (fun x => x * 129 / 100)
       (level := .state) (statute := s!"K.S.A. 79-3310: $1.29 per 20-pack; {g.year}"),
     charge .excise s!"Kansas liquor enforcement tax" (pos (intField o "liquorReceipts")) id (fun x => bpOf x 800)
       (level := .state) (statute := s!"K.S.A. 79-4101: 8% gross receipts; {g.year}"),
     charge .excise s!"Kansas oil and gas severance tax" (pos (intField o "oilGasValue")) id (fun x => bpOf x 800)
       (level := .state) (statute := s!"K.S.A. 79-4217: 8% gross value; {g.year}"),
     charge .excise s!"Kansas coal severance tax" (pos (intField o "coalTons")) id (fun x => x)
       (level := .state) (statute := s!"K.S.A. 79-4217: $1 per ton; {g.year}")]

-- snippet 61dffcc9
-- USC-AL-61dffcc9 | Ala. Code § 40-23-61(d) (HB386)
def r_61dffcc9 (g : CanonGlobal) : List Charge :=
  match input g "alGroceryFoodUseTax" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Alabama grocery food use tax" (pos (intField o "price")) id
       (fun x =>
         let rate := if g.year == 2025 && intField o "month" < 9 then 300 else 200
         x * rate / 10000)
       (level := .state) (statute := s!"Ala. Code § 40-23-61(d); {g.year}")]

-- snippet 61f17057
-- USC-WY-61f17057 | W.S. 39-15-203(a)(v), 39-15-204(a)(iv), (vi)
def r_61f17057 (g : CanonGlobal) : List Charge :=
  match input g "wyCountyEconDevTax" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let avail := max (300 - max (intField o "otherCountyRateBp") 0) 0
    let req := if intField o "rateBp" > 0 then (intField o "rateBp" / 25) * 25 else 100
    let r := min (min req 100) avail
    [charge .salesTax s!"Wyoming county economic development sales tax" (pos (intField o "price")) id
       (fun x => x * r / 10000)
       (level := .local) (statute := s!"W.S. 39-15-203(a)(v), 39-15-204(a)(iv), (vi); {g.year}")]

-- snippet 6204c465
-- USC-ND-6204c465 | N.D.C.C. § 57-38-01.4
def r_6204c465 (g : CanonGlobal) : List Charge :=
  match input g "ndScorpEntityTax" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .cit s!"North Dakota S-corporation entity-level income tax" (pos (intField o "federallyTaxedIncome")) id
       (fun x => ((min x 25000) * 141 + (max ((min x 50000) - 25000) 0) * 355 + (max (x - 50000) 0) * 431) / 10000)
       (level := .state) (statute := s!"N.D.C.C. §§ 57-38-01.4(1)-(2), 57-38-30; {g.year}")]

-- snippet 66a0c4f8
-- USC-WY-66a0c4f8 | W.S. 39-15-103(a)(i)(A), (K)
def r_66a0c4f8 (g : CanonGlobal) : List Charge :=
  match input g "wyWellSiteServices" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Wyoming well-site services sales tax" (pos (intField o "price")) id (fun x => x * 400 / 10000)
       (level := .state) (statute := s!"W.S. 39-15-103(a)(i)(A), (K); {g.year}")]

-- snippet 67338eb9
-- USC-SD-67338eb9 | S.D. Codified Laws § 10-43-4(1)
def r_67338eb9 (g : CanonGlobal) : List Charge :=
  match input g "sdBankFranchiseTier1" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .cit s!"South Dakota bank franchise tax tier 1" (pos (intField o "netIncome")) id
       (fun x => (min x 400000000) * 600 / 10000)
       (level := .state) (statute := s!"S.D. Codified Laws § 10-43-4(1); {g.year}")]

-- snippet 68312f20
-- USC-AZ-68312f20 | A.R.S. § 42-5155
def r_68312f20 (g : CanonGlobal) : List Charge :=
  match input g "azUseTax" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Arizona state use tax" (pos (intField o "outOfStatePurchases")) id (fun x => bpOf x 560)
       (level := .state) (statute := s!"A.R.S. § 42-5155: 5.6% use tax; {g.year}")]

-- snippet 684b69fb
-- USC-WI-684b69fb | Wis. Stat. §§ 77.9961(1m), 77.9962
def r_684b69fb (g : CanonGlobal) : List Charge :=
  match input g "wiDryCleaningFee" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Wisconsin dry cleaning facility license fee" (pos (intField o "dryCleaningSales")) id (fun x => bpOf x 280)
       (level := .state) (statute := s!"Wis. Stat. § 77.9961(1m): 2.8% gross receipts; {g.year}"),
     charge .excise s!"Wisconsin perchloroethylene dry cleaning fee" (pos (intField o "percGallons")) id (fun x => x * 5)
       (level := .state) (statute := s!"Wis. Stat. § 77.9962(1): $5 per gal; {g.year}"),
     charge .excise s!"Wisconsin dry cleaning solvent fee" (pos (intField o "otherSolventGallons")) id (fun x => x * 75 / 100)
       (level := .state) (statute := s!"Wis. Stat. § 77.9962(2): $0.75 per gal; {g.year}")]

-- snippet 68d51045
-- USC-AZ-68d51045 | A.R.S. § 42-5010(A)(1)(a)-(k)
def r_68d51045 (g : CanonGlobal) : List Charge :=
  match input g "azTptGeneralClass" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Arizona general classification TPT" (pos (intField o "grossIncome")) id (fun x => x * 500 / 10000)
       (level := .state) (statute := s!"A.R.S. § 42-5010(A)(1)(a)-(k): 5.0% base TPT; {g.year}")]

-- snippet 69e419e2
-- USC-AZ-69e419e2 | A.R.S. § 42-5010.01(A)
def r_69e419e2 (g : CanonGlobal) : List Charge :=
  match input g "azEducationTpt" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Arizona education TPT increment" (pos (intField o "taxableSales")) id (fun x => bpOf x 60)
       (level := .state) (statute := s!"A.R.S. § 42-5010.01(A): 0.6% education TPT; {g.year}")]

-- snippet 6aa05ce0
-- USC-AL-6aa05ce0 | Ala. Code § 40-23-2(3)
def r_6aa05ce0 (g : CanonGlobal) : List Charge :=
  match input g "alMachinerySales" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Alabama manufacturing machinery sales tax" (pos (intField o "price")) id
       (fun x => x * 150 / 10000)
       (level := .state) (statute := s!"Ala. Code § 40-23-2(3); {g.year}")]

-- snippet 6b33e3ca
-- USC-WY-6b33e3ca | W.S. 39-15-103(a)(i)(A), (P), (c)(ii)
def r_6b33e3ca (g : CanonGlobal) : List Charge :=
  match input g "wyDigitalProductSales" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Wyoming specified digital products sales tax" (pos (intField o "price")) id (fun x => x * 400 / 10000)
       (level := .state) (statute := s!"W.S. 39-15-103(a)(i)(A), (P), (c)(ii); {g.year}")]

-- snippet 6b8962f8
-- USC-AL-6b8962f8 | Ala. Code § 40-23-2(6); HB527 § 2
def r_6b8962f8 (g : CanonGlobal) : List Charge :=
  match input g "alFoodSalesHoliday2026" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Alabama state food sales tax" (pos (intField o "price")) id
       (fun x =>
         let suspended := g.year == 2026 && (intField o "month" == 5 || intField o "month" == 6 || boolField o "mayJuneSuspension")
         if suspended then 0 else x * 200 / 10000)
       (level := .state) (statute := s!"Ala. Code § 40-23-2(6); HB527 § 2; {g.year}")]

-- snippet 6e3a95fb
-- USC-IN-6e3a95fb | IN BMV Excise Tax Information (Mini-Truck)
def r_6e3a95fb (g : CanonGlobal) : List Charge :=
  match input g "inMiniTruckExcise" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Indiana mini-truck vehicle excise tax" (pos (intField o "vehicles")) id (fun x => x * 30)
       (level := .state) (statute := s!"IN BMV Excise Tax Information: $30.00 mini-truck flat annual vehicle excise tax; {g.year}")]

-- snippet 6e724e1f
-- USC-SD-6e724e1f | S.D. Codified Laws § 10-43-4(5)
def r_6e724e1f (g : CanonGlobal) : List Charge :=
  match input g "sdBankFranchiseTier5" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .cit s!"South Dakota bank franchise tax tier 5" (pos (intField o "netIncome")) id
       (fun x => (min (max (x - 475000000) 0) 25000000) * 200 / 10000)
       (level := .state) (statute := s!"S.D. Codified Laws § 10-43-4(5); {g.year}")]

-- snippet 719aa5d7
-- USC-WY-719aa5d7 | W.S. 39-17-307(b)(iii)
def r_719aa5d7 (g : CanonGlobal) : List Charge :=
  match input g "wyBulkAltFuelExcise" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Wyoming bulk alternative fuel excise tax" (pos (intField o "gallons")) id
       (fun x =>
         let netGal := if x >= 35 && boolField o "hasBulkPlant" then x * 99 / 100 else x
         netGal * 24 / 100)
       (level := .state) (statute := s!"W.S. 39-17-307(b)(iii); {g.year}")]

-- snippet 72f8e7c4
-- USC-GA-72f8e7c4 | O.C.G.A. §§ 48-6-1 to 48-6-10
def r_72f8e7c4 (g : CanonGlobal) : List Charge :=
  match input g "gaRealEstateTransfer" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .transactions s!"Georgia real estate transfer tax" (pos (intField o "realEstateSalePrice")) id (fun x =>
      if x <= 100 then 0
      else if x <= 1000 then 1
      else (100 + ((x - 1000 + 99) / 100) * 10) / 100)
       (level := .state) (statute := s!"O.C.G.A. §§ 48-6-1 to 48-6-10: $1 first $1,000 plus $0.10 per $100; {g.year}")]

-- snippet 78928401
-- USC-WY-78928401 | W.S. 39-17-304(a), 39-17-301(a)(xxv)
def r_78928401 (g : CanonGlobal) : List Charge :=
  match input g "wyAlternativeFuelExcise" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Wyoming alternative motor vehicle fuel tax" (pos (intField o "gallons")) id (fun x => x * 24 / 100)
       (level := .state) (statute := s!"W.S. 39-17-304(a), 39-17-301(a)(xxv); {g.year}")]

-- snippet 7a8e0f68
-- USC-AL-7a8e0f68 | Ala. Code § 40-23-2(4)
def r_7a8e0f68 (g : CanonGlobal) : List Charge :=
  match input g "alVehicleSales" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Alabama automotive vehicle sales tax" (pos (intField o "price")) id
       (fun x => if boolField o "exemptExport" then 0 else x * 200 / 10000)
       (level := .state) (statute := s!"Ala. Code § 40-23-2(4); {g.year}")]

-- snippet 7aa0d0a1
-- USC-SD-7aa0d0a1 | S.D. Codified Laws § 10-43-4(2)
def r_7aa0d0a1 (g : CanonGlobal) : List Charge :=
  match input g "sdBankFranchiseTier2" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .cit s!"South Dakota bank franchise tax tier 2" (pos (intField o "netIncome")) id
       (fun x => (min (max (x - 400000000) 0) 25000000) * 500 / 10000)
       (level := .state) (statute := s!"S.D. Codified Laws § 10-43-4(2); {g.year}")]

-- snippet 7b2dfc33
-- USC-VA-7b2dfc33 | Va. Code Ann. § 58.1-2402(A)(1)-(2)
def r_7b2dfc33 (g : CanonGlobal) : List Charge :=
  match input g "vaMopedAtvSales" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Virginia ATV and moped sales tax" (pos (intField o "price")) id
       (fun x =>
         let rate := if boolField o "historicTriangle" then 700 else if boolField o "regional" then 600 else 530
         x * rate / 10000)
       (level := .state) (statute := s!"Va. Code Ann. § 58.1-2402(A)(1)-(2); {g.year}")]

-- snippet 7bef53ec
-- USC-WI-7bef53ec | Wis. Stat. § 77.22
def r_7bef53ec (g : CanonGlobal) : List Charge :=
  match input g "wiRealEstateTransfer" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .transactions s!"Wisconsin real estate transfer fee" (pos (intField o "price")) id
       (fun x => if x <= 1000 then 0 else ((x + 99) / 100) * 30 / 100)
       (level := .state) (statute := s!"Wis. Stat. §§ 77.22(1), 77.25: $0.30 per $100; {g.year}")]

-- snippet 7c286cbf
-- USC-GA-7c286cbf | O.C.G.A. § 48-5C-1(d)
def r_7c286cbf (g : CanonGlobal) : List Charge :=
  match input g "gaFamilyTransferTavt" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .transactions s!"Georgia family transfer title ad valorem tax" (pos (intField o "vehicleFMV")) id (fun x => if boolField o "familyTransfer" then x * 50 / 10000 else x * 700 / 10000)
       (level := .state) (statute := s!"O.C.G.A. § 48-5C-1(d): 0.5% family transfer or inheritance TAVT; {g.year}")]

-- snippet 7cd945b7
-- USC-ND-7cd945b7 | N.D.C.C. § 57-38-01.3
def r_7cd945b7 (g : CanonGlobal) : List Charge :=
  match input g "ndCorpModifiedIncome" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .cit s!"North Dakota modified corporate income tax"
       (pos (intField o "federalTaxableIncome" + intField o "addbacks" - intField o "subtractions")) id
       (fun x => ((min x 25000) * 141 + (max ((min x 50000) - 25000) 0) * 355 + (max (x - 50000) 0) * 431) / 10000)
       (level := .state) (statute := s!"N.D.C.C. §§ 57-38-01.3(1), 57-38-30; {g.year}")]

-- snippet 8105a514
-- USC-IN-8105a514 | DOR Rates, Fees & Penalties (Bad Check & Dealer Fees)
def r_8105a514 (g : CanonGlobal) : List Charge :=
  match input g "inBadCheckDealerFee" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .other s!"Indiana bad check penalty and dealer registration fee"
       (pos (intField o "badChecks" + intField o "dealerRegistrations")) id
       (fun x => if x <= 0 then 0 else (max (intField o "badChecks") 0) * 35 + (max (intField o "dealerRegistrations") 0) * 25)
       (level := .state) (statute := s!"IN DOR Rates, Fees & Penalties; {g.year}")]

-- snippet 828b4d05
-- USC-WY-828b4d05 | W.S. 39-15-203(a)(ii), 39-15-204(a)(ii)
def r_828b4d05 (g : CanonGlobal) : List Charge :=
  match input g "wyLocalLodgingTax" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let r := min (if intField o "rateBp" > 0 then (intField o "rateBp" / 100) * 100 else 200) 200
    [charge .excise s!"Wyoming local lodging excise tax" (pos (intField o "price")) id
       (fun x => x * r / 10000)
       (level := .local) (statute := s!"W.S. 39-15-203(a)(ii), 39-15-204(a)(ii); {g.year}")]

-- snippet 845f17d8
-- USC-US-CNTY-845f17d8 | DeSoto County, MS Board Minutes Sep. 2, 2025 Item G.1.b
def r_845f17d8 (g : CanonGlobal) : List Charge :=
  match input g "msDesotoFireLevy2025" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .propertyRecurrent s!"DeSoto County, MS fire district ad valorem levy" (pos (intField o "assessedValue")) id (fun x => x * 275 / 100000)
       (level := .local) (statute := s!"DeSoto County, MS Board Minutes Sep. 2, 2025 Item G.1.b; {g.year}")]

-- snippet 867e4967
-- USC-AZ-867e4967 | A.R.S. § 42-3052(5)
def r_867e4967 (g : CanonGlobal) : List Charge :=
  match input g "azCigaretteBaseTax" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Arizona cigarette base luxury tax" (pos (intField o "cigarettes")) id (fun x => x * 9 / 1000)
       (level := .state) (statute := s!"A.R.S. § 42-3052(5): $0.009 per cigarette; {g.year}")]

-- snippet 8701a4b5
-- USC-VA-8701a4b5 | Va. Code Ann. § 58.1-400
def r_8701a4b5 (g : CanonGlobal) : List Charge :=
  match input g "vaCorporateIncome" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .cit s!"Virginia corporate income tax" (pos (intField o "taxableIncome")) id
       (fun x => x * 600 / 10000)
       (level := .state) (statute := s!"Va. Code Ann. § 58.1-400; {g.year}")]

-- snippet 8703eccf
-- USC-VA-8703eccf | Va. Code Ann. § 58.1-802(A)-(B)
def r_8703eccf (g : CanonGlobal) : List Charge :=
  match input g "vaGrantorTax" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .transactions s!"Virginia grantor realty transfer tax" (pos (intField o "consideration")) id
       (fun x => if x <= 100 then 0 else ((x + 499) / 500) * 50 / 100)
       (level := .state) (statute := s!"Va. Code Ann. § 58.1-802(A)-(B); {g.year}")]

-- snippet 873ce667
-- USC-GA-873ce667 | O.C.G.A. § 48-8-2(8); § 48-8-3
def r_873ce667 (g : CanonGlobal) : List Charge :=
  match input g "gaRemoteSellerSales" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Georgia remote seller sales tax" (pos (intField o "sales" - intField o "exemptPrescriptionDrugs" - intField o "exemptManufacturingEnergy")) id (fun x => if intField o "remoteSellerSales" > 100000 || intField o "remoteTransactions" >= 200 then x * 400 / 10000 else 0)
       (level := .state) (statute := s!"O.C.G.A. § 48-8-2(8), § 48-8-3: 4% remote seller nexus and exemptions; {g.year}")]

-- snippet 89602a8a
-- USC-SD-89602a8a | S.D. Codified Laws §§ 32-5B-19(1), 10-45-5
def r_89602a8a (g : CanonGlobal) : List Charge :=
  match input g "sdVehicleLease" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let exempt := intField o "leaseDays" > 28
    [charge .excise s!"South Dakota leased vehicle tax" (pos (intField o "price")) id
       (fun x => if exempt then 0 else bpOf x 840)
       (level := .state) (statute := s!"S.D. Codified Laws §§ 32-5B-19(1), 32-5B-20, 10-45-5; {g.year}")]

-- snippet 8999e2f4
-- USC-ND-8999e2f4 | N.D.C.C. § 57-38-30
def r_8999e2f4 (g : CanonGlobal) : List Charge :=
  match input g "ndCorpIncome" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .cit s!"North Dakota corporate income tax" (pos (intField o "taxableIncome")) id
       (fun x => ((min x 25000) * 141 + (max ((min x 50000) - 25000) 0) * 355 + (max (x - 50000) 0) * 431) / 10000)
       (level := .state) (statute := s!"N.D.C.C. § 57-38-30(1)-(3); {g.year}")]

-- snippet 8a8440e8
-- USC-WY-8a8440e8 | W.S. 39-15-202(a), 39-15-204(a)(iii)-(v)
def r_8a8440e8 (g : CanonGlobal) : List Charge :=
  match input g "wySpecificResortSalesTax" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let countyAvail := max (300 - max (intField o "otherCountyRateBp") 0) 0
    let specReq := if intField o "specificPurposeRateBp" > 0 then intField o "specificPurposeRateBp" else if intField o "resortRateBp" > 0 then 0 else 100
    let specRate := min (max specReq 0) (min 200 countyAvail)
    let resortRate := min ((max (intField o "resortRateBp") 0 / 50) * 50) 300
    let r := specRate + resortRate
    [charge .salesTax s!"Wyoming specific purpose and resort district sales tax" (pos (intField o "price")) id
       (fun x => x * r / 10000)
       (level := .local) (statute := s!"W.S. 39-15-202(a), 39-15-204(a)(iii)-(v); {g.year}")]

-- snippet 8c025e99
-- USC-WY-8c025e99 | W.S. 39-17-303(a)(iii), 39-17-304(a)(iv)
def r_8c025e99 (g : CanonGlobal) : List Charge :=
  match input g "wyEvFastChargeExcise" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Wyoming DC fast charging electricity excise tax" (pos (intField o "kwh")) id
       (fun x => if g.year < 2026 || boolField o "beforeJuly2026" then 0 else x * 35 / 1000)
       (level := .state) (statute := s!"W.S. 39-17-303(a)(iii), 39-17-304(a)(iv); {g.year}")]

-- snippet 8d69262c
-- USC-IN-8d69262c | IN BMV Excise Tax Information (Motor Driven Cycle)
def r_8d69262c (g : CanonGlobal) : List Charge :=
  match input g "inMdcExcise" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Indiana motor driven cycle excise tax" (pos (intField o "vehicles")) id (fun x => x * 10)
       (level := .state) (statute := s!"IN BMV Excise Tax Information: $10.00 motor driven cycle annual excise tax; {g.year}")]

-- snippet 8e430fc2
-- USC-KY-8e430fc2 | KRS 141.0401
def r_8e430fc2 (g : CanonGlobal) : List Charge :=
  match input g "kyLlet" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .cit s!"Kentucky limited liability entity tax" (pos (intField o "kyGrossReceipts")) id
       (fun x =>
         let rTax := if x <= 3000000 then 0 else if x < 6000000 then (x - 3000000) * 190 / 100000 else x * 95 / 100000
         if has o "kyGrossProfits" then
           let p := max (intField o "kyGrossProfits") 0
           let pTax := if p <= 3000000 then 0 else if p < 6000000 then (p - 3000000) * 150 / 10000 else bpOf p 75
           max 175 (min rTax pTax)
         else max 175 rTax)
       (level := .state) (statute := s!"KRS 141.0401; {g.year}")]

-- snippet 93cf6a4c
-- USC-AZ-93cf6a4c | A.R.S. § 42-3052(2)-(3)
def r_93cf6a4c (g : CanonGlobal) : List Charge :=
  match input g "azWineLuxuryTax" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Arizona wine luxury tax" (pos (intField o "gallons")) id (fun x => if intField o "abvPercent" > 24 then x * 4 else x * 84 / 100)
       (level := .state) (statute := s!"A.R.S. § 42-3052(2)-(3): $0.84/gal <=24% ABV, $0.25/8oz >24% ABV; {g.year}")]

-- snippet 96046175
-- USC-WI-96046175 | Wis. Stat. § 139.02
def r_96046175 (g : CanonGlobal) : List Charge :=
  match input g "wiMaltBeverageExcise" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Wisconsin fermented malt beverage tax" (pos (intField o "maltBeverageBarrels")) id
       (fun x => if boolField o "smallProducer" then (min x 50000) + (max (x - 50000) 0) * 2 else x * 2)
       (level := .state) (statute := s!"Wis. Stat. § 139.02(1)-(2); {g.year}")]

-- snippet 966dba00
-- USC-US-CNTY-966dba00 | DeSoto County, MS Board Minutes Sep. 2, 2025 Item G.1.b
def r_966dba00 (g : CanonGlobal) : List Charge :=
  match input g "msDesotoCombinedLevy2025" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .propertyRecurrent s!"DeSoto County, MS combined county-wide ad valorem tax" (pos (intField o "assessedValue")) id (fun x => x * 8074 / 100000)
       (level := .local) (statute := s!"DeSoto County, MS Board Minutes Sep. 2, 2025 Item G.1.b; {g.year}")]

-- snippet 9b935761
-- USC-IN-9b935761 | IN BMV Excise Tax Information (Flat Rate $12)
def r_9b935761 (g : CanonGlobal) : List Charge :=
  match input g "inFlat12VehicleExcise" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Indiana flat rate vehicle excise tax" (pos (intField o "vehicles")) id (fun x =>
      if (intField o "modelYear" > 0 && intField o "modelYear" <= 1980) || boolField o "truckLe11000" || boolField o "motorcycle" then x * 12
      else 0)
       (level := .state) (statute := s!"IN BMV Excise Tax Information: $12.00 flat excise for <=1980 passenger, trucks <=11,000 lbs, motorcycles; {g.year}")]

-- snippet 9bb28c04
-- USC-WY-9bb28c04 | W.S. 31-3-102(a)(xxiv)
def r_9bb28c04 (g : CanonGlobal) : List Charge :=
  match input g "wyPhevDecalFee" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .other s!"Wyoming plug-in hybrid vehicle decal fee" (pos (intField o "vehicles")) id
       (fun x => if g.year < 2026 || boolField o "beforeJuly2026" then 0 else x * 50)
       (level := .state) (statute := s!"W.S. 31-3-102(a)(xxiv); {g.year}")]

-- snippet 9c48b2a6
-- USC-WY-9c48b2a6 | W.S. 31-3-102(a)(xxiii)
def r_9c48b2a6 (g : CanonGlobal) : List Charge :=
  match input g "wyEvDecalFee" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .other s!"Wyoming all-electric vehicle decal fee" (pos (intField o "vehicles")) id
       (fun x => x * (if g.year == 2025 || boolField o "beforeJuly2026" then 200 else 100))
       (level := .state) (statute := s!"W.S. 31-3-102(a)(xxiii); {g.year}")]

-- snippet a40a199e
-- USC-VA-a40a199e | Va. Code Ann. § 58.1-2402(A)(1)-(2)
def r_a40a199e (g : CanonGlobal) : List Charge :=
  match input g "vaMotorVehicleSales" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Virginia motor vehicle sales and use tax" (pos (intField o "price")) id
       (fun x =>
         if intField o "grossWeightLbs" >= 26001 then 0
         else if boolField o "manufacturedHome" then x * 300 / 10000
         else if boolField o "mobileOffice" then x * 200 / 10000
         else x * 415 / 10000)
       (level := .state) (statute := s!"Va. Code Ann. § 58.1-2402(A)(1)-(2); {g.year}")]

-- snippet a6ae318c
-- USC-WI-a6ae318c | Wis. Stat. § 77.995
def r_a6ae318c (g : CanonGlobal) : List Charge :=
  match input g "wiRentalVehicleFee" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Wisconsin state rental vehicle fee" (pos (intField o "vehicleRental")) id (fun x => bpOf x 500)
       (level := .state) (statute := s!"Wis. Stat. § 77.995: 5% rental vehicle fee; {g.year}")]

-- snippet a7fea2ec
-- USC-WI-a7fea2ec | Wis. Stat. §§ 77.981, 77.99
def r_a7fea2ec (g : CanonGlobal) : List Charge :=
  match input g "wiLocalExpoFoodBev" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Wisconsin local exposition food and beverage tax" (pos (intField o "restaurantSales")) id
       (fun x => bpOf x (if boolField o "higherDistrictRate" then 50 else 25))
       (level := .local) (statute := s!"Wis. Stat. § 77.981; {g.year}")]

-- snippet a8715716
-- USC-AR-a8715716 | Ark. Code §§ 3-7-104, 26-57-208, 26-57-801 et seq.
def r_a8715716 (g : CanonGlobal) : List Charge :=
  match input g "arAlcoholTobaccoExcise" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Arkansas cigarette excise tax" (pos (intField o "cigarettePacks")) id (fun x => x * 115 / 100)
       (level := .state) (statute := s!"Ark. Code §§ 26-57-208, 26-57-801 et seq.: $1.15 per pack; {g.year}"),
     charge .excise s!"Arkansas beer excise tax" (pos (intField o "beerGallons")) id (fun x => x * 242188 / 1000000)
       (level := .state) (statute := s!"Ark. Code § 3-7-104: $0.242188 per gal; {g.year}"),
     charge .excise s!"Arkansas wine excise tax" (pos (intField o "wineGallons")) id (fun x => x * 75 / 100)
       (level := .state) (statute := s!"Ark. Code § 3-7-104: $0.75 per gal; {g.year}"),
     charge .excise s!"Arkansas tobacco products excise tax" (pos (intField o "otpWholesale")) id (fun x => bpOf x 6800)
       (level := .state) (statute := s!"Ark. Code § 26-57-208: 68% wholesale; {g.year}")]

-- snippet a9129306
-- USC-AZ-a9129306 | A.R.S. § 42-5010(A)(1)(l)
def r_a9129306 (g : CanonGlobal) : List Charge :=
  match input g "azTptRetail" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Arizona retail TPT" (pos (intField o "taxableSales")) id (fun x => x * 500 / 10000)
       (level := .state) (statute := s!"A.R.S. § 42-5010(A)(1)(l): 5.0% base retail TPT; {g.year}")]

-- snippet a9445f38
-- USC-WI-a9445f38 | Wis. Stat. § 71.27
def r_a9445f38 (g : CanonGlobal) : List Charge :=
  match input g "wiCorpIncomeFranchise" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .cit s!"Wisconsin corporate income and franchise tax" (pos (intField o "corpNetIncome")) id (fun x => bpOf x 790)
       (level := .state) (statute := s!"Wis. Stat. § 71.27(1)-(2): 7.9%; {g.year}")]

-- snippet aa8b7e82
-- USC-WI-aa8b7e82 | Wis. Stat. § 139.03
def r_aa8b7e82 (g : CanonGlobal) : List Charge :=
  match input g "wiIntoxicatingLiquor" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Wisconsin intoxicating liquor tax" (pos (intField o "liquorLiters")) id (fun x => x * 8586 / 10000)
       (level := .state) (statute := s!"Wis. Stat. § 139.03(2m): 85.86 cents/L; {g.year}")]

-- snippet ababad05
-- USC-IN-ababad05 | DOR Rates, Fees & Penalties (Aircraft Reg/Transfer)
def r_ababad05 (g : CanonGlobal) : List Charge :=
  match input g "inAircraftRegFee" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .transactions s!"Indiana aircraft registration or transfer fee" (pos (intField o "registrations")) id (fun x => x * 10)
       (level := .state) (statute := s!"IN DOR Rates, Fees & Penalties: $10.00 aircraft registration or transfer fee (Form AE-7); {g.year}")]

-- snippet ad17a58e
-- USC-AZ-ad17a58e | A.R.S. § 42-3052(1)
def r_ad17a58e (g : CanonGlobal) : List Charge :=
  match input g "azSpirituousLiquorTax" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Arizona spirituous liquor luxury tax" (pos (intField o "gallons")) id (fun x => x * 3)
       (level := .state) (statute := s!"A.R.S. § 42-3052(1): $3.00/gal spirituous liquor; {g.year}")]

-- snippet b1ecc655
-- USC-AZ-b1ecc655 | A.R.S. § 42-5010(A)(2)(a)-(b)
def r_b1ecc655 (g : CanonGlobal) : List Charge :=
  match input g "azTptTransientLodging" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Arizona transient lodging TPT" (pos (intField o "grossIncome")) id (fun x => x * 550 / 10000)
       (level := .state) (statute := s!"A.R.S. § 42-5010(A)(2)(a)-(b): 5.5% transient lodging TPT; {g.year}")]

-- snippet b328cea5
-- USC-ND-b328cea5 | N.D.C.C. Ch. 57-36
def r_b328cea5 (g : CanonGlobal) : List Charge :=
  match input g "ndTobaccoExcise" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"North Dakota cigarette excise tax" (pos (intField o "cigarettePacks")) id (fun x => x * 44 / 100)
       (level := .state) (statute := s!"N.D.C.C. §§ 57-36-06, 57-36-32: 22 mills per cigarette; {g.year}"),
     charge .excise s!"North Dakota tobacco products excise tax" (pos (intField o "tobaccoWholesale")) id (fun x => bpOf x 2800)
       (level := .state) (statute := s!"N.D.C.C. § 57-36-25: 28% wholesale; {g.year}"),
     charge .excise s!"North Dakota snuff excise tax" (pos (intField o "snuffOunces")) id (fun x => x * 60 / 100)
       (level := .state) (statute := s!"N.D.C.C. § 57-36-25: $0.60 per oz; {g.year}"),
     charge .excise s!"North Dakota chewing tobacco excise tax" (pos (intField o "chewOunces")) id (fun x => x * 16 / 100)
       (level := .state) (statute := s!"N.D.C.C. § 57-36-25: $0.16 per oz; {g.year}")]

-- snippet b56a1def
-- USC-AZ-b56a1def | A.R.S. § 28-5801(B)(1)
def r_b56a1def (g : CanonGlobal) : List Charge :=
  match input g "azVltYear1" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .propertyRecurrent s!"Arizona vehicle license tax year 1" (pos (intField o "msrp")) id (fun x => max ((x * 60 / 100) * 280 / 10000) 10)
       (level := .state) (statute := s!"A.R.S. § 28-5801(B)(1): 60% MSRP at $2.80 per $100; {g.year}")]

-- snippet b9f259df
-- USC-SD-b9f259df | S.D. Codified Laws § 10-43-4(4)
def r_b9f259df (g : CanonGlobal) : List Charge :=
  match input g "sdBankFranchiseTier4" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .cit s!"South Dakota bank franchise tax tier 4" (pos (intField o "netIncome")) id
       (fun x => (min (max (x - 450000000) 0) 25000000) * 300 / 10000)
       (level := .state) (statute := s!"S.D. Codified Laws § 10-43-4(4); {g.year}")]

-- snippet bd4cd222
-- USC-GA-bd4cd222 | O.C.G.A. § 48-5C-1
def r_bd4cd222 (g : CanonGlobal) : List Charge :=
  match input g "gaVehicleTavt" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .transactions s!"Georgia title ad valorem tax" (pos (intField o "vehicleFMV" - (if boolField o "dealerSale" then pos (intField o "tradeInValue") + pos (intField o "dealerRebate") else 0))) id (fun x => x * 700 / 10000)
       (level := .state) (statute := s!"O.C.G.A. § 48-5C-1: 7.0% TAVT less dealer trade-in and rebates; {g.year}")]

-- snippet c0dac692
-- USC-AZ-c0dac692 | A.R.S. § 42-3052(6)-(9)
def r_c0dac692 (g : CanonGlobal) : List Charge :=
  match input g "azTobaccoBaseTax" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Arizona tobacco base luxury tax" (pos (intField o "largeCigars")) id (fun x => (x * 20 + pos (intField o "smokingOz") * 20 + pos (intField o "plugOz") * 5 + pos (intField o "smallCigars") * 2) / 1000)
       (level := .state) (statute := s!"A.R.S. § 42-3052(6)-(9): base tobacco luxury taxes; {g.year}")]

-- snippet c14ea034
-- USC-DE-c14ea034 | 6 Del. C. §§ 18-1107, 17-1109, 15-1208
def r_c14ea034 (g : CanonGlobal) : List Charge :=
  match input g "dePassThroughAnnualTax" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .other s!"Delaware LLC and LP annual tax" (pos (intField o "entities")) id (fun x => x * 400)
       (level := .state) (statute := s!"6 Del. C. §§ 18-1107, 17-1109: $400 annual tax; {g.year}")]

-- snippet c3788936
-- USC-SD-c3788936 | S.D. Codified Laws ch. 10-52
def r_c3788936 (g : CanonGlobal) : List Charge :=
  match input g "sdMunicipalSalesTax" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"South Dakota municipal sales and use tax" (pos (intField o "price")) id
       (fun x =>
         let r := min (if intField o "localRateBp" > 0 then intField o "localRateBp" else 200) 200
         x * r / 10000)
       (level := .local) (statute := s!"S.D. Codified Laws ch. 10-52; {g.year}")]

-- snippet c4b39fad
-- USC-GA-c4b39fad | O.C.G.A. § 48-5C-1(d)
def r_c4b39fad (g : CanonGlobal) : List Charge :=
  match input g "gaTavtExemption" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .transactions s!"Georgia TAVT veteran military and first responder exemption" (pos (intField o "vehicleFMV")) id (fun x =>
      if boolField o "disabledVeteran100" || boolField o "powPurpleHeartMedal" || boolField o "nonresidentMilitary" then 0
      else if boolField o "firstResponderIndemnified" then max (x - max (50000 - pos (intField o "prior3YrExemptFMV")) 0) 0 * 700 / 10000
      else x * 700 / 10000)
       (level := .state) (statute := s!"O.C.G.A. § 48-5C-1(d): TAVT veteran, military, and $50,000 first responder exemptions; {g.year}")]

-- snippet c93e0e12
-- USC-WI-c93e0e12 | Wis. Stat. § 139.31
def r_c93e0e12 (g : CanonGlobal) : List Charge :=
  match input g "wiCigaretteOccTax" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Wisconsin cigarette occupational tax" (pos (intField o "cigarettePacks")) id
       (fun x => x * (if boolField o "overThreeLbsPerThousand" then 504 else 252) / 100)
       (level := .state) (statute := s!"Wis. Stat. § 139.31(1)(a)-(b); {g.year}")]

-- snippet cbcb6622
-- USC-AZ-cbcb6622 | A.R.S. § 42-5010(A)(3)
def r_cbcb6622 (g : CanonGlobal) : List Charge :=
  match input g "azTptMining" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Arizona mining TPT" (pos (intField o "grossIncome")) id (fun x => x * 3125 / 100000)
       (level := .state) (statute := s!"A.R.S. § 42-5010(A)(3): 3.125% mining TPT; {g.year}")]

-- snippet ccb58704
-- USC-IN-ccb58704 | DOR Rates, Fees & Penalties (Solid Waste)
def r_ccb58704 (g : CanonGlobal) : List Charge :=
  match input g "inSolidWasteFee" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Indiana solid waste disposal fee" (pos (intField o "tons")) id (fun x =>
      let centsPerTon := if boolField o "outOfState" then max (pos (intField o "outOfStateFeeCentsPerTon")) 50 else 50
      x * centsPerTon / 100)
       (level := .state) (statute := s!"IN DOR Rates, Fees & Penalties: $0.50/ton solid waste disposal fee; {g.year}")]

-- snippet cfdaa5e0
-- USC-VA-cfdaa5e0 | Va. Code Ann. § 58.1-803(E)(1)
def r_cfdaa5e0 (g : CanonGlobal) : List Charge :=
  match input g "vaRefinanceMortgageRecordation" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .transactions s!"Virginia refinance mortgage recordation tax" (pos (intField o "principal")) id
       (fun x =>
         let t1 := min x 10000000
         let t2 := min (max (x - 10000000) 0) 10000000
         let t3 := min (max (x - 20000000) 0) 10000000
         let t4 := min (max (x - 30000000) 0) 10000000
         let t5 := max (x - 40000000) 0
         (t1 * 18 + t2 * 16 + t3 * 14 + t4 * 12 + t5 * 10) / 10000)
       (level := .state) (statute := s!"Va. Code Ann. § 58.1-803(E)(1); {g.year}")]

-- snippet d0a7a071
-- USC-US-CNTY-d0a7a071 | DeSoto County, MS Board Minutes Sep. 8, 2026 Item G.1
def r_d0a7a071 (g : CanonGlobal) : List Charge :=
  match input g "msDesotoEduLevy2026" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .propertyRecurrent s!"DeSoto County, MS education ad valorem tax" (pos (intField o "assessedValue")) id (fun x => x * 4649 / 100000)
       (level := .local) (statute := s!"DeSoto County, MS Board Minutes Sep. 8, 2026 Item G.1; {g.year}")]

-- snippet d27db66d
-- USC-WI-d27db66d | Wis. Stat. ch. 341
def r_d27db66d (g : CanonGlobal) : List Charge :=
  match input g "wiVehicleRegistration" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .other s!"Wisconsin automobile registration fee" (pos (intField o "autos")) id
       (fun x => x * (85 + (if boolField o "isEv" then 175 else if boolField o "isHybrid" then 75 else 0)))
       (level := .state) (statute := s!"Wis. Stat. § 341.25(1)(a), (L); {g.year}")]

-- snippet d3111154
-- USC-ND-d3111154 | N.D.C.C. Ch. 57-40.3
def r_d3111154 (g : CanonGlobal) : List Charge :=
  match input g "ndMotorVehicleExcise" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"North Dakota motor vehicle excise tax" (pos (intField o "purchasePrice")) id (fun x => bpOf x 500)
       (level := .state) (statute := s!"N.D.C.C. § 57-40.3-02: 5% of purchase price; {g.year}")]

-- snippet d40ee7bc
-- USC-AL-d40ee7bc | Ala. Code § 40-23-2(2)
def r_d40ee7bc (g : CanonGlobal) : List Charge :=
  match input g "alAmusementSales" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Alabama amusement gross receipts tax" (pos (intField o "price")) id
       (fun x => x * 400 / 10000)
       (level := .state) (statute := s!"Ala. Code § 40-23-2(2); {g.year}")]

-- snippet d7464bdf
-- USC-VA-d7464bdf | Va. Code Ann. § 58.1-3706(A)
def r_d7464bdf (g : CanonGlobal) : List Charge :=
  match input g "vaBpolThreshold" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let pop := intField o "population"
    let gr := pos (intField o "grossReceipts")
    let exempt := (pop > 50000 && gr < 100000) || (pop >= 25000 && pop <= 50000 && gr < 50000)
    let rate := if boolField o "contracting" then 16
      else if boolField o "retail" then 20
      else if boolField o "financialProf" then 58
      else 36
    [charge .other s!"Virginia BPOL gross receipts threshold tax" gr id
       (fun x => if exempt then 0 else x * rate / 10000)
       (level := .local) (statute := s!"Va. Code Ann. § 58.1-3706(A); {g.year}")]

-- snippet d8e1feef
-- USC-SD-d8e1feef | S.D. Codified Laws § 10-43-4(8)
def r_d8e1feef (g : CanonGlobal) : List Charge :=
  match input g "sdBankFranchiseTier8" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .cit s!"South Dakota bank franchise tax tier 8" (pos (intField o "netIncome")) id
       (fun x => (max (x - 1200000000) 0) * 25 / 10000)
       (level := .state) (statute := s!"S.D. Codified Laws § 10-43-4(8); {g.year}")]

-- snippet dd891282
-- USC-VA-dd891282 | Va. Code Ann. § 58.1-611.1
def r_dd891282 (g : CanonGlobal) : List Charge :=
  match input g "vaGroceryHygieneSales" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Virginia local grocery and hygiene sales tax" (pos (intField o "price")) id
       (fun x => x * 100 / 10000)
       (level := .local) (statute := s!"Va. Code Ann. § 58.1-611.1; {g.year}")]

-- snippet e111c22b
-- USC-AL-e111c22b | Ala. Code § 40-23-61(d); HB527 § 2
def r_e111c22b (g : CanonGlobal) : List Charge :=
  match input g "alFoodUseHoliday2026" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Alabama state food use tax" (pos (intField o "price")) id
       (fun x =>
         let suspended := g.year == 2026 && (intField o "month" == 5 || intField o "month" == 6 || boolField o "mayJuneSuspension")
         if suspended then 0 else x * 200 / 10000)
       (level := .state) (statute := s!"Ala. Code § 40-23-61(d); HB527 § 2; {g.year}")]

-- snippet e49f1208
-- USC-IN-e49f1208 | IN BMV Excise Tax Information (Trailers <=9,000 lbs)
def r_e49f1208 (g : CanonGlobal) : List Charge :=
  match input g "inLightTrailerExcise" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Indiana light trailer vehicle excise tax" (pos (intField o "trailers")) id (fun x =>
      if intField o "grossWeightLbs" > 9000 then 0 else x * 8)
       (level := .state) (statute := s!"IN BMV Excise Tax Information: $8.00 flat excise for trailers <=9,000 lbs; {g.year}")]

-- snippet e4db53b9
-- USC-WY-e4db53b9 | W.S. 39-15-107(b)(i), 39-15-103(b)(ii)-(iii)
def r_e4db53b9 (g : CanonGlobal) : List Charge :=
  match input g "wyVehicleSalesUse" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let base := max (pos (intField o "price")) (pos (intField o "fmv"))
    [charge .salesTax s!"Wyoming motor vehicle sales and use tax" base id (fun x => x * 400 / 10000)
       (level := .state) (statute := s!"W.S. 39-15-107(b)(i), 39-15-103(b)(ii)-(iii); {g.year}")]

-- snippet e4ee5dce
-- USC-WI-e4ee5dce | Wis. Stat. § 77.994
def r_e4ee5dce (g : CanonGlobal) : List Charge :=
  match input g "wiPremierResortTax" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Wisconsin premier resort area tax" (pos (intField o "retailSales")) id
       (fun x => bpOf x (if boolField o "rate125Bp" then 125 else if boolField o "rate100Bp" then 100 else 50))
       (level := .local) (statute := s!"Wis. Stat. § 77.994(1),(3); {g.year}")]

-- snippet e6031356
-- USC-AZ-e6031356 | A.R.S. § 28-5801(B)(3)
def r_e6031356 (g : CanonGlobal) : List Charge :=
  match input g "azVltMinimum" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .propertyRecurrent s!"Arizona minimum vehicle license tax" (pos (intField o "assessedValue")) id (fun x => max (x * 289 / 10000) 10)
       (level := .state) (statute := s!"A.R.S. § 28-5801(B)(3): $10 minimum annual VLT; {g.year}")]

-- snippet e7b133c6
-- USC-WY-e7b133c6 | W.S. 39-15-501(a), 39-15-502(a)(i)
def r_e7b133c6 (g : CanonGlobal) : List Charge :=
  match input g "wyRemoteSellerSales" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let taxable := if intField o "wyTaxableSales" > 0 then intField o "wyTaxableSales" else intField o "wyGrossSales"
    let nexus := boolField o "marketplaceFacilitator" || intField o "wyGrossSales" > 100000 || intField o "priorWyGrossSales" > 100000
    let rateBp := 400 + max (intField o "localRateBp") 0
    [charge .salesTax s!"Wyoming remote seller sales tax" (pos taxable) id
       (fun x => if nexus then x * rateBp / 10000 else 0)
       (level := .state) (statute := s!"W.S. 39-15-501(a), 39-15-502(a)(i): >$100,000 WY gross sales or marketplace facilitator; {g.year}")]

-- snippet e9af0d3b
-- USC-NE-e9af0d3b | Neb. Rev. Stat. § 77-2734.02(1)(f)-(h)
def r_e9af0d3b (g : CanonGlobal) : List Charge :=
  match input g "neCorpIncomeTax" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .cit s!"Nebraska corporate income tax" (pos (intField o "corporateIncome")) id
       (fun x => if boolField o "isSCorp" then 0 else bpOf x (if g.year == 2025 then 520 else 455))
       (level := .state) (statute := s!"Neb. Rev. Stat. § 77-2734.02(1)(f)-(h); {g.year}")]

-- snippet e9f6dd70
-- USC-VA-e9f6dd70 | Va. Code Ann. § 58.1-801(A)
def r_e9f6dd70 (g : CanonGlobal) : List Charge :=
  match input g "vaDeedRecordation" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .transactions s!"Virginia deed recordation tax" (pos (intField o "consideration")) id
       (fun x => x * 25 / 10000)
       (level := .state) (statute := s!"Va. Code Ann. § 58.1-801(A); {g.year}")]

-- snippet ea7926f4
-- USC-WY-ea7926f4 | W.S. 39-15-105(a)(vi)(F)
def r_ea7926f4 (g : CanonGlobal) : List Charge :=
  match input g "wyResaleDeliverySales" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Wyoming delivered tangible property sales tax" (pos (intField o "price")) id
       (fun x => if boolField o "signedResaleCert" then 0 else x * 400 / 10000)
       (level := .state) (statute := s!"W.S. 39-15-105(a)(vi)(F); {g.year}")]

-- snippet ee60bfae
-- USC-SD-ee60bfae | S.D. Dep't of Revenue, Municipal Tax
def r_ee60bfae (g : CanonGlobal) : List Charge :=
  match input g "sdTribalSpecialJurisdictionTax" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"South Dakota special jurisdiction tribal sales tax" (pos (intField o "price")) id
       (fun x =>
         let r := min (if intField o "localRateBp" > 0 then intField o "localRateBp" else 200) 200
         x * r / 10000)
       (level := .local) (statute := s!"S.D. DOR Municipal Tax (Special Jurisdiction); {g.year}")]

-- snippet efe8fe8a
-- USC-SD-efe8fe8a | S.D. Codified Laws § 10-58-1
def r_efe8fe8a (g : CanonGlobal) : List Charge :=
  match input g "sdAmusementDeviceExcise" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"South Dakota amusement device excise tax" (pos (intField o "grossReceipts")) id
       (fun x => x * 420 / 10000)
       (level := .state) (statute := s!"S.D. Codified Laws § 10-58-1; {g.year}")]

-- snippet f0692e51
-- USC-VA-f0692e51 | Va. Code Ann. § 58.1-612(C)
def r_f0692e51 (g : CanonGlobal) : List Charge :=
  match input g "vaRemoteSellerSalesTax" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let nexus := intField o "vaGrossSales" > 100000 || intField o "transactions" >= 200 || boolField o "priorYearNexus"
    let amt := if intField o "taxableSales" > 0 then intField o "taxableSales" else intField o "vaGrossSales"
    [charge .salesTax s!"Virginia remote seller sales tax" (pos amt) id
       (fun x => if nexus then bpOf x 530 else 0)
       (level := .state) (statute := s!"Va. Code Ann. § 58.1-612(C): 5.3% over $100k or 200 tx; {g.year}")]

-- snippet f06fc7bc
-- USC-IN-f06fc7bc | DOR Rates, Fees & Penalties (Late Payment Penalty)
def r_f06fc7bc (g : CanonGlobal) : List Charge :=
  match input g "inLatePaymentPenalty" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .other s!"Indiana late payment penalty" (pos (intField o "taxUnderpaid")) id (fun x =>
      if x <= 0 then 0
      else if boolField o "fraud" then x
      else if boolField o "dorPreparedLateFiling" then max (x * 2000 / 10000) 5
      else max (x * 1000 / 10000) 5)
       (level := .state) (statute := s!"IN DOR Rates, Fees & Penalties: 10% late payment penalty ($5 min), 20% DOR-prepared, 100% fraud; {g.year}")]

-- snippet f137c2a1
-- USC-US-CNTY-f137c2a1 | DeSoto County, MS Board Minutes Sep. 8, 2026 Item G.1
def r_f137c2a1 (g : CanonGlobal) : List Charge :=
  match input g "msDesotoCountyLevy2026" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .propertyRecurrent s!"DeSoto County, MS county-wide ad valorem levy" (pos (intField o "assessedValue")) id (fun x => x * 3425 / 100000)
       (level := .local) (statute := s!"DeSoto County, MS Board Minutes Sep. 8, 2026 Item G.1; {g.year}")]

-- snippet f2b4162a
-- USC-SD-f2b4162a | S.D. Codified Laws § 32-5B-20
def r_f2b4162a (g : CanonGlobal) : List Charge :=
  match input g "sdRentalVehicleTax" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"South Dakota rental vehicle gross receipts tax" (pos (intField o "price")) id
       (fun x => if intField o "rentalDays" > 28 && !boolField o "heavyTrailerUnder6Mo" then 0 else x * 420 / 10000)
       (level := .state) (statute := s!"S.D. Codified Laws § 32-5B-20; {g.year}")]

-- snippet f340030d
-- USC-US-CNTY-f340030d | Wake County, NC FY2027 Fire Tax District Budget Ord. § 1
def r_f340030d (g : CanonGlobal) : List Charge :=
  match input g "ncWakeFireTax" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .propertyRecurrent s!"Wake County, NC Special Fire Tax District property tax" (pos (intField o "assessedValue")) id (fun x => x * 1225 / 1000000)
       (level := .local) (statute := s!"Wake County, NC FY2027 Fire Tax District Budget Ord. § 1; {g.year}")]

-- snippet f49b3836
-- USC-GA-f49b3836 | O.C.G.A. § 48-8-3(95)
def r_f49b3836 (g : CanonGlobal) : List Charge :=
  match input g "gaSalesMotorVehicleExempt" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Georgia sales and use tax motor vehicle exemption" (pos (intField o "purchases" - intField o "exemptTitledMotorVehicle")) id (fun x => x * 400 / 10000)
       (level := .state) (statute := s!"O.C.G.A. § 48-8-3(95): titled motor vehicles exempt from 4% sales and use tax; {g.year}")]

-- snippet f7454539
-- USC-SD-f7454539 | S.D. Codified Laws § 10-43-4(7)
def r_f7454539 (g : CanonGlobal) : List Charge :=
  match input g "sdBankFranchiseTier7" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .cit s!"South Dakota bank franchise tax tier 7" (pos (intField o "netIncome")) id
       (fun x => (min (max (x - 600000000) 0) 600000000) * 50 / 10000)
       (level := .state) (statute := s!"S.D. Codified Laws § 10-43-4(7); {g.year}")]

-- snippet fabd73c3
-- USC-AL-fabd73c3 | Ala. Code § 40-23-4
def r_fabd73c3 (g : CanonGlobal) : List Charge :=
  match input g "alSalesTaxExemptions" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let exempt := boolField o "prescriptionDrug" || boolField o "gasolineMotorOil" || boolField o "agInput" || boolField o "governmentSale" || boolField o "snapPurchase"
    [charge .salesTax s!"Alabama sales tax with exemptions" (pos (intField o "price")) id
       (fun x => if exempt then 0 else x * 400 / 10000)
       (level := .state) (statute := s!"Ala. Code § 40-23-4; {g.year}")]

-- snippet ffaae218
-- USC-WI-ffaae218 | Wis. Stat. §§ 77.93(1),(4), 77.94
def r_ffaae218 (g : CanonGlobal) : List Charge :=
  match input g "wiEconomicDevSurcharge" with
  | none => []
  | some o =>
    if !yearOk g || intField o "grossReceipts" < 4000000 then [] else
    [charge .cit s!"Wisconsin economic development surcharge" (pos (intField o "corpNetIncome")) id
       (fun x => min (max (if boolField o "isSCorp" then bpOf x 20 else bpOf (bpOf x 790) 300) 25) 9800)
       (level := .state) (statute := s!"Wis. Stat. §§ 77.93(1),(4), 77.94; {g.year}")]

-- snippet 0894acd2
-- USC-IN-0894acd2 | DOR Rates, Fees & Penalties (UST & HazChem)
def r_0894acd2 (g : CanonGlobal) : List Charge :=
  match input g "inUstFees" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    (if intField o "undergroundStorageTanks" > 0 then
      [charge .excise s!"Indiana underground storage tank fee" (pos (intField o "undergroundStorageTanks")) id (fun x => x * 200)
         (level := .state) (statute := s!"IN DOR Rates, Fees & Penalties (UST); {g.year}")]
     else []) ++
    (if intField o "petroleumTanks" > 0 then
      [charge .excise s!"Indiana petroleum storage tank fee" (pos (intField o "petroleumTanks")) id (fun x => x * 90)
         (level := .state) (statute := s!"IN DOR Rates, Fees & Penalties (UST); {g.year}")]
     else []) ++
    (if intField o "otherRegulatedTanks" > 0 then
      [charge .excise s!"Indiana regulated-substance tank fee" (pos (intField o "otherRegulatedTanks")) id (fun x => x * 45)
         (level := .state) (statute := s!"IN DOR Rates, Fees & Penalties (UST); {g.year}")]
     else [])

-- snippet 3a7f49aa
-- USC-AZ-3a7f49aa | A.R.S. § 42-6001(A); Phoenix Ord. G-7369
def r_3a7f49aa (g : CanonGlobal) : List Charge :=
  match input g "azPhoenixTpt" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Arizona Phoenix municipal TPT" (pos (intField o "taxableSales")) id (fun x => bpOf x 280)
       (level := .local) (statute := s!"A.R.S. § 42-6001(A); Phoenix Ord. G-7369 (2.8% general rate); {g.year}")]

def family : Family :=
  { name := "1200 usb2g rules (stated amounts)",
    covers := [],
    run := fun _ g _ => r_00320039 g ++ r_01934b2c g ++ r_07426512 g ++ r_07bb53a0 g ++ r_0adf8649 g ++ r_0d335b5b g ++ r_12a66952 g ++ r_1659ce54 g ++ r_16e42f2f g ++ r_172e917b g ++ r_1b0b0099 g ++ r_1c1cf914 g ++ r_1cb7d160 g ++ r_1d1ce27b g ++ r_22361f17 g ++ r_23c506e9 g ++ r_23c70b55 g ++ r_24b28815 g ++ r_257647af g ++ r_259e150a g ++ r_28725cfa g ++ r_30516870 g ++ r_341c22ea g ++ r_35048821 g ++ r_35453454 g ++ r_38d87882 g ++ r_3c60ed83 g ++ r_401c9328 g ++ r_40e158c1 g ++ r_4131d3f7 g ++ r_4134eca2 g ++ r_41e65a78 g ++ r_453c432e g ++ r_47a5dad7 g ++ r_48d1c2d0 g ++ r_4972e175 g ++ r_4c7a91a6 g ++ r_4d0b1f5d g ++ r_4e4a563b g ++ r_4e548cad g ++ r_4ee4a41c g ++ r_4fa45807 g ++ r_534df339 g ++ r_586edd4f g ++ r_59b3cd7e g ++ r_5a2201b0 g ++ r_5b7441d8 g ++ r_5beab348 g ++ r_5d8aec68 g ++ r_5f2bda7f g ++ r_5f8247c2 g ++ r_61ba9b27 g ++ r_61dffcc9 g ++ r_61f17057 g ++ r_6204c465 g ++ r_66a0c4f8 g ++ r_67338eb9 g ++ r_68312f20 g ++ r_684b69fb g ++ r_68d51045 g ++ r_69e419e2 g ++ r_6aa05ce0 g ++ r_6b33e3ca g ++ r_6b8962f8 g ++ r_6e3a95fb g ++ r_6e724e1f g ++ r_719aa5d7 g ++ r_72f8e7c4 g ++ r_78928401 g ++ r_7a8e0f68 g ++ r_7aa0d0a1 g ++ r_7b2dfc33 g ++ r_7bef53ec g ++ r_7c286cbf g ++ r_7cd945b7 g ++ r_8105a514 g ++ r_828b4d05 g ++ r_845f17d8 g ++ r_867e4967 g ++ r_8701a4b5 g ++ r_8703eccf g ++ r_873ce667 g ++ r_89602a8a g ++ r_8999e2f4 g ++ r_8a8440e8 g ++ r_8c025e99 g ++ r_8d69262c g ++ r_8e430fc2 g ++ r_93cf6a4c g ++ r_96046175 g ++ r_966dba00 g ++ r_9b935761 g ++ r_9bb28c04 g ++ r_9c48b2a6 g ++ r_a40a199e g ++ r_a6ae318c g ++ r_a7fea2ec g ++ r_a8715716 g ++ r_a9129306 g ++ r_a9445f38 g ++ r_aa8b7e82 g ++ r_ababad05 g ++ r_ad17a58e g ++ r_b1ecc655 g ++ r_b328cea5 g ++ r_b56a1def g ++ r_b9f259df g ++ r_bd4cd222 g ++ r_c0dac692 g ++ r_c14ea034 g ++ r_c3788936 g ++ r_c4b39fad g ++ r_c93e0e12 g ++ r_cbcb6622 g ++ r_ccb58704 g ++ r_cfdaa5e0 g ++ r_d0a7a071 g ++ r_d27db66d g ++ r_d3111154 g ++ r_d40ee7bc g ++ r_d7464bdf g ++ r_d8e1feef g ++ r_dd891282 g ++ r_e111c22b g ++ r_e49f1208 g ++ r_e4db53b9 g ++ r_e4ee5dce g ++ r_e6031356 g ++ r_e7b133c6 g ++ r_e9af0d3b g ++ r_e9f6dd70 g ++ r_ea7926f4 g ++ r_ee60bfae g ++ r_efe8fe8a g ++ r_f0692e51 g ++ r_f06fc7bc g ++ r_f137c2a1 g ++ r_f2b4162a g ++ r_f340030d g ++ r_f49b3836 g ++ r_f7454539 g ++ r_fabd73c3 g ++ r_ffaae218 g ++ r_0894acd2 g ++ r_3a7f49aa g }


namespace GeorgiaBpp
/-!
# Georgia: Business personal property ad valorem valuation and taxation (2025-2026)

Official texts read (uso49, fetched 2026-12-04, 
- Ga. Comp. R. & Regs. r. 560-11-10-.10 (O.C.G.A. §§ 48-2-12, 48-5-269, 48-5-269.1; adopted Dec. 16, 2024,
  eff. Jan. 5, 2025; law.cornell.edu/regulations/georgia/Ga-Comp-R-Regs-R-560-11-10-.10,
  sha256 68aadc81951b2ba666ba06878c451329b2284ade9d359292e309ebe6a139cf3e):
  "Commencing with the 2025 calendar year", county boards of tax assessors apply composite conversion
  factors by economic life group and age to original cost new:
  - Group I (5-7 yr): Y1=.84, Y2=.68, Y3=.60, Y4=.43, Y5=.22, Y6=.20, residual=.15
  - Group II (8-12 yr): Y1=.91, Y2=.82, Y3=.80, Y4=.78, Y5=.66, Y6=.54, Y7=.42, Y8=.29, Y9=.21, residual=.15
  - Group III (13+ yr): Y1=.95, Y2=.90, Y3=.89, Y4=.87, Y5=.86, Y6=.84, Y7=.83, Y8=.76, Y9=.67, Y10=.59,
    Y11=.51, Y12=.43, Y13=.36, Y14=.28, Y15=.23, residual=.15
  - Group IV (<=4 yr / computers, IRS Pub 946 Asset Class 00.12): Y1=.76, Y2=.51, Y3=.30, residual=.10
- Ga. Comp. R. & Regs. r. 560-11-10-.08(3)(f)4.(v) (law.cornell.edu/regulations/georgia/Ga-Comp-R-Regs-R-560-11-10-.08,
  sha256 b210dab812d0d7b46fe78b460f1b8e9bfd55cb314533ab19e2df51743eafed9c):
  salvage value (out of service at or after end of typical economic life) = 10% of original cost new;
  backup equipment withdrawn from active use = 50% of otherwise applicable basic cost approach value.
- O.C.G.A. § 48-5-7(a) & GA DOR Property Tax Valuation (dor.georgia.gov/property-tax-valuation,
  sha256 fbc60348be206a62890c38ffba824003973428e14fcd61f9bdee921e1a9049e8):
  "In Georgia property is required to be assessed at 40% of the fair market value unless otherwise
  specified by law. (O.C.G.A. 48-5-7)" / "Equipment, machinery, and fixtures are assessed at 40 percent
  of fair market value."
- O.C.G.A. § 48-5-8 & GA DOR Millage Rates (dor.georgia.gov/property-tax-millage-rates,
  sha256 d5ae055b16dea8b4adfc1b398161b468d18412460934b075d2a9ab7f91717c5f):
  no State levy for ad valorem taxation since Jan. 1, 2016 (state millage = 0). Local ad valorem taxes
  are levied at county, municipal, and school-district millage rates (1 mill = $1 per $1,000 assessed).
- O.C.G.A. § 48-5-311 & GA DOR Real and Personal Property FAQ
  (dor.georgia.gov/property-tax-real-and-personal-property-faq,
  sha256 86e373d1d13cb5dcec9078e07f2a59d1be01bf7228e885fe17c2c1875648992c):
  "Upon receipt of this Assessment Notice, the property owner desiring to appeal the assessment may do
  so within 45 days of the date the Assessment Notice was mailed."

Conditions:
- Tax years: 2025 and 2026 (modelled; Rule 560-11-10-.10 effective Jan. 5, 2025 "Commencing with the 2025 calendar year").
- Economic life group (1-4) and age in years: input flags (default group 1, age 1 when omitted).
- Salvage value / backup equipment reductions (Rule 560-11-10-.08): input flags (`salvage`, `backupEquipment`).
- 40% statutory assessment ratio (O.C.G.A. § 48-5-7(a)): modelled.
- State millage = 0 (O.C.G.A. § 48-5-8): modelled; local millage rate: input flag (`millage`, `millageThousandths`, `localRateBp`).
- 45-day assessment appeal window (O.C.G.A. § 48-5-311): modelled in `appealTimely`.
- Small-account tangible personal property exemption (O.C.G.A. § 48-5-42.1) and Freeport inventory
  exemptions (O.C.G.A. § 48-5-48.2): not modelled.
-/

def hasKey (j : Json) (k : String) : Bool :=
  match j.getObjVal? k with
  | .ok .null => false
  | .ok _ => true
  | .error _ => false

def strFieldLocal (j : Json) (k : String) : String :=
  match j.getObjVal? k with
  | .ok (.str s) => s
  | _ => ""

def bppYearOk (g : CanonGlobal) : Bool := g.year == 2025 || g.year == 2026

def isGaState (j : Json) : Bool :=
  let s := strFieldLocal j "usState"
  let s2 := strFieldLocal j "state"
  s == "GA" || s == "ga" || s2 == "GA" || s2 == "ga"

def isGeorgia (g : CanonGlobal) : Bool :=
  isGaState g.household.raw || isGaState g.raw || isGaState (g.raw.getObjValD "company")

def bppInput (g : CanonGlobal) : Option Json :=
  let co := g.raw.getObjValD "company"
  if hasKey g.household.raw "gaBusinessPersonalProperty" then
    some (g.household.raw.getObjValD "gaBusinessPersonalProperty")
  else if hasKey g.raw "gaBusinessPersonalProperty" then
    some (g.raw.getObjValD "gaBusinessPersonalProperty")
  else if hasKey co "gaBusinessPersonalProperty" then
    some (co.getObjValD "gaBusinessPersonalProperty")
  else if isGeorgia g then
    if hasKey g.household.raw "businessPersonalPropertyCost" then some g.household.raw
    else if hasKey g.raw "businessPersonalPropertyCost" then some g.raw
    else if hasKey co "businessPersonalPropertyCost" then some co
    else none
  else none

/-- Composite conversion factor in percent (0-100) under Ga. Comp. R. & Regs. r. 560-11-10-.10. -/
def factorPct (group age : Int) : Int :=
  let a := if age ≤ 1 then 1 else age
  match group with
  | 1 =>
    match a with
    | 1 => 84 | 2 => 68 | 3 => 60 | 4 => 43 | 5 => 22 | 6 => 20 | _ => 15
  | 2 =>
    match a with
    | 1 => 91 | 2 => 82 | 3 => 80 | 4 => 78 | 5 => 66 | 6 => 54 | 7 => 42 | 8 => 29 | 9 => 21 | _ => 15
  | 3 =>
    match a with
    | 1 => 95 | 2 => 90 | 3 => 89 | 4 => 87 | 5 => 86 | 6 => 84 | 7 => 83 | 8 => 76
    | 9 => 67 | 10 => 59 | 11 => 51 | 12 => 43 | 13 => 36 | 14 => 28 | 15 => 23 | _ => 15
  | 4 =>
    match a with
    | 1 => 76 | 2 => 51 | 3 => 30 | _ => 10
  | _ =>
    match a with
    | 1 => 84 | 2 => 68 | 3 => 60 | 4 => 43 | 5 => 22 | 6 => 20 | _ => 15

def bppFmv (cost group age : Int) (salvage backup : Bool) : Int :=
  if cost ≤ 0 then 0
  else if salvage then divR .halfUp (cost * 10) 100
  else
    let basic := divR .halfUp (cost * factorPct group age) 100
    if backup then divR .halfUp (basic * 50) 100 else basic

def bppAssessed (fmv : Int) : Int :=
  if fmv ≤ 0 then 0 else divR .halfUp (fmv * 40) 100

def bppLocalTax (assessed millage millageThousandths localRateBp : Int) : Int :=
  if assessed ≤ 0 then 0
  else if millageThousandths > 0 then divR .halfUp (assessed * millageThousandths) 1000000
  else if millage > 0 then divR .halfUp (assessed * millage) 1000
  else if localRateBp > 0 then divR .halfUp (assessed * localRateBp) BP
  else 0

def appealTimely (daysSinceNoticeMailed : Int) : Bool :=
  0 ≤ daysSinceNoticeMailed && daysSinceNoticeMailed ≤ 45

def bppCharges (g : CanonGlobal) : List Charge :=
  match bppInput g with
  | none => []
  | some o =>
    if !bppYearOk g then [] else
    let cost :=
      if hasKey o "businessPersonalPropertyCost" then pos (intField o "businessPersonalPropertyCost")
      else pos (intField o "originalCost")
    if cost ≤ 0 then [] else
    let grp := if hasKey o "economicLifeGroup" then intField o "economicLifeGroup" 1 else 1
    let age := if hasKey o "ageYears" then intField o "ageYears" 1 else 1
    let salvage := boolField o "salvage" false
    let backup := boolField o "backupEquipment" false
    let fmv := bppFmv cost grp age salvage backup
    let assessed := bppAssessed fmv
    let millage := pos (intField o "millage")
    let millTh := pos (intField o "millageThousandths")
    let locBp := pos (intField o "localRateBp")
    let locTax := bppLocalTax assessed millage millTh locBp
    let stCharge :=
      charge .propertyRecurrent "Georgia state business personal property ad valorem tax" assessed id
        (fun _ => 0) (level := .state)
        (statute := s!"O.C.G.A. §§ 48-5-7(a), 48-5-8, 48-5-269, 48-5-269.1, 48-5-311; Ga. Comp. R. & Regs. r. 560-11-10-.08, -.10 ({g.year}): group {grp} age {age} FMV=${fmv}, 40% assessed=${assessed}, state millage=0 since 2016, 45-day appeal window")
    let locCharges :=
      if locTax > 0 then
        [charge .propertyRecurrent "Georgia local business personal property ad valorem tax" assessed id
          (fun _ => locTax) (level := .local)
          (statute := s!"O.C.G.A. §§ 48-5-7(a), 48-5-269, 48-5-269.1; Ga. Comp. R. & Regs. r. 560-11-10-.10 ({g.year}): 40% assessed=${assessed} (group {grp} age {age}, FMV=${fmv}) at supplied local millage")]
      else []
    stCharge :: locCharges

def family : Family :=
  { name := "1200 Georgia business personal property ad valorem tax (2025-2026, DOR composite conversion factors, 40% assessment)",
    covers := [.propertyRecurrent],
    run := fun _ g _ => bppCharges g }

#guard factorPct 1 1 == 84 && factorPct 1 6 == 20 && factorPct 1 7 == 15
#guard factorPct 2 1 == 91 && factorPct 2 9 == 21 && factorPct 2 10 == 15
#guard factorPct 3 1 == 95 && factorPct 3 15 == 23 && factorPct 3 16 == 15
#guard factorPct 4 1 == 76 && factorPct 4 3 == 30 && factorPct 4 4 == 10
#guard bppFmv 100000 1 1 false false == 84000
#guard bppAssessed 84000 == 33600
#guard bppLocalTax 33600 30 0 0 == 1008
#guard bppLocalTax 33600 0 30500 0 == 1025
#guard bppLocalTax 33600 0 0 300 == 1008
#guard bppLocalTax (bppAssessed (bppFmv 100000 4 2 false false)) 30 0 0 == 612
#guard bppLocalTax (bppAssessed (bppFmv 200000 2 3 false true)) 25 0 0 == 800
#guard bppLocalTax (bppAssessed (bppFmv 100000 3 10 true false)) 30 0 0 == 120
#guard bppLocalTax (bppAssessed (bppFmv 100000 3 16 false false)) 30 0 0 == 180
#guard appealTimely 0 == true && appealTimely 45 == true && appealTimely 46 == false && appealTimely (-1) == false

end GeorgiaBpp

def families : List Family := [family, GeorgiaBpp.family]

end UsGlobal.Usb2gTaxes
