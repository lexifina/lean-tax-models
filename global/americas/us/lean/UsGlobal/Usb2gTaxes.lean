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

-- snippet 12a66952
-- USC-AZ-12a66952 | A.R.S. § 43-1111(5)
def r_12a66952 (g : CanonGlobal) : List Charge :=
  match input g "azCorporateIncome" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .cit s!"Arizona corporate income tax" (pos (intField o "netIncome")) id (fun x => x * 490 / 10000)
       (level := .state) (statute := s!"A.R.S. § 43-1111: 4.9% corporate income tax; {g.year}")]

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

-- snippet 23c506e9
-- USC-IN-23c506e9 | DOR Rates, Fees & Penalties (Prepaid Wireless)
def r_23c506e9 (g : CanonGlobal) : List Charge :=
  match input g "inPrepaidWireless" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Indiana prepaid wireless charge" (pos (intField o "transactions")) id (fun x => x * 1)
       (level := .state) (statute := s!"IN DOR Rates, Fees & Penalties: $1.00 per prepaid wireless retail transaction; {g.year}")]

-- snippet 257647af
-- USC-AZ-257647af | A.R.S. § 42-5010(A)(4)
def r_257647af (g : CanonGlobal) : List Charge :=
  match input g "azTptCommercialLease" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Arizona commercial lease TPT" (pos (intField o "grossIncome")) id (fun _ => 0)
       (level := .state) (statute := s!"A.R.S. § 42-5010(A)(4): 0% commercial lease TPT; {g.year}")]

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

-- snippet 41e65a78
-- USC-GA-41e65a78 | O.C.G.A. § 48-5C-1(d)
def r_41e65a78 (g : CanonGlobal) : List Charge :=
  match input g "gaNewResidentTavt" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .transactions s!"Georgia new resident title ad valorem tax" (pos (intField o "vehicleFMV")) id (fun x => if boolField o "newGaResident" then x * 300 / 10000 else x * 700 / 10000)
       (level := .state) (statute := s!"O.C.G.A. § 48-5C-1(d): 3.0% new resident TAVT; {g.year}")]

-- snippet 48d1c2d0
-- USC-GA-48d1c2d0 | O.C.G.A. § 48-7-21
def r_48d1c2d0 (g : CanonGlobal) : List Charge :=
  match input g "gaCorporateIncome" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .cit s!"Georgia corporate income tax" (pos (intField o "gaTaxableNetIncome")) id (fun x => x * 499 / 10000)
       (level := .state) (statute := s!"O.C.G.A. § 48-7-21: 4.99% corporate income tax; {g.year}")]

-- snippet 4e4a563b
-- USC-IN-4e4a563b | DOR Rates, Fees & Penalties (Waste Tire Fee)
def r_4e4a563b (g : CanonGlobal) : List Charge :=
  match input g "inWasteTireFee" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Indiana waste tire management fee" (pos (intField o "newTires")) id (fun x => x * 25 / 100)
       (level := .state) (statute := s!"IN DOR Rates, Fees & Penalties: $0.25 per new tire waste tire management fee; {g.year}")]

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

-- snippet 68d51045
-- USC-AZ-68d51045 | A.R.S. § 42-5010(A)(1)(a)-(k)
def r_68d51045 (g : CanonGlobal) : List Charge :=
  match input g "azTptGeneralClass" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Arizona general classification TPT" (pos (intField o "grossIncome")) id (fun x => x * 500 / 10000)
       (level := .state) (statute := s!"A.R.S. § 42-5010(A)(1)(a)-(k): 5.0% base TPT; {g.year}")]

-- snippet 6e3a95fb
-- USC-IN-6e3a95fb | IN BMV Excise Tax Information (Mini-Truck)
def r_6e3a95fb (g : CanonGlobal) : List Charge :=
  match input g "inMiniTruckExcise" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Indiana mini-truck vehicle excise tax" (pos (intField o "vehicles")) id (fun x => x * 30)
       (level := .state) (statute := s!"IN BMV Excise Tax Information: $30.00 mini-truck flat annual vehicle excise tax; {g.year}")]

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

-- snippet 7c286cbf
-- USC-GA-7c286cbf | O.C.G.A. § 48-5C-1(d)
def r_7c286cbf (g : CanonGlobal) : List Charge :=
  match input g "gaFamilyTransferTavt" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .transactions s!"Georgia family transfer title ad valorem tax" (pos (intField o "vehicleFMV")) id (fun x => if boolField o "familyTransfer" then x * 50 / 10000 else x * 700 / 10000)
       (level := .state) (statute := s!"O.C.G.A. § 48-5C-1(d): 0.5% family transfer or inheritance TAVT; {g.year}")]

-- snippet 867e4967
-- USC-AZ-867e4967 | A.R.S. § 42-3052(5)
def r_867e4967 (g : CanonGlobal) : List Charge :=
  match input g "azCigaretteBaseTax" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Arizona cigarette base luxury tax" (pos (intField o "cigarettes")) id (fun x => x * 9 / 1000)
       (level := .state) (statute := s!"A.R.S. § 42-3052(5): $0.009 per cigarette; {g.year}")]

-- snippet 873ce667
-- USC-GA-873ce667 | O.C.G.A. § 48-8-2(8); § 48-8-3
def r_873ce667 (g : CanonGlobal) : List Charge :=
  match input g "gaRemoteSellerSales" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Georgia remote seller sales tax" (pos (intField o "sales" - intField o "exemptPrescriptionDrugs" - intField o "exemptManufacturingEnergy")) id (fun x => if intField o "remoteSellerSales" > 100000 || intField o "remoteTransactions" >= 200 then x * 400 / 10000 else 0)
       (level := .state) (statute := s!"O.C.G.A. § 48-8-2(8), § 48-8-3: 4% remote seller nexus and exemptions; {g.year}")]

-- snippet 8d69262c
-- USC-IN-8d69262c | IN BMV Excise Tax Information (Motor Driven Cycle)
def r_8d69262c (g : CanonGlobal) : List Charge :=
  match input g "inMdcExcise" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Indiana motor driven cycle excise tax" (pos (intField o "vehicles")) id (fun x => x * 10)
       (level := .state) (statute := s!"IN BMV Excise Tax Information: $10.00 motor driven cycle annual excise tax; {g.year}")]

-- snippet 93cf6a4c
-- USC-AZ-93cf6a4c | A.R.S. § 42-3052(2)-(3)
def r_93cf6a4c (g : CanonGlobal) : List Charge :=
  match input g "azWineLuxuryTax" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Arizona wine luxury tax" (pos (intField o "gallons")) id (fun x => if intField o "abvPercent" > 24 then x * 4 else x * 84 / 100)
       (level := .state) (statute := s!"A.R.S. § 42-3052(2)-(3): $0.84/gal <=24% ABV, $0.25/8oz >24% ABV; {g.year}")]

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

-- snippet a9129306
-- USC-AZ-a9129306 | A.R.S. § 42-5010(A)(1)(l)
def r_a9129306 (g : CanonGlobal) : List Charge :=
  match input g "azTptRetail" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Arizona retail TPT" (pos (intField o "taxableSales")) id (fun x => x * 500 / 10000)
       (level := .state) (statute := s!"A.R.S. § 42-5010(A)(1)(l): 5.0% base retail TPT; {g.year}")]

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

-- snippet b56a1def
-- USC-AZ-b56a1def | A.R.S. § 28-5801(B)(1)
def r_b56a1def (g : CanonGlobal) : List Charge :=
  match input g "azVltYear1" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .propertyRecurrent s!"Arizona vehicle license tax year 1" (pos (intField o "msrp")) id (fun x => max ((x * 60 / 100) * 280 / 10000) 10)
       (level := .state) (statute := s!"A.R.S. § 28-5801(B)(1): 60% MSRP at $2.80 per $100; {g.year}")]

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

-- snippet e6031356
-- USC-AZ-e6031356 | A.R.S. § 28-5801(B)(3)
def r_e6031356 (g : CanonGlobal) : List Charge :=
  match input g "azVltMinimum" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .propertyRecurrent s!"Arizona minimum vehicle license tax" (pos (intField o "assessedValue")) id (fun x => max (x * 289 / 10000) 10)
       (level := .state) (statute := s!"A.R.S. § 28-5801(B)(3): $10 minimum annual VLT; {g.year}")]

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

-- snippet f49b3836
-- USC-GA-f49b3836 | O.C.G.A. § 48-8-3(95)
def r_f49b3836 (g : CanonGlobal) : List Charge :=
  match input g "gaSalesMotorVehicleExempt" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Georgia sales and use tax motor vehicle exemption" (pos (intField o "purchases" - intField o "exemptTitledMotorVehicle")) id (fun x => x * 400 / 10000)
       (level := .state) (statute := s!"O.C.G.A. § 48-8-3(95): titled motor vehicles exempt from 4% sales and use tax; {g.year}")]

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

def family : Family :=
  { name := "1200 usb2g rules (stated amounts)",
    covers := [],
    run := fun _ g _ => r_01934b2c g ++ r_07426512 g ++ r_07bb53a0 g ++ r_12a66952 g ++ r_1cb7d160 g ++ r_1d1ce27b g ++ r_23c506e9 g ++ r_257647af g ++ r_341c22ea g ++ r_41e65a78 g ++ r_48d1c2d0 g ++ r_4e4a563b g ++ r_586edd4f g ++ r_68d51045 g ++ r_6e3a95fb g ++ r_72f8e7c4 g ++ r_7c286cbf g ++ r_867e4967 g ++ r_873ce667 g ++ r_8d69262c g ++ r_93cf6a4c g ++ r_9b935761 g ++ r_a9129306 g ++ r_ababad05 g ++ r_ad17a58e g ++ r_b1ecc655 g ++ r_b56a1def g ++ r_bd4cd222 g ++ r_c0dac692 g ++ r_c4b39fad g ++ r_cbcb6622 g ++ r_ccb58704 g ++ r_e49f1208 g ++ r_e6031356 g ++ r_f06fc7bc g ++ r_f49b3836 g ++ r_00320039 g ++ r_16e42f2f g ++ r_1b0b0099 g ++ r_35048821 g ++ r_35453454 g ++ r_4e548cad g ++ r_4ee4a41c g ++ r_61dffcc9 g ++ r_6aa05ce0 g ++ r_6b8962f8 g ++ r_7a8e0f68 g ++ r_7b2dfc33 g ++ r_8105a514 g ++ r_8701a4b5 g ++ r_8703eccf g ++ r_a40a199e g ++ r_cfdaa5e0 g ++ r_d40ee7bc g ++ r_dd891282 g ++ r_e111c22b g ++ r_e9f6dd70 g }

def families : List Family := [family]

end UsGlobal.Usb2gTaxes
