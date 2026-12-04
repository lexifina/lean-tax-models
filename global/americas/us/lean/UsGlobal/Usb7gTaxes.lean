import UsGlobal.Pit

/-!
# WA, FL, US-TR: rules added (30 Nov 2026)

Rows from uscov/TODO.tsv. Every rule here charges only when its input key is present on the household, the
line or the company, so lines without the key are unchanged. Quote each provision in a comment above its rule.

| Key | Provision |
|---|---|
-/
namespace UsGlobal.Usb7gTaxes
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

/-! ## Rules: assembled by uscov/assemble.py; snippets in rowtasks/usb7g/ -/

-- snippet 00a78183
-- USC-SC-00a78183 | S.C. Code Title 12 Ch. 24; SCDOR /tax
def r_00a78183 (g : CanonGlobal) : List Charge :=
  match input g "scDeedRecording" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let val := pos (intField o "consideration")
    if val <= 100 then [] else
    let units := (val + 499) / 500
    [charge .transactions s!"South Carolina deed recording fee" val id (fun _ => units * 185 / 100)
       (level := .state) (statute := s!"S.C. Code § 12-24-10: $1.85 per $500; {g.year}")]

-- snippet 00ede426
-- USC-FL-00ede426 | Fla. Stat. § 212.05(1)(a)
def r_00ede426 (g : CanonGlobal) : List Charge :=
  match input g "flRetailSales" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Florida retail sales and use tax" (pos (intField o "taxableSales")) id (fun x => x * 600 / 10000)
       (level := .state) (statute := s!"Fla. Stat. § 212.05(1)(a); {g.year}")]

-- snippet 0149ff73
-- USC-WA-0149ff73 | RCW 82.08.0273
def r_0149ff73 (g : CanonGlobal) : List Charge :=
  match input g "waNonresidentSalesTaxRemittance" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let eligible := pos (intField o "eligibleNonresidentPurchases")
    let nonEligible := pos (intField o "nonEligiblePurchases")
    let stateTaxOnEligible := eligible * 650 / 10000
    let remitted := boolField o "qualifyingNonresident" && stateTaxOnEligible >= 25
    let taxable := nonEligible + (if remitted then 0 else eligible)
    if taxable == 0 then [] else
    [charge .salesTax s!"Washington state sales tax after nonresident remittance" (eligible + nonEligible) (fun _ => taxable)
       (fun x => x * 650 / 10000)
       (level := .state) (statute := s!"RCW 82.08.0273; {g.year}")]

-- snippet 01ad5350
-- USC-FL-01ad5350 | Fla. Stat. §§ 201.02(1)(a), 201.031(1)
def r_01ad5350 (g : CanonGlobal) : List Charge :=
  match input g "flMiamiDadeDeed" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let rateCents : Int := if boolField o "singleFamily" then 60 else 105
    [charge .transactions s!"Florida Miami-Dade deed tax and surtax" (pos (intField o "consideration")) id
       (fun (x : Int) => ((x + 99) / 100) * rateCents / 100)
       (level := .state) (statute := s!"Fla. Stat. §§ 201.02(1)(a), 201.031(1); {g.year}")]

-- snippet 01feb8bd
-- USC-AR-01feb8bd | Ark. Code §§ 26-52-457, 26-52-317, 26-53-145 (Act 1008 of 2025)
def r_01feb8bd (g : CanonGlobal) : List Charge :=
  match input g "arFoodAct1008Exemption" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    if g.year >= 2026 then [] else
    [charge .salesTax s!"Arkansas statutory food sales tax" (pos (intField o "grocerySales")) id (fun x => x * 1375 / 100000)
       (level := .state) (statute := s!"Ark. Code §§ 26-52-457, 26-52-317, 26-53-145 (Act 1008 of 2025): 1.375% in 2025, 0% in 2026; {g.year}")]

-- snippet 0263f75e
-- USC-FL-0263f75e | Fla. Stat. ch. 210
def r_0263f75e (g : CanonGlobal) : List Charge :=
  match input g "flCigaretteExcise" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let packs20 := pos (intField o "packs20")
    let packs10 := pos (intField o "packs10")
    let stdCigs := pos (intField o "stdCigarettes")
    let heavyShort := pos (intField o "heavyShortCigarettes")
    let heavyLong := pos (intField o "heavyLongCigarettes")
    let totalUnits := packs20 + packs10 + stdCigs + heavyShort + heavyLong
    let totalTax := (packs20 * 33900 + packs10 * 16950 + stdCigs * 1695 + heavyShort * 3390 + heavyLong * 6780) / 100000
    if totalUnits == 0 then [] else
    [charge .excise s!"Florida cigarette excise tax" totalUnits id (fun _ => totalTax)
       (level := .state) (statute := s!"Fla. Stat. § 210.02(1)-(5); {g.year}")]

-- snippet 043b2ee2
-- USC-FL-043b2ee2 | Fla. Stat. ch. 320 (§§ 320.08, 320.072)
def r_043b2ee2 (g : CanonGlobal) : List Charge :=
  match input g "flVehicleLicense" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let w := pos (intField o "weightLbs")
    let singleCents := if w == 0 then 0 else if w < 2500 then 1450 else if w < 3500 then 2250 else 3250
    let c1 := pos (intField o "autosUnder2500")
    let c2 := pos (intField o "autos2500To3499")
    let c3 := pos (intField o "autos3500Plus")
    let base := (if w > 0 then 1 else 0) + c1 + c2 + c3
    let totalTax := (singleCents + c1 * 1450 + c2 * 2250 + c3 * 3250) / 100
    if base == 0 then [] else
    [charge .other s!"Florida motor vehicle annual license tax" base id (fun _ => totalTax)
       (level := .state) (statute := s!"Fla. Stat. § 320.08(2); {g.year}")]

-- snippet 05f35b92
-- USC-WA-05f35b92 | RCW 82.38.030(1)-(9), (12)
def r_05f35b92 (g : CanonGlobal) : List Charge :=
  match input g "waMotorFuelExcise" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let rateTenthsCent :=
      if g.year == 2025 then (if boolField o "onOrAfterJul1" then 554 else 494)
      else (if boolField o "onOrAfterJul1" then 565 else 554)
    [charge .excise s!"Washington motor fuel excise tax" (pos (intField o "gasolineGallons")) id (fun x => x * rateTenthsCent / 1000)
       (level := .state) (statute := s!"RCW 82.38.030(1)-(9), (12); {g.year}")]

-- snippet 0e9ebe50
-- USC-IA-0e9ebe50 | Iowa Code § 422.33
def r_0e9ebe50 (g : CanonGlobal) : List Charge :=
  match input g "iaCorporateIncome" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .cit s!"Iowa corporate income tax" (pos (intField o "taxableIncome")) id (fun x =>
      min x 100000 * 550 / 10000 + max (x - 100000) 0 * 710 / 10000)
       (level := .state) (statute := s!"Iowa Code § 422.33: 5.5% up to $100,000 and 7.1% over $100,000; {g.year}")]

-- snippet 12c93a19
-- USC-FL-12c93a19 | Fla. Stat. § 212.055(1),(12)
def r_12c93a19 (g : CanonGlobal) : List Charge :=
  match input g "flCountySalesSurtax" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    if boolField o "repealed" then [] else
    let rawBp := pos (intField o "rateBp")
    let rateBp := if rawBp == 0 then 100 else min rawBp 100
    [charge .salesTax s!"Florida county discretionary sales surtax" (pos (intField o "taxableSales")) id (fun x => x * rateBp / 10000)
       (level := .local) (statute := s!"Fla. Stat. § 212.055(1),(12); {g.year}")]

-- snippet 1465d072
-- USC-FL-1465d072 | Fla. Stat. ch. 328
def r_1465d072 (g : CanonGlobal) : List Charge :=
  match input g "flVesselRegistration" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let len := pos (intField o "vesselLengthFt")
    let qty := max 1 (pos (intField o "vesselCount"))
    let feeCents :=
      if len == 0 then 0
      else if len < 12 then 550
      else if len < 16 then 1625
      else if len < 26 then 2875
      else if len < 40 then 7825
      else if len < 65 then 12775
      else if len < 110 then 15275
      else 18975
    if len == 0 then [] else
    [charge .other s!"Florida annual vessel registration fee" qty id (fun n => n * feeCents / 100)
       (level := .state) (statute := s!"Fla. Stat. § 328.72(1)(a); {g.year}")]

-- snippet 1477f01c
-- USC-AR-1477f01c | Ark. Code § 26-51-205(a)(5), (b)(5)
def r_1477f01c (g : CanonGlobal) : List Charge :=
  match input g "arCorporateIncome" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .cit s!"Arkansas corporate income tax" (pos (intField o "netIncome")) id (fun x =>
      let b1 := min x 3000 * 100 / 10000
      let b2 := min (max (x - 3000) 0) 3000 * 200 / 10000
      let b3 := min (max (x - 6000) 0) 5000 * 300 / 10000
      let b4 := max (x - 11000) 0 * 430 / 10000
      b1 + b2 + b3 + b4)
       (level := .state) (statute := s!"Ark. Code § 26-51-205(a)(5), (b)(5): 1%/2%/3%/4.3% corporate income tax; {g.year}")]

-- snippet 1951992e
-- USC-ME-1951992e | 36 M.R.S. § 4104
def r_1951992e (g : CanonGlobal) : List Charge :=
  match input g "meNonresidentEstate" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let fedGross := pos (intField o "federalGrossEstate")
    let rawEst := pos (intField o "maineTaxableEstate")
    let est := if rawEst > 0 then rawEst else fedGross
    let meProp := min (pos (intField o "maineSitusProperty")) fedGross
    let excl := if g.year == 2025 then 7000000 else 7160000
    let above := pos (est - excl)
    if above == 0 || fedGross == 0 || meProp == 0 then [] else
    let resTax := bpOf (min above 3000000) 800 + bpOf (min (pos (above - 3000000)) 3000000) 1000 + bpOf (pos (above - 6000000)) 1200
    [charge .estate s!"Maine nonresident estate tax" meProp id (fun _ => resTax * meProp / fedGross)
       (level := .state) (statute := s!"36 M.R.S. §§ 4104, 4103; {g.year}")]

-- snippet 1ff35952
-- USC-ME-1ff35952 | 36 M.R.S. ch. 357 (§§ 2511-2536)
def r_1ff35952 (g : CanonGlobal) : List Charge :=
  match input g "meInsurancePremiums" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let stdP := pos (intField o "standardPremiums")
    let ltcP := pos (intField o "ltcDisabilityPremiums")
    let domP := pos (intField o "largeDomesticPremiums")
    let surP := pos (intField o "surplusLinesPremiums")
    let base := stdP + ltcP + domP + surP
    let tax := bpOf stdP 200 + bpOf ltcP 100 + bpOf domP 255 + bpOf surP 300
    if base == 0 then [] else
    [charge .cit s!"Maine insurance companies premiums tax" base id (fun _ => tax)
       (level := .state) (statute := s!"36 M.R.S. §§ 2513, 2531; {g.year}")]

-- snippet 20b5c1be
-- USC-IA-20b5c1be | Iowa Code ch. 453A (Tobacco)
def r_20b5c1be (g : CanonGlobal) : List Charge :=
  match input g "iaTobaccoProductsExcise" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let otp := pos (intField o "wholesalePrice")
    let snuffOz := pos (intField o "snuffOunces")
    let cigarVal := pos (intField o "cigarWholesalePrice")
    let cigarCnt := pos (intField o "cigarCount")
    let base := otp + snuffOz + cigarVal
    if base == 0 then [] else
    let cigarCents := if cigarCnt > 0 then min (cigarVal * 50) (cigarCnt * 50) else cigarVal * 50
    [charge .excise s!"Iowa tobacco products excise tax" base id (fun _ => (otp * 50 + snuffOz * 119 + cigarCents) / 100)
       (level := .state) (statute := s!"Iowa Code ch. 453A: 50% wholesale, snuff $1.19/oz, cigars capped $0.50/cigar; {g.year}")]

-- snippet 225b1abe
-- USC-WA-225b1abe | RCW 84.55.010
def r_225b1abe (g : CanonGlobal) : List Charge :=
  match input g "waPropertyLevyLimit" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .propertyRecurrent s!"Washington regular property levy growth limit" (pos (intField o "priorDistrictLevy")) id (fun x => x * 101 / 100 + pos (intField o "newConstructionLevy"))
       (level := .local) (statute := s!"RCW 84.55.010; {g.year}")]

-- snippet 243d057a
-- USC-AR-243d057a | Ark. Code § 26-52-323 (Act 1008 of 2025)
def r_243d057a (g : CanonGlobal) : List Charge :=
  match input g "arCandySoftDrinkSales" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Arkansas candy and soft drinks sales tax" (pos (intField o "candySales")) id (fun x => x * 650 / 10000)
       (level := .state) (statute := s!"Ark. Code § 26-52-323 (Act 1008 of 2025): 6.5% state tax on candy and soft drinks; {g.year}")]

-- snippet 2447c8b1
-- USC-WA-2447c8b1 | RCW 82.46.010; RCW 82.46.035
def r_2447c8b1 (g : CanonGlobal) : List Charge :=
  match input g "waLocalReet" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let rateBp := 25 + (if boolField o "gmaReet2" then 25 else 0)
    [charge .transactions s!"Washington local real estate excise tax" (pos (intField o "realEstateSalePrice")) id (fun x => x * rateBp / 10000)
       (level := .local) (statute := s!"RCW 82.46.010 (0.25% REET 1); RCW 82.46.035 (0.25% GMA REET 2); {g.year}")]

-- snippet 25d69258
-- USC-SC-25d69258 | S.C. Code Title 12 Ch. 36; SCDOR /tax
def r_25d69258 (g : CanonGlobal) : List Charge :=
  match input g "scSalesAndAccommodations" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let retail := pos (intField o "taxableRetailSales")
    let accom := pos (intField o "accommodationsCharges")
    let base := retail + accom
    if base == 0 then [] else
    [charge .salesTax s!"South Carolina sales and accommodations tax" base id (fun _ => bpOf retail 600 + bpOf accom 700)
       (level := .state) (statute := s!"S.C. Code §§ 12-36-910, 12-36-920, 12-36-1110; {g.year}")]

-- snippet 26cb1217
-- USC-WA-26cb1217 | RCW 82.45.180
def r_26cb1217 (g : CanonGlobal) : List Charge :=
  match input g "waReetTechFee" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .transactions s!"Washington REET technology transaction fee" (pos (intField o "affidavits")) id (fun x => if boolField o "exemptTransfer" then max (x * 5) 10 else x * 5)
       (level := .state) (statute := s!"RCW 82.45.180; {g.year}")]

-- snippet 2b42df98
-- USC-FL-2b42df98 | Fla. Stat. § 193.155(8)
def r_2b42df98 (g : CanonGlobal) : List Charge :=
  match input g "flSohPortability" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let priorJust := pos (intField o "priorJustValue")
    let priorAssessed := pos (intField o "priorAssessedValue")
    let newJust := pos (intField o "newJustValue")
    let millageBp := pos (intField o "millageBp")
    let yearsGap := pos (intField o "yearsGap")
    let benefit :=
      if yearsGap > 3 || priorJust == 0 || priorAssessed >= priorJust then 0
      else if newJust >= priorJust then
        min 500000 (pos (priorJust - priorAssessed))
      else
        let scaledAssessed := newJust * priorAssessed / priorJust
        min 500000 (pos (newJust - scaledAssessed))
    let assessed := pos (newJust - benefit)
    if assessed == 0 || millageBp == 0 then [] else
    [charge .propertyRecurrent s!"Florida Save Our Homes portable homestead property tax" assessed id (fun x => bpOf x millageBp)
       (level := .local) (statute := s!"Fla. Stat. § 193.155(8)(a)-(d); {g.year}")]

-- snippet 2f627631
-- USC-FL-2f627631 | Fla. Stat. § 212.05(1)(a)1.b.
def r_2f627631 (g : CanonGlobal) : List Charge :=
  match input g "flMobileHomeSales" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Florida new mobile home sales tax" (pos (intField o "newMobileHomePurchase")) id (fun x => x * 300 / 10000)
       (level := .state) (statute := s!"Fla. Stat. § 212.05(1)(a)1.b.; {g.year}")]

-- snippet 301db128
-- USC-WA-301db128 | RCW 84.04.080; RCW 84.36.070; RCW 84.36.110
def r_301db128 (g : CanonGlobal) : List Charge :=
  match input g "waBusinessPersonalProperty" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let exempt := if boolField o "soleProprietor" then 15000 else 0
    let rateBp := min (if intField o "levyRateBp" > 0 then intField o "levyRateBp" else 100) 100
    [charge .propertyRecurrent s!"Washington business personal property tax" (pos (intField o "businessPersonalPropertyValue")) id (fun x => max (x - exempt) 0 * rateBp / 10000)
       (level := .state) (statute := s!"RCW 84.04.080; RCW 84.36.070; RCW 84.36.110; {g.year}")]

-- snippet 31868a85
-- USC-FL-31868a85 | Fla. Stat. § 201.02(2),(4)
def r_31868a85 (g : CanonGlobal) : List Charge :=
  match input g "flCoopLandTrustTransfer" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .transactions s!"Florida cooperative and land trust transfer tax" (pos (intField o "consideration")) id
       (fun (x : Int) => ((x + 99) / 100) * 70 / 100)
       (level := .state) (statute := s!"Fla. Stat. § 201.02(2),(4); {g.year}")]

-- snippet 31a1002f
-- USC-WA-31a1002f | RCW 46.17.323; RCW 46.17.324
def r_31a1002f (g : CanonGlobal) : List Charge :=
  match input g "waEvHybridRegFee" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let hybrids := pos (intField o "hybridVehicles")
    [charge .other s!"Washington electric and hybrid vehicle registration fee" (pos (intField o "electricVehicles")) id (fun x => x * 225 + hybrids * 75)
       (level := .state) (statute := s!"RCW 46.17.323; RCW 46.17.324; {g.year}")]

-- snippet 36fb757a
-- USC-FL-36fb757a | Fla. Stat. § 212.05
def r_36fb757a (g : CanonGlobal) : List Charge :=
  match input g "flSpecialSales" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let services := pos (intField o "taxableServices")
    let elec := pos (intField o "electricityCharges")
    let amuse := pos (intField o "amusementReceipts")
    let mobileHome := pos (intField o "newMobileHomePrice")
    let boat := pos (intField o "boatPrice")
    let totalBase := services + elec + amuse + mobileHome + boat
    let totalTax := bpOf services 600 + bpOf elec 695 + bpOf amuse 400 + bpOf mobileHome 300 + min (bpOf boat 600) 18000
    if totalBase == 0 then [] else
    [charge .salesTax s!"Florida special-rate sales and use tax" totalBase id (fun _ => totalTax)
       (level := .state) (statute := s!"Fla. Stat. § 212.05(1), (5); {g.year}")]

-- snippet 371f5d17
-- USC-SC-371f5d17 | S.C. Code Title 12 Ch. 21; SCDOR /tax
def r_371f5d17 (g : CanonGlobal) : List Charge :=
  match input g "scTobaccoVaporExcise" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let packs20 := pos (intField o "cigarettePacks20")
    let sticks := pos (intField o "smokingCigarettes")
    let heated := pos (intField o "heatedCigarettes")
    let vaporMl := pos (intField o "vaporMl")
    let otpPrice := pos (intField o "otpManufacturerPrice")
    let base := packs20 + sticks + heated + vaporMl + otpPrice
    let new2026 := if g.year >= 2026 then heated * 21375 + vaporMl * 50000 else 0
    let tax := (packs20 * 570000 + sticks * 28500 + new2026 + otpPrice * 50000) / 1000000
    if base == 0 then [] else
    [charge .excise s!"South Carolina tobacco and vapor excise tax" base id (fun _ => tax)
       (level := .state) (statute := s!"S.C. Code §§ 12-21-620, 12-21-625, 12-21-800; {g.year}")]

-- snippet 3729ae98
-- USC-WY-3729ae98 | W.S. 39-11-101(a)(xvii), 39-11-105
def r_3729ae98 (g : CanonGlobal) : List Charge :=
  match input g "wyAdValoremProperty" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let minFmv := pos (intField o "mineralFmv")
    let indFmv := pos (intField o "industrialFmv")
    let resFmv := pos (intField o "residentialFmv")
    let millBp := pos (intField o "millRateBp")
    let resEx :=
      if boolField o "age65Exemption" && resFmv <= 3000000 then bpOf resFmv 5000
      else if boolField o "singleFamilyOwnerOccupied" then bpOf (min resFmv 1000000) 2500
      else 0
    let assessed := minFmv + bpOf indFmv 1150 + bpOf (pos (resFmv - resEx)) 950
    if assessed == 0 || millBp == 0 then [] else
    [charge .propertyRecurrent s!"Wyoming ad valorem property tax" assessed id (fun x => bpOf x millBp)
       (level := .local) (statute := s!"W.S. 39-11-101(a)(xvii), 39-11-105(a)(xliii)-(xlvi); {g.year}")]

-- snippet 3a251a63
-- USC-WA-3a251a63 | RCW 82.29A.030
def r_3a251a63 (g : CanonGlobal) : List Charge :=
  match input g "waLeaseholdExcise" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Washington leasehold excise tax" (pos (intField o "publicPropertyLeaseRent")) id (fun x => x * 1284 / 10000)
       (level := .state) (statute := s!"RCW 82.29A.030; {g.year}")]

-- snippet 3b3e179f
-- USC-WA-3b3e179f | Wash. Const. art. VII, § 2; RCW 84.52.050
def r_3b3e179f (g : CanonGlobal) : List Charge :=
  match input g "waRegularPropertyCap" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let reqBp := if intField o "requestedRateBp" > 0 then intField o "requestedRateBp" else 100
    [charge .propertyRecurrent s!"Washington regular property tax cap" (pos (intField o "assessedValue")) id (fun x => x * min reqBp 100 / 10000)
       (level := .state) (statute := s!"Wash. Const. art. VII, § 2; RCW 84.52.050; {g.year}")]

-- snippet 3d6b85e4
-- USC-WA-3d6b85e4 | RCW 82.14B.030; RCW 82.86.020
def r_3d6b85e4 (g : CanonGlobal) : List Charge :=
  match input g "waTelecomLineExcise" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let months := max (pos (intField o "months")) 1
    [charge .excise s!"Washington 911 and 988 line excise tax" (pos (intField o "wirelessLines")) id (fun x => x * months * 65 / 100)
       (level := .state) (statute := s!"RCW 82.14B.030; RCW 82.86.020; {g.year}")]

-- snippet 3dc8490a
-- USC-WA-3dc8490a | RCW 82.04.440
def r_3dc8490a (g : CanonGlobal) : List Charge :=
  match input g "waMultipleActivitiesBno" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let sellTax := pos (intField o "sellingBnoDue")
    [charge .cit s!"Washington B&O tax after multiple activities credit" (pos (intField o "manufacturingBnoDue")) id (fun x => x + sellTax - min x sellTax)
       (level := .state) (statute := s!"RCW 82.04.440; {g.year}")]

-- snippet 3fc819bd
-- USC-WA-3fc819bd | RCW 82.08.0293; RCW 82.12.0293
def r_3fc819bd (g : CanonGlobal) : List Charge :=
  match input g "waGroceryFoodExemption" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let grocery := pos (intField o "groceryFoodAmount")
    let taxable := pos (intField o "preparedFoodAmount") + pos (intField o "softDrinksAmount")
    if taxable == 0 then [] else
    [charge .salesTax s!"Washington food sales tax net of grocery exemption" (grocery + taxable) (fun _ => taxable)
       (fun x => x * 650 / 10000)
       (level := .state) (statute := s!"RCW 82.08.0293; RCW 82.12.0293; {g.year}")]

-- snippet 464b10d9
-- USC-WA-464b10d9 | RCW 82.04.299(1)
def r_464b10d9 (g : CanonGlobal) : List Charge :=
  match input g "waAdvancedComputingSurcharge" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let rateBp := if g.year == 2025 then 122 else 750
    [charge .cit s!"Washington select advanced computing B&O surcharge" (pos (intField o "advancedComputingReceipts")) id (fun x => min (x * rateBp / 10000) 75000000)
       (level := .state) (statute := s!"RCW 82.04.299(1); {g.year}")]

-- snippet 48247610
-- USC-AL-48247610 | Ala. Code Title 40, Ch. 12; ALDOR business-license page
def r_48247610 (g : CanonGlobal) : List Charge :=
  match input g "alTobaccoVaporExcise" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let cigPacks := pos (intField o "cigarettePacks20")
    let heatedPacks := pos (intField o "heatedTobaccoPacks20")
    let vaporMl := pos (intField o "vaporMl")
    let cigars := pos (intField o "cigars")
    let totalUnits := cigPacks + heatedPacks + vaporMl + cigars
    let vaporPart := if g.year >= 2026 then vaporMl * 1000 else 0
    let totalTax := (cigPacks * 6750 + heatedPacks * 3400 + vaporPart + cigars * 405) / 10000
    if totalUnits == 0 then [] else
    [charge .excise s!"Alabama tobacco and vapor excise tax" totalUnits id (fun _ => totalTax)
       (level := .state) (statute := s!"Ala. Code §§ 40-25-2, 40-25-2.1, 40-25-81; {g.year}")]

-- snippet 48c9fd98
-- USC-FL-48c9fd98 | Fla. Stat. § 201.02(8),(9),(11)
def r_48c9fd98 (g : CanonGlobal) : List Charge :=
  match input g "flSpecialDeedBase" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    if boolField o "employeeRelocationExempt" then [] else
    let bid := pos (intField o "foreclosureBid")
    let base := if bid > 0 then bid else pos (intField o "consideration")
    let gross := base + pos (intField o "forgivenMortgageDebt")
    [charge .transactions s!"Florida short sale and foreclosure deed tax" gross (fun _ => base)
       (fun (x : Int) => ((x + 99) / 100) * 70 / 100)
       (level := .state) (statute := s!"Fla. Stat. § 201.02(8),(9),(11); {g.year}")]

-- snippet 4fb09101
-- USC-WA-4fb09101 | RCW 82.45.060(1)(c); Laws 2026 ch. 171 § 1
def r_4fb09101 (g : CanonGlobal) : List Charge :=
  match input g "waAgTimberReet" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .transactions s!"Washington agricultural and timberland REET" (pos (intField o "realEstateSalePrice")) id (fun x => x * 128 / 10000)
       (level := .state) (statute := s!"RCW 82.45.060(1)(c); Laws 2026 ch. 171 § 1; {g.year}")]

-- snippet 50a60a28
-- USC-WY-50a60a28 | W.S. 39-17-104, 39-18-104, 39-14-104, 12-3-101
def r_50a60a28 (g : CanonGlobal) : List Charge :=
  match input g "wyFuelTobaccoLiquorCoalExcise" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let gas := pos (intField o "gasolineGallons")
    let avgas := pos (intField o "aviationGasGallons")
    let cigs := pos (intField o "cigaretteSticks")
    let snuff := pos (intField o "moistSnuffOz")
    let otp := pos (intField o "otpWholesale")
    let vapor := pos (intField o "vaporWholesale")
    let surfCoal := pos (intField o "surfaceCoalValue")
    let ugCoal := pos (intField o "undergroundCoalValue")
    let wine := pos (intField o "wine100MlUnits")
    let spirits := pos (intField o "spirits100MlUnits")
    let malt := pos (intField o "maltLiters")
    let base := gas + avgas + cigs + snuff + otp + vapor + surfCoal + ugCoal + wine + spirits + malt
    let tax := (gas * 2400 + avgas * 400 + cigs * 300 + snuff * 6000 + otp * 2000 + vapor * 1500 + surfCoal * 600 + ugCoal * 375 + wine * 75 + spirits * 250 + malt * 50) / 10000
    if base == 0 then [] else
    [charge .excise s!"Wyoming fuel, tobacco, liquor, and coal excise tax" base id (fun _ => tax)
       (level := .state) (statute := s!"W.S. 39-17-104, 39-18-104, 39-14-104, 12-3-101; {g.year}")]

-- snippet 549a3bf2
-- USC-AR-549a3bf2 | Ark. Code §§ 26-52-317(c)(1), 26-53-145(c)(1) (pre-Act 1008)
def r_549a3bf2 (g : CanonGlobal) : List Charge :=
  match input g "arFoodStatutorySales2025" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    if g.year != 2025 then [] else
    [charge .salesTax s!"Arkansas reduced food sales tax" (pos (intField o "grocerySales")) id (fun x => x * 1375 / 100000)
       (level := .state) (statute := s!"Ark. Code §§ 26-52-317(c)(1), 26-53-145(c)(1): 1.375% statutory food tax (2025); {g.year}")]

-- snippet 56d1bc23
-- USC-IA-56d1bc23 | Iowa Code § 423.2(5)-(6)
def r_56d1bc23 (g : CanonGlobal) : List Charge :=
  match input g "iaEnumeratedServicesSales" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Iowa enumerated services sales tax" (pos (intField o "servicePrice")) id (fun x => x * 600 / 10000)
       (level := .state) (statute := s!"Iowa Code § 423.2(5)-(6): 6% sales tax on enumerated services; {g.year}")]

-- snippet 5b820a9b
-- USC-ME-5b820a9b | 36 M.R.S. ch. 704 (§§ 4401-4409)
def r_5b820a9b (g : CanonGlobal) : List Charge :=
  match input g "meTobaccoProductsExcise" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let smokelessOz := pos (intField o "smokelessTobaccoOz")
    let otpCost := pos (intField o "otherTobaccoCost")
    let base := smokelessOz + otpCost
    let smokelessCents := if g.year == 2025 then 202 else 354
    let otpBp := if g.year == 2025 then 4300 else 7500
    if base == 0 then [] else
    [charge .excise s!"Maine tobacco products excise tax" base id (fun _ => smokelessOz * smokelessCents / 100 + bpOf otpCost otpBp)
       (level := .state) (statute := s!"36 M.R.S. § 4403; {g.year}")]

-- snippet 5cafcbc0
-- USC-ME-5cafcbc0 | 36 M.R.S. ch. 367, 371, 373, 375, 377, 701, 709, 714, 719, 721
def r_5cafcbc0 (g : CanonGlobal) : List Charge :=
  match input g "meSpecialIndustryExcise" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let mining := pos (intField o "miningGrossProceeds")
    let nursing := pos (intField o "nursingNetRevenue")
    let hospital := pos (intField o "hospitalRevenue")
    let blueberry := pos (intField o "blueberryLbs")
    let quahog := pos (intField o "quahogBushels")
    let recycling := pos (intField o "tiresAndBatteries")
    let base := mining + nursing + hospital + blueberry + quahog + recycling
    let tax := bpOf mining 500 + bpOf nursing 600 + bpOf hospital 325 + (blueberry * 15 + quahog * 1200 + recycling * 1000) / 1000
    if base == 0 then [] else
    [charge .excise s!"Maine special industry excise tax" base id (fun _ => tax)
       (level := .state) (statute := s!"36 M.R.S. §§ 2856, 2872, 2892, 4303, 4712, 4832; {g.year}")]

-- snippet 5eaf7d69
-- USC-WA-5eaf7d69 | RCW 82.38.030(10)
def r_5eaf7d69 (g : CanonGlobal) : List Charge :=
  match input g "waDieselFuelExcise" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let rateTenthsCent :=
      if g.year == 2025 then (if boolField o "onOrAfterJul1" then 584 else 494)
      else (if boolField o "onOrAfterJul1" then 595 else 584)
    [charge .excise s!"Washington special fuel diesel excise tax" (pos (intField o "dieselGallons")) id (fun x => x * rateTenthsCent / 1000)
       (level := .state) (statute := s!"RCW 82.38.030(10); {g.year}")]

-- snippet 62aed482
-- USC-WA-62aed482 | RCW 83.100.040(2)(b)
def r_62aed482 (g : CanonGlobal) : List Charge :=
  match input g "waEstateApportioned" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let calcEstate := fun (t : Int) =>
      if boolField o "jul2025ToJun2026" then
        min t 1000000 * 1000 / 10000 +
        min (max (t - 1000000) 0) 1000000 * 1500 / 10000 +
        min (max (t - 2000000) 0) 1000000 * 1700 / 10000 +
        min (max (t - 3000000) 0) 1000000 * 1900 / 10000 +
        min (max (t - 4000000) 0) 2000000 * 2300 / 10000 +
        min (max (t - 6000000) 0) 1000000 * 2600 / 10000 +
        min (max (t - 7000000) 0) 2000000 * 3000 / 10000 +
        max (t - 9000000) 0 * 3500 / 10000
      else
        min t 1000000 * 1000 / 10000 +
        min (max (t - 1000000) 0) 1000000 * 1400 / 10000 +
        min (max (t - 2000000) 0) 1000000 * 1500 / 10000 +
        min (max (t - 3000000) 0) 1000000 * 1600 / 10000 +
        min (max (t - 4000000) 0) 2000000 * 1800 / 10000 +
        min (max (t - 6000000) 0) 1000000 * 1900 / 10000 +
        min (max (t - 7000000) 0) 2000000 * 1950 / 10000 +
        max (t - 9000000) 0 * 2000 / 10000
    let waProp := pos (intField o "waPropertyValue")
    let gross := pos (intField o "grossEstateValue")
    [charge .estate s!"Washington apportioned estate tax" (pos (intField o "waTaxableEstate")) id (fun x => if gross > 0 then calcEstate x * min waProp gross / gross else calcEstate x)
       (level := .state) (statute := s!"RCW 83.100.040(2)(b); {g.year}")]

-- snippet 63e4f159
-- USC-WA-63e4f159 | RCW 82.08.0281; RCW 82.12.0275
def r_63e4f159 (g : CanonGlobal) : List Charge :=
  match input g "waPrescriptionProstheticExemption" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let exempt := pos (intField o "prescriptionDrugAmount") + pos (intField o "prostheticDeviceAmount")
    let taxable := pos (intField o "nonExemptMedicalSupplies")
    if taxable == 0 then [] else
    [charge .salesTax s!"Washington medical sales tax net of prescription exemption" (exempt + taxable) (fun _ => taxable)
       (fun x => x * 650 / 10000)
       (level := .state) (statute := s!"RCW 82.08.0281; RCW 82.12.0275; {g.year}")]

-- snippet 65f769d5
-- USC-IA-65f769d5 | Iowa Code ch. 453A (Cigarette)
def r_65f769d5 (g : CanonGlobal) : List Charge :=
  match input g "iaCigaretteExcise" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let p20 := pos (intField o "packs20")
    let p25 := pos (intField o "packs25")
    let totalPacks := p20 + p25
    if totalPacks == 0 then [] else
    [charge .excise s!"Iowa cigarette excise tax" totalPacks id (fun _ => (p20 * 136 + p25 * 170) / 100)
       (level := .state) (statute := s!"Iowa Code ch. 453A: $1.36 per 20-pack and $1.70 per 25-pack; {g.year}")]

-- snippet 6a3600ab
-- USC-FL-6a3600ab | Fla. Stat. § 196.031(7)
def r_6a3600ab (g : CanonGlobal) : List Charge :=
  match input g "flDamagedHomestead" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let assessed := pos (intField o "assessedValue")
    let keepsExemption := !boolField o "homesteadDamagedUninhabitable" || (boolField o "intendsToRebuild" && pos (intField o "yearsSinceDamage") <= 5)
    let ex := if keepsExemption then pos (intField o "homesteadExemption") else 0
    let rateBp := pos (intField o "millageBp")
    [charge .propertyRecurrent s!"Florida damaged homestead property tax" assessed (fun x => max (x - ex) 0) (fun x => x * rateBp / 10000)
       (level := .local) (statute := s!"Fla. Stat. § 196.031(7); {g.year}")]

-- snippet 6a873c9b
-- USC-FL-6a873c9b | Fla. Stat. § 212.055
def r_6a873c9b (g : CanonGlobal) : List Charge :=
  match input g "flCountyDiscretionarySurtax" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let itemPrice := pos (intField o "tppItemPrice")
    let rateBp := pos (intField o "surtaxRateBp")
    let cappedRateBp := if boolField o "subjectToOnePctCap" then min rateBp 100 else rateBp
    let taxableBase := min itemPrice 5000
    if taxableBase == 0 || cappedRateBp == 0 then [] else
    [charge .salesTax s!"Florida county discretionary sales surtax" taxableBase id (fun x => bpOf x cappedRateBp)
       (level := .local) (statute := s!"Fla. Stat. § 212.055(1)-(9); {g.year}")]

-- snippet 7065277f
-- USC-WA-7065277f | Laws 2025 ch. 420 § 201 (Chapter 82.04 RCW)
def r_7065277f (g : CanonGlobal) : List Charge :=
  match input g "waHighGrossBnoSurcharge" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .cit s!"Washington high gross income B&O surcharge" (pos (intField o "waTaxableGrossReceipts")) id (fun x => if g.year >= 2026 then max (x - 250000000) 0 * 50 / 10000 else 0)
       (level := .state) (statute := s!"Laws 2025 ch. 420 § 201; {g.year}")]

-- snippet 728f9ef9
-- USC-WA-728f9ef9 | RCW 82.08.020(2)(a)
def r_728f9ef9 (g : CanonGlobal) : List Charge :=
  match input g "waRentalCarAdditionalTax" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let base := pos (intField o "rentalCarAmount")
    if base == 0 then [] else
    let rBp := if g.year == 2025 then 590 else 1190
    [charge .salesTax s!"Washington additional car rental sales tax" base id (fun x => x * rBp / 10000)
       (level := .state) (statute := s!"RCW 82.08.020(2)(a); {g.year}")]

-- snippet 7296f7e4
-- USC-WY-7296f7e4 | W.S. 17-16-1630, 17-29-209
def r_7296f7e4 (g : CanonGlobal) : List Charge :=
  match input g "wyAnnualReportLicense" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let assets := pos (intField o "wyAssets")
    [charge .cit s!"Wyoming annual report license tax" (max 1 assets) id (fun _ => max 60 (bpOf assets 2))
       (level := .state) (statute := s!"W.S. 17-16-1630(a), 17-29-209(a); {g.year}")]

-- snippet 741b2363
-- USC-FL-741b2363 | Fla. Stat. chs. 202, 203, 212
def r_741b2363 (g : CanonGlobal) : List Charge :=
  match input g "flCommAndGrossReceipts" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let retailComm := pos (intField o "retailCommunications")
    let satComm := pos (intField o "satelliteServices")
    let telecomGr := pos (intField o "telecomGrossReceipts")
    let utilityGr := pos (intField o "utilityGrossReceipts")
    let electricGr := pos (intField o "electricGrossReceipts")
    let totalBase := retailComm + satComm + telecomGr + utilityGr + electricGr
    let totalTax := bpOf retailComm 492 + bpOf satComm 907 + bpOf telecomGr 252 + bpOf utilityGr 250 + bpOf electricGr 260
    if totalBase == 0 then [] else
    [charge .salesTax s!"Florida communications and gross receipts tax" totalBase id (fun _ => totalTax)
       (level := .state) (statute := s!"Fla. Stat. §§ 202.12(1)(a)-(b), 203.01(1)(b); {g.year}")]

-- snippet 75981087
-- USC-WY-75981087 | W.S. 39-15-105(a)(vi)
def r_75981087 (g : CanonGlobal) : List Charge :=
  match input g "wySalesTaxEssentialExemption" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let gross := pos (intField o "grossPurchases")
    let exempt := pos (intField o "exemptFoodAndMedical")
    let taxable := pos (gross - exempt)
    if taxable == 0 then [] else
    [charge .salesTax s!"Wyoming state sales tax net of essential exemptions" taxable id (fun x => bpOf x 400)
       (level := .state) (statute := s!"W.S. 39-15-105(a)(vi)(A)-(E); {g.year}")]

-- snippet 76e74df0
-- USC-SC-76e74df0 | S.C. Code Title 12 Ch. 6; SCDOR /tax/corporate
def r_76e74df0 (g : CanonGlobal) : List Charge :=
  match input g "scCorporateIncome" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let inc := pos (intField o "scTaxableIncome") + pos (intField o "decoupledAddbacks")
    if inc == 0 then [] else
    [charge .cit s!"South Carolina corporate income tax" inc id (fun x => bpOf x 500)
       (level := .state) (statute := s!"S.C. Code § 12-6-530: 5% corporate income tax; {g.year}")]

-- snippet 7a1561ec
-- USC-IA-7a1561ec | Iowa Code § 423.2(8)
def r_7a1561ec (g : CanonGlobal) : List Charge :=
  match input g "iaBundledTransactionSales" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Iowa bundled transactions sales tax" (pos (intField o "bundledPrice")) id (fun x => x * 600 / 10000)
       (level := .state) (statute := s!"Iowa Code § 423.2(8): 6% sales tax on bundled transactions; {g.year}")]

-- snippet 7ab4a23b
-- USC-ME-7ab4a23b | 36 M.R.S. ch. 819 (§§ 5205-5206-G)
def r_7ab4a23b (g : CanonGlobal) : List Charge :=
  match input g "meFinancialFranchise" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let netInc := pos (intField o "maineNetIncome")
    let assets := pos (intField o "maineAssets")
    let assetsOnly := boolField o "electAssetsOnly"
    let base := netInc + assets
    let tax := if assetsOnly then assets * 39 / 100000 else bpOf netInc 100 + assets * 8 / 100000
    if base == 0 then [] else
    [charge .cit s!"Maine financial institution franchise tax" base id (fun _ => tax)
       (level := .state) (statute := s!"36 M.R.S. § 5206; {g.year}")]

-- snippet 7b9c38a0
-- USC-FL-7b9c38a0 | Fla. Stat. § 201.02(1)(b)
def r_7b9c38a0 (g : CanonGlobal) : List Charge :=
  match input g "flConduitEntityTransfer" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    if pos (intField o "yearsHeld") > 3 then [] else
    let rawShare := pos (intField o "realtyShareBp")
    let shareBp := if rawShare == 0 then 10000 else min rawShare 10000
    let base := (pos (intField o "consideration")) * shareBp / 10000
    [charge .transactions s!"Florida conduit entity transfer tax" base id
       (fun (x : Int) => ((x + 99) / 100) * 70 / 100)
       (level := .state) (statute := s!"Fla. Stat. § 201.02(1)(b); {g.year}")]

-- snippet 7e89d578
-- USC-AR-7e89d578 | DFA Sales & Use Tax FAQs
def r_7e89d578 (g : CanonGlobal) : List Charge :=
  match input g "arCombinedSalesUseTax" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Arkansas combined state sales and use tax" (pos (intField o "taxableSales")) id (fun x => x * 650 / 10000)
       (level := .state) (statute := s!"DFA Sales & Use Tax FAQs: 6.5% combined state sales and use tax; {g.year}")]

-- snippet 82f53233
-- USC-SD-82f53233 | S.D. Dep't of Revenue, Businesses Taxes (dor.sd.gov/businesses/taxes/)
def r_82f53233 (g : CanonGlobal) : List Charge :=
  match input g "sdContractorsExcise" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"South Dakota contractor's excise tax" (pos (intField o "grossReceipts")) id (fun x => bpOf x 200)
       (level := .state) (statute := s!"SDCL Ch. 10-46A, 10-46B: 2% contractor's excise tax; {g.year}")]

-- snippet 87816dd5
-- USC-WA-87816dd5 | RCW 82.12.020
def r_87816dd5 (g : CanonGlobal) : List Charge :=
  match input g "waStateUseTax" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let base := pos (intField o "untaxedUseAmount")
    if base == 0 then [] else
    [charge .salesTax s!"Washington state use tax" base id (fun x => x * 650 / 10000)
       (level := .state) (statute := s!"RCW 82.12.020; {g.year}")]

-- snippet 8b81fcda
-- USC-WA-8b81fcda | RCW 82.08.150(1)-(2), (5)-(6)
def r_8b81fcda (g : CanonGlobal) : List Charge :=
  match input g "waSpiritsExcise" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let isLic := boolField o "isLicensee"
    let pctBp := if isLic then 1370 else 2050
    let literRate := if isLic then 24408 else 37708
    let liters := pos (intField o "spiritsLiters")
    [charge .excise s!"Washington spirits retail and liter tax" (pos (intField o "spiritsRetailPrice")) id (fun x => (x * pctBp + liters * literRate) / 10000)
       (level := .state) (statute := s!"RCW 82.08.150(1)-(2), (5)-(6); {g.year}")]

-- snippet 8e13b331
-- USC-WA-8e13b331 | RCW 84.38.030
def r_8e13b331 (g : CanonGlobal) : List Charge :=
  match input g "waSeniorPropertyDeferral" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let eqCap := pos (intField o "equityValue") * 80 / 100
    [charge .propertyRecurrent s!"Washington property tax after senior deferral" (pos (intField o "annualPropertyTax")) id (fun x => if boolField o "eligibleSeniorOrDisabled" then max (x - min x eqCap) 0 else x)
       (level := .state) (statute := s!"RCW 84.38.030; {g.year}")]

-- snippet 91a0b9aa
-- USC-FL-91a0b9aa | Fla. Stat. § 196.031(8)
def r_91a0b9aa (g : CanonGlobal) : List Charge :=
  match input g "flHomesteadExemptionOrder" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let assessed := pos (intField o "assessedValue")
    let hsEx := pos (intField o "homesteadExemption")
    let otherEx := pos (intField o "otherExemption")
    let rateBp := pos (intField o "millageBp")
    [charge .propertyRecurrent s!"Florida ordered-exemption property tax" assessed (fun x => max (max (x - hsEx) 0 - otherEx) 0) (fun x => x * rateBp / 10000)
       (level := .local) (statute := s!"Fla. Stat. § 196.031(8); {g.year}")]

-- snippet 956e5dc0
-- USC-WA-956e5dc0 | RCW 82.08.02565; RCW 82.12.02565
def r_956e5dc0 (g : CanonGlobal) : List Charge :=
  match input g "waManufacturingMachineryExemption" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let exempt := pos (intField o "manufacturingMachineryAmount")
    let taxable := pos (intField o "nonQualifyingEquipmentAmount")
    if taxable == 0 then [] else
    [charge .salesTax s!"Washington equipment sales tax net of M&E exemption" (exempt + taxable) (fun _ => taxable)
       (fun x => x * 650 / 10000)
       (level := .state) (statute := s!"RCW 82.08.02565; RCW 82.12.02565; {g.year}")]

-- snippet 959101d0
-- USC-WA-959101d0 | RCW 82.08.020(1)(b)-(e)
def r_959101d0 (g : CanonGlobal) : List Charge :=
  match input g "waRetailSalesDigitalServices" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let base := pos (intField o "digitalGoodsAmount") + pos (intField o "retailServicesAmount") + pos (intField o "warrantiesAmount")
    if base == 0 then [] else
    [charge .salesTax s!"Washington retail sales tax on digital goods and services" base id (fun x => x * 650 / 10000)
       (level := .state) (statute := s!"RCW 82.08.020(1)(b)-(e); {g.year}")]

-- snippet 9fd25119
-- USC-FL-9fd25119 | Fla. Stat. § 193.155
def r_9fd25119 (g : CanonGlobal) : List Charge :=
  match input g "flSaveOurHomes" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let prior := pos (intField o "priorAssessedValue")
    let justVal := pos (intField o "justValue")
    let capBp := min 300 (pos (intField o "cpiBp"))
    let cappedAssessed := min justVal (prior + prior * capBp / 10000)
    let rateBp := pos (intField o "millageBp")
    [charge .propertyRecurrent s!"Florida Save Our Homes property tax" justVal (fun _ => cappedAssessed) (fun x => x * rateBp / 10000)
       (level := .local) (statute := s!"Fla. Stat. § 193.155; {g.year}")]

-- snippet 9fe5cc7e
-- USC-AL-9fe5cc7e | Ala. Code Title 40, Ch. 12; ALDOR business-license page
def r_9fe5cc7e (g : CanonGlobal) : List Charge :=
  match input g "alMotorFuelExcise" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let gas := pos (intField o "gasolineGallons")
    let diesel := pos (intField o "dieselGallons")
    let avgas := pos (intField o "aviationGasGallons")
    let jet := pos (intField o "jetFuelGallons")
    let cng := pos (intField o "cngLngUnits")
    let totalUnits := gas + diesel + avgas + jet + cng
    let totalTax := (gas * 300 + diesel * 310 + avgas * 95 + jet * 35 + cng * 130) / 1000
    if totalUnits == 0 then [] else
    [charge .excise s!"Alabama motor fuel excise tax" totalUnits id (fun _ => totalTax)
       (level := .state) (statute := s!"Ala. Code §§ 40-17-325, 40-17-370, 40-17-168.2; {g.year}")]

-- snippet a0099333
-- USC-ME-a0099333 | 36 M.R.S. ch. 105 (§§ 501-1152)
def r_a0099333 (g : CanonGlobal) : List Charge :=
  match input g "meMunicipalProperty" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let justVal := pos (intField o "justValue")
    let isHomestead := boolField o "homestead"
    let millRateBp := pos (intField o "millRateBp")
    let taxableVal := pos (justVal - (if isHomestead then 25000 else 0))
    if taxableVal == 0 || millRateBp == 0 then [] else
    [charge .propertyRecurrent s!"Maine municipal property tax" taxableVal id (fun x => bpOf x millRateBp)
       (level := .local) (statute := s!"36 M.R.S. §§ 501-1152, 683; {g.year}")]

-- snippet a0bf199b
-- USC-ME-a0bf199b | 36 M.R.S. § 4119
def r_a0bf199b (g : CanonGlobal) : List Charge :=
  match input g "meResidentEstate" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let est := pos (intField o "maineTaxableEstate")
    let excl := if g.year == 2025 then 7000000 else 7160000
    let above := pos (est - excl)
    if above == 0 then [] else
    let b1 := min above 3000000
    let b2 := min (pos (above - 3000000)) 3000000
    let b3 := pos (above - 6000000)
    [charge .estate s!"Maine resident estate tax" above id (fun _ => bpOf b1 800 + bpOf b2 1000 + bpOf b3 1200)
       (level := .state) (statute := s!"36 M.R.S. §§ 4119, 4103; {g.year}")]

-- snippet a2a92fbb
-- USC-WA-a2a92fbb | RCW 36.73.065
def r_a2a92fbb (g : CanonGlobal) : List Charge :=
  match input g "waTbdVehicleFee" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    if !(boolField o "vehicleRegisteredInTbd") then [] else
    let rawFee := intField o "annualFeeDollars"
    let fee := if rawFee > 0 then min (max rawFee 20) 50 else 50
    let rawCount := pos (intField o "vehicleCount")
    let n := if rawCount > 0 then rawCount else 1
    [charge .excise s!"Washington transportation benefit district vehicle fee" n id (fun x => x * fee)
       (level := .local) (statute := s!"RCW 36.73.065: local TBD annual vehicle license fee ($20-$50, Seattle $50); {g.year}")]

-- snippet a7c0feb4
-- USC-IA-a7c0feb4 | Iowa Code ch. 423C
def r_a7c0feb4 (g : CanonGlobal) : List Charge :=
  match input g "iaAutoRentalExcise" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let days := intField o "rentalDays"
    if days > 60 then [] else
    [charge .excise s!"Iowa automobile rental excise tax" (pos (intField o "rentalPrice")) id (fun x => x * 500 / 10000)
       (level := .state) (statute := s!"Iowa Code ch. 423C: 5% automobile rental excise tax (60 days or less); {g.year}")]

-- snippet ab9e893b
-- USC-WA-ab9e893b | RCW 84.33.041
def r_ab9e893b (g : CanonGlobal) : List Charge :=
  match input g "waTimberExcise" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let countyCred := pos (intField o "countyCredit")
    [charge .excise s!"Washington timber excise tax" (pos (intField o "harvestedTimberStumpageValue")) id (fun x => x * 500 / 10000 - min countyCred (x * 400 / 10000))
       (level := .state) (statute := s!"RCW 84.33.041; {g.year}")]

-- snippet acddcf0b
-- USC-SC-acddcf0b | S.C. Code Title 12 Ch. 33; SCDOR /tax
def r_acddcf0b (g : CanonGlobal) : List Charge :=
  match input g "scAlcoholExcise" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let beerOz := pos (intField o "beerOz")
    let wineGal := pos (intField o "wineGallons")
    let liq8oz := pos (intField o "liquorEightOzUnits")
    let liqWh := pos (intField o "liquorWholesaleSales")
    let liqCases := pos (intField o "liquorStandardCases")
    let drinkGr := pos (intField o "liquorByDrinkReceipts")
    let base := beerOz + wineGal + liq8oz + liqWh + liqCases + drinkGr
    let tax := (beerOz * 6 + wineGal * 1080 + liq8oz * 170 + liqWh * 90 + liqCases * 5360 + drinkGr * 50) / 1000
    if base == 0 then [] else
    [charge .excise s!"South Carolina alcoholic beverage excise tax" base id (fun _ => tax)
       (level := .state) (statute := s!"S.C. Code §§ 12-21-1020, 12-33-230, 12-33-245; {g.year}")]

-- snippet ad5eb678
-- USC-WA-ad5eb678 | RCW 83.100.047
def r_ad5eb678 (g : CanonGlobal) : List Charge :=
  match input g "waEstateQtipDeduction" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let calcEstate := fun (t : Int) =>
      if boolField o "jul2025ToJun2026" then
        min t 1000000 * 1000 / 10000 +
        min (max (t - 1000000) 0) 1000000 * 1500 / 10000 +
        min (max (t - 2000000) 0) 1000000 * 1700 / 10000 +
        min (max (t - 3000000) 0) 1000000 * 1900 / 10000 +
        min (max (t - 4000000) 0) 2000000 * 2300 / 10000 +
        min (max (t - 6000000) 0) 1000000 * 2600 / 10000 +
        min (max (t - 7000000) 0) 2000000 * 3000 / 10000 +
        max (t - 9000000) 0 * 3500 / 10000
      else
        min t 1000000 * 1000 / 10000 +
        min (max (t - 1000000) 0) 1000000 * 1400 / 10000 +
        min (max (t - 2000000) 0) 1000000 * 1500 / 10000 +
        min (max (t - 3000000) 0) 1000000 * 1600 / 10000 +
        min (max (t - 4000000) 0) 2000000 * 1800 / 10000 +
        min (max (t - 6000000) 0) 1000000 * 1900 / 10000 +
        min (max (t - 7000000) 0) 2000000 * 1950 / 10000 +
        max (t - 9000000) 0 * 2000 / 10000
    let qtip := pos (intField o "stateQtipElection")
    [charge .estate s!"Washington estate tax after QTIP election" (pos (intField o "waTaxableEstateBeforeQtip")) id (fun x => calcEstate (max (x - qtip) 0))
       (level := .state) (statute := s!"RCW 83.100.047; {g.year}")]

-- snippet ade92848
-- USC-FL-ade92848 | Fla. Stat. § 212.05
def r_ade92848 (g : CanonGlobal) : List Charge :=
  match input g "flBoatSalesRepair" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let purchase := pos (intField o "boatPurchase")
    let repair := pos (intField o "boatRepair")
    [charge .salesTax s!"Florida boat sales and repair tax" (purchase + repair) id
       (fun _ => min (purchase * 600 / 10000) 18000 + min (repair * 600 / 10000) 60000)
       (level := .state) (statute := s!"Fla. Stat. § 212.05; {g.year}")]

-- snippet af2076dd
-- USC-IA-af2076dd | Iowa Code § 423.2(9)
def r_af2076dd (g : CanonGlobal) : List Charge :=
  match input g "iaMobileTelecomSales" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Iowa mobile telecommunications sales tax" (pos (intField o "telecomCharges")) id (fun x => x * 600 / 10000)
       (level := .state) (statute := s!"Iowa Code § 423.2(9): 6% sales tax on mobile telecommunications; {g.year}")]

-- snippet af31cd4f
-- USC-WA-af31cd4f | RCW 82.16.020(1)
def r_af31cd4f (g : CanonGlobal) : List Charge :=
  match input g "waPublicUtilityTax" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let water := pos (intField o "waterRevenue")
    let gas := pos (intField o "gasRevenue")
    let transit := pos (intField o "urbanTransitRevenue")
    let other := pos (intField o "otherUtilityRevenue")
    [charge .excise s!"Washington public utility gross-revenue tax" (pos (intField o "electricUtilityGrossRevenue")) id (fun x => (x * 38734 + water * 50290 + gas * 38520 + transit * 6420 + other * 19260) / 1000000)
       (level := .state) (statute := s!"RCW 82.16.020(1); {g.year}")]

-- snippet b12854a2
-- USC-WA-b12854a2 | RCW 82.08.020(4)
def r_b12854a2 (g : CanonGlobal) : List Charge :=
  match input g "waRecreationalVesselTax" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let base := pos (intField o "recreationalVesselSale")
    if base == 0 then [] else
    [charge .salesTax s!"Washington additional recreational vessel sales tax" base id (fun x => x * 50 / 10000)
       (level := .state) (statute := s!"RCW 82.08.020(4); {g.year}")]

-- snippet b3a1da21
-- USC-FL-b3a1da21 | Fla. Stat. § 201.08
def r_b3a1da21 (g : CanonGlobal) : List Charge :=
  match input g "flDocStampObligations" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let noteAmt := pos (intField o "promissoryNoteAmount")
    let mortAmt := pos (intField o "mortgageAmount")
    let noteUnits := if noteAmt > 0 then (noteAmt + 99) / 100 else 0
    let mortUnits := if mortAmt > 0 then (mortAmt + 99) / 100 else 0
    let noteTax := min (noteUnits * 35 / 100) 2450
    let mortTax := mortUnits * 35 / 100
    let base := noteAmt + mortAmt
    if base == 0 then [] else
    [charge .excise s!"Florida documentary stamp tax on notes and mortgages" base id (fun _ => noteTax + mortTax)
       (level := .state) (statute := s!"Fla. Stat. § 201.08(1)(a)-(b), (2)(a): $0.35 per $100; {g.year}")]

-- snippet b87ce879
-- USC-AR-b87ce879 | Ark. Code § 26-52-301
def r_b87ce879 (g : CanonGlobal) : List Charge :=
  match input g "arBaseSalesTax" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Arkansas state gross receipts sales tax" (pos (intField o "taxableSales")) id (fun x => x * 300 / 10000)
       (level := .state) (statute := s!"Ark. Code § 26-52-301: 3% base gross receipts tax; {g.year}")]

-- snippet b9c2e464
-- USC-WA-b9c2e464 | RCW 69.50.535
def r_b9c2e464 (g : CanonGlobal) : List Charge :=
  match input g "waCannabisExcise" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Washington retail cannabis excise tax" (pos (intField o "cannabisRetailAmount")) id (fun x => x * 3700 / 10000)
       (level := .state) (statute := s!"RCW 69.50.535; {g.year}")]

-- snippet bc1f03cb
-- USC-WA-bc1f03cb | RCW 84.34.060; RCW 84.34.108
def r_bc1f03cb (g : CanonGlobal) : List Charge :=
  match input g "waCurrentUseProperty" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let rateBp := min (if intField o "levyRateBp" > 0 then intField o "levyRateBp" else 100) 100
    let mkt := pos (intField o "marketValue")
    [charge .propertyRecurrent s!"Washington current-use property and rollback tax" (pos (intField o "farmCurrentUseValue")) id (fun x =>
      let curTax := x * rateBp / 10000
      let rollback := if boolField o "withdrawn" then (7 * (max (mkt - x) 0 * rateBp / 10000)) * 120 / 100 else 0
      curTax + rollback)
       (level := .local) (statute := s!"RCW 84.34.060; RCW 84.34.108; {g.year}")]

-- snippet bd8982f2
-- USC-IA-bd8982f2 | Iowa Code § 423.2(3)
def r_bd8982f2 (g : CanonGlobal) : List Charge :=
  match input g "iaAdmissionsSales" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Iowa admissions sales tax" (pos (intField o "admissionsAmount")) id (fun x => x * 600 / 10000)
       (level := .state) (statute := s!"Iowa Code § 423.2(3): 6% sales tax on admissions and club sports fees; {g.year}")]

-- snippet be709aff
-- USC-IA-be709aff | Iowa Code § 423.2(4)(a)-(b)
def r_be709aff (g : CanonGlobal) : List Charge :=
  match input g "iaAmusementGamesSales" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Iowa amusement devices sales tax" (pos (intField o "grossReceipts")) id (fun x => x * 600 / 10000)
       (level := .state) (statute := s!"Iowa Code § 423.2(4)(a)-(b): 6% sales tax on amusement devices and games; {g.year}")]

-- snippet c1f71dca
-- USC-IA-c1f71dca | Iowa Code § 423.2(7)(a)-(b)
def r_c1f71dca (g : CanonGlobal) : List Charge :=
  match input g "iaSolidWasteSales" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    if boolField o "recycling85PctExempt" then [] else
    [charge .salesTax s!"Iowa commercial solid waste sales tax" (pos (intField o "solidWasteCharges")) id (fun x => x * 600 / 10000)
       (level := .state) (statute := s!"Iowa Code § 423.2(7)(a)-(b): 6% sales tax on commercial solid waste; {g.year}")]

-- snippet c2b7469f
-- USC-FL-c2b7469f | Fla. Stat. § 201.02(1)(a)
def r_c2b7469f (g : CanonGlobal) : List Charge :=
  match input g "flDeedConsideration" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let base := pos (intField o "consideration") + pos (intField o "unassumedMortgage") + pos (intField o "exchangeFmv")
    [charge .transactions s!"Florida deed documentary stamp tax" base id
       (fun (x : Int) => ((x + 99) / 100) * 70 / 100)
       (level := .state) (statute := s!"Fla. Stat. § 201.02(1)(a); {g.year}")]

-- snippet c30ebb3e
-- USC-ME-c30ebb3e | 36 M.R.S. ch. 451, 455, 459, 465 (§§ 2901-3321)
def r_c30ebb3e (g : CanonGlobal) : List Charge :=
  match input g "meMotorFuelExcise" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let gas := pos (intField o "gasolineGallons")
    let diesel := pos (intField o "dieselGallons")
    let jet := pos (intField o "jetFuelGallons")
    let totalUnits := gas + diesel + jet
    let totalTax := (gas * 300 + diesel * 312 + jet * 34) / 1000
    if totalUnits == 0 then [] else
    [charge .excise s!"Maine motor fuel excise tax" totalUnits id (fun _ => totalTax)
       (level := .state) (statute := s!"36 M.R.S. §§ 2903(1), 3203(1-B); {g.year}")]

-- snippet c50ee372
-- USC-WY-c50ee372 | W.S. 39-17-209(c)(v)(C), 39-17-204(a)(i)
def r_c50ee372 (g : CanonGlobal) : List Charge :=
  match input g "wyDieselExcise" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let hwy := pos (intField o "highwayDieselGallons")
    let offHwy := pos (intField o "offHighwayDieselGallons")
    let jet := pos (intField o "jetFuelGallons")
    let base := hwy + offHwy + jet
    if base == 0 then [] else
    [charge .excise s!"Wyoming diesel fuel license tax" base id (fun _ => (hwy * 24 + offHwy + jet * 4) / 100)
       (level := .state) (statute := s!"W.S. 39-17-204(a)(i)-(iii), 39-17-209(c); {g.year}")]

-- snippet c766973b
-- USC-IA-c766973b | Iowa Code § 423.2(10)
def r_c766973b (g : CanonGlobal) : List Charge :=
  match input g "iaDigitalProductsSales" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Iowa digital products sales tax" (pos (intField o "digitalPrice")) id (fun x => x * 600 / 10000)
       (level := .state) (statute := s!"Iowa Code § 423.2(10): 6% sales tax on specified digital products; {g.year}")]

-- snippet ceec3089
-- USC-IA-ceec3089 | Iowa Code § 423.5
def r_ceec3089 (g : CanonGlobal) : List Charge :=
  match input g "iaStateUseTax" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Iowa state use tax" (pos (intField o "purchasePrice")) id (fun x => x * 600 / 10000)
       (level := .state) (statute := s!"Iowa Code § 423.5: 6% state use tax; {g.year}")]

-- snippet d125f390
-- USC-FL-d125f390 | Fla. Stat. § 201.08(1)
def r_d125f390 (g : CanonGlobal) : List Charge :=
  match input g "flPromissoryNoteStamp" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Florida promissory note documentary stamp tax" (pos (intField o "promissoryNoteAmount")) id
       (fun (x : Int) => min (((x + 99) / 100) * 35 / 100) 2450)
       (level := .state) (statute := s!"Fla. Stat. § 201.08(1); {g.year}")]

-- snippet d6c27402
-- USC-WA-d6c27402 | RCW 81.104.160(1); RCW 82.49.010
def r_d6c27402 (g : CanonGlobal) : List Charge :=
  match input g "waRtaMvetWatercraft" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let mvetBase := if boolField o "rtaDistrict" then pos (intField o "depreciatedMsrp") else 0
    let boatBase := pos (intField o "watercraftValue")
    (if mvetBase > 0 then
      [charge .excise s!"Washington Sound Transit RTA motor vehicle excise tax" mvetBase id (fun x => x * 110 / 10000)
         (level := .local) (statute := s!"RCW 81.104.160(1): 1.1% RTA MVET; {g.year}")]
     else []) ++
    (if boatBase > 0 then
      [charge .excise s!"Washington watercraft excise tax" boatBase id (fun x => x * 50 / 10000)
         (level := .state) (statute := s!"RCW 82.49.010: 0.5% watercraft excise tax; {g.year}")]
     else [])

-- snippet d797d414
-- USC-FL-d797d414 | Fla. Stat. § 201.02(7)(a)-(b)
def r_d797d414 (g : CanonGlobal) : List Charge :=
  match input g "flMaritalHomesteadDeed" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let gross := pos (intField o "dissolutionMaritalHome") + pos (intField o "interspousalHomesteadMortgage") + pos (intField o "nonExemptConsideration")
    let taxable := pos (intField o "nonExemptConsideration")
    if taxable == 0 then [] else
    [charge .transactions s!"Florida marital and homestead deed tax" gross (fun _ => taxable)
       (fun (x : Int) => ((x + 99) / 100) * 70 / 100)
       (level := .state) (statute := s!"Fla. Stat. § 201.02(7)(a)-(b); {g.year}")]

-- snippet d7b18c23
-- USC-AR-d7b18c23 | DFA Sales & Use Tax FAQs
def r_d7b18c23 (g : CanonGlobal) : List Charge :=
  match input g "arConsumerUseCredit" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let credit := pos (intField o "otherStateTaxPaid")
    [charge .salesTax s!"Arkansas consumer use tax" (pos (intField o "outOfStatePurchases")) id (fun x => max (x * 650 / 10000 - credit) 0)
       (level := .state) (statute := s!"DFA Sales & Use Tax FAQs: 6.5% consumer use tax less credit for out-of-state tax paid; {g.year}")]

-- snippet d8f82cb9
-- USC-AR-d8f82cb9 | Ark. Code § 26-52-302(a)(1), (b)(1), (c)(1), (d)(1)
def r_d8f82cb9 (g : CanonGlobal) : List Charge :=
  match input g "arAdditionalSalesTax" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Arkansas additional state sales tax" (pos (intField o "taxableSales")) id (fun x => x * 2875 / 100000)
       (level := .state) (statute := s!"Ark. Code § 26-52-302(a)(1), (b)(1), (c)(1), (d)(1): 2.875% additional levies; {g.year}")]

-- snippet ddb7da6b
-- USC-FL-ddb7da6b | Fla. Stat. § 201.02(1)(c)
def r_ddb7da6b (g : CanonGlobal) : List Charge :=
  match input g "flTrustEntityConversion" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .transactions s!"Florida trust conversion documentary stamp tax" (pos (intField o "propertyFmv")) id
       (fun (x : Int) => ((x + 99) / 100) * 70 / 100)
       (level := .state) (statute := s!"Fla. Stat. § 201.02(1)(c); {g.year}")]

-- snippet df95a441
-- USC-WA-df95a441 | RCW 83.100.046
def r_df95a441 (g : CanonGlobal) : List Charge :=
  match input g "waEstateFarmDeduction" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let calcEstate := fun (t : Int) =>
      if boolField o "jul2025ToJun2026" then
        min t 1000000 * 1000 / 10000 +
        min (max (t - 1000000) 0) 1000000 * 1500 / 10000 +
        min (max (t - 2000000) 0) 1000000 * 1700 / 10000 +
        min (max (t - 3000000) 0) 1000000 * 1900 / 10000 +
        min (max (t - 4000000) 0) 2000000 * 2300 / 10000 +
        min (max (t - 6000000) 0) 1000000 * 2600 / 10000 +
        min (max (t - 7000000) 0) 2000000 * 3000 / 10000 +
        max (t - 9000000) 0 * 3500 / 10000
      else
        min t 1000000 * 1000 / 10000 +
        min (max (t - 1000000) 0) 1000000 * 1400 / 10000 +
        min (max (t - 2000000) 0) 1000000 * 1500 / 10000 +
        min (max (t - 3000000) 0) 1000000 * 1600 / 10000 +
        min (max (t - 4000000) 0) 2000000 * 1800 / 10000 +
        min (max (t - 6000000) 0) 1000000 * 1900 / 10000 +
        min (max (t - 7000000) 0) 2000000 * 1950 / 10000 +
        max (t - 9000000) 0 * 2000 / 10000
    let farmDed := pos (intField o "qualifiedFarmProperty")
    [charge .estate s!"Washington estate tax after farm deduction" (pos (intField o "waTaxableEstateBeforeFarm")) id (fun x => calcEstate (max (x - farmDed) 0))
       (level := .state) (statute := s!"RCW 83.100.046; {g.year}")]

-- snippet e6122e5d
-- USC-AR-e6122e5d | Ark. Code §§ 26-52-317(d)(1)-(2), 26-53-145(d)(1)-(2)
def r_e6122e5d (g : CanonGlobal) : List Charge :=
  match input g "arFoodConservationTax" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let localBp := pos (intField o "localRateBp")
    [charge .salesTax s!"Arkansas food conservation sales tax" (pos (intField o "grocerySales")) id (fun x => x * (125 + localBp * 10) / 100000)
       (level := .state) (statute := s!"Ark. Code §§ 26-52-317(d)(1)-(2), 26-53-145(d)(1)-(2): 0.125% Amend. 75 food tax; {g.year}")]

-- snippet e82128da
-- USC-FL-e82128da | Fla. Stat. § 201.08(1)
def r_e82128da (g : CanonGlobal) : List Charge :=
  match input g "flMortgageStamp" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Florida mortgage documentary stamp tax" (pos (intField o "mortgageAmount")) id
       (fun (x : Int) => ((x + 99) / 100) * 35 / 100)
       (level := .state) (statute := s!"Fla. Stat. § 201.08(1); {g.year}")]

-- snippet e99260fe
-- USC-FL-e99260fe | Fla. Stat. § 201.02(5)
def r_e99260fe (g : CanonGlobal) : List Charge :=
  match input g "flPartnershipRealtyDist" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let base := if boolField o "nonContributingPartner" then pos (intField o "consideration") else pos (intField o "nonRecourseMortgage")
    if base == 0 then [] else
    [charge .transactions s!"Florida partnership realty conveyance tax" base id
       (fun (x : Int) => ((x + 99) / 100) * 70 / 100)
       (level := .state) (statute := s!"Fla. Stat. § 201.02(5); {g.year}")]

-- snippet eaed4fdc
-- USC-WA-eaed4fdc | RCW 82.24.020; RCW 82.26.020; RCW 82.25.010
def r_eaed4fdc (g : CanonGlobal) : List Charge :=
  match input g "waTobaccoVaporExcise" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let openMl := pos (intField o "openVaporMl")
    let closedMl := pos (intField o "closedVaporMl")
    [charge .excise s!"Washington cigarette and vapor excise tax" (pos (intField o "cigarettePacks")) id (fun x => (x * 3025 + openMl * 90 + closedMl * 270) / 1000)
       (level := .state) (statute := s!"RCW 82.24.020; RCW 82.26.020; RCW 82.25.010; {g.year}")]

-- snippet ebc63253
-- USC-AK-ebc63253 | AS 43.98.025; SLA 2026 SB 164 § 5
def r_ebc63253 (g : CanonGlobal) : List Charge :=
  match input g "akTireFee" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let newTires := pos (intField o "newTires")
    let studdedTires := pos (intField o "heavyStuddedTires")
    if newTires == 0 && studdedTires == 0 then [] else
    [charge .excise s!"Alaska new and studded tire fee" (newTires + studdedTires) id (fun _ => (newTires * 250 + studdedTires * 500) / 100)
       (level := .state) (statute := s!"AS 43.98.025; SLA 2026 SB 164 § 5; {g.year}")]

-- snippet ec751eed
-- USC-AR-ec751eed | Ark. Code §§ 26-53-106(a), 26-53-107(a)-(d)
def r_ec751eed (g : CanonGlobal) : List Charge :=
  match input g "arStatutoryUseTax" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Arkansas state compensating use tax" (pos (intField o "outOfStatePurchases")) id (fun x => x * 5875 / 100000)
       (level := .state) (statute := s!"Ark. Code §§ 26-53-106(a), 26-53-107(a)-(d): 5.875% statutory compensating use tax; {g.year}")]

-- snippet ecf33a96
-- USC-AR-ecf33a96 | Ark. Code § 26-54-104 / SOS BCS Annual Reports
def r_ecf33a96 (g : CanonGlobal) : List Charge :=
  match input g "arPartnershipAnnualReport" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let cnt := pos (intField o "partnershipCount")
    let n := if cnt > 0 then cnt else (if boolField o "activePartnership" then 1 else 0)
    if n == 0 then [] else
    [charge .other s!"Arkansas partnership annual report fee" n id (fun x => x * 15)
       (level := .state) (statute := s!"Ark. Code § 26-54-104: $15 LP/LLP/LLLP annual report filing fee; {g.year}")]

-- snippet ed3a7c3d
-- USC-ME-ed3a7c3d | 36 M.R.S. ch. 723 (§§ 4921-4925)
def r_ed3a7c3d (g : CanonGlobal) : List Charge :=
  match input g "meCannabisExcise" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let flower := pos (intField o "flowerLbs")
    let trim := pos (intField o "trimLbs")
    let mature := pos (intField o "maturePlants")
    let immature := pos (intField o "immaturePlants")
    let seeds := pos (intField o "seeds")
    let base := flower + trim + mature + immature + seeds
    let tax :=
      if g.year == 2025 then flower * 335 + trim * 94 + mature * 35
      else flower * 223 + trim * 63 + mature * 23 + immature + seeds * 20 / 100
    if base == 0 then [] else
    [charge .excise s!"Maine cannabis cultivation excise tax" base id (fun _ => tax)
       (level := .state) (statute := s!"36 M.R.S. § 4923; {g.year}")]

-- snippet f40286c4
-- USC-WY-f40286c4 | W.S. 31-3-101
def r_f40286c4 (g : CanonGlobal) : List Charge :=
  match input g "wyVehicleRegistration" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let msrp := pos (intField o "factoryPrice")
    let yr := max 1 (pos (intField o "serviceYear"))
    if msrp == 0 then [] else
    let valPct :=
      if yr == 1 then 60
      else if yr == 2 then 50
      else if yr == 3 then 40
      else if yr == 4 then 30
      else if yr == 5 then 20
      else 15
    let countyFee := max 5 (msrp * valPct * 3 / 10000)
    let stateFee := if boolField o "isMotorcycle" then 25 else 30
    [charge .other s!"Wyoming motor vehicle registration fee" msrp id (fun _ => countyFee + stateFee)
       (level := .state) (statute := s!"W.S. 31-3-101(a)(i)-(ii); {g.year}")]

-- snippet f75142ee
-- USC-FL-f75142ee | Fla. Stat. § 196.031(6)
def r_f75142ee (g : CanonGlobal) : List Charge :=
  match input g "flHomesteadDualResidency" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let assessed := pos (intField o "assessedValue")
    let ex := if boolField o "otherStateHomesteadExemption" then 0 else pos (intField o "homesteadExemption")
    let rateBp := pos (intField o "millageBp")
    [charge .propertyRecurrent s!"Florida homestead property tax" assessed (fun x => max (x - ex) 0) (fun x => x * rateBp / 10000)
       (level := .local) (statute := s!"Fla. Stat. § 196.031(6); {g.year}")]

-- snippet fa26c536
-- USC-WA-fa26c536 | RCW 82.04.29004
def r_fa26c536 (g : CanonGlobal) : List Charge :=
  match input g "waFinancialInstSurtax" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let rateBp := if g.year == 2025 && !boolField o "onOrAfterOct2025" then 120 else 150
    [charge .cit s!"Washington specified financial institution B&O surtax" (pos (intField o "financialInstServiceReceipts")) id (fun x => if intField o "consolidatedNetIncome" >= 1000000000 then x * rateBp / 10000 else 0)
       (level := .state) (statute := s!"RCW 82.04.29004; {g.year}")]

-- snippet ff119083
-- USC-FL-ff119083 | Fla. Stat. § 212.05
def r_ff119083 (g : CanonGlobal) : List Charge :=
  match input g "flRetailSales" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Florida retail sales and use tax" (pos (intField o "salesPrice")) id (fun x => bpOf x 600)
       (level := .state) (statute := s!"Fla. Stat. § 212.05(1)(a)1.a: 6% retail sales and use tax; {g.year}")]

-- snippet 502e875e
-- USC-WA-502e875e | RCW 82.45.010(2)(a)
def r_502e875e (g : CanonGlobal) : List Charge :=
  match input g "waControllingInterestReet" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let pct := pos (intField o "controllingInterestTransferredPct")
    if pct < 50 || !boolField o "within36Months" then [] else
    let calcReet := fun (x : Int) =>
      min x 525000 * 110 / 10000 +
      min (max (x - 525000) 0) 1000000 * 128 / 10000 +
      min (max (x - 1525000) 0) 1500000 * 275 / 10000 +
      max (x - 3025000) 0 * 300 / 10000
    [charge .transactions s!"Washington controlling interest real estate excise tax" (pos (intField o "entityWaRealPropertyValue")) id calcReet
       (level := .state) (statute := s!"RCW 82.45.010(2)(a); RCW 82.45.060; {g.year}")]

-- snippet 553aab79
-- USC-WA-553aab79 | RCW 82.12.020; RCW 82.12.818
def r_553aab79 (g : CanonGlobal) : List Charge :=
  match input g "waMotorVehicleUseTax" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let baseRate := if g.year == 2025 then 680 else 700
    let luxThresh := if boolField o "julToDec2026" then 102000 else 100000
    [charge .salesTax s!"Washington motor vehicle use tax" (pos (intField o "vehicleValue")) id
       (fun x => x * baseRate / 10000 + (if g.year >= 2026 then max (x - luxThresh) 0 * 800 / 10000 else 0))
       (level := .state) (statute := s!"RCW 82.12.020(4); RCW 82.12.818; {g.year}")]

-- snippet 5ea837fd
-- USC-WA-5ea837fd | RCW 82.45.010(3)
def r_5ea837fd (g : CanonGlobal) : List Charge :=
  match input g "waReetStatutoryExemptions" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let exempt := pos (intField o "exemptTransferValue")
    let taxable := pos (intField o "nonExemptRealEstateValue")
    if taxable == 0 then [] else
    let calcReet := fun (x : Int) =>
      min x 525000 * 110 / 10000 +
      min (max (x - 525000) 0) 1000000 * 128 / 10000 +
      min (max (x - 1525000) 0) 1500000 * 275 / 10000 +
      max (x - 3025000) 0 * 300 / 10000
    [charge .transactions s!"Washington real estate excise tax net of statutory exemptions" (exempt + taxable) (fun _ => taxable) calcReet
       (level := .state) (statute := s!"RCW 82.45.010(3); RCW 82.45.060; {g.year}")]

-- snippet 8110f23f
-- USC-WA-8110f23f | RCW 67.28.180; RCW 67.28.181
def r_8110f23f (g : CanonGlobal) : List Charge :=
  match input g "waLocalLodgingTax" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let capSpecial := if boolField o "seattleKingCounty" then 400 else 200
    let rawBasic := pos (intField o "basicRateBp")
    let rawSpecial := pos (intField o "specialRateBp")
    let basicBp := if rawBasic == 0 && rawSpecial == 0 then 200 else min rawBasic 200
    let specialBp := if rawBasic == 0 && rawSpecial == 0 then capSpecial else min rawSpecial capSpecial
    let rateBp := basicBp + specialBp
    [charge .excise s!"Washington local transient lodging excise tax" (pos (intField o "hotelRoomCharge")) id (fun x => x * rateBp / 10000)
       (level := .local) (statute := s!"RCW 67.28.180(1); RCW 67.28.181(1),(2)(c); {g.year}")]

-- snippet 8357eece
-- USC-WA-8357eece | RCW 46.17.350(1)(j); RCW 46.17.365(1)
def r_8357eece (g : CanonGlobal) : List Charge :=
  match input g "waPassengerVehicleWeightFee" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let wt := pos (intField o "passengerVehicleScaleWeightLb")
    if wt == 0 then [] else
    let weightFee :=
      if g.year == 2025 then
        if wt <= 4000 then 25 else if wt <= 6000 then 45 else if wt <= 8000 then 65 else 72
      else
        if wt <= 4000 then 35 else if wt <= 6000 then 65 else if wt <= 8000 then 82 else 96
    [charge .other s!"Washington passenger vehicle registration and weight fee" wt id (fun _ => 30 + weightFee)
       (level := .state) (statute := s!"RCW 46.17.350(1)(j); RCW 46.17.365(1); {g.year}")]

-- snippet bfe9c471
-- USC-WA-bfe9c471 | RCW 83.100.048
def r_bfe9c471 (g : CanonGlobal) : List Charge :=
  match input g "waEstateQfobiDeduction" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let newRates := g.year >= 2026 || boolField o "postJun2025"
    let calcEstate := fun (t : Int) =>
      if newRates then
        min t 1000000 * 1000 / 10000 +
        min (max (t - 1000000) 0) 1000000 * 1500 / 10000 +
        min (max (t - 2000000) 0) 1000000 * 1700 / 10000 +
        min (max (t - 3000000) 0) 1000000 * 1900 / 10000 +
        min (max (t - 4000000) 0) 2000000 * 2300 / 10000 +
        min (max (t - 6000000) 0) 1000000 * 2600 / 10000 +
        min (max (t - 7000000) 0) 2000000 * 3000 / 10000 +
        max (t - 9000000) 0 * 3500 / 10000
      else
        min t 1000000 * 1000 / 10000 +
        min (max (t - 1000000) 0) 1000000 * 1400 / 10000 +
        min (max (t - 2000000) 0) 1000000 * 1500 / 10000 +
        min (max (t - 3000000) 0) 1000000 * 1600 / 10000 +
        min (max (t - 4000000) 0) 2000000 * 1800 / 10000 +
        min (max (t - 6000000) 0) 1000000 * 1900 / 10000 +
        min (max (t - 7000000) 0) 2000000 * 1950 / 10000 +
        max (t - 9000000) 0 * 2000 / 10000
    let taxableBefore := pos (intField o "waTaxableEstateBeforeQfobi")
    let qfobiVal := pos (intField o "qfobiValue")
    let cap := if g.year == 2025 then (if boolField o "postJun2025" then 3000000 else 2500000) else 3076000
    let eligible := boolField o "ownsAndParticipates5Of8Yrs" && qfobiVal <= 6000000 && qfobiVal * 2 > taxableBefore
    let ded := if eligible then min qfobiVal cap else 0
    [charge .estate s!"Washington estate tax after QFOBI deduction" taxableBefore id (fun x => calcEstate (max (x - ded) 0))
       (level := .state) (statute := s!"RCW 83.100.048; {g.year}")]

-- snippet c62e0d7d
-- USC-ME-c62e0d7d | 36 M.R.S. ch. 703 (§§ 4361-4384)
def r_c62e0d7d (g : CanonGlobal) : List Charge :=
  match input g "meCigExcise" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let centsPerPack := if g.year == 2025 then 200 else 350
    [charge .excise s!"Maine cigarette excise tax" (pos (intField o "packs")) id (fun x => x * centsPerPack / 100)
       (level := .state) (statute := s!"36 M.R.S. § 4365; {g.year}")]


-- snippet 90e19ddb
-- USC-ME-90e19ddb | 36 M.R.S. ch. 115 (§§ 1601-1612); 36 M.R.S. § 683(1), (1-B)
-- Sources (fetched 2026-12-04):
--   https://legislature.maine.gov/statutes/36/title36sec1602.html (sha256 1a96e1abf1695272):
--     § 1602(1): "A tax, to be known as the Unorganized Territory Educational and Services Tax,
--     shall be levied each year upon all nonexempt real and personal property located in the
--     Unorganized Territory Tax District on April 1st of each year."
--     § 1602(4)(A)-(C): separate county mill rate + district-wide mill rate "added and rounded
--     to the next highest 1/4 of a mill to determine the mill rate for the municipal cost component".
--   https://www.maine.gov/revenue/taxes/property-tax/unorganized-territory/tax-rates (sha256 1b40dd755ef91ccb):
--     2026 UT county tax rates (bills mailed Aug 2026, due Oct 1, 2026), per $100,000 of value:
--     Aroostook 714, Franklin 874, Hancock 377, Kennebec 391, Knox 357, Lincoln 704,
--     Oxford 880, Penobscot 689, Piscataquis 536, Somerset 592, Waldo 427, Washington 817.
--   https://legislature.maine.gov/statutes/36/title36sec683.html:
--     $10,000 (§ 683(1)) + $15,000 (§ 683(1-B), on/after Apr 1, 2020) = $25,000 homestead exemption.
def r_90e19ddb (g : CanonGlobal) : List Charge :=
  if g.year != 2026 then [] else
  let objOpt : Option Json :=
    match input g "meUnorganizedTerritory" with
    | some o => some o
    | none =>
      let h := g.household.raw
      let c := g.raw.getObjValD "company"
      if (strField h "usState" == "ME" || strField g.raw "usState" == "ME") && boolField h "unorganizedTerritory" then some h
      else if strField g.raw "usState" == "ME" && boolField g.raw "unorganizedTerritory" then some g.raw
      else if strField c "usState" == "ME" && boolField c "unorganizedTerritory" then some c
      else none
  match objOpt with
  | none => []
  | some o =>
    let propVal :=
      let v1 := pos (intField o "propertyValue")
      if v1 > 0 then v1 else pos (intField o "justValue")
    let exempt := if boolField o "homestead" then 25000 else 0
    let taxableVal := pos (propVal - exempt)
    if taxableVal == 0 then [] else
    let countyMillH := pos (intField o "countyMillRateHundredths")
    let distMillH := pos (intField o "districtMillRateHundredths")
    let explicitPer100k := pos (intField o "ratePer100000")
    let explicitBp := pos (intField o "millRateBp")
    let ratePer100k : Int :=
      if countyMillH > 0 || distMillH > 0 then
        let sumH := countyMillH + distMillH
        ((sumH + 24) / 25) * 25
      else if explicitPer100k > 0 then explicitPer100k
      else if explicitBp > 0 then explicitBp * 10
      else
        match (strField o "county").toLower with
        | "" | "aroostook" => 714
        | "franklin" => 874
        | "hancock" => 377
        | "kennebec" => 391
        | "knox" => 357
        | "lincoln" => 704
        | "oxford" => 880
        | "penobscot" => 689
        | "piscataquis" => 536
        | "somerset" => 592
        | "waldo" => 427
        | "washington" => 817
        | _ => 0
    if ratePer100k == 0 then [] else
    [charge .propertyRecurrent s!"Maine Unorganized Territory Educational and Services Tax"
       taxableVal id (fun x => divR .halfUp (pos x * ratePer100k) 100000)
       (level := .state) (statute := s!"36 M.R.S. §§ 1601-1612, 1602(1),(4),(5), 683; {g.year}")]


-- snippet 54a5ced8
-- USC-IN-54a5ced8 | Ind. Const. Art. 10 § 1; Ind. Code §§ 6-1.1-1-3, 6-1.1-12-13, 6-1.1-12-14,
--   6-1.1-12-37, 6-1.1-12-37.5, 6-1.1-12-47, 6-1.1-20.6-3, 6-1.1-20.6-7.5, 6-1.1-20.6-7.7,
--   6-1.1-20.6-8.5, 6-1.1-51.3-0.6, 6-1.1-51.3-1, 6-1.1-51.3-2 (SEA 1-2025; HEA 1210-2026)
-- Verified from official Indiana DLGF 2025/2026 legal memos, legislative presentations, and 2026 Certified Tax Rates:
--   * 260527-Cockerill-Memo-Legislation-Affecting-Deductions-Credits-and-Exemptions.pdf (May 27, 2026):
--     - IC 6-1.1-12-37(c) Homestead Standard Deduction: "(2) for the 2025 assessment date [Pay 2026], $48,000" (60% cap removed by SEA 1-2025).
--     - IC 6-1.1-12-37.5 Supplemental Homestead Deduction: "assessed value of property as reduced by the homestead standard deduction ... multiplied by: (1) 40%, for taxes due and payable in 2026" ($600K split tier removed by SEA 1-2025).
--     - IC 6-1.1-12-47 Deduction for 2% Circuit Breaker Credit Properties: "(1) 6% of AV for 2025 Pay 2026".
--     - IC 6-1.1-12-13 Service-connected disabled veteran deduction: $24,960 (applies for 2025 Pay 2026; repealed eff. Jan 1, 2026 for Pay 2027).
--     - IC 6-1.1-12-14 Totally disabled / 62+ 10%+ disabled veteran deduction: $14,000 if AV <= $240,000 (2025 Pay 2026).
--     - IC 6-1.1-20.6-3(3) Order of Operations (p. 9): 1 Exemptions -> 2 Deductions -> 3 Local PTC -> 4 Property Tax Caps (1%/2%/3%, referendum exempt) -> 5 Over 65 / Blind-Disabled Credits -> 6 Supplemental Homestead Credit (1% bucket, referendum exempt) -> 7A Over 65 Circuit Breaker Credit.
--   * 250618-Crisler-Lucas-Marusarz-Presentation-2025-Legislative-Overview-10-am.pdf (June 18, 2025):
--     - IC 6-1.1-51.3-1 Over 65 Credit: "$150" (first applies 25 Pay 26; income limit $60,000 single / $70,000 MFJ; AV limit removed).
--     - IC 6-1.1-51.3-2 Blind/Disabled Credit: "$125" (no income limit; first applies 25 Pay 26).
--     - IC 6-1.1-20.6-7.7 Supplemental Homestead Credit: "lesser of A) $300 or B) the property tax liability for the year multiplied by one-tenth (0.1)" (beginning Pay 2026).
--     - IC 6-1.1-20.6-8.5 Over 65 Circuit Breaker Credit: caps annual homestead tax growth at 2% (1.02 * prior year tax); income limits "$60,000/$70,000" (confirmed in Apr 20, 2026 DLGF Memo); AV limit removed.
--   * 2026_Certifed_Tax_Rates_By_District.pdf (DLGF 2026 Certified Tax Rates by District):
--     - Default certified rate when no district rate is provided: Marion County District 101 INDIANAPOLIS CENTER = $2.7291 per $100 AV (2.7291%).
-- Guarded strictly to tax year 2026, usState == "IN" (or `inProperty`), no `assets` array (avoids overlap with PropertyEngine26), and explicit `propertyValue` / `grossAssessedValue`.
private def inPctE8? (j : Json) (k : String) : Option Int :=
  match j.getObjVal? k with
  | .ok (.num n) => some (divR .halfUp (n.mantissa * 1000000) ((10 : Int) ^ n.exponent))
  | .ok (.str s) =>
    let t := s.trimAscii.toString
    match t.toInt? with
    | some v => some (v * 1000000)
    | none =>
      match t.splitOn "." with
      | [a, b] =>
        match a.toInt?, b.toInt? with
        | some ai, some bi =>
          let scale : Int := (10 : Int) ^ b.length
          let frac := divR .halfUp (bi * 1000000) scale
          some (ai * 1000000 + (if ai < 0 || t.startsWith "-" then -frac else frac))
        | _, _ => none
      | _ => none
  | _ => none

def r_54a5ced8 (g : CanonGlobal) : List Charge :=
  if g.year != 2026 then [] else
  let h := g.household.raw
  let hasAssets := !(arr (g.raw.getObjValD "assets")).isEmpty || !(arr (h.getObjValD "assets")).isEmpty
  if hasAssets then [] else
  let objOpt : Option Json :=
    match input g "inProperty" with
    | some o => some o
    | none =>
      let c := g.raw.getObjValD "company"
      if (strField h "usState" == "IN" || strField g.raw "usState" == "IN") &&
         (pos (intField h "propertyValue") > 0 || pos (intField h "grossAssessedValue") > 0) then some h
      else if strField g.raw "usState" == "IN" &&
         (pos (intField g.raw "propertyValue") > 0 || pos (intField g.raw "grossAssessedValue") > 0) then some g.raw
      else if strField c "usState" == "IN" &&
         (pos (intField c "propertyValue") > 0 || pos (intField c "grossAssessedValue") > 0) then some c
      else none
  match objOpt with
  | none => []
  | some o =>
    let grossAV :=
      let g1 := pos (intField o "grossAssessedValue")
      if g1 > 0 then g1 else pos (intField o "propertyValue")
    if grossAV <= 0 then [] else
    let pClass := (strField o "propertyClass").toLower
    let isHomestead := boolField o "homestead" || pClass == "homestead"
    let capBucket : Int :=
      if isHomestead then 1
      else if pClass == "commercial" || pClass == "industrial" || pClass == "personal" || pClass == "other" || pClass == "3pct" then 3
      else if pClass == "residential" || pClass == "rental" || pClass == "nonhomestead_residential" ||
              pClass == "agricultural" || pClass == "ag" || pClass == "long_term_care" || pClass == "2pct" then 2
      else if g.entity == .company then 3
      else 2
    -- Step 2: Deductions (2025 Pay 2026)
    let stdHomesteadDed := if isHomestead then min grossAV 48000 else 0
    let suppHomesteadDed := if isHomestead then divR .halfUp (pos (grossAV - stdHomesteadDed) * 40) 100 else 0
    let ded2PctProp := if capBucket == 2 then divR .halfUp (grossAV * 6) 100 else 0
    let vetServiceDed := if boolField o "serviceConnectedVeteran" then 24960 else 0
    let vetTotalDed := if boolField o "totallyDisabledVeteran" && grossAV <= 240000 then 14000 else 0
    let totalDed := stdHomesteadDed + suppHomesteadDed + ded2PctProp + vetServiceDed + vetTotalDed
    let netAV := pos (grossAV - totalDed)
    -- Certified tax rate (per $100 AV; default Marion County Dist. 101 Indianapolis Center = $2.7291/$100)
    let rateE8 : Int :=
      let rPer100x10000 := pos (intField o "taxRatePer100x10000")
      if rPer100x10000 > 0 then rPer100x10000 * 100
      else match inPctE8? o "localRatePct" with
      | some v => pos v
      | none =>
        match inPctE8? o "taxRatePct" with
        | some v => pos v
        | none => 2729100
    let refRateE8 : Int :=
      let refPer100x10000 := pos (intField o "referendumRatePer100x10000")
      if refPer100x10000 > 0 then refPer100x10000 * 100
      else match inPctE8? o "referendumRatePct" with
      | some v => pos v
      | none => 0
    let grossNonRefTax := divR .halfUp (netAV * rateE8) 100000000
    let grossRefTax := divR .halfUp (netAV * refRateE8) 100000000
    -- Step 3: Local Property Tax Credits (optional)
    let localPtc := pos (intField o "localPtcAmount")
    let taxAfterStep3 := pos (grossNonRefTax - localPtc)
    -- Step 4: Property Tax Caps / Circuit Breaker Credits (1% / 2% / 3% of gross AV; referendum exempt)
    let capAmount := divR .halfUp (grossAV * capBucket) 100
    let nonRefAfterCap := min taxAfterStep3 capAmount
    -- Step 5: Over 65 Credit ($150, IC 6-1.1-51.3-1) and Blind/Disabled Credit ($125, IC 6-1.1-51.3-2)
    let agi :=
      if has o "agi" then pos (intField o "agi")
      else if has o "adjustedGrossIncome" then pos (intField o "adjustedGrossIncome")
      else if has h "agi" then pos (intField h "agi")
      else pos (intField h "wages")
    let fs := (if strField o "filingStatus" != "" then strField o "filingStatus" else strField h "filingStatus").toLower
    let isMarried := fs == "mfj" || fs == "married_joint" || boolField o "married"
    let over65IncLimit : Int := if isMarried then 70000 else 60000
    let ageVal := if has o "age" then intField o "age" else intField h "age"
    let isOver65 := boolField o "over65" || ageVal >= 65
    let over65Credit : Int := if isOver65 && agi <= over65IncLimit then 150 else 0
    let blindDisabledCredit : Int :=
      if boolField o "blindOrDisabled" || boolField o "disabled" || boolField o "blind" then 125 else 0
    let step5Credits := over65Credit + blindDisabledCredit
    let usedOnNonRef := min nonRefAfterCap step5Credits
    let nonRefAfterStep5 := pos (nonRefAfterCap - usedOnNonRef)
    let refAfterStep5 := pos (grossRefTax - (step5Credits - usedOnNonRef))
    -- Step 6: Supplemental Homestead Credit (IC 6-1.1-20.6-7.7): min($300, 10% of homestead non-ref liability)
    let suppHsCredit : Int :=
      if isHomestead then min 300 (divR .halfUp (nonRefAfterStep5 * 10) 100) else 0
    let nonRefAfterStep6 := pos (nonRefAfterStep5 - suppHsCredit)
    let totalAfterStep6 := nonRefAfterStep6 + refAfterStep5
    -- Step 7A: Over 65 Circuit Breaker Credit (IC 6-1.1-20.6-8.5): 2% annual liability cap on homestead
    let priorTax := pos (intField o "priorYearTax")
    let finalTax :=
      if isHomestead && isOver65 && agi <= over65IncLimit && priorTax > 0 then
        min totalAfterStep6 (divR .halfUp (priorTax * 102) 100)
      else totalAfterStep6
    [charge .propertyRecurrent s!"Indiana local property tax ({capBucket}% cap class)" netAV id (fun _ => finalTax)
       (level := .local)
       (statute := s!"Ind. Const. Art. 10 § 1; Ind. Code §§ 6-1.1-12-37, 6-1.1-12-37.5, 6-1.1-12-47, 6-1.1-20.6-7.5, 6-1.1-20.6-7.7, 6-1.1-20.6-8.5, 6-1.1-51.3-1, -2 (2025 Pay 2026); grossAV={grossAV}, ded={totalDed}, netAV={netAV}, cap={capAmount}, suppHsCred={suppHsCredit}")]

def family : Family :=
  { name := "1200 usb7g rules (stated amounts)",
    covers := [],
    run := fun _ g _ => r_00a78183 g ++ r_00ede426 g ++ r_0149ff73 g ++ r_01ad5350 g ++ r_01feb8bd g ++ r_0263f75e g ++ r_043b2ee2 g ++ r_05f35b92 g ++ r_0e9ebe50 g ++ r_12c93a19 g ++ r_1465d072 g ++ r_1477f01c g ++ r_1951992e g ++ r_1ff35952 g ++ r_20b5c1be g ++ r_225b1abe g ++ r_243d057a g ++ r_2447c8b1 g ++ r_25d69258 g ++ r_26cb1217 g ++ r_2b42df98 g ++ r_2f627631 g ++ r_301db128 g ++ r_31868a85 g ++ r_31a1002f g ++ r_36fb757a g ++ r_371f5d17 g ++ r_3729ae98 g ++ r_3a251a63 g ++ r_3b3e179f g ++ r_3d6b85e4 g ++ r_3dc8490a g ++ r_3fc819bd g ++ r_464b10d9 g ++ r_48247610 g ++ r_48c9fd98 g ++ r_4fb09101 g ++ r_50a60a28 g ++ r_549a3bf2 g ++ r_56d1bc23 g ++ r_5b820a9b g ++ r_5cafcbc0 g ++ r_5eaf7d69 g ++ r_62aed482 g ++ r_63e4f159 g ++ r_65f769d5 g ++ r_6a3600ab g ++ r_6a873c9b g ++ r_7065277f g ++ r_728f9ef9 g ++ r_7296f7e4 g ++ r_741b2363 g ++ r_75981087 g ++ r_76e74df0 g ++ r_7a1561ec g ++ r_7ab4a23b g ++ r_7b9c38a0 g ++ r_7e89d578 g ++ r_82f53233 g ++ r_87816dd5 g ++ r_8b81fcda g ++ r_8e13b331 g ++ r_91a0b9aa g ++ r_956e5dc0 g ++ r_959101d0 g ++ r_9fd25119 g ++ r_9fe5cc7e g ++ r_a0099333 g ++ r_a0bf199b g ++ r_a2a92fbb g ++ r_a7c0feb4 g ++ r_ab9e893b g ++ r_acddcf0b g ++ r_ad5eb678 g ++ r_ade92848 g ++ r_af2076dd g ++ r_af31cd4f g ++ r_b12854a2 g ++ r_b3a1da21 g ++ r_b87ce879 g ++ r_b9c2e464 g ++ r_bc1f03cb g ++ r_bd8982f2 g ++ r_be709aff g ++ r_c1f71dca g ++ r_c2b7469f g ++ r_c30ebb3e g ++ r_c50ee372 g ++ r_c766973b g ++ r_ceec3089 g ++ r_d125f390 g ++ r_d6c27402 g ++ r_d797d414 g ++ r_d7b18c23 g ++ r_d8f82cb9 g ++ r_ddb7da6b g ++ r_df95a441 g ++ r_e6122e5d g ++ r_e82128da g ++ r_e99260fe g ++ r_eaed4fdc g ++ r_ebc63253 g ++ r_ec751eed g ++ r_ecf33a96 g ++ r_ed3a7c3d g ++ r_f40286c4 g ++ r_f75142ee g ++ r_fa26c536 g ++ r_ff119083 g ++ r_502e875e g ++ r_553aab79 g ++ r_5ea837fd g ++ r_8110f23f g ++ r_8357eece g ++ r_bfe9c471 g ++ r_c62e0d7d g ++ r_90e19ddb g ++ r_54a5ced8 g }

def families : List Family := [family]

end UsGlobal.Usb7gTaxes
