import UsGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# WA, FL, US-TR: rules added by builder usb7g (30 Nov 2026)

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

/-! ## Rules: assembled by uscov/assemble.py; snippets in rowtasks/usb7g/ -/

-- snippet 00a78183
-- USC-SC-00a78183 | S.C. Code Title 12 Ch. 24; SCDOR /tax
def r_00a78183 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«scDeedRecording» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let val := pos (TaxKernel.K.«consideration».int o)
    if val <= 100 then [] else
    let units := (val + 499) / 500
    [charge .transactions s!"South Carolina deed recording fee" val id (fun _ => units * 185 / 100)
       (level := .state) (statute := s!"S.C. Code § 12-24-10: $1.85 per $500; {g.year}")]

-- snippet 00ede426
-- USC-FL-00ede426 | Fla. Stat. § 212.05(1)(a)
def r_00ede426 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«flRetailSales» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Florida retail sales and use tax" (pos (TaxKernel.K.«taxableSales».int o)) id (fun x => x * 600 / 10000)
       (level := .state) (statute := s!"Fla. Stat. § 212.05(1)(a); {g.year}")]

-- snippet 0149ff73
-- USC-WA-0149ff73 | RCW 82.08.0273
def r_0149ff73 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«waNonresidentSalesTaxRemittance» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let eligible := pos (TaxKernel.K.«eligibleNonresidentPurchases».int o)
    let nonEligible := pos (TaxKernel.K.«nonEligiblePurchases».int o)
    let stateTaxOnEligible := eligible * 650 / 10000
    let remitted := TaxKernel.K.«qualifyingNonresident».bool o && stateTaxOnEligible >= 25
    let taxable := nonEligible + (if remitted then 0 else eligible)
    if taxable == 0 then [] else
    [charge .salesTax s!"Washington state sales tax after nonresident remittance" (eligible + nonEligible) (fun _ => taxable)
       (fun x => x * 650 / 10000)
       (level := .state) (statute := s!"RCW 82.08.0273; {g.year}")]

-- snippet 01ad5350
-- USC-FL-01ad5350 | Fla. Stat. §§ 201.02(1)(a), 201.031(1)
def r_01ad5350 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«flMiamiDadeDeed» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let rateCents : Int := if TaxKernel.K.«singleFamily».bool o then 60 else 105
    [charge .transactions s!"Florida Miami-Dade deed tax and surtax" (pos (TaxKernel.K.«consideration».int o)) id
       (fun (x : Int) => ((x + 99) / 100) * rateCents / 100)
       (level := .state) (statute := s!"Fla. Stat. §§ 201.02(1)(a), 201.031(1); {g.year}")]

-- snippet 01feb8bd
-- USC-AR-01feb8bd | Ark. Code §§ 26-52-457, 26-52-317, 26-53-145 (Act 1008 of 2025)
def r_01feb8bd (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«arFoodAct1008Exemption» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    if g.year >= 2026 then [] else
    [charge .salesTax s!"Arkansas statutory food sales tax" (pos (TaxKernel.K.«grocerySales».int o)) id (fun x => x * 1375 / 100000)
       (level := .state) (statute := s!"Ark. Code §§ 26-52-457, 26-52-317, 26-53-145 (Act 1008 of 2025): 1.375% in 2025, 0% in 2026; {g.year}")]

-- snippet 0263f75e
-- USC-FL-0263f75e | Fla. Stat. ch. 210
def r_0263f75e (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«flCigaretteExcise» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let packs20 := pos (TaxKernel.K.«packs20».int o)
    let packs10 := pos (TaxKernel.K.«packs10».int o)
    let stdCigs := pos (TaxKernel.K.«stdCigarettes».int o)
    let heavyShort := pos (TaxKernel.K.«heavyShortCigarettes».int o)
    let heavyLong := pos (TaxKernel.K.«heavyLongCigarettes».int o)
    let totalUnits := packs20 + packs10 + stdCigs + heavyShort + heavyLong
    let totalTax := (packs20 * 33900 + packs10 * 16950 + stdCigs * 1695 + heavyShort * 3390 + heavyLong * 6780) / 100000
    if totalUnits == 0 then [] else
    [charge .excise s!"Florida cigarette excise tax" totalUnits id (fun _ => totalTax)
       (level := .state) (statute := s!"Fla. Stat. § 210.02(1)-(5); {g.year}")]

-- snippet 043b2ee2
-- USC-FL-043b2ee2 | Fla. Stat. ch. 320 (§§ 320.08, 320.072)
def r_043b2ee2 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«flVehicleLicense» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let w := pos (TaxKernel.K.«weightLbs».int o)
    let singleCents := if w == 0 then 0 else if w < 2500 then 1450 else if w < 3500 then 2250 else 3250
    let c1 := pos (TaxKernel.K.«autosUnder2500».int o)
    let c2 := pos (TaxKernel.K.«autos2500To3499».int o)
    let c3 := pos (TaxKernel.K.«autos3500Plus».int o)
    let base := (if w > 0 then 1 else 0) + c1 + c2 + c3
    let totalTax := (singleCents + c1 * 1450 + c2 * 2250 + c3 * 3250) / 100
    if base == 0 then [] else
    [charge .other s!"Florida motor vehicle annual license tax" base id (fun _ => totalTax)
       (level := .state) (statute := s!"Fla. Stat. § 320.08(2); {g.year}")]

-- snippet 05f35b92
-- USC-WA-05f35b92 | RCW 82.38.030(1)-(9), (12)
def r_05f35b92 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«waMotorFuelExcise» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let rateTenthsCent :=
      if g.year == 2025 then (if TaxKernel.K.«onOrAfterJul1».bool o then 554 else 494)
      else (if TaxKernel.K.«onOrAfterJul1».bool o then 565 else 554)
    [charge .excise s!"Washington motor fuel excise tax" (pos (TaxKernel.K.«gasolineGallons».int o)) id (fun x => x * rateTenthsCent / 1000)
       (level := .state) (statute := s!"RCW 82.38.030(1)-(9), (12); {g.year}")]

-- snippet 0e9ebe50
-- USC-IA-0e9ebe50 | Iowa Code § 422.33
def r_0e9ebe50 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«iaCorporateIncome» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .cit s!"Iowa corporate income tax" (pos (TaxKernel.K.«taxableIncome».int o)) id (fun x =>
      min x 100000 * 550 / 10000 + max (x - 100000) 0 * 710 / 10000)
       (level := .state) (statute := s!"Iowa Code § 422.33: 5.5% up to $100,000 and 7.1% over $100,000; {g.year}")]

-- snippet 12c93a19
-- USC-FL-12c93a19 | Fla. Stat. § 212.055(1),(12)
def r_12c93a19 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«flCountySalesSurtax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    if TaxKernel.K.«repealed».bool o then [] else
    let rawBp := pos (TaxKernel.K.«rateBp».int o)
    let rateBp := if rawBp == 0 then 100 else min rawBp 100
    [charge .salesTax s!"Florida county discretionary sales surtax" (pos (TaxKernel.K.«taxableSales».int o)) id (fun x => x * rateBp / 10000)
       (level := .local) (statute := s!"Fla. Stat. § 212.055(1),(12); {g.year}")]

-- snippet 1465d072
-- USC-FL-1465d072 | Fla. Stat. ch. 328
def r_1465d072 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«flVesselRegistration» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let len := pos (TaxKernel.K.«vesselLengthFt».int o)
    let qty := max 1 (pos (TaxKernel.K.«vesselCount».int o))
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
-- USC-AR-e576459e | Ark. Code §§ 26-51-202(f), 26-51-709, 26-51-717 (Act 719 of 2025, eff. TY 2026+):
--   § 26-51-202(f): nonresident with no physical presence subject to tax if AR receipts exceed $250,000
--   in the current or immediately preceding tax year; § 26-51-709: single-receipts-factor apportionment;
--   § 26-51-717(a): market-based sourcing for receipts other than sales of tangible personal property.
def r_1477f01c (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«arCorporateIncome» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let netInc := pos (TaxKernel.K.«netIncome».int o)
    let arReceipts :=
      if TaxKernel.K.«arReceipts».has o then pos (TaxKernel.K.«arReceipts».int o)
      else pos (TaxKernel.K.«arTppReceipts».int o) + pos (TaxKernel.K.«arServiceMarketReceipts».int o) + pos (TaxKernel.K.«arIntangibleMarketReceipts».int o)
    let priorArReceipts := pos (TaxKernel.K.«priorYearArReceipts».int o)
    let everywhereReceipts := pos (TaxKernel.K.«everywhereReceipts».int o)
    let noPhys := TaxKernel.K.«noPhysicalPresence».bool o
    if g.year >= 2026 && noPhys && arReceipts <= 250000 && priorArReceipts <= 250000 then []
    else
      let base :=
        if g.year >= 2026 && everywhereReceipts > 0 then
          netInc * min arReceipts everywhereReceipts / everywhereReceipts
        else netInc
      let citStatute :=
        if g.year >= 2026 && (everywhereReceipts > 0 || noPhys) then
          s!"Ark. Code §§ 26-51-205(a)(5),(b)(5), 26-51-202(f), 26-51-709, 26-51-717 (Act 719 of 2025): single-receipts-factor market-based sourcing & $250,000 economic nexus; {g.year}"
        else
          s!"Ark. Code § 26-51-205(a)(5), (b)(5): 1%/2%/3%/4.3% corporate income tax; {g.year}"
      [charge .cit s!"Arkansas corporate income tax" base id (fun x =>
        let b1 := min x 3000 * 100 / 10000
        let b2 := min (max (x - 3000) 0) 3000 * 200 / 10000
        let b3 := min (max (x - 6000) 0) 5000 * 300 / 10000
        let b4 := max (x - 11000) 0 * 430 / 10000
        b1 + b2 + b3 + b4)
         (level := .state) (statute := citStatute)]

-- snippet 1951992e
-- USC-ME-1951992e | 36 M.R.S. § 4104
def r_1951992e (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«meNonresidentEstate» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let fedGross := pos (TaxKernel.K.«federalGrossEstate».int o)
    let rawEst := pos (TaxKernel.K.«maineTaxableEstate».int o)
    let est := if rawEst > 0 then rawEst else fedGross
    let meProp := min (pos (TaxKernel.K.«maineSitusProperty».int o)) fedGross
    let excl := if g.year == 2025 then 7000000 else 7160000
    let above := pos (est - excl)
    if above == 0 || fedGross == 0 || meProp == 0 then [] else
    let resTax := bpOf (min above 3000000) 800 + bpOf (min (pos (above - 3000000)) 3000000) 1000 + bpOf (pos (above - 6000000)) 1200
    [charge .estate s!"Maine nonresident estate tax" meProp id (fun _ => resTax * meProp / fedGross)
       (level := .state) (statute := s!"36 M.R.S. §§ 4104, 4103; {g.year}")]

-- snippet 1ff35952
-- USC-ME-1ff35952 | 36 M.R.S. ch. 357 (§§ 2511-2536)
def r_1ff35952 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«meInsurancePremiums» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let stdP := pos (TaxKernel.K.«standardPremiums».int o)
    let ltcP := pos (TaxKernel.K.«ltcDisabilityPremiums».int o)
    let domP := pos (TaxKernel.K.«largeDomesticPremiums».int o)
    let surP := pos (TaxKernel.K.«surplusLinesPremiums».int o)
    let base := stdP + ltcP + domP + surP
    let tax := bpOf stdP 200 + bpOf ltcP 100 + bpOf domP 255 + bpOf surP 300
    if base == 0 then [] else
    [charge .cit s!"Maine insurance companies premiums tax" base id (fun _ => tax)
       (level := .state) (statute := s!"36 M.R.S. §§ 2513, 2531; {g.year}")]

-- snippet 20b5c1be
-- USC-IA-20b5c1be | Iowa Code ch. 453A (Tobacco)
def r_20b5c1be (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«iaTobaccoProductsExcise» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let otp := pos (TaxKernel.K.«wholesalePrice».int o)
    let snuffOz := pos (TaxKernel.K.«snuffOunces».int o)
    let cigarVal := pos (TaxKernel.K.«cigarWholesalePrice».int o)
    let cigarCnt := pos (TaxKernel.K.«cigarCount».int o)
    let base := otp + snuffOz + cigarVal
    if base == 0 then [] else
    let cigarCents := if cigarCnt > 0 then min (cigarVal * 50) (cigarCnt * 50) else cigarVal * 50
    [charge .excise s!"Iowa tobacco products excise tax" base id (fun _ => (otp * 50 + snuffOz * 119 + cigarCents) / 100)
       (level := .state) (statute := s!"Iowa Code ch. 453A: 50% wholesale, snuff $1.19/oz, cigars capped $0.50/cigar; {g.year}")]

-- snippet 225b1abe
-- USC-WA-225b1abe | RCW 84.55.010
def r_225b1abe (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«waPropertyLevyLimit» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .propertyRecurrent s!"Washington regular property levy growth limit" (pos (TaxKernel.K.«priorDistrictLevy».int o)) id (fun x => x * 101 / 100 + pos (TaxKernel.K.«newConstructionLevy».int o))
       (level := .local) (statute := s!"RCW 84.55.010; {g.year}")]

-- snippet 243d057a
-- USC-AR-243d057a | Ark. Code § 26-52-323 (Act 1008 of 2025)
def r_243d057a (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«arCandySoftDrinkSales» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Arkansas candy and soft drinks sales tax" (pos (TaxKernel.K.«candySales».int o)) id (fun x => x * 650 / 10000)
       (level := .state) (statute := s!"Ark. Code § 26-52-323 (Act 1008 of 2025): 6.5% state tax on candy and soft drinks; {g.year}")]

-- snippet 2447c8b1
-- USC-WA-2447c8b1 | RCW 82.46.010; RCW 82.46.035
def r_2447c8b1 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«waLocalReet» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let rateBp := 25 + (if TaxKernel.K.«gmaReet2».bool o then 25 else 0)
    [charge .transactions s!"Washington local real estate excise tax" (pos (TaxKernel.K.«realEstateSalePrice».int o)) id (fun x => x * rateBp / 10000)
       (level := .local) (statute := s!"RCW 82.46.010 (0.25% REET 1); RCW 82.46.035 (0.25% GMA REET 2); {g.year}")]

-- snippet 25d69258
-- USC-SC-25d69258 | S.C. Code Title 12 Ch. 36; SCDOR /tax
def r_25d69258 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«scSalesAndAccommodations» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let retail := pos (TaxKernel.K.«taxableRetailSales».int o)
    let accom := pos (TaxKernel.K.«accommodationsCharges».int o)
    let base := retail + accom
    if base == 0 then [] else
    [charge .salesTax s!"South Carolina sales and accommodations tax" base id (fun _ => bpOf retail 600 + bpOf accom 700)
       (level := .state) (statute := s!"S.C. Code §§ 12-36-910, 12-36-920, 12-36-1110; {g.year}")]

-- snippet 26cb1217
-- USC-WA-26cb1217 | RCW 82.45.180
def r_26cb1217 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«waReetTechFee» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .transactions s!"Washington REET technology transaction fee" (pos (TaxKernel.K.«affidavits».int o)) id (fun x => if TaxKernel.K.«exemptTransfer».bool o then max (x * 5) 10 else x * 5)
       (level := .state) (statute := s!"RCW 82.45.180; {g.year}")]

-- snippet 2b42df98
-- USC-FL-2b42df98 | Fla. Stat. § 193.155(8)
def r_2b42df98 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«flSohPortability» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let priorJust := pos (TaxKernel.K.«priorJustValue».int o)
    let priorAssessed := pos (TaxKernel.K.«priorAssessedValue».int o)
    let newJust := pos (TaxKernel.K.«newJustValue».int o)
    let millageBp := pos (TaxKernel.K.«millageBp».int o)
    let yearsGap := pos (TaxKernel.K.«yearsGap».int o)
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
  match input g TaxKernel.K.«flMobileHomeSales» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Florida new mobile home sales tax" (pos (TaxKernel.K.«newMobileHomePurchase».int o)) id (fun x => x * 300 / 10000)
       (level := .state) (statute := s!"Fla. Stat. § 212.05(1)(a)1.b.; {g.year}")]

-- snippet 301db128
-- USC-WA-301db128 | RCW 84.04.080; RCW 84.36.070; RCW 84.36.110
def r_301db128 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«waBusinessPersonalProperty» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let exempt := if TaxKernel.K.«soleProprietor».bool o then 15000 else 0
    let rateBp := min (if TaxKernel.K.«levyRateBp».int o > 0 then TaxKernel.K.«levyRateBp».int o else 100) 100
    [charge .propertyRecurrent s!"Washington business personal property tax" (pos (TaxKernel.K.«businessPersonalPropertyValue».int o)) id (fun x => max (x - exempt) 0 * rateBp / 10000)
       (level := .state) (statute := s!"RCW 84.04.080; RCW 84.36.070; RCW 84.36.110; {g.year}")]

-- snippet 31868a85
-- USC-FL-31868a85 | Fla. Stat. § 201.02(2),(4)
def r_31868a85 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«flCoopLandTrustTransfer» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .transactions s!"Florida cooperative and land trust transfer tax" (pos (TaxKernel.K.«consideration».int o)) id
       (fun (x : Int) => ((x + 99) / 100) * 70 / 100)
       (level := .state) (statute := s!"Fla. Stat. § 201.02(2),(4); {g.year}")]

-- snippet 31a1002f
-- USC-WA-31a1002f | RCW 46.17.323; RCW 46.17.324
def r_31a1002f (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«waEvHybridRegFee» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let hybrids := pos (TaxKernel.K.«hybridVehicles».int o)
    [charge .other s!"Washington electric and hybrid vehicle registration fee" (pos (TaxKernel.K.«electricVehicles».int o)) id (fun x => x * 225 + hybrids * 75)
       (level := .state) (statute := s!"RCW 46.17.323; RCW 46.17.324; {g.year}")]

-- snippet 36fb757a
-- USC-FL-36fb757a | Fla. Stat. § 212.05
def r_36fb757a (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«flSpecialSales» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let services := pos (TaxKernel.K.«taxableServices».int o)
    let elec := pos (TaxKernel.K.«electricityCharges».int o)
    let amuse := pos (TaxKernel.K.«amusementReceipts».int o)
    let mobileHome := pos (TaxKernel.K.«newMobileHomePrice».int o)
    let boat := pos (TaxKernel.K.«boatPrice».int o)
    let totalBase := services + elec + amuse + mobileHome + boat
    -- Fla. Stat. § 212.05(1)(e)1.c. (2026 Florida Statutes): "the tax rate for charges for electrical power or energy is
    -- 4.35 percent" (A9 law fix 2026-12-11: was 6.95 %, the 4.35 % sales tax plus the 2.6 % ch. 203 gross receipts
    -- tax, which r_741b2363 already charges)
    let totalTax := bpOf services 600 + bpOf elec 435 + bpOf amuse 400 + bpOf mobileHome 300 + min (bpOf boat 600) 18000
    if totalBase == 0 then [] else
    [charge .salesTax s!"Florida special-rate sales and use tax" totalBase id (fun _ => totalTax)
       (level := .state) (statute := s!"Fla. Stat. § 212.05(1), (5); {g.year}")]

-- snippet 371f5d17
-- USC-SC-371f5d17 | S.C. Code Title 12 Ch. 21; SCDOR /tax
def r_371f5d17 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«scTobaccoVaporExcise» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let packs20 := pos (TaxKernel.K.«cigarettePacks20».int o)
    let sticks := pos (TaxKernel.K.«smokingCigarettes».int o)
    let heated := pos (TaxKernel.K.«heatedCigarettes».int o)
    let vaporMl := pos (TaxKernel.K.«vaporMl».int o)
    let otpPrice := pos (TaxKernel.K.«otpManufacturerPrice».int o)
    let base := packs20 + sticks + heated + vaporMl + otpPrice
    let new2026 := if g.year >= 2026 then heated * 21375 + vaporMl * 50000 else 0
    let tax := (packs20 * 570000 + sticks * 28500 + new2026 + otpPrice * 50000) / 1000000
    if base == 0 then [] else
    [charge .excise s!"South Carolina tobacco and vapor excise tax" base id (fun _ => tax)
       (level := .state) (statute := s!"S.C. Code §§ 12-21-620, 12-21-625, 12-21-800; {g.year}")]

-- snippet 3729ae98
-- USC-WY-3729ae98 | W.S. 39-11-101(a)(xvii), 39-11-105
def r_3729ae98 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«wyAdValoremProperty» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let minFmv := pos (TaxKernel.K.«mineralFmv».int o)
    let indFmv := pos (TaxKernel.K.«industrialFmv».int o)
    let resFmv := pos (TaxKernel.K.«residentialFmv».int o)
    let millBp := pos (TaxKernel.K.«millRateBp».int o)
    let resEx :=
      if TaxKernel.K.«age65Exemption».bool o && resFmv <= 3000000 then bpOf resFmv 5000
      else if TaxKernel.K.«singleFamilyOwnerOccupied».bool o then bpOf (min resFmv 1000000) 2500
      else 0
    let assessed := minFmv + bpOf indFmv 1150 + bpOf (pos (resFmv - resEx)) 950
    if assessed == 0 || millBp == 0 then [] else
    [charge .propertyRecurrent s!"Wyoming ad valorem property tax" assessed id (fun x => bpOf x millBp)
       (level := .local) (statute := s!"W.S. 39-11-101(a)(xvii), 39-11-105(a)(xliii)-(xlvi); {g.year}")]

-- snippet 3a251a63
-- USC-WA-3a251a63 | RCW 82.29A.030
def r_3a251a63 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«waLeaseholdExcise» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Washington leasehold excise tax" (pos (TaxKernel.K.«publicPropertyLeaseRent».int o)) id (fun x => x * 1284 / 10000)
       (level := .state) (statute := s!"RCW 82.29A.030; {g.year}")]

-- snippet 3b3e179f
-- USC-WA-3b3e179f | Wash. Const. art. VII, § 2; RCW 84.52.050
def r_3b3e179f (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«waRegularPropertyCap» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let reqBp := if TaxKernel.K.«requestedRateBp».int o > 0 then TaxKernel.K.«requestedRateBp».int o else 100
    [charge .propertyRecurrent s!"Washington regular property tax cap" (pos (TaxKernel.K.«assessedValue».int o)) id (fun x => x * min reqBp 100 / 10000)
       (level := .state) (statute := s!"Wash. Const. art. VII, § 2; RCW 84.52.050; {g.year}")]

-- snippet 3d6b85e4
-- USC-WA-3d6b85e4 | RCW 82.14B.030; RCW 82.86.020
def r_3d6b85e4 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«waTelecomLineExcise» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let months := max (pos (TaxKernel.K.«months».int o)) 1
    [charge .excise s!"Washington 911 and 988 line excise tax" (pos (TaxKernel.K.«wirelessLines».int o)) id (fun x => x * months * 65 / 100)
       (level := .state) (statute := s!"RCW 82.14B.030; RCW 82.86.020; {g.year}")]

-- snippet 3dc8490a
-- USC-WA-3dc8490a | RCW 82.04.440
def r_3dc8490a (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«waMultipleActivitiesBno» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let sellTax := pos (TaxKernel.K.«sellingBnoDue».int o)
    [charge .cit s!"Washington B&O tax after multiple activities credit" (pos (TaxKernel.K.«manufacturingBnoDue».int o)) id (fun x => x + sellTax - min x sellTax)
       (level := .state) (statute := s!"RCW 82.04.440; {g.year}")]

-- snippet 3fc819bd
-- USC-WA-3fc819bd | RCW 82.08.0293; RCW 82.12.0293
def r_3fc819bd (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«waGroceryFoodExemption» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let grocery := pos (TaxKernel.K.«groceryFoodAmount».int o)
    let taxable := pos (TaxKernel.K.«preparedFoodAmount».int o) + pos (TaxKernel.K.«softDrinksAmount».int o)
    if taxable == 0 then [] else
    [charge .salesTax s!"Washington food sales tax net of grocery exemption" (grocery + taxable) (fun _ => taxable)
       (fun x => x * 650 / 10000)
       (level := .state) (statute := s!"RCW 82.08.0293; RCW 82.12.0293; {g.year}")]

-- snippet 464b10d9
-- USC-WA-464b10d9 | RCW 82.04.299(1)
def r_464b10d9 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«waAdvancedComputingSurcharge» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let rateBp := if g.year == 2025 then 122 else 750
    [charge .cit s!"Washington select advanced computing B&O surcharge" (pos (TaxKernel.K.«advancedComputingReceipts».int o)) id (fun x => min (x * rateBp / 10000) 75000000)
       (level := .state) (statute := s!"RCW 82.04.299(1); {g.year}")]

-- snippet 48247610
-- USC-AL-48247610 | Ala. Code Title 40, Ch. 12; ALDOR business-license page
def r_48247610 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«alTobaccoVaporExcise» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let cigPacks := pos (TaxKernel.K.«cigarettePacks20».int o)
    let heatedPacks := pos (TaxKernel.K.«heatedTobaccoPacks20».int o)
    let vaporMl := pos (TaxKernel.K.«vaporMl».int o)
    let cigars := pos (TaxKernel.K.«cigars».int o)
    let totalUnits := cigPacks + heatedPacks + vaporMl + cigars
    let vaporPart := if g.year >= 2026 then vaporMl * 1000 else 0
    let totalTax := (cigPacks * 6750 + heatedPacks * 3400 + vaporPart + cigars * 405) / 10000
    if totalUnits == 0 then [] else
    [charge .excise s!"Alabama tobacco and vapor excise tax" totalUnits id (fun _ => totalTax)
       (level := .state) (statute := s!"Ala. Code §§ 40-25-2, 40-25-2.1, 40-25-81; {g.year}")]

-- snippet 48c9fd98
-- USC-FL-48c9fd98 | Fla. Stat. § 201.02(8),(9),(11)
def r_48c9fd98 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«flSpecialDeedBase» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    if TaxKernel.K.«employeeRelocationExempt».bool o then [] else
    let bid := pos (TaxKernel.K.«foreclosureBid».int o)
    let base := if bid > 0 then bid else pos (TaxKernel.K.«consideration».int o)
    let gross := base + pos (TaxKernel.K.«forgivenMortgageDebt».int o)
    [charge .transactions s!"Florida short sale and foreclosure deed tax" gross (fun _ => base)
       (fun (x : Int) => ((x + 99) / 100) * 70 / 100)
       (level := .state) (statute := s!"Fla. Stat. § 201.02(8),(9),(11); {g.year}")]

-- snippet 4fb09101
-- USC-WA-4fb09101 | RCW 82.45.060(1)(c); Laws 2026 ch. 171 § 1
def r_4fb09101 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«waAgTimberReet» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .transactions s!"Washington agricultural and timberland REET" (pos (TaxKernel.K.«realEstateSalePrice».int o)) id (fun x => x * 128 / 10000)
       (level := .state) (statute := s!"RCW 82.45.060(1)(c); Laws 2026 ch. 171 § 1; {g.year}")]

-- snippet 502e875e
-- USC-WA-502e875e | RCW 82.45.010(2)(a)
def r_502e875e (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«waControllingInterestReet» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let pct := pos (TaxKernel.K.«controllingInterestTransferredPct».int o)
    if pct < 50 || !TaxKernel.K.«within36Months».bool o then [] else
    let calcReet := fun (x : Int) =>
      min x 525000 * 110 / 10000 +
      min (max (x - 525000) 0) 1000000 * 128 / 10000 +
      min (max (x - 1525000) 0) 1500000 * 275 / 10000 +
      max (x - 3025000) 0 * 300 / 10000
    [charge .transactions s!"Washington controlling interest real estate excise tax" (pos (TaxKernel.K.«entityWaRealPropertyValue».int o)) id calcReet
       (level := .state) (statute := s!"RCW 82.45.010(2)(a); RCW 82.45.060; {g.year}")]

-- snippet 50a60a28
-- USC-WY-50a60a28 | W.S. 39-17-104, 39-18-104, 39-14-104, 12-3-101
def r_50a60a28 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«wyFuelTobaccoLiquorCoalExcise» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let gas := pos (TaxKernel.K.«gasolineGallons».int o)
    let avgas := pos (TaxKernel.K.«aviationGasGallons».int o)
    let cigs := pos (TaxKernel.K.«cigaretteSticks».int o)
    let snuff := pos (TaxKernel.K.«moistSnuffOz».int o)
    let otp := pos (TaxKernel.K.«otpWholesale».int o)
    let vapor := pos (TaxKernel.K.«vaporWholesale».int o)
    let surfCoal := pos (TaxKernel.K.«surfaceCoalValue».int o)
    let ugCoal := pos (TaxKernel.K.«undergroundCoalValue».int o)
    let wine := pos (TaxKernel.K.«wine100MlUnits».int o)
    let spirits := pos (TaxKernel.K.«spirits100MlUnits».int o)
    let malt := pos (TaxKernel.K.«maltLiters».int o)
    let base := gas + avgas + cigs + snuff + otp + vapor + surfCoal + ugCoal + wine + spirits + malt
    let tax := (gas * 2400 + avgas * 400 + cigs * 300 + snuff * 6000 + otp * 2000 + vapor * 1500 + surfCoal * 600 + ugCoal * 375 + wine * 75 + spirits * 250 + malt * 50) / 10000
    if base == 0 then [] else
    [charge .excise s!"Wyoming fuel, tobacco, liquor, and coal excise tax" base id (fun _ => tax)
       (level := .state) (statute := s!"W.S. 39-17-104, 39-18-104, 39-14-104, 12-3-101; {g.year}")]

-- snippet 549a3bf2
-- USC-AR-549a3bf2 | Ark. Code §§ 26-52-317(c)(1), 26-53-145(c)(1) (pre-Act 1008)
def r_549a3bf2 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«arFoodStatutorySales2025» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    if g.year != 2025 then [] else
    [charge .salesTax s!"Arkansas reduced food sales tax" (pos (TaxKernel.K.«grocerySales».int o)) id (fun x => x * 1375 / 100000)
       (level := .state) (statute := s!"Ark. Code §§ 26-52-317(c)(1), 26-53-145(c)(1): 1.375% statutory food tax (2025); {g.year}")]

-- snippet 553aab79
-- USC-WA-553aab79 | RCW 82.12.020; RCW 82.12.818
def r_553aab79 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«waMotorVehicleUseTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let baseRate := if g.year == 2025 then 680 else 700
    let luxThresh := if TaxKernel.K.«julToDec2026».bool o then 102000 else 100000
    [charge .salesTax s!"Washington motor vehicle use tax" (pos (TaxKernel.K.«vehicleValue».int o)) id
       (fun x => x * baseRate / 10000 + (if g.year >= 2026 then max (x - luxThresh) 0 * 800 / 10000 else 0))
       (level := .state) (statute := s!"RCW 82.12.020(4); RCW 82.12.818; {g.year}")]

-- snippet 56d1bc23
-- USC-IA-56d1bc23 | Iowa Code § 423.2(5)-(6)
def r_56d1bc23 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«iaEnumeratedServicesSales» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Iowa enumerated services sales tax" (pos (TaxKernel.K.«servicePrice».int o)) id (fun x => x * 600 / 10000)
       (level := .state) (statute := s!"Iowa Code § 423.2(5)-(6): 6% sales tax on enumerated services; {g.year}")]

-- snippet 5b820a9b
-- USC-ME-5b820a9b | 36 M.R.S. ch. 704 (§§ 4401-4409)
def r_5b820a9b (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«meTobaccoProductsExcise» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let smokelessOz := pos (TaxKernel.K.«smokelessTobaccoOz».int o)
    let otpCost := pos (TaxKernel.K.«otherTobaccoCost».int o)
    let base := smokelessOz + otpCost
    let smokelessCents := if g.year == 2025 then 202 else 354
    let otpBp := if g.year == 2025 then 4300 else 7500
    if base == 0 then [] else
    [charge .excise s!"Maine tobacco products excise tax" base id (fun _ => smokelessOz * smokelessCents / 100 + bpOf otpCost otpBp)
       (level := .state) (statute := s!"36 M.R.S. § 4403; {g.year}")]

-- snippet 5cafcbc0
-- USC-ME-5cafcbc0 | 36 M.R.S. ch. 367, 371, 373, 375, 377, 701, 709, 714, 719, 721
def r_5cafcbc0 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«meSpecialIndustryExcise» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let mining := pos (TaxKernel.K.«miningGrossProceeds».int o)
    let nursing := pos (TaxKernel.K.«nursingNetRevenue».int o)
    let hospital := pos (TaxKernel.K.«hospitalRevenue».int o)
    let blueberry := pos (TaxKernel.K.«blueberryLbs».int o)
    let quahog := pos (TaxKernel.K.«quahogBushels».int o)
    let recycling := pos (TaxKernel.K.«tiresAndBatteries».int o)
    let base := mining + nursing + hospital + blueberry + quahog + recycling
    let tax := bpOf mining 500 + bpOf nursing 600 + bpOf hospital 325 + (blueberry * 15 + quahog * 1200 + recycling * 1000) / 1000
    if base == 0 then [] else
    [charge .excise s!"Maine special industry excise tax" base id (fun _ => tax)
       (level := .state) (statute := s!"36 M.R.S. §§ 2856, 2872, 2892, 4303, 4712, 4832; {g.year}")]

-- snippet 5ea837fd
-- USC-WA-5ea837fd | RCW 82.45.010(3)
def r_5ea837fd (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«waReetStatutoryExemptions» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let exempt := pos (TaxKernel.K.«exemptTransferValue».int o)
    let taxable := pos (TaxKernel.K.«nonExemptRealEstateValue».int o)
    if taxable == 0 then [] else
    let calcReet := fun (x : Int) =>
      min x 525000 * 110 / 10000 +
      min (max (x - 525000) 0) 1000000 * 128 / 10000 +
      min (max (x - 1525000) 0) 1500000 * 275 / 10000 +
      max (x - 3025000) 0 * 300 / 10000
    [charge .transactions s!"Washington real estate excise tax net of statutory exemptions" (exempt + taxable) (fun _ => taxable) calcReet
       (level := .state) (statute := s!"RCW 82.45.010(3); RCW 82.45.060; {g.year}")]

-- snippet 5eaf7d69
-- USC-WA-5eaf7d69 | RCW 82.38.030(10)
def r_5eaf7d69 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«waDieselFuelExcise» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let rateTenthsCent :=
      if g.year == 2025 then (if TaxKernel.K.«onOrAfterJul1».bool o then 584 else 494)
      else (if TaxKernel.K.«onOrAfterJul1».bool o then 595 else 584)
    [charge .excise s!"Washington special fuel diesel excise tax" (pos (TaxKernel.K.«dieselGallons».int o)) id (fun x => x * rateTenthsCent / 1000)
       (level := .state) (statute := s!"RCW 82.38.030(10); {g.year}")]

-- snippet 62aed482
-- USC-WA-62aed482 | RCW 83.100.040(2)(b)
def r_62aed482 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«waEstateApportioned» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let calcEstate := fun (t : Int) =>
      if TaxKernel.K.«jul2025ToJun2026».bool o then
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
    let waProp := pos (TaxKernel.K.«waPropertyValue».int o)
    let gross := pos (TaxKernel.K.«grossEstateValue».int o)
    [charge .estate s!"Washington apportioned estate tax" (pos (TaxKernel.K.«waTaxableEstate».int o)) id (fun x => if gross > 0 then calcEstate x * min waProp gross / gross else calcEstate x)
       (level := .state) (statute := s!"RCW 83.100.040(2)(b); {g.year}")]

-- snippet 63e4f159
-- USC-WA-63e4f159 | RCW 82.08.0281; RCW 82.12.0275
def r_63e4f159 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«waPrescriptionProstheticExemption» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let exempt := pos (TaxKernel.K.«prescriptionDrugAmount».int o) + pos (TaxKernel.K.«prostheticDeviceAmount».int o)
    let taxable := pos (TaxKernel.K.«nonExemptMedicalSupplies».int o)
    if taxable == 0 then [] else
    [charge .salesTax s!"Washington medical sales tax net of prescription exemption" (exempt + taxable) (fun _ => taxable)
       (fun x => x * 650 / 10000)
       (level := .state) (statute := s!"RCW 82.08.0281; RCW 82.12.0275; {g.year}")]

-- snippet 65f769d5
-- USC-IA-65f769d5 | Iowa Code ch. 453A (Cigarette)
def r_65f769d5 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«iaCigaretteExcise» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let p20 := pos (TaxKernel.K.«packs20».int o)
    let p25 := pos (TaxKernel.K.«packs25».int o)
    let totalPacks := p20 + p25
    if totalPacks == 0 then [] else
    [charge .excise s!"Iowa cigarette excise tax" totalPacks id (fun _ => (p20 * 136 + p25 * 170) / 100)
       (level := .state) (statute := s!"Iowa Code ch. 453A: $1.36 per 20-pack and $1.70 per 25-pack; {g.year}")]

-- snippet 6a3600ab
-- USC-FL-6a3600ab | Fla. Stat. § 196.031(7)
def r_6a3600ab (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«flDamagedHomestead» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let assessed := pos (TaxKernel.K.«assessedValue».int o)
    let keepsExemption := !TaxKernel.K.«homesteadDamagedUninhabitable».bool o || (TaxKernel.K.«intendsToRebuild».bool o && pos (TaxKernel.K.«yearsSinceDamage».int o) <= 5)
    let ex := if keepsExemption then pos (TaxKernel.K.«homesteadExemption».int o) else 0
    let rateBp := pos (TaxKernel.K.«millageBp».int o)
    [charge .propertyRecurrent s!"Florida damaged homestead property tax" assessed (fun x => max (x - ex) 0) (fun x => x * rateBp / 10000)
       (level := .local) (statute := s!"Fla. Stat. § 196.031(7); {g.year}")]

-- snippet 6a873c9b
-- USC-FL-6a873c9b | Fla. Stat. § 212.055
def r_6a873c9b (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«flCountyDiscretionarySurtax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let itemPrice := pos (TaxKernel.K.«tppItemPrice».int o)
    let rateBp := pos (TaxKernel.K.«surtaxRateBp».int o)
    let cappedRateBp := if TaxKernel.K.«subjectToOnePctCap».bool o then min rateBp 100 else rateBp
    let taxableBase := min itemPrice 5000
    if taxableBase == 0 || cappedRateBp == 0 then [] else
    [charge .salesTax s!"Florida county discretionary sales surtax" taxableBase id (fun x => bpOf x cappedRateBp)
       (level := .local) (statute := s!"Fla. Stat. § 212.055(1)-(9); {g.year}")]

-- snippet 7065277f
-- USC-WA-7065277f | Laws 2025 ch. 420 § 201 (Chapter 82.04 RCW)
def r_7065277f (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«waHighGrossBnoSurcharge» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .cit s!"Washington high gross income B&O surcharge" (pos (TaxKernel.K.«waTaxableGrossReceipts».int o)) id (fun x => if g.year >= 2026 then max (x - 250000000) 0 * 50 / 10000 else 0)
       (level := .state) (statute := s!"Laws 2025 ch. 420 § 201; {g.year}")]

-- snippet 728f9ef9
-- USC-WA-728f9ef9 | RCW 82.08.020(2)(a)
def r_728f9ef9 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«waRentalCarAdditionalTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let base := pos (TaxKernel.K.«rentalCarAmount».int o)
    if base == 0 then [] else
    let rBp := if g.year == 2025 then 590 else 1190
    [charge .salesTax s!"Washington additional car rental sales tax" base id (fun x => x * rBp / 10000)
       (level := .state) (statute := s!"RCW 82.08.020(2)(a); {g.year}")]

-- snippet 7296f7e4
-- USC-WY-7296f7e4 | W.S. 17-16-1630, 17-29-209
def r_7296f7e4 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«wyAnnualReportLicense» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let assets := pos (TaxKernel.K.«wyAssets».int o)
    [charge .cit s!"Wyoming annual report license tax" (max 1 assets) id (fun _ => max 60 (bpOf assets 2))
       (level := .state) (statute := s!"W.S. 17-16-1630(a), 17-29-209(a); {g.year}")]

-- snippet 741b2363
-- USC-FL-741b2363 | Fla. Stat. chs. 202, 203, 212
def r_741b2363 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«flCommAndGrossReceipts» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let retailComm := pos (TaxKernel.K.«retailCommunications».int o)
    let satComm := pos (TaxKernel.K.«satelliteServices».int o)
    let telecomGr := pos (TaxKernel.K.«telecomGrossReceipts».int o)
    let utilityGr := pos (TaxKernel.K.«utilityGrossReceipts».int o)
    let electricGr := pos (TaxKernel.K.«electricGrossReceipts».int o)
    let totalBase := retailComm + satComm + telecomGr + utilityGr + electricGr
    let totalTax := bpOf retailComm 492 + bpOf satComm 907 + bpOf telecomGr 252 + bpOf utilityGr 250 + bpOf electricGr 260
    if totalBase == 0 then [] else
    [charge .salesTax s!"Florida communications and gross receipts tax" totalBase id (fun _ => totalTax)
       (level := .state) (statute := s!"Fla. Stat. §§ 202.12(1)(a)-(b), 203.01(1)(b); {g.year}")]

-- snippet 75981087
-- USC-WY-75981087 | W.S. 39-15-105(a)(vi)
def r_75981087 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«wySalesTaxEssentialExemption» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let gross := pos (TaxKernel.K.«grossPurchases».int o)
    let exempt := pos (TaxKernel.K.«exemptFoodAndMedical».int o)
    let taxable := pos (gross - exempt)
    if taxable == 0 then [] else
    [charge .salesTax s!"Wyoming state sales tax net of essential exemptions" taxable id (fun x => bpOf x 400)
       (level := .state) (statute := s!"W.S. 39-15-105(a)(vi)(A)-(E); {g.year}")]

-- snippet 76e74df0
-- USC-SC-76e74df0 | S.C. Code Title 12 Ch. 6; SCDOR /tax/corporate
def r_76e74df0 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«scCorporateIncome» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let inc := pos (TaxKernel.K.«scTaxableIncome».int o) + pos (TaxKernel.K.«decoupledAddbacks».int o)
    if inc == 0 then [] else
    [charge .cit s!"South Carolina corporate income tax" inc id (fun x => bpOf x 500)
       (level := .state) (statute := s!"S.C. Code § 12-6-530: 5% corporate income tax; {g.year}")]

-- snippet 7a1561ec
-- USC-IA-7a1561ec | Iowa Code § 423.2(8)
def r_7a1561ec (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«iaBundledTransactionSales» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Iowa bundled transactions sales tax" (pos (TaxKernel.K.«bundledPrice».int o)) id (fun x => x * 600 / 10000)
       (level := .state) (statute := s!"Iowa Code § 423.2(8): 6% sales tax on bundled transactions; {g.year}")]

-- snippet 7ab4a23b
-- USC-ME-7ab4a23b | 36 M.R.S. ch. 819 (§§ 5205-5206-G)
def r_7ab4a23b (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«meFinancialFranchise» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let netInc := pos (TaxKernel.K.«maineNetIncome».int o)
    let assets := pos (TaxKernel.K.«maineAssets».int o)
    let assetsOnly := TaxKernel.K.«electAssetsOnly».bool o
    let base := netInc + assets
    let tax := if assetsOnly then assets * 39 / 100000 else bpOf netInc 100 + assets * 8 / 100000
    if base == 0 then [] else
    [charge .cit s!"Maine financial institution franchise tax" base id (fun _ => tax)
       (level := .state) (statute := s!"36 M.R.S. § 5206; {g.year}")]

-- snippet 7b9c38a0
-- USC-FL-7b9c38a0 | Fla. Stat. § 201.02(1)(b)
def r_7b9c38a0 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«flConduitEntityTransfer» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    if pos (TaxKernel.K.«yearsHeld».int o) > 3 then [] else
    let rawShare := pos (TaxKernel.K.«realtyShareBp».int o)
    let shareBp := if rawShare == 0 then 10000 else min rawShare 10000
    let base := (pos (TaxKernel.K.«consideration».int o)) * shareBp / 10000
    [charge .transactions s!"Florida conduit entity transfer tax" base id
       (fun (x : Int) => ((x + 99) / 100) * 70 / 100)
       (level := .state) (statute := s!"Fla. Stat. § 201.02(1)(b); {g.year}")]

-- snippet 7e89d578
-- USC-AR-7e89d578 | DFA Sales & Use Tax FAQs
-- USC-AR-2891ddd0 | Ark. Code §§ 26-74-201 et seq., 26-75-201 et seq.; DFA Sales & Use Tax FAQs:
--   Destination-sourced city and county local sales and use tax at jurisdiction rate; $2,500
--   single-transaction cap applies to motor vehicles licensed for highway use, aircraft, watercraft,
--   manufactured housing (and business purchase rebate on invoices exceeding $2,500).
def r_7e89d578 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«arCombinedSalesUseTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let sales := pos (TaxKernel.K.«taxableSales».int o)
    let stateCharge :=
      charge .salesTax s!"Arkansas combined state sales and use tax" sales id (fun x => x * 650 / 10000)
        (level := .state) (statute := s!"DFA Sales & Use Tax FAQs: 6.5% combined state sales and use tax; {g.year}")
    let localBp :=
      if TaxKernel.K.«localRateBp».has o then pos (TaxKernel.K.«localRateBp».int o)
      else pos (TaxKernel.K.«cityRateBp».int o) + pos (TaxKernel.K.«countyRateBp».int o)
    let localCharges :=
      if g.year == 2026 && localBp > 0 then
        let localBase :=
          if TaxKernel.K.«singleTransactionCap».bool o || TaxKernel.K.«businessPurchaseRebate».bool o then min sales 2500
          else sales
        [charge .salesTax s!"Arkansas local city and county sales and use tax" localBase id (fun x => x * localBp / 10000)
           (level := .local) (statute := s!"Ark. Code §§ 26-74-201 et seq., 26-75-201 et seq.; DFA Sales & Use Tax FAQs ($2,500 single-transaction cap where applicable); {g.year}")]
      else []
    stateCharge :: localCharges

-- snippet 8110f23f
-- USC-WA-8110f23f | RCW 67.28.180; RCW 67.28.181
def r_8110f23f (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«waLocalLodgingTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let capSpecial := if TaxKernel.K.«seattleKingCounty».bool o then 400 else 200
    let rawBasic := pos (TaxKernel.K.«basicRateBp».int o)
    let rawSpecial := pos (TaxKernel.K.«specialRateBp».int o)
    let basicBp := if rawBasic == 0 && rawSpecial == 0 then 200 else min rawBasic 200
    let specialBp := if rawBasic == 0 && rawSpecial == 0 then capSpecial else min rawSpecial capSpecial
    let rateBp := basicBp + specialBp
    [charge .excise s!"Washington local transient lodging excise tax" (pos (TaxKernel.K.«hotelRoomCharges».int o)) id (fun x => x * rateBp / 10000)
       (level := .local) (statute := s!"RCW 67.28.180(1); RCW 67.28.181(1),(2)(c); {g.year}")]

-- snippet 82f53233
-- USC-SD-82f53233 | S.D. Dep't of Revenue, Businesses Taxes (dor.sd.gov/businesses/taxes/)
def r_82f53233 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«sdContractorsExcise» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"South Dakota contractor's excise tax" (pos (TaxKernel.K.«grossReceipts».int o)) id (fun x => bpOf x 200)
       (level := .state) (statute := s!"SDCL Ch. 10-46A, 10-46B: 2% contractor's excise tax; {g.year}")]

-- snippet 8357eece
-- USC-WA-8357eece | RCW 46.17.350(1)(j); RCW 46.17.365(1)
def r_8357eece (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«waPassengerVehicleWeightFee» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let wt := pos (TaxKernel.K.«passengerVehicleScaleWeightLb».int o)
    if wt == 0 then [] else
    let weightFee :=
      if g.year == 2025 then
        if wt <= 4000 then 25 else if wt <= 6000 then 45 else if wt <= 8000 then 65 else 72
      else
        if wt <= 4000 then 35 else if wt <= 6000 then 65 else if wt <= 8000 then 82 else 96
    [charge .other s!"Washington passenger vehicle registration and weight fee" wt id (fun _ => 30 + weightFee)
       (level := .state) (statute := s!"RCW 46.17.350(1)(j); RCW 46.17.365(1); {g.year}")]

-- snippet 87816dd5
-- USC-WA-87816dd5 | RCW 82.12.020
def r_87816dd5 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«waStateUseTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let base := pos (TaxKernel.K.«untaxedUseAmount».int o)
    if base == 0 then [] else
    [charge .salesTax s!"Washington state use tax" base id (fun x => x * 650 / 10000)
       (level := .state) (statute := s!"RCW 82.12.020; {g.year}")]

-- snippet 8b81fcda
-- USC-WA-8b81fcda | RCW 82.08.150(1)-(2), (5)-(6)
def r_8b81fcda (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«waSpiritsExcise» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let isLic := TaxKernel.K.«isLicensee».bool o
    let pctBp := if isLic then 1370 else 2050
    let literRate := if isLic then 24408 else 37708
    let liters := pos (TaxKernel.K.«spiritsLiters».int o)
    [charge .excise s!"Washington spirits retail and liter tax" (pos (TaxKernel.K.«spiritsRetailPrice».int o)) id (fun x => (x * pctBp + liters * literRate) / 10000)
       (level := .state) (statute := s!"RCW 82.08.150(1)-(2), (5)-(6); {g.year}")]

-- snippet 8e13b331
-- USC-WA-8e13b331 | RCW 84.38.030
def r_8e13b331 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«waSeniorPropertyDeferral» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let eqCap := pos (TaxKernel.K.«equityValue».int o) * 80 / 100
    [charge .propertyRecurrent s!"Washington property tax after senior deferral" (pos (TaxKernel.K.«annualPropertyTax».int o)) id (fun x => if TaxKernel.K.«eligibleSeniorOrDisabled».bool o then max (x - min x eqCap) 0 else x)
       (level := .state) (statute := s!"RCW 84.38.030; {g.year}")]

-- snippet 91a0b9aa
-- USC-FL-91a0b9aa | Fla. Stat. § 196.031(8)
def r_91a0b9aa (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«flHomesteadExemptionOrder» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let assessed := pos (TaxKernel.K.«assessedValue».int o)
    let hsEx := pos (TaxKernel.K.«homesteadExemption».int o)
    let otherEx := pos (TaxKernel.K.«otherExemption».int o)
    let rateBp := pos (TaxKernel.K.«millageBp».int o)
    [charge .propertyRecurrent s!"Florida ordered-exemption property tax" assessed (fun x => max (max (x - hsEx) 0 - otherEx) 0) (fun x => x * rateBp / 10000)
       (level := .local) (statute := s!"Fla. Stat. § 196.031(8); {g.year}")]

-- snippet 956e5dc0
-- USC-WA-956e5dc0 | RCW 82.08.02565; RCW 82.12.02565
def r_956e5dc0 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«waManufacturingMachineryExemption» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let exempt := pos (TaxKernel.K.«manufacturingMachineryAmount».int o)
    let taxable := pos (TaxKernel.K.«nonQualifyingEquipmentAmount».int o)
    if taxable == 0 then [] else
    [charge .salesTax s!"Washington equipment sales tax net of M&E exemption" (exempt + taxable) (fun _ => taxable)
       (fun x => x * 650 / 10000)
       (level := .state) (statute := s!"RCW 82.08.02565; RCW 82.12.02565; {g.year}")]

-- snippet 959101d0
-- USC-WA-959101d0 | RCW 82.08.020(1)(b)-(e)
def r_959101d0 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«waRetailSalesDigitalServices» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let base := pos (TaxKernel.K.«digitalGoodsAmount».int o) + pos (TaxKernel.K.«retailServicesAmount».int o) + pos (TaxKernel.K.«warrantiesAmount».int o)
    if base == 0 then [] else
    [charge .salesTax s!"Washington retail sales tax on digital goods and services" base id (fun x => x * 650 / 10000)
       (level := .state) (statute := s!"RCW 82.08.020(1)(b)-(e); {g.year}")]

-- snippet 9fd25119
-- USC-FL-9fd25119 | Fla. Stat. § 193.155
def r_9fd25119 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«flSaveOurHomes» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let prior := pos (TaxKernel.K.«priorAssessedValue».int o)
    let justVal := pos (TaxKernel.K.«justValue».int o)
    let capBp := min 300 (pos (TaxKernel.K.«cpiBp».int o))
    let cappedAssessed := min justVal (prior + prior * capBp / 10000)
    let rateBp := pos (TaxKernel.K.«millageBp».int o)
    [charge .propertyRecurrent s!"Florida Save Our Homes property tax" justVal (fun _ => cappedAssessed) (fun x => x * rateBp / 10000)
       (level := .local) (statute := s!"Fla. Stat. § 193.155; {g.year}")]

-- snippet 9fe5cc7e
-- USC-AL-9fe5cc7e | Ala. Code Title 40, Ch. 12; ALDOR business-license page
def r_9fe5cc7e (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«alMotorFuelExcise» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let gas := pos (TaxKernel.K.«gasolineGallons».int o)
    let diesel := pos (TaxKernel.K.«dieselGallons».int o)
    let avgas := pos (TaxKernel.K.«aviationGasGallons».int o)
    let jet := pos (TaxKernel.K.«jetFuelGallons».int o)
    let cng := pos (TaxKernel.K.«cngLngUnits».int o)
    let totalUnits := gas + diesel + avgas + jet + cng
    let totalTax := (gas * 300 + diesel * 310 + avgas * 95 + jet * 35 + cng * 130) / 1000
    if totalUnits == 0 then [] else
    [charge .excise s!"Alabama motor fuel excise tax" totalUnits id (fun _ => totalTax)
       (level := .state) (statute := s!"Ala. Code §§ 40-17-325, 40-17-370, 40-17-168.2; {g.year}")]

-- snippet a0099333
-- USC-ME-a0099333 | 36 M.R.S. ch. 105 (§§ 501-1152)
def r_a0099333 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«meMunicipalProperty» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let justVal := pos (TaxKernel.K.«justValue».int o)
    let isHomestead := TaxKernel.K.«homestead».bool o
    let millRateBp := pos (TaxKernel.K.«millRateBp».int o)
    let taxableVal := pos (justVal - (if isHomestead then 25000 else 0))
    if taxableVal == 0 || millRateBp == 0 then [] else
    [charge .propertyRecurrent s!"Maine municipal property tax" taxableVal id (fun x => bpOf x millRateBp)
       (level := .local) (statute := s!"36 M.R.S. §§ 501-1152, 683; {g.year}")]

-- snippet a0bf199b
-- USC-ME-a0bf199b | 36 M.R.S. § 4119
def r_a0bf199b (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«meResidentEstate» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let est := pos (TaxKernel.K.«maineTaxableEstate».int o)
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
  match input g TaxKernel.K.«waTbdVehicleFee» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    if !(TaxKernel.K.«vehicleRegisteredInTbd».bool o) then [] else
    let rawFee := TaxKernel.K.«annualFeeDollars».int o
    let fee := if rawFee > 0 then min (max rawFee 20) 50 else 50
    let rawCount := pos (TaxKernel.K.«vehicleCount».int o)
    let n := if rawCount > 0 then rawCount else 1
    [charge .excise s!"Washington transportation benefit district vehicle fee" n id (fun x => x * fee)
       (level := .local) (statute := s!"RCW 36.73.065: local TBD annual vehicle license fee ($20-$50, Seattle $50); {g.year}")]

-- snippet a7c0feb4
-- USC-IA-a7c0feb4 | Iowa Code ch. 423C
def r_a7c0feb4 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«iaAutoRentalExcise» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let days := TaxKernel.K.«rentalDays».int o
    if days > 60 then [] else
    [charge .excise s!"Iowa automobile rental excise tax" (pos (TaxKernel.K.«rentalPrice».int o)) id (fun x => x * 500 / 10000)
       (level := .state) (statute := s!"Iowa Code ch. 423C: 5% automobile rental excise tax (60 days or less); {g.year}")]

-- snippet ab9e893b
-- USC-WA-ab9e893b | RCW 84.33.041
def r_ab9e893b (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«waTimberExcise» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let countyCred := pos (TaxKernel.K.«countyCredit».int o)
    [charge .excise s!"Washington timber excise tax" (pos (TaxKernel.K.«harvestedTimberStumpageValue».int o)) id (fun x => x * 500 / 10000 - min countyCred (x * 400 / 10000))
       (level := .state) (statute := s!"RCW 84.33.041; {g.year}")]

-- snippet acddcf0b
-- USC-SC-acddcf0b | S.C. Code Title 12 Ch. 33; SCDOR /tax
def r_acddcf0b (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«scAlcoholExcise» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let beerOz := pos (TaxKernel.K.«beerOz».int o)
    let wineGal := pos (TaxKernel.K.«wineGallons».int o)
    let liq8oz := pos (TaxKernel.K.«liquorEightOzUnits».int o)
    let liqWh := pos (TaxKernel.K.«liquorWholesaleSales».int o)
    let liqCases := pos (TaxKernel.K.«liquorStandardCases».int o)
    let drinkGr := pos (TaxKernel.K.«liquorByDrinkReceipts».int o)
    let base := beerOz + wineGal + liq8oz + liqWh + liqCases + drinkGr
    let tax := (beerOz * 6 + wineGal * 1080 + liq8oz * 170 + liqWh * 90 + liqCases * 5360 + drinkGr * 50) / 1000
    if base == 0 then [] else
    [charge .excise s!"South Carolina alcoholic beverage excise tax" base id (fun _ => tax)
       (level := .state) (statute := s!"S.C. Code §§ 12-21-1020, 12-33-230, 12-33-245; {g.year}")]

-- snippet ad5eb678
-- USC-WA-ad5eb678 | RCW 83.100.047
def r_ad5eb678 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«waEstateQtipDeduction» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let calcEstate := fun (t : Int) =>
      if TaxKernel.K.«jul2025ToJun2026».bool o then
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
    let qtip := pos (TaxKernel.K.«stateQtipElection».int o)
    [charge .estate s!"Washington estate tax after QTIP election" (pos (TaxKernel.K.«waTaxableEstateBeforeQtip».int o)) id (fun x => calcEstate (max (x - qtip) 0))
       (level := .state) (statute := s!"RCW 83.100.047; {g.year}")]

-- snippet ade92848
-- USC-FL-ade92848 | Fla. Stat. § 212.05
def r_ade92848 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«flBoatSalesRepair» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let purchase := pos (TaxKernel.K.«boatPurchase».int o)
    let repair := pos (TaxKernel.K.«boatRepair».int o)
    [charge .salesTax s!"Florida boat sales and repair tax" (purchase + repair) id
       (fun _ => min (purchase * 600 / 10000) 18000 + min (repair * 600 / 10000) 60000)
       (level := .state) (statute := s!"Fla. Stat. § 212.05; {g.year}")]

-- snippet af2076dd
-- USC-IA-af2076dd | Iowa Code § 423.2(9)
def r_af2076dd (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«iaMobileTelecomSales» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Iowa mobile telecommunications sales tax" (pos (TaxKernel.K.«telecomCharges».int o)) id (fun x => x * 600 / 10000)
       (level := .state) (statute := s!"Iowa Code § 423.2(9): 6% sales tax on mobile telecommunications; {g.year}")]

-- snippet af31cd4f
-- USC-WA-af31cd4f | RCW 82.16.020(1)
def r_af31cd4f (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«waPublicUtilityTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let water := pos (TaxKernel.K.«waterRevenue».int o)
    let gas := pos (TaxKernel.K.«gasRevenue».int o)
    let transit := pos (TaxKernel.K.«urbanTransitRevenue».int o)
    let other := pos (TaxKernel.K.«otherUtilityRevenue».int o)
    [charge .excise s!"Washington public utility gross-revenue tax" (pos (TaxKernel.K.«electricUtilityGrossRevenue».int o)) id (fun x => (x * 38734 + water * 50290 + gas * 38520 + transit * 6420 + other * 19260) / 1000000)
       (level := .state) (statute := s!"RCW 82.16.020(1); {g.year}")]

-- snippet b12854a2
-- USC-WA-b12854a2 | RCW 82.08.020(4)
def r_b12854a2 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«waRecreationalVesselTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let base := pos (TaxKernel.K.«recreationalVesselSale».int o)
    if base == 0 then [] else
    [charge .salesTax s!"Washington additional recreational vessel sales tax" base id (fun x => x * 50 / 10000)
       (level := .state) (statute := s!"RCW 82.08.020(4); {g.year}")]

-- snippet b3a1da21
-- USC-FL-b3a1da21 | Fla. Stat. § 201.08
def r_b3a1da21 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«flDocStampObligations» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let noteAmt := pos (TaxKernel.K.«promissoryNoteAmount».int o)
    let mortAmt := pos (TaxKernel.K.«mortgageAmount».int o)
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
  match input g TaxKernel.K.«arBaseSalesTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Arkansas state gross receipts sales tax" (pos (TaxKernel.K.«taxableSales».int o)) id (fun x => x * 300 / 10000)
       (level := .state) (statute := s!"Ark. Code § 26-52-301: 3% base gross receipts tax; {g.year}")]

-- snippet b9c2e464
-- USC-WA-b9c2e464 | RCW 69.50.535
def r_b9c2e464 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«waCannabisExcise» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Washington retail cannabis excise tax" (pos (TaxKernel.K.«cannabisRetailAmount».int o)) id (fun x => x * 3700 / 10000)
       (level := .state) (statute := s!"RCW 69.50.535; {g.year}")]

-- snippet bc1f03cb
-- USC-WA-bc1f03cb | RCW 84.34.060; RCW 84.34.108
def r_bc1f03cb (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«waCurrentUseProperty» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let rateBp := min (if TaxKernel.K.«levyRateBp».int o > 0 then TaxKernel.K.«levyRateBp».int o else 100) 100
    let mkt := pos (TaxKernel.K.«marketValue».int o)
    [charge .propertyRecurrent s!"Washington current-use property and rollback tax" (pos (TaxKernel.K.«farmCurrentUseValue».int o)) id (fun x =>
      let curTax := x * rateBp / 10000
      let rollback := if TaxKernel.K.«withdrawn».bool o then (7 * (max (mkt - x) 0 * rateBp / 10000)) * 120 / 100 else 0
      curTax + rollback)
       (level := .local) (statute := s!"RCW 84.34.060; RCW 84.34.108; {g.year}")]

-- snippet bd8982f2
-- USC-IA-bd8982f2 | Iowa Code § 423.2(3)
def r_bd8982f2 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«iaAdmissionsSales» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Iowa admissions sales tax" (pos (TaxKernel.K.«admissionsAmount».int o)) id (fun x => x * 600 / 10000)
       (level := .state) (statute := s!"Iowa Code § 423.2(3): 6% sales tax on admissions and club sports fees; {g.year}")]

-- snippet be709aff
-- USC-IA-be709aff | Iowa Code § 423.2(4)(a)-(b)
def r_be709aff (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«iaAmusementGamesSales» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Iowa amusement devices sales tax" (pos (TaxKernel.K.«grossReceipts».int o)) id (fun x => x * 600 / 10000)
       (level := .state) (statute := s!"Iowa Code § 423.2(4)(a)-(b): 6% sales tax on amusement devices and games; {g.year}")]

-- snippet bfe9c471
-- USC-WA-bfe9c471 | RCW 83.100.048
def r_bfe9c471 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«waEstateQfobiDeduction» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let newRates := g.year >= 2026 || TaxKernel.K.«postJun2025».bool o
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
    let taxableBefore := pos (TaxKernel.K.«waTaxableEstateBeforeQfobi».int o)
    let qfobiVal := pos (TaxKernel.K.«qfobiValue».int o)
    let cap := if g.year == 2025 then (if TaxKernel.K.«postJun2025».bool o then 3000000 else 2500000) else 3076000
    let eligible := TaxKernel.K.«ownsAndParticipates5Of8Yrs».bool o && qfobiVal <= 6000000 && qfobiVal * 2 > taxableBefore
    let ded := if eligible then min qfobiVal cap else 0
    [charge .estate s!"Washington estate tax after QFOBI deduction" taxableBefore id (fun x => calcEstate (max (x - ded) 0))
       (level := .state) (statute := s!"RCW 83.100.048; {g.year}")]

-- snippet c1f71dca
-- USC-IA-c1f71dca | Iowa Code § 423.2(7)(a)-(b)
def r_c1f71dca (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«iaSolidWasteSales» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    if TaxKernel.K.«recycling85PctExempt».bool o then [] else
    [charge .salesTax s!"Iowa commercial solid waste sales tax" (pos (TaxKernel.K.«solidWasteCharges».int o)) id (fun x => x * 600 / 10000)
       (level := .state) (statute := s!"Iowa Code § 423.2(7)(a)-(b): 6% sales tax on commercial solid waste; {g.year}")]

-- snippet c2b7469f
-- USC-FL-c2b7469f | Fla. Stat. § 201.02(1)(a)
def r_c2b7469f (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«flDeedConsideration» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let base := pos (TaxKernel.K.«consideration».int o) + pos (TaxKernel.K.«unassumedMortgage».int o) + pos (TaxKernel.K.«exchangeFmv».int o)
    [charge .transactions s!"Florida deed documentary stamp tax" base id
       (fun (x : Int) => ((x + 99) / 100) * 70 / 100)
       (level := .state) (statute := s!"Fla. Stat. § 201.02(1)(a); {g.year}")]

-- snippet c30ebb3e
-- USC-ME-c30ebb3e | 36 M.R.S. ch. 451, 455, 459, 465 (§§ 2901-3321)
def r_c30ebb3e (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«meMotorFuelExcise» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let gas := pos (TaxKernel.K.«gasolineGallons».int o)
    let diesel := pos (TaxKernel.K.«dieselGallons».int o)
    let jet := pos (TaxKernel.K.«jetFuelGallons».int o)
    let totalUnits := gas + diesel + jet
    let totalTax := (gas * 300 + diesel * 312 + jet * 34) / 1000
    if totalUnits == 0 then [] else
    [charge .excise s!"Maine motor fuel excise tax" totalUnits id (fun _ => totalTax)
       (level := .state) (statute := s!"36 M.R.S. §§ 2903(1), 3203(1-B); {g.year}")]

-- snippet c50ee372
-- USC-WY-c50ee372 | W.S. 39-17-209(c)(v)(C), 39-17-204(a)(i)
def r_c50ee372 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«wyDieselExcise» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let hwy := pos (TaxKernel.K.«highwayDieselGallons».int o)
    let offHwy := pos (TaxKernel.K.«offHighwayDieselGallons».int o)
    let jet := pos (TaxKernel.K.«jetFuelGallons».int o)
    let base := hwy + offHwy + jet
    if base == 0 then [] else
    [charge .excise s!"Wyoming diesel fuel license tax" base id (fun _ => (hwy * 24 + offHwy + jet * 4) / 100)
       (level := .state) (statute := s!"W.S. 39-17-204(a)(i)-(iii), 39-17-209(c); {g.year}")]

-- snippet c62e0d7d
-- USC-ME-c62e0d7d | 36 M.R.S. ch. 703 (§§ 4361-4384)
def r_c62e0d7d (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«meCigExcise» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let centsPerPack := if g.year == 2025 then 200 else 350
    [charge .excise s!"Maine cigarette excise tax" (pos (TaxKernel.K.«packs».int o)) id (fun x => x * centsPerPack / 100)
       (level := .state) (statute := s!"36 M.R.S. § 4365; {g.year}")]

-- snippet c766973b
-- USC-IA-c766973b | Iowa Code § 423.2(10)
def r_c766973b (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«iaDigitalProductsSales» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Iowa digital products sales tax" (pos (TaxKernel.K.«digitalPrice».int o)) id (fun x => x * 600 / 10000)
       (level := .state) (statute := s!"Iowa Code § 423.2(10): 6% sales tax on specified digital products; {g.year}")]

-- snippet ceec3089
-- USC-IA-ceec3089 | Iowa Code § 423.5
def r_ceec3089 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«iaStateUseTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Iowa state use tax" (pos (TaxKernel.K.«purchasePrice».int o)) id (fun x => x * 600 / 10000)
       (level := .state) (statute := s!"Iowa Code § 423.5: 6% state use tax; {g.year}")]

-- snippet d125f390
-- USC-FL-d125f390 | Fla. Stat. § 201.08(1)
def r_d125f390 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«flPromissoryNoteStamp» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Florida promissory note documentary stamp tax" (pos (TaxKernel.K.«promissoryNoteAmount».int o)) id
       (fun (x : Int) => min (((x + 99) / 100) * 35 / 100) 2450)
       (level := .state) (statute := s!"Fla. Stat. § 201.08(1); {g.year}")]

-- snippet d6c27402
-- USC-WA-d6c27402 | RCW 81.104.160(1); RCW 82.49.010
def r_d6c27402 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«waRtaMvetWatercraft» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let mvetBase := if TaxKernel.K.«rtaDistrict».bool o then pos (TaxKernel.K.«depreciatedMsrp».int o) else 0
    let boatBase := pos (TaxKernel.K.«watercraftValue».int o)
    (if mvetBase > 0 then
      [charge .excise s!"Washington Sound Transit RTA motor vehicle excise tax" mvetBase id (fun x => x * 110 / 10000)
         (level := .local) (statute := s!"RCW 81.104.160(1): 1.1% RTA MVET; {g.year}")]
     else []) ++
    (if boatBase > 0 then
      -- RCW 82.49.010(1) (current text): "one-half of one percent of fair market value ... or five dollars, whichever is
      -- greater" (A9 law fix 2026-12-11: the $5 minimum was missing)
      [charge .excise s!"Washington watercraft excise tax" boatBase id (fun x => max (x * 50 / 10000) 5)
         (level := .state) (statute := s!"RCW 82.49.010: 0.5% watercraft excise tax; {g.year}")]
     else [])

-- snippet d797d414
-- USC-FL-d797d414 | Fla. Stat. § 201.02(7)(a)-(b)
def r_d797d414 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«flMaritalHomesteadDeed» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let gross := pos (TaxKernel.K.«dissolutionMaritalHome».int o) + pos (TaxKernel.K.«interspousalHomesteadMortgage».int o) + pos (TaxKernel.K.«nonExemptConsideration».int o)
    let taxable := pos (TaxKernel.K.«nonExemptConsideration».int o)
    if taxable == 0 then [] else
    [charge .transactions s!"Florida marital and homestead deed tax" gross (fun _ => taxable)
       (fun (x : Int) => ((x + 99) / 100) * 70 / 100)
       (level := .state) (statute := s!"Fla. Stat. § 201.02(7)(a)-(b); {g.year}")]

-- snippet d7b18c23
-- USC-AR-d7b18c23 | DFA Sales & Use Tax FAQs
def r_d7b18c23 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«arConsumerUseCredit» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let credit := pos (TaxKernel.K.«otherStateTaxPaid».int o)
    [charge .salesTax s!"Arkansas consumer use tax" (pos (TaxKernel.K.«outOfStatePurchases».int o)) id (fun x => max (x * 650 / 10000 - credit) 0)
       (level := .state) (statute := s!"DFA Sales & Use Tax FAQs: 6.5% consumer use tax less credit for out-of-state tax paid; {g.year}")]

-- snippet d8f82cb9
-- USC-AR-d8f82cb9 | Ark. Code § 26-52-302(a)(1), (b)(1), (c)(1), (d)(1)
def r_d8f82cb9 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«arAdditionalSalesTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Arkansas additional state sales tax" (pos (TaxKernel.K.«taxableSales».int o)) id (fun x => x * 2875 / 100000)
       (level := .state) (statute := s!"Ark. Code § 26-52-302(a)(1), (b)(1), (c)(1), (d)(1): 2.875% additional levies; {g.year}")]

-- snippet ddb7da6b
-- USC-FL-ddb7da6b | Fla. Stat. § 201.02(1)(c)
def r_ddb7da6b (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«flTrustEntityConversion» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .transactions s!"Florida trust conversion documentary stamp tax" (pos (TaxKernel.K.«propertyFmv».int o)) id
       (fun (x : Int) => ((x + 99) / 100) * 70 / 100)
       (level := .state) (statute := s!"Fla. Stat. § 201.02(1)(c); {g.year}")]

-- snippet df95a441
-- USC-WA-df95a441 | RCW 83.100.046
def r_df95a441 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«waEstateFarmDeduction» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let calcEstate := fun (t : Int) =>
      if TaxKernel.K.«jul2025ToJun2026».bool o then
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
    let farmDed := pos (TaxKernel.K.«qualifiedFarmProperty».int o)
    [charge .estate s!"Washington estate tax after farm deduction" (pos (TaxKernel.K.«waTaxableEstateBeforeFarm».int o)) id (fun x => calcEstate (max (x - farmDed) 0))
       (level := .state) (statute := s!"RCW 83.100.046; {g.year}")]

-- snippet e6122e5d
-- USC-AR-e6122e5d | Ark. Code §§ 26-52-317(d)(1)-(2), 26-53-145(d)(1)-(2)
def r_e6122e5d (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«arFoodConservationTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let localBp := pos (TaxKernel.K.«localRateBp».int o)
    [charge .salesTax s!"Arkansas food conservation sales tax" (pos (TaxKernel.K.«grocerySales».int o)) id (fun x => x * (125 + localBp * 10) / 100000)
       (level := .state) (statute := s!"Ark. Code §§ 26-52-317(d)(1)-(2), 26-53-145(d)(1)-(2): 0.125% Amend. 75 food tax; {g.year}")]

-- snippet e82128da
-- USC-FL-e82128da | Fla. Stat. § 201.08(1)
def r_e82128da (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«flMortgageStamp» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Florida mortgage documentary stamp tax" (pos (TaxKernel.K.«mortgageAmount».int o)) id
       (fun (x : Int) => ((x + 99) / 100) * 35 / 100)
       (level := .state) (statute := s!"Fla. Stat. § 201.08(1); {g.year}")]

-- snippet e99260fe
-- USC-FL-e99260fe | Fla. Stat. § 201.02(5)
def r_e99260fe (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«flPartnershipRealtyDist» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let base := if TaxKernel.K.«nonContributingPartner».bool o then pos (TaxKernel.K.«consideration».int o) else pos (TaxKernel.K.«nonRecourseMortgage».int o)
    if base == 0 then [] else
    [charge .transactions s!"Florida partnership realty conveyance tax" base id
       (fun (x : Int) => ((x + 99) / 100) * 70 / 100)
       (level := .state) (statute := s!"Fla. Stat. § 201.02(5); {g.year}")]

-- snippet eaed4fdc
-- USC-WA-eaed4fdc | RCW 82.24.020; RCW 82.26.020; RCW 82.25.010
def r_eaed4fdc (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«waTobaccoVaporExcise» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let openMl := pos (TaxKernel.K.«openVaporMl».int o)
    let closedMl := pos (TaxKernel.K.«closedVaporMl».int o)
    [charge .excise s!"Washington cigarette and vapor excise tax" (pos (TaxKernel.K.«cigarettePacks».int o)) id (fun x => (x * 3025 + openMl * 90 + closedMl * 270) / 1000)
       (level := .state) (statute := s!"RCW 82.24.020; RCW 82.26.020; RCW 82.25.010; {g.year}")]

-- snippet ebc63253
-- USC-AK-ebc63253 | AS 43.98.025; SLA 2026 SB 164 § 5
def r_ebc63253 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«akTireFee» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let newTires := pos (TaxKernel.K.«newTires».int o)
    let studdedTires := pos (TaxKernel.K.«heavyStuddedTires».int o)
    if newTires == 0 && studdedTires == 0 then [] else
    [charge .excise s!"Alaska new and studded tire fee" (newTires + studdedTires) id (fun _ => (newTires * 250 + studdedTires * 500) / 100)
       (level := .state) (statute := s!"AS 43.98.025; SLA 2026 SB 164 § 5; {g.year}")]

-- snippet ec751eed
-- USC-AR-ec751eed | Ark. Code §§ 26-53-106(a), 26-53-107(a)-(d)
def r_ec751eed (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«arStatutoryUseTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Arkansas state compensating use tax" (pos (TaxKernel.K.«outOfStatePurchases».int o)) id (fun x => x * 5875 / 100000)
       (level := .state) (statute := s!"Ark. Code §§ 26-53-106(a), 26-53-107(a)-(d): 5.875% statutory compensating use tax; {g.year}")]

-- snippet ecf33a96
-- USC-AR-ecf33a96 | Ark. Code § 26-54-104 / SOS BCS Annual Reports
def r_ecf33a96 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«arPartnershipAnnualReport» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let cnt := pos (TaxKernel.K.«partnershipCount».int o)
    let n := if cnt > 0 then cnt else (if TaxKernel.K.«activePartnership».bool o then 1 else 0)
    if n == 0 then [] else
    [charge .other s!"Arkansas partnership annual report fee" n id (fun x => x * 15)
       (level := .state) (statute := s!"Ark. Code § 26-54-104: $15 LP/LLP/LLLP annual report filing fee; {g.year}")]

-- snippet ed3a7c3d
-- USC-ME-ed3a7c3d | 36 M.R.S. ch. 723 (§§ 4921-4925)
def r_ed3a7c3d (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«meCannabisExcise» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let flower := pos (TaxKernel.K.«flowerLbs».int o)
    let trim := pos (TaxKernel.K.«trimLbs».int o)
    let mature := pos (TaxKernel.K.«maturePlants».int o)
    let immature := pos (TaxKernel.K.«immaturePlants».int o)
    let seeds := pos (TaxKernel.K.«seeds».int o)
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
  match input g TaxKernel.K.«wyVehicleRegistration» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let msrp := pos (TaxKernel.K.«factoryPrice».int o)
    let yr := max 1 (pos (TaxKernel.K.«serviceYear».int o))
    if msrp == 0 then [] else
    let valPct :=
      if yr == 1 then 60
      else if yr == 2 then 50
      else if yr == 3 then 40
      else if yr == 4 then 30
      else if yr == 5 then 20
      else 15
    let countyFee := max 5 (msrp * valPct * 3 / 10000)
    let stateFee := if TaxKernel.K.«isMotorcycle».bool o then 25 else 30
    [charge .other s!"Wyoming motor vehicle registration fee" msrp id (fun _ => countyFee + stateFee)
       (level := .state) (statute := s!"W.S. 31-3-101(a)(i)-(ii); {g.year}")]

-- snippet f75142ee
-- USC-FL-f75142ee | Fla. Stat. § 196.031(6)
def r_f75142ee (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«flHomesteadDualResidency» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let assessed := pos (TaxKernel.K.«assessedValue».int o)
    let ex := if TaxKernel.K.«otherStateHomesteadExemption».bool o then 0 else pos (TaxKernel.K.«homesteadExemption».int o)
    let rateBp := pos (TaxKernel.K.«millageBp».int o)
    [charge .propertyRecurrent s!"Florida homestead property tax" assessed (fun x => max (x - ex) 0) (fun x => x * rateBp / 10000)
       (level := .local) (statute := s!"Fla. Stat. § 196.031(6); {g.year}")]

-- snippet fa26c536
-- USC-WA-fa26c536 | RCW 82.04.29004
def r_fa26c536 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«waFinancialInstSurtax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let rateBp := if g.year == 2025 && !TaxKernel.K.«onOrAfterOct2025».bool o then 120 else 150
    [charge .cit s!"Washington specified financial institution B&O surtax" (pos (TaxKernel.K.«financialInstServiceReceipts».int o)) id (fun x => if TaxKernel.K.«consolidatedNetIncome».int o >= 1000000000 then x * rateBp / 10000 else 0)
       (level := .state) (statute := s!"RCW 82.04.29004; {g.year}")]

-- snippet ff119083
-- USC-FL-ff119083 | Fla. Stat. § 212.05
def r_ff119083 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«flRetailSales» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Florida retail sales and use tax" (pos (TaxKernel.K.«salesPrice».int o)) id (fun x => bpOf x 600)
       (level := .state) (statute := s!"Fla. Stat. § 212.05(1)(a)1.a: 6% retail sales and use tax; {g.year}")]

-- snippet 4d24ddf7
-- USC-IA-4d24ddf7 | Iowa Code § 441.21(5)(a)(2), (b)(2), (c)(2)
def r_4d24ddf7 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«iaCommercialProperty» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let actualVal := pos (TaxKernel.K.«actualValue».int o)
    let resRollbackBp := min (pos (TaxKernel.K.«residentialRollbackBp».int o)) 10000
    let levyBp := pos (TaxKernel.K.«levyRateBp».int o)
    let taxable := bpOf (min actualVal 150000) resRollbackBp + bpOf (max (actualVal - 150000) 0) 9000
    if taxable == 0 || levyBp == 0 then [] else
    [charge .propertyRecurrent s!"Iowa commercial property tax" taxable id (fun x => bpOf x levyBp)
       (level := .local) (statute := s!"Iowa Code § 441.21(5)(a)(2), (b)(2), (c)(2); {g.year}")]

-- snippet 5fe86e31
-- USC-FL-5fe86e31 | Fla. Stat. § 125.0104; § 166.231; ch. 205
def r_5fe86e31 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«flLocalExcise» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let rental := pos (TaxKernel.K.«transientRental».int o)
    let touristBp := min (pos (TaxKernel.K.«touristRateBp».int o)) 600
    let utility := pos (TaxKernel.K.«utilityPurchases».int o)
    let utilityBp := min (pos (TaxKernel.K.«utilityRateBp».int o)) 1000
    let busTax := pos (TaxKernel.K.«localBusinessTax».int o)
    let tax := bpOf rental touristBp + bpOf utility utilityBp + busTax
    let base := rental + utility + busTax
    if tax == 0 then [] else
    [charge .excise s!"Florida local tourist development and excise tax" base id (fun _ => tax)
       (level := .local) (statute := s!"Fla. Stat. § 125.0104; § 166.231; ch. 205; {g.year}")]

-- snippet e24777a6
-- USC-FL-e24777a6 | Fla. Stat. ch. 211 (§§ 211.02, 211.31, 211.3103)
def r_e24777a6 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«flSeverance» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let oilVal := pos (TaxKernel.K.«oilGrossValue».int o)
    let smallOilVal := pos (TaxKernel.K.«smallWellOilValue».int o)
    let escapedOilVal := pos (TaxKernel.K.«escapedOilValue».int o)
    let solidVal := pos (TaxKernel.K.«solidMineralValue».int o)
    let phosTons := pos (TaxKernel.K.«phosphateTons».int o)
    let tax := bpOf oilVal 800 + bpOf smallOilVal 500 + bpOf escapedOilVal 1250 + bpOf solidVal 800 + phosTons * 161 / 100
    let base := oilVal + smallOilVal + escapedOilVal + solidVal + phosTons
    if tax == 0 then [] else
    [charge .excise s!"Florida severance tax" base id (fun _ => tax)
       (level := .state) (statute := s!"Fla. Stat. ch. 211 (§§ 211.02, 211.31, 211.3103); {g.year}")]

-- snippet fca71625
-- USC-FL-fca71625 | Fla. Stat. § 212.055; § 212.054(2)(b)1
def r_fca71625 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«flDiscretionarySurtax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let rateBp := min (pos (TaxKernel.K.«surtaxRateBp».int o)) 200
    let cappedItem := min (pos (TaxKernel.K.«singleItemSales».int o)) 5000
    let otherSales := pos (TaxKernel.K.«otherTaxableSales».int o)
    let base := cappedItem + otherSales
    if base == 0 || rateBp == 0 then [] else
    [charge .salesTax s!"Florida county discretionary sales surtax" base id (fun x => bpOf x rateBp)
       (level := .local) (statute := s!"Fla. Stat. § 212.055; § 212.054(2)(b)1; {g.year}")]

def family : Family :=
  { name := "1200 usb7g rules (stated amounts)",
    covers := [],
    run := fun _ g _ => r_00a78183 g ++ r_00ede426 g ++ r_0149ff73 g ++ r_01ad5350 g ++ r_01feb8bd g ++ r_0263f75e g ++ r_043b2ee2 g ++ r_05f35b92 g ++ r_0e9ebe50 g ++ r_12c93a19 g ++ r_1465d072 g ++ r_1477f01c g ++ r_1951992e g ++ r_1ff35952 g ++ r_20b5c1be g ++ r_225b1abe g ++ r_243d057a g ++ r_2447c8b1 g ++ r_25d69258 g ++ r_26cb1217 g ++ r_2b42df98 g ++ r_2f627631 g ++ r_301db128 g ++ r_31868a85 g ++ r_31a1002f g ++ r_36fb757a g ++ r_371f5d17 g ++ r_3729ae98 g ++ r_3a251a63 g ++ r_3b3e179f g ++ r_3d6b85e4 g ++ r_3dc8490a g ++ r_3fc819bd g ++ r_464b10d9 g ++ r_48247610 g ++ r_48c9fd98 g ++ r_4fb09101 g ++ r_502e875e g ++ r_50a60a28 g ++ r_549a3bf2 g ++ r_553aab79 g ++ r_56d1bc23 g ++ r_5b820a9b g ++ r_5cafcbc0 g ++ r_5ea837fd g ++ r_5eaf7d69 g ++ r_62aed482 g ++ r_63e4f159 g ++ r_65f769d5 g ++ r_6a3600ab g ++ r_6a873c9b g ++ r_7065277f g ++ r_728f9ef9 g ++ r_7296f7e4 g ++ r_741b2363 g ++ r_75981087 g ++ r_76e74df0 g ++ r_7a1561ec g ++ r_7ab4a23b g ++ r_7b9c38a0 g ++ r_7e89d578 g ++ r_8110f23f g ++ r_82f53233 g ++ r_8357eece g ++ r_87816dd5 g ++ r_8b81fcda g ++ r_8e13b331 g ++ r_91a0b9aa g ++ r_956e5dc0 g ++ r_959101d0 g ++ r_9fd25119 g ++ r_9fe5cc7e g ++ r_a0099333 g ++ r_a0bf199b g ++ r_a2a92fbb g ++ r_a7c0feb4 g ++ r_ab9e893b g ++ r_acddcf0b g ++ r_ad5eb678 g ++ r_ade92848 g ++ r_af2076dd g ++ r_af31cd4f g ++ r_b12854a2 g ++ r_b3a1da21 g ++ r_b87ce879 g ++ r_b9c2e464 g ++ r_bc1f03cb g ++ r_bd8982f2 g ++ r_be709aff g ++ r_bfe9c471 g ++ r_c1f71dca g ++ r_c2b7469f g ++ r_c30ebb3e g ++ r_c50ee372 g ++ r_c62e0d7d g ++ r_c766973b g ++ r_ceec3089 g ++ r_d125f390 g ++ r_d6c27402 g ++ r_d797d414 g ++ r_d7b18c23 g ++ r_d8f82cb9 g ++ r_ddb7da6b g ++ r_df95a441 g ++ r_e6122e5d g ++ r_e82128da g ++ r_e99260fe g ++ r_eaed4fdc g ++ r_ebc63253 g ++ r_ec751eed g ++ r_ecf33a96 g ++ r_ed3a7c3d g ++ r_f40286c4 g ++ r_f75142ee g ++ r_fa26c536 g ++ r_ff119083 g ++ r_4d24ddf7 g ++ r_5fe86e31 g ++ r_e24777a6 g ++ r_fca71625 g }

def families : List Family := [family]

end UsGlobal.Usb7gTaxes
