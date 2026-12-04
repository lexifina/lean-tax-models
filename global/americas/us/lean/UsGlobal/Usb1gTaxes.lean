import UsGlobal.Pit

/-!
# CA, NY, NJ: rules added (30 Nov 2026)

Rows from uscov/TODO.tsv. Every rule here charges only when its input key is present on the household, the
line or the company, so lines without the key are unchanged. Quote each provision in a comment above its rule.

| Key | Provision |
|---|---|
-/
namespace UsGlobal.Usb1gTaxes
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

/-! ## Rules: assembled by uscov/assemble.py; snippets in rowtasks/usb1g/ -/

-- snippet 03553f83
-- USC-NY-03553f83 | N.Y. Tax Law art. 28/29 (§§ 1109, 1210)
def r_03553f83 (g : CanonGlobal) : List Charge :=
  match input g "nyMctdSalesSurcharge" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"New York MCTD sales tax surcharge" (pos (intField o "retailPurchase")) id (fun x => x * 375 / 100000)
       (level := .local) (statute := s!"N.Y. Tax Law §§ 1109, 1210: 0.375% MCTD sales tax surcharge; {g.year}")]

-- snippet 044753d1
-- USC-CA-044753d1 | Cal. Pub. Res. Code §§ 42464, 42464.3
def r_044753d1 (g : CanonGlobal) : List Charge :=
  match input g "caEwasteFee" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let ewaste := pos (intField o "smallCount") * 4 + pos (intField o "mediumCount") * 5 + pos (intField o "largeCount") * 6
    let cbePrice := pos (intField o "cbeRetailPrice")
    let cbeCount := max (pos (intField o "cbeCount")) (if cbePrice > 0 then 1 else 0)
    let cbe := if g.year >= 2026 then min (bpOf cbePrice 150) (15 * cbeCount) else 0
    [charge .excise s!"California electronic waste and battery-embedded recycling fee" (ewaste + cbe) id id
       (level := .state) (statute := s!"Cal. Pub. Res. Code §§ 42464, 42464.3; {g.year}")]

-- snippet 04e81bb6
-- USC-NV-04e81bb6 | Nev. Rev. Stat. ch. 363D
def r_04e81bb6 (g : CanonGlobal) : List Charge :=
  match input g "nvGoldSilverExcise" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Nevada gold and silver excise tax" (pos (intField o "grossRevenue")) id
       (fun x => bpOf (min (max (x - 20000000) 0) 130000000) 75 + bpOf (max (x - 150000000) 0) 110)
       (level := .state) (statute := s!"NRS ch. 363D: 0.75% $20M-$150M, 1.1% over $150M; {g.year}")]

-- snippet 092ac73d
-- USC-CO-092ac73d | Colo. Rev. Stat. §§ 39-28-103, 39-28.5-102, 39-28.6-103
def r_092ac73d (g : CanonGlobal) : List Charge :=
  match input g "coCigaretteExcise" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Colorado cigarette excise tax" (pos (intField o "cigarettePacks")) id (fun x => x * 224 / 100)
       (level := .state) (statute := s!"Colo. Rev. Stat. § 39-28-103: $2.24 per 20-pack; {g.year}")]

-- snippet 0e7c551c
-- USC-NV-0e7c551c | Nev. Rev. Stat. §§ 372A.080, 372A.105
def r_0e7c551c (g : CanonGlobal) : List Charge :=
  match input g "nvCannabisExcise" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let wholesale := pos (intField o "wholesaleSales")
    let retail := pos (intField o "retailSales")
    [charge .excise s!"Nevada cannabis excise tax" (wholesale + retail) id (fun _ => bpOf wholesale 1500 + bpOf retail 1000)
       (level := .state) (statute := s!"NRS 372A.080, 372A.105: 15% wholesale, 10% retail; {g.year}")]

-- snippet 0f08c33c
-- USC-CT-0f08c33c | Conn. Gen. Stat. §§ 12-296, 12-330c
def r_0f08c33c (g : CanonGlobal) : List Charge :=
  match input g "ctTobaccoExcise" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let packs := pos (intField o "cigarettePacks")
    let wholesale := pos (intField o "wholesaleValue")
    let snuffOz := pos (intField o "snuffOunces")
    let modRisk := boolField o "modifiedRisk"
    let cigCents := if modRisk then packs * 435 / 2 else packs * 435
    let base := packs + wholesale + snuffOz
    [charge .excise s!"Connecticut cigarette and tobacco products tax" base id
       (fun _ => (cigCents + snuffOz * 300) / 100 + bpOf wholesale 5000)
       (level := .state) (statute := s!"Conn. Gen. Stat. §§ 12-296, 12-330c: $4.35/pack cigarettes, 50% wholesale tobacco, $3.00/oz snuff; {g.year}")]

-- snippet 0f869291
-- USC-CA-0f869291 | Cal. Rev. & Tax. Code § 36011
def r_0f869291 (g : CanonGlobal) : List Charge :=
  match input g "caFirearmsExcise" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"California firearms and ammunition excise tax" (pos (intField o "firearmsRetailSpend")) id (fun x => bpOf x 1100)
       (level := .state) (statute := s!"Cal. Rev. & Tax. Code § 36011: 11% of retail gross receipts; {g.year}")]

-- snippet 142cd310
-- USC-US-CITY-142cd310 | Juneau Code § 69.05.020; Oct 2025 Prop 3
def r_142cd310 (g : CanonGlobal) : List Charge :=
  match input g "juneauSales" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let m := intField o "month"
    let rateBp := if g.year == 2025 then 500 else if 4 <= m && m <= 9 then 650 else 200
    [charge .salesTax s!"Juneau sales tax" (pos (intField o "amount")) id (fun x => bpOf x rateBp)
       (level := .local) (statute := s!"Juneau Code § 69.05.020; {g.year}")]

-- snippet 144d0de5
-- USC-US-LA-144d0de5 | La. R.S. 47:301(16)(h) (Act 11 of 2024 3rd ES)
def r_144d0de5 (g : CanonGlobal) : List Charge :=
  match input g "laCustomSoftwareSales" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Louisiana custom software sales tax" (pos (intField o "price")) id (fun x => bpOf x 500)
       (level := .state) (statute := s!"La. R.S. 47:301(16)(h) (Act 11 of 2024 3rd ES); {g.year}")]

-- snippet 14b4ddb4
-- USC-SC-14b4ddb4 | S.C. Code §§ 12-36-70, 12-36-2691
def r_14b4ddb4 (g : CanonGlobal) : List Charge :=
  match input g "scRemoteSellerSales" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"South Carolina remote seller sales tax"
       (pos (if intField o "grossRevenue" > 100000 then intField o "taxableSales" else 0)) id (fun x => bpOf x 600)
       (level := .state) (statute := s!"S.C. Code §§ 12-36-70, 12-36-2691: remote seller 6% sales tax over 100000 nexus; {g.year}")]

-- snippet 15e2843e
-- USC-CT-15e2843e | Conn. Gen. Stat. § 12-71e
def r_15e2843e (g : CanonGlobal) : List Charge :=
  match input g "ctMotorVehicleCapTax" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let millHundredths := min (pos (intField o "localMillRateHundredths")) 3246
    [charge .propertyRecurrent s!"Connecticut capped motor vehicle property tax" (pos (intField o "assessedValue")) id
       (fun x => x * millHundredths / 100000)
       (level := .local) (statute := s!"Conn. Gen. Stat. § 12-71e: 32.46 mill motor vehicle property tax cap; {g.year}")]

-- snippet 162630b2
-- USC-CA-162630b2 | Cal. Rev. & Tax. Code §§ 30123(b), 30130.51(b), 30131.2(b)
def r_162630b2 (g : CanonGlobal) : List Charge :=
  match input g "caOtherTobacco" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"California other tobacco products excise tax" (pos (intField o "wholesaleCost")) id
       (fun x => bpOf x (if g.year == 2025 then (if boolField o "firstHalf" then 5292 else 5427) else (if boolField o "firstHalf" then 5427 else 5108)))
       (level := .state) (statute := s!"Cal. Rev. & Tax. Code §§ 30123(b), 30130.51(b), 30131.2(b); {g.year}")]

-- snippet 1791bd05
-- USC-NV-1791bd05 | Nev. Rev. Stat. § 363A.130
def r_1791bd05 (g : CanonGlobal) : List Charge :=
  match input g "nvBankBranchExcise" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let branches := pos (intField o "branches")
    let counties := max (pos (intField o "counties")) 1
    let q := pos (intField o "quarters")
    let quarters := if q == 0 then 4 else q
    let taxable := max (branches - counties) 0
    [charge .excise s!"Nevada bank branch excise tax" taxable id (fun x => x * quarters * 1750)
       (level := .state) (statute := s!"NRS 363A.130: $1,750 per additional branch per quarter; {g.year}")]

-- snippet 179c73b7
-- USC-CT-179c73b7 | Conn. Gen. Stat. §§ 12-494(a)-(b), 12-498(a)(1)-(22)
def r_179c73b7 (g : CanonGlobal) : List Charge :=
  match input g "ctConveyanceExempt" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let c := pos (intField o "consideration")
    let ex := c < 2000 || boolField o "exemptDeed"
    let nonres := boolField o "nonresidential"
    let stateTax :=
      if nonres then bpOf c 125
      else bpOf (min c 800000) 75 + bpOf (min (pos (c - 800000)) 1700000) 125 + bpOf (pos (c - 2500000)) 225
    let muniTax := bpOf c 25
    [charge .transactions s!"Connecticut conveyance tax with exemptions" (if ex then 0 else c) id
       (fun _ => if ex then 0 else stateTax + muniTax)
       (level := .state) (statute := s!"Conn. Gen. Stat. §§ 12-494(a)-(b), 12-498(a)(1)-(22); {g.year}")]

-- snippet 189ded73
-- USC-US-CITY-189ded73 | Juneau Code § 69.05.040(44)-(45) (Oct 2025 Prop 2)
def r_189ded73 (g : CanonGlobal) : List Charge :=
  match input g "akJuneauSales" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let total := pos (intField o "totalAmount")
    let exempt := pos (intField o "essentialFoodAmount") + pos (intField o "residentialUtilityAmount")
    let taxable := pos (total - exempt)
    [charge .salesTax s!"Juneau municipal sales tax" taxable id (fun x => bpOf x 500)
       (level := .local) (statute := s!"Juneau Code § 69.05.040(44)-(45): 5% sales tax, 0% essential food and residential utilities; {g.year}")]

-- snippet 18bd2ade
-- USC-KY-18bd2ade | KRS 138.460
def r_18bd2ade (g : CanonGlobal) : List Charge :=
  match input g "kyVehicleUsage" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .transactions s!"Kentucky motor vehicle usage tax" (pos (intField o "vehiclePurchasePrice")) id (fun x => bpOf x 600)
       (level := .state) (statute := s!"KRS 138.460: 6%; {g.year}")]

-- snippet 1a3e5e99
-- USC-CT-1a3e5e99 | Conn. Gen. Stat. § 12-407(a)(12)(G), (a)(15)(A)(v)
def r_1a3e5e99 (g : CanonGlobal) : List Charge :=
  match input g "ctRemoteSeller" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let receipts := pos (intField o "remoteSales")
    let txns := pos (intField o "transactions")
    if receipts < 100000 || txns < 200 then [] else
    [charge .salesTax s!"Connecticut remote seller sales tax" receipts id (fun x => bpOf x 635)
       (level := .state) (statute := s!"Conn. Gen. Stat. § 12-407(a)(12)(G), § 12-408(1)(A): $100k and 200 sales nexus; {g.year}")]

-- snippet 1b00884d
-- USC-GU-1b00884d | 11 GCA Ch. 26 (Form GRT-1)
def r_1b00884d (g : CanonGlobal) : List Charge :=
  match input g "guGrossReceipts" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let receipts := pos (intField o "grossReceipts")
    [charge .other s!"Guam gross receipts tax" receipts id
       (fun x => if boolField o "lecsb" then bpOf (min x 250000) 300 + bpOf (max (x - 250000) 0) 500 else bpOf x 500)
       (level := .state) (statute := s!"11 GCA Ch. 26 (Form GRT-1): 5% gross receipts (3% up to $250k LECSB); {g.year}")]

-- snippet 1ba85d5a
-- USC-CA-1ba85d5a | Cal. Const. Art. XIII A § 2(a); Cal. Rev. & Tax. Code §§ 60, 75.10
def r_1ba85d5a (g : CanonGlobal) : List Charge :=
  match input g "caProp13Reassessment" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let mkt := pos (intField o "homePurchasePrice")
    let prior := pos (intField o "priorAssessedValue")
    let taxable := if boolField o "ownershipChange" then mkt else prior
    [charge .propertyRecurrent s!"California Prop 13 reassessed property tax" taxable id (fun x => bpOf x 100)
       (level := .local) (statute := s!"Cal. Const. Art. XIII A § 2(a); Cal. Rev. & Tax. Code §§ 60, 75.10: 1% on reassessed market value; {g.year}")]

-- snippet 1bf2d154
-- USC-MN-1bf2d154 | Minn. Stat. § 297A.62 subd. 3, 4
def r_1bf2d154 (g : CanonGlobal) : List Charge :=
  match input g "mnManufacturedHomeSales" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Minnesota manufactured home sales tax" (pos (intField o "price")) id (fun x => (x * 65 / 100) * 6875 / 100000)
       (level := .state) (statute := s!"Minn. Stat. § 297A.62 subd. 3, 4: 6.875% on 65% of price; {g.year}")]

-- snippet 1e474c84
-- USC-CA-1e474c84 | Cal. Rev. & Tax. Code § 6357.7
def r_1e474c84 (g : CanonGlobal) : List Charge :=
  match input g "caMotorVehicleFuelSales" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"California motor vehicle fuel sales tax" (pos (intField o "gasolineSpend")) id (fun x => bpOf x 225)
       (level := .state) (statute := s!"Cal. Rev. & Tax. Code § 6357.7: 2.25% state/local rate; {g.year}")]

-- snippet 23670df9
-- USC-MN-23670df9 | Minn. Stat. § 291.03 subd. 1, 1d
def r_23670df9 (g : CanonGlobal) : List Charge :=
  match input g "mnEstateApportionment" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .estate s!"Minnesota estate tax"
       (pos ((intField o "federalTaxableEstate") - (pos (intField o "mnQtip")) - 3000000)) id
       (fun x =>
         (bpOf (min x 7100000) 1300
          + bpOf (min (max (x - 7100000) 0) 1000000) 1360
          + bpOf (min (max (x - 8100000) 0) 1000000) 1440
          + bpOf (min (max (x - 9100000) 0) 1000000) 1520
          + bpOf (max (x - 10100000) 0) 1600)
         * (min (pos (intField o "mnGrossWithGifts")) (pos (intField o "fedGrossWithGifts")))
         / (max (pos (intField o "fedGrossWithGifts")) 1))
       (level := .state) (statute := s!"Minn. Stat. § 291.03 subd. 1, 1d; {g.year}")]

-- snippet 23c6042f
-- USC-US-CITY-23c6042f | NYC Admin. Code §§ 11-2105, 11-2106(b)(9)
def r_23c6042f (g : CanonGlobal) : List Charge :=
  match input g "nycRpttNonDeedFee" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let exempt := boolField o "hdfcExempt" || boolField o "govExempt" || boolField o "mereChange"
    let isDeed := boolField o "deed"
    [charge .transactions s!"New York City RPTT non-deed filing fee" (pos (intField o "price")) id
       (fun _ => if isDeed || exempt then 0 else 100)
       (level := .local) (statute := s!"NYC Admin. Code §§ 11-2105, 11-2106(b)(9); {g.year}")]

-- snippet 247b6e14
-- USC-DC-247b6e14 | D.C. Code § 47-903
def r_247b6e14 (g : CanonGlobal) : List Charge :=
  match input g "dcDeedTransfer" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .transactions s!"District of Columbia deed transfer tax" (pos (intField o "consideration")) id (fun x => if boolField o "residential" then (if pos (x - 399999) == 0 then bpOf x 110 else bpOf x 145) else bpOf x 145)
       (level := .state) (statute := s!"D.C. Code § 47-903(a)(1), (a-4); {g.year}")]

-- snippet 24ebaace
-- USC-CT-24ebaace | Conn. Gen. Stat. § 12-494(b)(1)
def r_24ebaace (g : CanonGlobal) : List Charge :=
  match input g "ctNonresidentialConveyance" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .transactions s!"Connecticut nonresidential conveyance tax"
       (pos (if boolField o "unimprovedLand" then 0 else intField o "consideration")) id (fun x => bpOf x 125)
       (level := .state) (statute := s!"Conn. Gen. Stat. § 12-494(b)(1): 1.25% nonresidential conveyance tax; {g.year}")]

-- snippet 26886a39
-- USC-NE-26886a39 | Neb. Rev. Stat. ch. 77, art. 26
def r_26886a39 (g : CanonGlobal) : List Charge :=
  match input g "neCigaretteExcise" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Nebraska cigarette excise tax" (pos (intField o "cigarettePacks")) id (fun x => x * 64 / 100)
       (level := .state) (statute := s!"Neb. Rev. Stat. ch. 77, art. 26: $0.64 per 20-pack; {g.year}")]

-- snippet 27fa344c
-- USC-NY-27fa344c | N.Y. Envtl. Conserv. Law § 27-2805
def r_27fa344c (g : CanonGlobal) : List Charge :=
  match input g "nyPaperBagFee" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"New York paper carryout bag fee" (pos (intField o "bags")) id (fun x => x * 5 / 100)
       (level := .state) (statute := s!"N.Y. Envtl. Conserv. Law § 27-2805: 5 cents per paper carryout bag; {g.year}")]

-- snippet 284348ff
-- USC-CA-284348ff | Cal. Rev. & Tax. Code §§ 6356.5, 6356.6, 6378
def r_284348ff (g : CanonGlobal) : List Charge :=
  match input g "caQualifiedFarmEquip" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"California farm equipment sales tax" (pos (intField o "farmEquipmentPurchase")) id (fun x => bpOf x 225)
       (level := .state) (statute := s!"Cal. Rev. & Tax. Code §§ 6356.5, 6356.6, 6378: 2.25% net after 5.00% state exemption; {g.year}")]

-- snippet 29102169
-- USC-KY-29102169 | KRS 138.462; KRS 138.463
def r_29102169 (g : CanonGlobal) : List Charge :=
  match input g "kyVehicleRental" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Kentucky motor vehicle rental excise tax" (pos (intField o "vehicleRentalReceipts")) id (fun x => bpOf x 600)
       (level := .state) (statute := s!"KRS 138.462: 6% of gross receipts; {g.year}")]

-- snippet 3077c02c
-- USC-CT-3077c02c | Conn. Gen. Stat. § 12-391(d)(1)(E), (g)(9)
def r_3077c02c (g : CanonGlobal) : List Charge :=
  match input g "ctResidentEstateCredit" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let estateVal := pos (intField o "taxableEstate")
    let post2005 := pos (intField o "priorCtGiftTaxPost2005")
    let post2016 := pos (intField o "priorCtGiftTaxPost2016")
    let excl := if g.year == 2025 then 13990000 else 15000000
    let cap := pos (15000000 - post2016)
    let preCredit := min (bpOf (pos (estateVal - excl)) 1200) cap
    [charge .estate s!"Connecticut resident estate tax with gift credit" estateVal id
       (fun _ => pos (preCredit - post2005))
       (level := .state) (statute := s!"Conn. Gen. Stat. § 12-391(d)(1)(E), (g)(9); {g.year}")]

-- snippet 31503366
-- USC-CT-31503366 | Conn. Gen. Stat. § 12-391(f)(1)-(2)
def r_31503366 (g : CanonGlobal) : List Charge :=
  match input g "ctEstateQtip" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let gross := pos (intField o "grossEstate")
    let qtip := pos (intField o "ctQtipElection")
    let taxable := pos (gross - qtip)
    let excl := if g.year == 2025 then 13990000 else 15000000
    [charge .estate s!"Connecticut estate tax after CT QTIP election" taxable id
       (fun x => min (bpOf (pos (x - excl)) 1200) 15000000)
       (level := .state) (statute := s!"Conn. Gen. Stat. § 12-391(f)(1)-(2); {g.year}")]

-- snippet 35dcf15c
-- USC-CT-35dcf15c | Conn. Gen. Stat. § 12-408(1)(B)-(I)
def r_35dcf15c (g : CanonGlobal) : List Charge :=
  match input g "ctSpecialSales" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let meals := pos (intField o "meals")
    let veh := pos (intField o "luxuryVehicle")
    let jew := pos (intField o "luxuryJewelry")
    let cloth := pos (intField o "luxuryClothing")
    let ves := pos (intField o "vessels")
    let dp := pos (intField o "dataProcessing")
    let car := pos (intField o "carRental")
    let lodg := pos (intField o "lodging")
    let base := meals + veh + jew + cloth + ves + dp + car + lodg
    let vehRate := if veh > 50000 then 775 else 635
    let jewRate := if jew > 5000 then 775 else 635
    let clothRate := if cloth > 1000 then 775 else 635
    [charge .salesTax s!"Connecticut special sales tax rates" base id
       (fun _ => bpOf meals 735 + bpOf veh vehRate + bpOf jew jewRate + bpOf cloth clothRate + bpOf ves 299 + bpOf dp 100 + bpOf car 935 + bpOf lodg 1500)
       (level := .state) (statute := s!"Conn. Gen. Stat. § 12-408(1)(B)-(I): special sales rates; {g.year}")]

-- snippet 36f68967
-- USC-GU-36f68967 | 11 GCA Ch. 28
def r_36f68967 (g : CanonGlobal) : List Charge :=
  match input g "guUseTax" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Guam use tax" (pos (intField o "landedValue")) id (fun x => bpOf x 400)
       (level := .state) (statute := s!"11 GCA §§ 28103, 28104, 28105; {g.year}")]

-- snippet 372dd3c3
-- USC-US-CITY-372dd3c3 | Chicago Mun. Code Titles 3 & 4
def r_372dd3c3 (g : CanonGlobal) : List Charge :=
  match input g "ilChicagoLocalExcise" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let amuse := pos (intField o "amusementReceipts")
    let bottles := pos (intField o "waterBottles")
    let tires := pos (intField o "tires")
    let base := amuse + bottles + tires
    [charge .excise s!"Chicago local amusement, bottled water, and tire taxes" base id
       (fun _ => bpOf amuse 900 + bottles * 5 / 100 + tires)
       (level := .local) (statute := s!"Chicago Mun. Code Titles 3 & 4: 9% amusement, $0.05/bottle water, $1.00/tire; {g.year}")]

-- snippet 4548fba7
-- USC-MN-4548fba7 | Minn. Stat. § 291.016 subd. 2(1)-(3)
def r_4548fba7 (g : CanonGlobal) : List Charge :=
  match input g "mnEstateAdditions" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .estate s!"Minnesota estate tax"
       (pos ((intField o "federalTaxableEstate") + (pos (intField o "stateDeathTaxes")) + (pos (intField o "foreignDeathTaxes")) + (pos (intField o "giftsWithin3Years")) - 3000000)) id
       (fun x =>
         bpOf (min x 7100000) 1300
         + bpOf (min (max (x - 7100000) 0) 1000000) 1360
         + bpOf (min (max (x - 8100000) 0) 1000000) 1440
         + bpOf (min (max (x - 9100000) 0) 1000000) 1520
         + bpOf (max (x - 10100000) 0) 1600)
       (level := .state) (statute := s!"Minn. Stat. § 291.016 subd. 2(1)-(3); {g.year}")]

-- snippet 466b74bb
-- USC-US-CITY-466b74bb | LAMC §§ 21.9.14, 21.9.15
def r_466b74bb (g : CanonGlobal) : List Charge :=
  match input g "laUlaExemption" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let exempt := boolField o "affordableHousing" || boolField o "governmentTransferee" ||
      (boolField o "nonprofit501c3" && intField o "yearsExisted" >= 10 && intField o "assets" < 1000000000)
    if !exempt then [] else
    [charge .transactions s!"Los Angeles Measure ULA exemption" (pos (intField o "salePrice")) id (fun _ => 0)
       (level := .local) (statute := s!"LAMC §§ 21.9.14, 21.9.15; {g.year}")]

-- snippet 4b5afb91
-- USC-CT-4b5afb91 | Conn. Gen. Stat. §§ 12-640, 12-642(a)(11), 12-643(3)(B)
def r_4b5afb91 (g : CanonGlobal) : List Charge :=
  match input g "ctNonresidentGift" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let val := pos (intField o "giftValue")
    let taxable := if boolField o "ctSitusRealOrTangible" then pos (val - 19000) else 0
    let excl := if g.year == 2025 then 13990000 else 15000000
    [charge .estate s!"Connecticut nonresident gift tax" taxable id
       (fun x => min (bpOf (pos (x - excl)) 1200) 15000000)
       (level := .state) (statute := s!"Conn. Gen. Stat. §§ 12-640, 12-642(a)(11), 12-643(3)(B); {g.year}")]

-- snippet 4ef90765
-- USC-CT-4ef90765 | Conn. Gen. Stat. § 12-458
def r_4ef90765 (g : CanonGlobal) : List Charge :=
  match input g "ctMotorFuelExcise" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let gas := pos (intField o "gasolineGallons")
    let diesel := pos (intField o "dieselGallons")
    let alt := pos (intField o "altFuelGallons")
    let base := gas + diesel + alt
    [charge .excise s!"Connecticut motor vehicle fuels tax" base id
       (fun _ => (gas * 250 + diesel * 499 + alt * 260) / 1000)
       (level := .state) (statute := s!"Conn. Gen. Stat. § 12-458: $0.25/gal gasoline, $0.499/gal diesel, $0.26/gal alternative fuel; {g.year}")]

-- snippet 4f8ed043
-- USC-US-CNTY-4f8ed043 | Wake County, NC FY 2027 Budget Ordinance; N.C. Gen. Stat. § 153A-149
def r_4f8ed043 (g : CanonGlobal) : List Charge :=
  match input g "wakeCountyPropertyFy27" with
  | none => []
  | some o =>
    if g.year != 2026 then [] else
    [charge .propertyRecurrent s!"Wake County General Fund property tax" (pos (intField o "assessedValue")) id
       (fun x => x * 5371 / 1000000)
       (level := .local) (statute := s!"Wake County FY 2027 Budget Ordinance; N.C. Gen. Stat. § 153A-149; {g.year}")]

-- snippet 52b14a49
-- USC-CT-52b14a49 | Conn. Gen. Stat. §§ 12-408(1)(B), 12-330ll
def r_52b14a49 (g : CanonGlobal) : List Charge :=
  match input g "ctOccupancyExcise" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let lodging := pos (intField o "lodgingAmount")
    let isBnb := boolField o "bedAndBreakfast"
    let cannabis := pos (intField o "cannabisReceipts")
    let lodgingRate := if isBnb then 1100 else 1500
    let base := lodging + cannabis
    [charge .excise s!"Connecticut room occupancy and cannabis tax" base id
       (fun _ => bpOf lodging lodgingRate + bpOf cannabis 1075)
       (level := .state) (statute := s!"Conn. Gen. Stat. §§ 12-408(1)(B), 12-330ll: 15% lodging (11% B&B), 10.75% cannabis; {g.year}")]

-- snippet 55e48f20
-- USC-WV-55e48f20 | W. Va. Code ch. 11 art. 16
def r_55e48f20 (g : CanonGlobal) : List Charge :=
  match input g "wvHktSales" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"West Virginia hemp-derived cannabinoid and kratom tax" (pos (intField o "hktRetailSales")) id (fun x => bpOf x 600)
       (level := .state) (statute := s!"W. Va. Code ch. 11 art. 16: 6%; {g.year}")]

-- snippet 589c0dc3
-- USC-CT-589c0dc3 | Hartford FY26 Tax Levy Ordinance
def r_589c0dc3 (g : CanonGlobal) : List Charge :=
  match input g "ctHartfordPropertyFy26" with
  | none => []
  | some o =>
    if !yearOk g || g.year != 2025 then [] else
    [charge .propertyRecurrent s!"Connecticut Hartford FY26 property tax" (pos (intField o "assessedValue")) id (fun x => x * 6895 / 100000)
       (level := .local) (statute := s!"Hartford FY26 Tax Levy Ordinance: 68.95 mills; {g.year}")]

-- snippet 5965d8c6
-- USC-CO-5965d8c6 | Colo. Rev. Stat. §§ 39-28.8-202, 39-28.8-302
def r_5965d8c6 (g : CanonGlobal) : List Charge :=
  match input g "coRetailMarijuana" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Colorado retail marijuana tax" (pos (intField o "retailMarijuanaSales")) id (fun x => bpOf x 1500)
       (level := .state) (statute := s!"Colo. Rev. Stat. § 39-28.8-202: 15%; {g.year}")]

-- snippet 5a4a485b
-- USC-CT-5a4a485b | Conn. Gen. Stat. § 12-494(c)
def r_5a4a485b (g : CanonGlobal) : List Charge :=
  match input g "ctTargetedConveyance" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .transactions s!"Connecticut targeted community extra conveyance tax"
       (pos (if intField o "consideration" >= 2000 then intField o "consideration" else 0)) id (fun x => bpOf x 25)
       (level := .local) (statute := s!"Conn. Gen. Stat. § 12-494(c): 0.25% extra targeted community conveyance tax; {g.year}")]

-- snippet 5bd50e40
-- USC-ND-5bd50e40 | N.D.C.C. Ch. 57-39.2
def r_5bd50e40 (g : CanonGlobal) : List Charge :=
  match input g "ndRetailSales" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"North Dakota retail sales tax" (pos (intField o "taxableSales")) id (fun x => bpOf x (if boolField o "manufacturedHome" then 300 else 500))
       (level := .state) (statute := s!"N.D.C.C. § 57-39.2-02.1; {g.year}")]

-- snippet 61620e44
-- USC-KY-61620e44 | KRS 139.310; KRS 139.330
def r_61620e44 (g : CanonGlobal) : List Charge :=
  match input g "kyConsumerUse" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let gross := bpOf (pos (intField o "outOfStatePurchases")) 600
    let credit := pos (intField o "otherStateTaxPaid")
    [charge .salesTax s!"Kentucky consumer use tax" (max (gross - credit) 0) id id
       (level := .state) (statute := s!"KRS 139.310; KRS 139.330; {g.year}")]

-- snippet 63207aa0
-- USC-CT-63207aa0 | Hartford FY27 Tax Levy Ordinance
def r_63207aa0 (g : CanonGlobal) : List Charge :=
  match input g "ctHartfordPropertyFy27" with
  | none => []
  | some o =>
    if !yearOk g || g.year != 2026 then [] else
    [charge .propertyRecurrent s!"Connecticut Hartford FY27 property tax" (pos (intField o "assessedValue")) id (fun x => x * 6995 / 100000)
       (level := .local) (statute := s!"Hartford FY27 Tax Levy Ordinance: 69.95 mills; {g.year}")]

-- snippet 648bedb8
-- USC-NY-648bedb8 | N.Y. Tax Law § 1105(e)
def r_648bedb8 (g : CanonGlobal) : List Charge :=
  match input g "nyHotelOccupancyState" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"New York hotel occupancy state sales tax" (pos (intField o "hotelRent")) id (fun x => bpOf x 400)
       (level := .state) (statute := s!"N.Y. Tax Law § 1105(e): 4% state hotel room occupancy sales tax; {g.year}")]

-- snippet 64ec197a
-- USC-CA-64ec197a | Cal. Const. Art. XIII A § 2.1(b); Cal. Rev. & Tax. Code § 69.6
def r_64ec197a (g : CanonGlobal) : List Charge :=
  match input g "caProp19BaseTransfer" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let sold := pos (intField o "soldHomeValue")
    let oldBase := pos (intField o "oldBaseValue")
    let newVal := pos (intField o "newHomeValue")
    let eligible := intField o "age" >= 55 || boolField o "severelyDisabled" || boolField o "disasterVictim"
    let taxable := if eligible then oldBase + max (newVal - sold) 0 else newVal
    [charge .propertyRecurrent s!"California Prop 19 base transfer property tax" taxable id (fun x => bpOf x 100)
       (level := .local) (statute := s!"Cal. Const. Art. XIII A § 2.1(b); Cal. Rev. & Tax. Code § 69.6: 1% on transferred base value; {g.year}")]

-- snippet 64f52735
-- USC-MN-64f52735 | Minn. Stat. § 291.03 subd. 1(b)
def r_64f52735 (g : CanonGlobal) : List Charge :=
  match input g "mnEstateBrackets" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .estate s!"Minnesota estate tax" (pos (intField o "taxableEstate")) id
       (fun x =>
         bpOf (min x 7100000) 1300
         + bpOf (min (max (x - 7100000) 0) 1000000) 1360
         + bpOf (min (max (x - 8100000) 0) 1000000) 1440
         + bpOf (min (max (x - 9100000) 0) 1000000) 1520
         + bpOf (max (x - 10100000) 0) 1600)
       (level := .state) (statute := s!"Minn. Stat. § 291.03 subd. 1(b); {g.year}")]

-- snippet 6712f184
-- USC-CT-6712f184 | Conn. Gen. Stat. § 12-63(b)(7)(A)-(B); P.A. 26-114 § 11
def r_6712f184 (g : CanonGlobal) : List Charge :=
  match input g "ctMv20PlusProperty" with
  | none => []
  | some o =>
    if g.year < 2026 then [] else
    let msrp := pos (intField o "vehicleMsrp")
    let age := pos (intField o "vehicleAgeYears")
    let opt := boolField o "optionalSchedule"
    let pct :=
      if age >= 20 then (if opt then 15 else 10)
      else if age <= 1 then (if opt then 90 else 85)
      else if age <= 14 then (if opt then 95 else 90) - 5 * age
      else if opt then 20 else 15
    let assessed :=
      if msrp == 0 then 0
      else if age <= 19 then max (bpOf msrp (pct * 100)) 500
      else min (bpOf msrp (pct * 100)) 500
    let millHundredths := min (pos (intField o "localMillRateHundredths")) 3246
    [charge .propertyRecurrent s!"Connecticut 20-plus year motor vehicle property tax" assessed id
       (fun x => x * millHundredths / 100000)
       (level := .local) (statute := s!"Conn. Gen. Stat. § 12-63(b)(7)(A)-(B); P.A. 26-114 § 11; {g.year}")]

-- snippet 69136ba2
-- USC-CA-69136ba2 | Cal. Rev. & Tax. Code §§ 6201, 6275
def r_69136ba2 (g : CanonGlobal) : List Charge :=
  match input g "caUseTaxAcquisition" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"California use tax" (pos (intField o "purchasePrice")) id (fun x => bpOf x 725)
       (level := .state) (statute := s!"Cal. Rev. & Tax. Code §§ 6201, 6275: 7.25% statewide use tax; {g.year}")]

-- snippet 6a308214
-- USC-CA-6a308214 | Cal. Rev. & Tax. Code § 34011.2
def r_6a308214 (g : CanonGlobal) : List Charge :=
  match input g "caCannabisRetailExcise" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let rateBp := if g.year == 2025 && intField o "quarter" == 3 then 1900 else 1500
    [charge .excise s!"California cannabis retail excise tax" (pos (intField o "cannabisRetailSpend")) id (fun x => bpOf x rateBp)
       (level := .state) (statute := s!"Cal. Rev. & Tax. Code § 34011.2: 15% retail excise (19% Q3 2025); {g.year}")]

-- snippet 6b115fab
-- USC-MN-6b115fab | Minn. Stat. § 291.016 subd. 3(a)(2), (b)(4)
def r_6b115fab (g : CanonGlobal) : List Charge :=
  match input g "mnEstateFarmSub" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .estate s!"Minnesota estate tax"
       (pos ((intField o "grossEstate") - 3000000 - min (pos (intField o "qualifiedFarmProperty")) 2000000)) id
       (fun x =>
         bpOf (min x 7100000) 1300
         + bpOf (min (max (x - 7100000) 0) 1000000) 1360
         + bpOf (min (max (x - 8100000) 0) 1000000) 1440
         + bpOf (min (max (x - 9100000) 0) 1000000) 1520
         + bpOf (max (x - 10100000) 0) 1600)
       (level := .state) (statute := s!"Minn. Stat. § 291.016 subd. 3(a)(2), (b)(4); {g.year}")]

-- snippet 6dffba4a
-- USC-MN-6dffba4a | Minn. Stat. § 287.21 subd. 1(b)
def r_6dffba4a (g : CanonGlobal) : List Charge :=
  match input g "mnDeedTax" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .transactions s!"Minnesota deed tax" (pos (intField o "netConsideration")) id
       (fun x => if boolField o "designatedTransfer" || x <= 3000 then 1 else x * 33 / 10000)
       (level := .state) (statute := s!"Minn. Stat. § 287.21 subd. 1(b): 0.0033 of net consideration over 3000; {g.year}")]

-- snippet 727d7a26
-- USC-CA-727d7a26 | Cal. Rev. & Tax. Code § 40016; Cal. Pub. Util. Code § 890
def r_727d7a26 (g : CanonGlobal) : List Charge :=
  match input g "caEnergySurcharge" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let elec := pos (intField o "electricityKwh") * 3 / 10000
    let gas := pos (intField o "gasTherms") * (if g.year == 2025 then 14324 else 12103) / 100000
    [charge .excise s!"California electrical energy and natural gas surcharge" (elec + gas) id id
       (level := .state) (statute := s!"Cal. Rev. & Tax. Code § 40016; Cal. Pub. Util. Code § 890; {g.year}")]

-- snippet 72ec0f8d
-- USC-NE-72ec0f8d | Neb. Rev. Stat. ch. 66, art. 4
def r_72ec0f8d (g : CanonGlobal) : List Charge :=
  match input g "neMotorFuel" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Nebraska motor fuels excise tax" (pos (intField o "motorFuelGallons")) id (fun x => x * 318 / 1000)
       (level := .state) (statute := s!"Neb. Rev. Stat. ch. 66, art. 4: 31.8 cents/gal; {g.year}")]

-- snippet 796a01c0
-- USC-GU-796a01c0 | Guam Pub. L. 36-81; 11 GCA Ch. 26
def r_796a01c0 (g : CanonGlobal) : List Charge :=
  match input g "guBusinessPrivilege" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Guam business privilege tax" (pos (intField o "grossReceipts")) id (fun x => if boolField o "poker" then bpOf x 800 else if boolField o "lecsbEligible" then bpOf (min x 500000) 300 + bpOf (max (x - 500000) 0) 500 else bpOf x 500)
       (level := .state) (statute := s!"11 GCA §§ 26201, 26202(a), 26203.2; Guam Pub. L. 36-81; {g.year}")]

-- snippet 809b27be
-- USC-CA-809b27be | Cal. Rev. & Tax. Code §§ 6051.8, 6357.1
def r_809b27be (g : CanonGlobal) : List Charge :=
  match input g "caDieselSales" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let rateBp := if boolField o "qualifiedAg" then 225 else 1300
    [charge .salesTax s!"California diesel fuel sales tax" (pos (intField o "dieselSpend")) id (fun x => bpOf x rateBp)
       (level := .state) (statute := s!"Cal. Rev. & Tax. Code §§ 6051.8, 6357.1: 13.00% diesel (2.25% ag); {g.year}")]

-- snippet 815c39bd
-- USC-US-CNTY-815c39bd | Wake County, NC Fire Tax District Ord. (FY26-FY27); N.C. Gen. Stat. § 69-25.4
def r_815c39bd (g : CanonGlobal) : List Charge :=
  match input g "wakeCountyFireDistrict" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    if !boolField o "fireDistrict" then [] else
    [charge .propertyRecurrent s!"Wake County Fire Tax District property tax" (pos (intField o "assessedValue")) id
       (fun x => x * 1225 / 1000000)
       (level := .local) (statute := s!"Wake County Fire Tax District Ord.; N.C. Gen. Stat. § 69-25.4; {g.year}")]

-- snippet 82d7bfad
-- USC-NV-82d7bfad | Nev. Rev. Stat. § 680B.027
def r_82d7bfad (g : CanonGlobal) : List Charge :=
  match input g "nvInsurancePremium" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let rate := if boolField o "isRiskRetentionGroup" then 200 else 350
    [charge .excise s!"Nevada insurance premium tax" (pos (intField o "netDirectPremiums")) id (fun x => bpOf x rate)
       (level := .state) (statute := s!"NRS 680B.027: 3.5% net direct premiums, 2% qualified RRG; {g.year}")]

-- snippet 851a493b
-- USC-CA-851a493b | Cal. Const. Art. XIII A § 2(b); Cal. Rev. & Tax. Code § 51(a)(2)
def r_851a493b (g : CanonGlobal) : List Charge :=
  match input g "caProp8DeclineValue" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let base := pos (intField o "factoredBaseValue")
    let mkt := pos (intField o "marketValue")
    [charge .propertyRecurrent s!"California Prop 8 property tax" (min base mkt) id (fun x => bpOf x 100)
       (level := .local) (statute := s!"Cal. Const. Art. XIII A § 2(b); Cal. Rev. & Tax. Code § 51(a)(2): 1% on lesser of factored base or market value; {g.year}")]

-- snippet 85aae615
-- USC-GU-85aae615 | 11 GCA Ch. 26, Ch. 30
def r_85aae615 (g : CanonGlobal) : List Charge :=
  match input g "guHotelOccupancy" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Guam hotel occupancy tax" (pos (intField o "hotelRoomCharges")) id (fun x => bpOf x 400)
       (level := .state) (statute := s!"11 GCA Ch. 30 / Form GRT-1: 4%; {g.year}")]

-- snippet 86318630
-- USC-US-CITY-86318630 | Nashville Metro Levy Ordinances BL2025 / BL2026
def r_86318630 (g : CanonGlobal) : List Charge :=
  match input g "nashvilleProperty" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let ratePer100k := if boolField o "usd" then 2814 else 2782
    [charge .propertyRecurrent s!"Nashville-Davidson property tax" (pos (intField o "assessedValue")) id (fun x => x * ratePer100k / 100000)
       (level := .local) (statute := s!"Nashville Metro Levy Ordinances BL2025 / BL2026; {g.year}")]

-- snippet 86b7d30b
-- USC-CA-86b7d30b | Cal. Const. Art. XIII § 1; Cal. Rev. & Tax. Code §§ 106, 441
def r_86b7d30b (g : CanonGlobal) : List Charge :=
  match input g "caBusinessPersonalProperty" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .propertyRecurrent s!"California business personal property tax" (pos (intField o "businessPersonalPropertyValue")) id (fun x => bpOf x 100)
       (level := .local) (statute := s!"Cal. Const. Art. XIII § 1; Cal. Rev. & Tax. Code §§ 106, 441: 1% unsecured roll property tax; {g.year}")]

-- snippet 8c44b805
-- USC-VT-8c44b805 | 24 V.S.A. § 138
def r_8c44b805 (g : CanonGlobal) : List Charge :=
  match input g "vtLocalOptionSales" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Vermont municipal local option tax" (pos (intField o "taxableSales")) id (fun x => bpOf x 100)
       (level := .local) (statute := s!"24 V.S.A. § 138; {g.year}")]

-- snippet 8d62d0a8
-- USC-CT-8d62d0a8 | Conn. Gen. Stat. § 12-494(b)(3)
def r_8d62d0a8 (g : CanonGlobal) : List Charge :=
  match input g "ctDelinquentMortgageConveyance" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .transactions s!"Connecticut delinquent mortgage conveyance tax" (pos (intField o "consideration")) id (fun x => bpOf x 75)
       (level := .state) (statute := s!"Conn. Gen. Stat. § 12-494(b)(3): 0.75% delinquent mortgage deed conveyance tax; {g.year}")]

-- snippet 8dfe9f46
-- USC-CA-8dfe9f46 | Cal. Rev. & Tax. Code § 31002
def r_8dfe9f46 (g : CanonGlobal) : List Charge :=
  match input g "caElectronicCigaretteExcise" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"California electronic cigarette excise tax" (pos (intField o "eCigaretteRetailSpend")) id (fun x => bpOf x 1250)
       (level := .state) (statute := s!"Cal. Rev. & Tax. Code § 31002: 12.5% retail sales price; {g.year}")]

-- snippet 8fb4312c
-- USC-ND-8fb4312c | N.D.C.C. Ch. 57-39.5
def r_8fb4312c (g : CanonGlobal) : List Charge :=
  match input g "ndFarmMachinery" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"North Dakota farm machinery gross receipts tax" (pos (intField o "grossReceipts")) id (fun x => if boolField o "usedEquipment" then 0 else bpOf x 300)
       (level := .state) (statute := s!"N.D.C.C. § 57-39.5-02; {g.year}")]

-- snippet 9285c92a
-- USC-CT-9285c92a | Conn. Gen. Stat. §§ 12-494(a)(1), (b), 12-498(b)(1)-(3)
def r_9285c92a (g : CanonGlobal) : List Charge :=
  match input g "ctConveyanceStateExempt" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let c := pos (intField o "consideration")
    let underMin := c < 2000
    let stateEx := boolField o "stateOnlyExempt"
    let nonres := boolField o "nonresidential"
    let stateTax :=
      if stateEx then 0
      else if nonres then bpOf c 125
      else bpOf (min c 800000) 75 + bpOf (min (pos (c - 800000)) 1700000) 125 + bpOf (pos (c - 2500000)) 225
    let muniTax := bpOf c 25
    [charge .transactions s!"Connecticut municipal conveyance tax on state-exempt deed" (if underMin then 0 else c) id
       (fun _ => if underMin then 0 else stateTax + muniTax)
       (level := .local) (statute := s!"Conn. Gen. Stat. §§ 12-494(a)(1), (b), 12-498(b)(1)-(3); {g.year}")]

-- snippet 92b6aa53
-- USC-CA-92b6aa53 | Cal. Rev. & Tax. Code §§ 41020, 41028, 42010
def r_92b6aa53 (g : CanonGlobal) : List Charge :=
  match input g "caPhoneSurcharge" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"California 911 and 988 telephone surcharge" (pos (intField o "accessLines")) id
       (fun x => x * (if g.year == 2025 then 49 else 46) / 100)
       (level := .state) (statute := s!"Cal. Rev. & Tax. Code §§ 41020, 41028, 42010; {g.year}")]

-- snippet 946def7f
-- USC-SC-946def7f | S.C. Code Title 12 Ch. 20
def r_946def7f (g : CanonGlobal) : List Charge :=
  match input g "scInitialCorporateLicense" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .cit s!"South Carolina initial corporate license fee" (pos (intField o "filings")) id (fun _ => 25)
       (level := .state) (statute := s!"S.C. Code Title 12 Ch. 20: 25 initial corporate license fee Form CL-1; {g.year}")]

-- snippet 968e6ee0
-- USC-CA-968e6ee0 | Cal. Const. Art. XIII § 3(k); Cal. Rev. & Tax. Code § 218
def r_968e6ee0 (g : CanonGlobal) : List Charge :=
  match input g "caHomeownersExemption" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let val := pos (intField o "assessedValue")
    let taxable := if boolField o "ownerOccupied" then max (val - 7000) 0 else val
    [charge .propertyRecurrent s!"California homeowners exemption property tax" taxable id (fun x => bpOf x 100)
       (level := .local) (statute := s!"Cal. Const. Art. XIII § 3(k); Cal. Rev. & Tax. Code § 218: 1% after $7,000 homeowners exemption; {g.year}")]

-- snippet 985267a4
-- USC-CT-985267a4 | Conn. Gen. Stat. § 12-646a(a)-(b)
def r_985267a4 (g : CanonGlobal) : List Charge :=
  match input g "ctFarmLandGift" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let fmv := pos (intField o "fairMarketValue")
    let farm := pos (intField o "farmUseValue")
    let lin := boolField o "linealDescendant"
    let recapture := boolField o "soldWithin10Years"
    let excl := if g.year == 2025 then 13990000 else 15000000
    let fmvTax := min (bpOf (pos (pos (fmv - 19000) - excl)) 1200) 15000000
    let farmTax := min (bpOf (pos (pos (farm - 19000) - excl)) 1200) 15000000
    let due := if lin && !recapture then farmTax else if lin && recapture then pos (fmvTax - farmTax) else fmvTax
    [charge .estate s!"Connecticut farm land gift tax" fmv id
       (fun _ => due)
       (level := .state) (statute := s!"Conn. Gen. Stat. § 12-646a(a)-(b): farm use valuation and 10-year recapture; {g.year}")]

-- snippet 997cbdb6
-- USC-SC-997cbdb6 | S.C. Code Title 12 Ch. 36
def r_997cbdb6 (g : CanonGlobal) : List Charge :=
  match input g "scRentalCommunicationsSales" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"South Carolina rental and communications sales tax"
       (pos (intField o "rentalReceipts" + intField o "communicationsReceipts" + intField o "leaseReceipts")) id (fun x => bpOf x 600)
       (level := .state) (statute := s!"S.C. Code Title 12 Ch. 36: 6% tax on rentals, leases, communications; {g.year}")]

-- snippet 9a281933
-- USC-CT-9a281933 | Conn. Gen. Stat. § 12-391(d)(2), (g)(9)
def r_9a281933 (g : CanonGlobal) : List Charge :=
  match input g "ctResidentEstateApportioned" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let gross := pos (intField o "grossEstate")
    let outState := min (pos (intField o "outOfStateRealAndTangible")) gross
    let excl := if g.year == 2025 then 13990000 else 15000000
    let preCredit := min (bpOf (pos (gross - excl)) 1200) 15000000
    let reduction := if gross > 0 then preCredit * outState / gross else 0
    [charge .estate s!"Connecticut resident estate tax with out-of-state property reduction" gross id
       (fun _ => pos (preCredit - reduction))
       (level := .state) (statute := s!"Conn. Gen. Stat. § 12-391(d)(2), (g)(9); {g.year}")]

-- snippet 9b06828c
-- USC-NY-9b06828c | N.Y. Tax Law art. 28 (§ 1105)
def r_9b06828c (g : CanonGlobal) : List Charge :=
  match input g "nyStateSalesTax" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"New York state sales and use tax" (pos (intField o "retailPurchase")) id (fun x => bpOf x 400)
       (level := .state) (statute := s!"N.Y. Tax Law § 1105: 4% state sales and use tax; {g.year}")]

-- snippet 9fd13651
-- USC-NY-9fd13651 | N.Y. Tax Law art. 29 (§§ 1201-1210)
def r_9fd13651 (g : CanonGlobal) : List Charge :=
  match input g "nyLocalSales" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let amt := pos (intField o "retailPurchase")
    let num :=
      if boolField o "isNycOrYonkers" then 4875
      else if boolField o "isErie" then 4750
      else if boolField o "isSaratogaWarrenWashington" then 3000
      else 4000
    [charge .salesTax s!"New York local county and city sales tax" amt id (fun x => x * num / 100000)
       (level := .local) (statute := s!"N.Y. Tax Law §§ 1201-1210; NY DTF Pub 718 (2/25); {g.year}")]

-- snippet a1409efd
-- USC-CT-a1409efd | Conn. Gen. Stat. § 12-214(a)-(b)
def r_a1409efd (g : CanonGlobal) : List Charge :=
  match input g "ctCorpIncomeTax" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let netInc := pos (intField o "netIncome")
    let fedGross := pos (intField o "federalGrossIncome")
    let baseTax := bpOf netInc 750
    let surtax := if baseTax > 250 && fedGross >= 100000000 then bpOf baseTax 1000 else 0
    [charge .cit s!"Connecticut corporation business income tax" netInc id
       (fun _ => max (baseTax + surtax) 250)
       (level := .state) (statute := s!"Conn. Gen. Stat. § 12-214(a)-(b): 7.5% net income, 10% surtax if >= $100M gross income, $250 minimum; {g.year}")]

-- snippet a4f10e2a
-- USC-NY-a4f10e2a | N.Y. Tax Law § 1104
def r_a4f10e2a (g : CanonGlobal) : List Charge :=
  match input g "nyNycHotelUnitFee" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"New York City hotel unit fee" (pos (intField o "unitDays")) id (fun x => x * 150 / 100)
       (level := .state) (statute := s!"N.Y. Tax Law § 1104: $1.50 per hotel unit per day in NYC; {g.year}")]

-- snippet a64ba0f1
-- USC-NV-a64ba0f1 | Nev. Rev. Stat. § 370.165
def r_a64ba0f1 (g : CanonGlobal) : List Charge :=
  match input g "nvCigaretteTax" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let p20 := pos (intField o "packs20")
    let p25 := pos (intField o "packs25")
    [charge .excise s!"Nevada cigarette tax" (p20 + p25) id (fun _ => (p20 * 180 + p25 * 225) / 100)
       (level := .state) (statute := s!"NRS 370.165: $1.80/20-pack, $2.25/25-pack; {g.year}")]

-- snippet a7a279e3
-- USC-KY-a7a279e3 | KRS 132.020(1)(a)
def r_a7a279e3 (g : CanonGlobal) : List Charge :=
  match input g "kyStateRealProperty" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .propertyRecurrent s!"Kentucky state real property tax" (pos (intField o "assessedValue")) id (fun x => x * 109 / 100000)
       (level := .state) (statute := s!"KRS 132.020(1)(a): 10.9 cents per 100; {g.year}")]

-- snippet aa14208b
-- USC-CT-aa14208b | Conn. Gen. Stat. § 12-391(e)(1)(D), (g)(9)
def r_aa14208b (g : CanonGlobal) : List Charge :=
  match input g "ctNonresidentEstate" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let gross := pos (intField o "grossEstate")
    let ctSitus := min (pos (intField o "ctSitusProperty")) gross
    let priorGift := pos (intField o "priorCtGiftTaxPost2005")
    let excl := if g.year == 2025 then 13990000 else 15000000
    let preCredit := min (bpOf (pos (gross - excl)) 1200) 15000000
    let apportioned := if gross > 0 then preCredit * ctSitus / gross else 0
    [charge .estate s!"Connecticut nonresident estate tax" ctSitus id
       (fun _ => pos (apportioned - priorGift))
       (level := .state) (statute := s!"Conn. Gen. Stat. § 12-391(e)(1)(D), (g)(9); {g.year}")]

-- snippet ab9f54cb
-- USC-VT-ab9f54cb | 32 V.S.A. Ch. 231
def r_ab9f54cb (g : CanonGlobal) : List Charge :=
  match input g "vtPropertyTransfer" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .transactions s!"Vermont property transfer tax" (pos (intField o "price")) id (fun x => if boolField o "primaryResidence" then bpOf (min x 200000) 50 + bpOf (max (x - 200000) 0) 147 else if boolField o "secondHome" then bpOf x 362 else bpOf x 147)
       (level := .state) (statute := s!"32 V.S.A. Ch. 231 (§§ 9602, 9602a); {g.year}")]

-- snippet b046da6f
-- USC-GU-b046da6f | 11 GCA §§ 20101, 20103, 20104
def r_b046da6f (g : CanonGlobal) : List Charge :=
  match input g "guDocumentsTax" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .transactions s!"Guam realty conveyance documents tax" (pos (intField o "netConsideration")) id (fun x => if x == 0 then 0 else ((x + 999) / 1000) * 5 / 2)
       (level := .state) (statute := s!"11 GCA §§ 20101, 20103, 20104; {g.year}")]

-- snippet b4b9d1b3
-- USC-CA-b4b9d1b3 | Cal. Rev. & Tax. Code §§ 38115, 47010; Cal. Health & Safety Code § 25215.25
def r_b4b9d1b3 (g : CanonGlobal) : List Charge :=
  match input g "caResourceExcise" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let timber := bpOf (pos (intField o "timberStumpageValue")) 290
    let battery := pos (intField o "leadAcidBatteries") * 2 + pos (intField o "leadAcidBatteriesMfr") * 2
    let ust := pos (intField o "ustGallons") * 2 / 100
    let mt := pos (intField o "lithiumMetricTons")
    let r1 := if g.year == 2025 then 413 else 425
    let r2 := if g.year == 2025 then 620 else 638
    let r3 := if g.year == 2025 then 826 else 851
    let lithium := min mt 20000 * r1 + min (max (mt - 20000) 0) 10000 * r2 + max (mt - 30000) 0 * r3
    [charge .excise s!"California timber, battery, UST, and lithium excise" (timber + battery + ust + lithium) id id
       (level := .state) (statute := s!"Cal. Rev. & Tax. Code §§ 38115, 47010; Cal. Health & Safety Code § 25215.25; {g.year}")]

-- snippet b738c2eb
-- USC-CT-b738c2eb | Hartford FY26 & FY27 Tax Levy Ordinances
def r_b738c2eb (g : CanonGlobal) : List Charge :=
  match input g "ctHartfordMotorVehicle" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .propertyRecurrent s!"Connecticut Hartford motor vehicle property tax" (pos (intField o "assessedValue")) id (fun x => x * 3246 / 100000)
       (level := .local) (statute := s!"Hartford FY26 & FY27 Tax Levy Ordinances: 32.46 mills MV tax; {g.year}")]

-- snippet b86f3d97
-- USC-DC-b86f3d97 | D.C. Code § 47-1807.02
def r_b86f3d97 (g : CanonGlobal) : List Charge :=
  match input g "dcCorpFranchise" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .cit s!"District of Columbia corporation franchise tax" (pos (intField o "taxableIncome")) id (fun x => max (bpOf x 825) (if pos (intField o "grossReceipts" - 1000000) == 0 then 250 else 1000))
       (level := .state) (statute := s!"D.C. Code § 47-1807.02(a)(8), (b); {g.year}")]

-- snippet ba39040d
-- USC-CT-ba39040d | Conn. Gen. Stat. § 12-408(1)(A), § 12-411(1)(A)
def r_ba39040d (g : CanonGlobal) : List Charge :=
  match input g "ctGeneralSales" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Connecticut general sales and use tax" (pos (intField o "grossReceipts")) id (fun x => bpOf x 635)
       (level := .state) (statute := s!"Conn. Gen. Stat. §§ 12-408(1)(A), 12-411(1)(A): 6.35%; {g.year}")]

-- snippet bba2e57b
-- USC-SC-bba2e57b | S.C. Code Title 12 Ch. 36
def r_bba2e57b (g : CanonGlobal) : List Charge :=
  match input g "scGeneralSales" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"South Carolina general sales and use tax" (pos (intField o "taxableSales")) id (fun x => bpOf x 600)
       (level := .state) (statute := s!"S.C. Code Title 12 Ch. 36: 6% statewide sales and use tax; {g.year}")]

-- snippet bc0ac61d
-- USC-IA-bc0ac61d | Iowa Code § 423.2(2)
def r_bc0ac61d (g : CanonGlobal) : List Charge :=
  match input g "iaUtilitiesCommunicationsSales" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Iowa utilities and communications sales tax" (pos (intField o "price")) id (fun x => bpOf x 600)
       (level := .state) (statute := s!"Iowa Code § 423.2(2): 6% utilities and communications sales tax; {g.year}")]

-- snippet bd67e25a
-- USC-CT-bd67e25a | Conn. Gen. Stat. § 12-63(b)(7)(A); P.A. 25-2 § 2
def r_bd67e25a (g : CanonGlobal) : List Charge :=
  match input g "ctDefaultMvProperty" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let msrp := pos (intField o "vehicleMsrp")
    let age := pos (intField o "vehicleAgeYears")
    let pct :=
      if age <= 1 then 85
      else if age <= 14 then 90 - 5 * age
      else 15
    let assessed :=
      if msrp == 0 then 0
      else if g.year <= 2025 || age <= 19 then max (bpOf msrp (pct * 100)) 500
      else min (bpOf msrp 1000) 500
    let millHundredths := min (pos (intField o "localMillRateHundredths")) 3246
    [charge .propertyRecurrent s!"Connecticut default motor vehicle property tax" assessed id
       (fun x => x * millHundredths / 100000)
       (level := .local) (statute := s!"Conn. Gen. Stat. § 12-63(b)(7)(A); P.A. 25-2 § 2; {g.year}")]

-- snippet c1780e5e
-- USC-NV-c1780e5e | Nev. Rev. Stat. § 369.330
def r_c1780e5e (g : CanonGlobal) : List Charge :=
  match input g "nvLiquorTax" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let malt := pos (intField o "maltGallons")
    let lowW := pos (intField o "lowWineGallons")
    let highW := pos (intField o "highWineGallons")
    let spirits := pos (intField o "spiritsGallons")
    [charge .excise s!"Nevada liquor excise tax" (malt + lowW + highW + spirits) id
       (fun _ => (malt * 16 + lowW * 70 + highW * 130 + spirits * 360) / 100)
       (level := .state) (statute := s!"NRS 369.330: $0.16 malt, $0.70/1.30/3.60 per gallon; {g.year}")]

-- snippet c2a5a15b
-- USC-CT-c2a5a15b | Conn. Gen. Stat. § 7-339r; Hartford FY26 & FY27 Levy Ordinances
def r_c2a5a15b (g : CanonGlobal) : List Charge :=
  match input g "ctHartfordSsd" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .propertyRecurrent s!"Connecticut Hartford special services district tax" (pos (intField o "assessedValue")) id
       (fun x =>
         if boolField o "columbiaSt" then (if g.year == 2025 then x * 307 / 100000 else x * 230 / 100000)
         else if boolField o "bid" then (if g.year == 2025 then x * 16648 / 10000000 else x * 17294 / 10000000)
         else if boolField o "parkville" then (if g.year == 2025 then x * 200 / 100000 else 0)
         else x * 350 / 100000)
       (level := .local) (statute := s!"Conn. Gen. Stat. § 7-339r; Hartford SSD Levy Ordinances; {g.year}")]

-- snippet c4570196
-- USC-CA-c4570196 | Cal. Const. Art. XIII A § 2.1(c); Cal. Rev. & Tax. Code § 63.2
def r_c4570196 (g : CanonGlobal) : List Charge :=
  match input g "caProp19ParentChild" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let mkt := pos (intField o "inheritedHomeValue")
    let base := pos (intField o "parentBaseValue")
    let taxable := if boolField o "childOccupies" then base + max (mkt - base - 1044586) 0 else mkt
    [charge .propertyRecurrent s!"California Prop 19 parent-child property tax" taxable id (fun x => bpOf x 100)
       (level := .local) (statute := s!"Cal. Const. Art. XIII A § 2.1(c); Cal. Rev. & Tax. Code § 63.2: 1% on Prop 19 taxable value; {g.year}")]

-- snippet c4b78aa2
-- USC-CT-c4b78aa2 | Conn. Gen. Stat. § 12-63(b)(7)(B); Hartford Mun. Code § 32-29
def r_c4b78aa2 (g : CanonGlobal) : List Charge :=
  match input g "ctOptionalMvProperty" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let msrp := pos (intField o "vehicleMsrp")
    let age := pos (intField o "vehicleAgeYears")
    let pct :=
      if age <= 1 then 90
      else if age <= 14 then 95 - 5 * age
      else 20
    let assessed :=
      if msrp == 0 then 0
      else if g.year <= 2025 || age <= 19 then max (bpOf msrp (pct * 100)) 500
      else min (bpOf msrp 1500) 500
    let rawMill := pos (intField o "localMillRateHundredths")
    let millHundredths := if rawMill == 0 then 3246 else min rawMill 3246
    [charge .propertyRecurrent s!"Connecticut optional motor vehicle property tax" assessed id
       (fun x => x * millHundredths / 100000)
       (level := .local) (statute := s!"Conn. Gen. Stat. § 12-63(b)(7)(B); Hartford Mun. Code § 32-29; {g.year}")]

-- snippet c62e0d7d
-- USC-ME-c62e0d7d | 36 M.R.S. § 4365
def r_c62e0d7d (g : CanonGlobal) : List Charge :=
  match input g "meCigaretteExcise" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Maine cigarette excise tax" (pos (intField o "cigarettePacks")) id
       (fun x => if g.year == 2025 then x * 2 else x * 350 / 100)
       (level := .state) (statute := s!"36 M.R.S. § 4365 (PL 2025 c. 388 Pt. E § 1); {g.year}")]

-- snippet c75b1509
-- USC-US-CITY-c75b1509 | NYC Admin. Code § 11-2102(a); N.Y. Tax Law § 1201(b)
def r_c75b1509 (g : CanonGlobal) : List Charge :=
  match input g "nycRpttResidential" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .transactions s!"New York City residential real property transfer tax" (pos (intField o "price")) id
       (fun x => if x <= 25000 then 0 else if x <= 500000 then x / 100 else x * 1425 / 100000)
       (level := .local) (statute := s!"NYC Admin. Code § 11-2102(a); N.Y. Tax Law § 1201(b); {g.year}")]

-- snippet c7ec450a
-- USC-CA-c7ec450a | Cal. Rev. & Tax. Code § 6480.1
def r_c7ec450a (g : CanonGlobal) : List Charge :=
  match input g "caFuelSalesPrepayment" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let mills := if boolField o "isDiesel" then (if g.year == 2025 then 385 else 425) else (if g.year == 2025 then 75 else 80)
    [charge .salesTax s!"California fuel sales tax prepayment" (pos (intField o "wholesaleGallons")) id (fun x => x * mills / 1000)
       (level := .state) (statute := s!"Cal. Rev. & Tax. Code § 6480.1: fuel sales tax prepayment per gallon; {g.year}")]

-- snippet c8568e0e
-- USC-IA-c8568e0e | Iowa Code § 423.2(1)(a)(1)-(5)
def r_c8568e0e (g : CanonGlobal) : List Charge :=
  match input g "iaSpecifiedServicesSales" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Iowa specified services and warranties sales tax" (pos (intField o "price")) id (fun x => bpOf x 600)
       (level := .state) (statute := s!"Iowa Code § 423.2(1)(a)(1)-(5): 6% sales tax; {g.year}")]

-- snippet cdc677aa
-- USC-VT-cdc677aa | 32 V.S.A. § 5836
def r_cdc677aa (g : CanonGlobal) : List Charge :=
  match input g "vtBankFranchise" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .cit s!"Vermont bank franchise tax" (pos (intField o "monthlyDeposits")) id (fun x => x * 1152 / 1000000)
       (level := .state) (statute := s!"32 V.S.A. § 5836; {g.year}")]

-- snippet d08c2418
-- USC-US-CNTY-d08c2418 | Wake County, NC FY 2026 Budget Ordinance; N.C. Gen. Stat. § 153A-149
def r_d08c2418 (g : CanonGlobal) : List Charge :=
  match input g "wakeCountyPropertyFy26" with
  | none => []
  | some o =>
    if g.year != 2025 then [] else
    [charge .propertyRecurrent s!"Wake County General Fund property tax" (pos (intField o "assessedValue")) id
       (fun x => x * 5171 / 1000000)
       (level := .local) (statute := s!"Wake County FY 2026 Budget Ordinance; N.C. Gen. Stat. § 153A-149; {g.year}")]

-- snippet d31e4953
-- USC-CT-d31e4953 | Conn. Gen. Stat. § 12-494(a)(2)
def r_d31e4953 (g : CanonGlobal) : List Charge :=
  match input g "ctMunicipalConveyance" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .transactions s!"Connecticut municipal real estate conveyance tax"
       (pos (if intField o "consideration" >= 2000 then intField o "consideration" else 0)) id (fun x => bpOf x 25)
       (level := .local) (statute := s!"Conn. Gen. Stat. § 12-494(a)(2): 0.25% municipal conveyance tax; {g.year}")]

-- snippet d5a80f16
-- USC-CT-d5a80f16 | Conn. Gen. Stat. § 12-504a(b)
def r_d5a80f16 (g : CanonGlobal) : List Charge :=
  match input g "ctOpenSpaceRecapture" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let yr := intField o "ownershipYear"
    let rateBp := if yr >= 1 && yr <= 10 then (11 - yr) * 100 else 0
    [charge .transactions s!"Connecticut open space land recapture conveyance tax"
       (pos (if rateBp > 0 then intField o "consideration" else 0)) id (fun x => bpOf x rateBp)
       (level := .state) (statute := s!"Conn. Gen. Stat. § 12-504a(b): 10-year declining recapture tax; {g.year}")]

-- snippet d7a7cf47
-- USC-US-CITY-d7a7cf47 | N.Y. Tax Law § 1210; NYC Admin. Code § 11-2002
def r_d7a7cf47 (g : CanonGlobal) : List Charge :=
  match input g "nycLocalSales" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"New York City local sales and use tax" (pos (intField o "amount")) id (fun x => bpOf x 450)
       (level := .local) (statute := s!"N.Y. Tax Law § 1210; NYC Admin. Code § 11-2002; {g.year}")]

-- snippet da97ea48
-- USC-DC-da97ea48 | D.C. Code § 47-2202(a); § 47-2002(a)(1)-(8)
def r_da97ea48 (g : CanonGlobal) : List Charge :=
  match input g "dcCompensatingUse" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"District of Columbia compensating use tax" (pos (intField o "amount")) id (fun x => bpOf x (if boolField o "parking" then 1800 else if boolField o "offPremAlcohol" then 1025 else if boolField o "lodging" then 1020 else if boolField o "meals" then 900 else 600))
       (level := .state) (statute := s!"D.C. Code §§ 47-2202(a), 47-2002(a); {g.year}")]

-- snippet db93460c
-- USC-US-CITY-db93460c | Chicago Mun. Code Ch. 4-156
def r_db93460c (g : CanonGlobal) : List Charge :=
  match input g "chicagoAmusement" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Chicago amusement tax" (pos (intField o "ticketPrice")) id (fun x => bpOf x 900)
       (level := .local) (statute := s!"Chicago Mun. Code Ch. 4-156; {g.year}")]

-- snippet e26da004
-- USC-CO-e26da004 | Colo. Rev. Stat. § 39-27-102
def r_e26da004 (g : CanonGlobal) : List Charge :=
  match input g "coMotorFuel" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Colorado gasoline excise tax" (pos (intField o "gasolineGallons")) id (fun x => x * 22 / 100)
       (level := .state) (statute := s!"Colo. Rev. Stat. § 39-27-102: $0.22/gal; {g.year}")]

-- snippet e4ce8ba6
-- USC-SC-e4ce8ba6 | S.C. Code §§ 12-36-2620 to 12-36-2646
def r_e4ce8ba6 (g : CanonGlobal) : List Charge :=
  match input g "scSeniorPersonalSales" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"South Carolina senior personal-use sales tax" (pos (intField o "taxableSales")) id
       (fun x => bpOf x (if intField o "age" >= 85 then 500 else 600))
       (level := .state) (statute := s!"S.C. Code §§ 12-36-2620 to 12-36-2646: 5% age 85+ personal-use sales tax; {g.year}")]

-- snippet e5306ad3
-- USC-US-CITY-e5306ad3 | Culver City Mun. Code § 3.08.400 (Measure RE)
def r_e5306ad3 (g : CanonGlobal) : List Charge :=
  match input g "culverCityRptt" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .transactions s!"Culver City real property transfer tax" (pos (intField o "price")) id
       (fun x =>
         if boolField o "nonprofitAffordable" then bpOf x 45
         else
           bpOf (min x 1500000) 45
           + bpOf (min (max (x - 1500000) 0) 1500000) 150
           + bpOf (min (max (x - 3000000) 0) 7000000) 300
           + bpOf (max (x - 10000000) 0) 400)
       (level := .local) (statute := s!"Culver City Mun. Code § 3.08.400(A)-(C); {g.year}")]

-- snippet e6f68742
-- USC-NV-e6f68742 | Nev. Rev. Stat. § 368A.200
def r_e6f68742 (g : CanonGlobal) : List Charge :=
  match input g "nvLiveEntertainment" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    if intField o "capacity" < 200 then [] else
    [charge .excise s!"Nevada live entertainment tax" (pos (intField o "admissionCharge")) id (fun x => bpOf x 900)
       (level := .state) (statute := s!"NRS 368A.200: 9% admission charge (200+ capacity); {g.year}")]

-- snippet e73b9bb4
-- USC-CA-e73b9bb4 | Cal. Pub. Res. Code § 42885
def r_e73b9bb4 (g : CanonGlobal) : List Charge :=
  match input g "caTireFee" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"California tire fee" (pos (intField o "newTiresPurchased")) id (fun x => x * 175 / 100)
       (level := .state) (statute := s!"Cal. Pub. Res. Code § 42885: $1.75 per new tire; {g.year}")]

-- snippet e889d009
-- USC-CA-e889d009 | Cal. Rev. & Tax. Code §§ 6203(c)(4), 6041, 7262
def r_e889d009 (g : CanonGlobal) : List Charge :=
  match input g "caRemoteSellerSales" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let sales := pos (intField o "caSales")
    if sales <= 500000 then [] else
    [charge .salesTax s!"California remote seller use tax" sales id (fun x => bpOf x 725)
       (level := .state) (statute := s!"Cal. Rev. & Tax. Code §§ 6203(c)(4), 6041, 7262: 7.25% above $500,000 CA sales; {g.year}")]

-- snippet e8dcb535
-- USC-KY-e8dcb535 | KRS 138.140; KRS 138.143
def r_e8dcb535 (g : CanonGlobal) : List Charge :=
  match input g "kyCigaretteExcise" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Kentucky cigarette excise tax" (pos (intField o "cigarettePacks")) id (fun x => x * 110 / 100)
       (level := .state) (statute := s!"KRS 138.140: $1.10 per 20-pack; {g.year}")]

-- snippet ee188a1f
-- USC-US-KY-ee188a1f | KRS 139.200(2)(c)1; 103 KAR 28:010
def r_ee188a1f (g : CanonGlobal) : List Charge :=
  match input g "kyAdmissions" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Kentucky admissions sales tax" (pos (intField o "admissions")) id
       (fun x => if boolField o "horseTrackKrs230" then 0 else bpOf x 600)
       (level := .state) (statute := s!"KRS 139.200(2)(c)1; 103 KAR 28:010; {g.year}")]

-- snippet ee5342ba
-- USC-CA-ee5342ba | Cal. Rev. & Tax. Code §§ 64(c), 64(d)
def r_ee5342ba (g : CanonGlobal) : List Charge :=
  match input g "caEntityChangeInControl" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let mkt := pos (intField o "realEstateValue")
    let base := pos (intField o "priorBaseValue")
    let taxable := if intField o "entityOwnershipAcquiredPct" > 50 then mkt else base
    [charge .propertyRecurrent s!"California entity reassessment property tax" taxable id (fun x => bpOf x 100)
       (level := .local) (statute := s!"Cal. Rev. & Tax. Code §§ 64(c), 64(d): 1% property tax after >50% control transfer; {g.year}")]

-- snippet f07aada5
-- USC-NV-f07aada5 | Nev. Rev. Stat. §§ 375.020, 375.070
def r_f07aada5 (g : CanonGlobal) : List Charge :=
  match input g "nvRealPropertyTransfer" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let val := pos (intField o "value")
    if val <= 100 then [] else
    let rateCents := if boolField o "isClark" then 255 else if boolField o "isWashoeOrChurchill" then 205 else 195
    [charge .transactions s!"Nevada real property transfer tax" val id (fun x => ((x + 499) / 500) * rateCents / 100)
       (level := .state) (statute := s!"NRS 375.020, 375.070: $1.95/$2.05/$2.55 per $500; {g.year}")]

-- snippet f1fb9893
-- USC-CT-f1fb9893 | Conn. Gen. Stat. § 12-219(a)
def r_f1fb9893 (g : CanonGlobal) : List Charge :=
  match input g "ctCorpCapitalTax" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let capBase := pos (intField o "capitalBase")
    let netInc := pos (intField o "netIncome")
    let capTax := min (bpOf capBase 21) 1000000
    let incTax := bpOf netInc 750
    [charge .cit s!"Connecticut corporation capital base tax" capBase id
       (fun _ => max (max capTax incTax) 250)
       (level := .state) (statute := s!"Conn. Gen. Stat. § 12-219(a): 2.1 mills/$1 capital base capped at $1,000,000, $250 minimum; {g.year}")]

-- snippet f23ca0c2
-- USC-CA-f23ca0c2 | Cal. Rev. & Tax. Code § 6377.1
def r_f23ca0c2 (g : CanonGlobal) : List Charge :=
  match input g "caQualifiedMfgEquip" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"California manufacturing equipment sales tax" (pos (intField o "qualifiedMfgEquipment")) id
       (fun x => (min x 200000000) * 33125 / 1000000 + bpOf (max (x - 200000000) 0) 725)
       (level := .state) (statute := s!"Cal. Rev. & Tax. Code § 6377.1: 3.3125% up to $200M (3.9375% exemption from 7.25%); {g.year}")]

-- snippet f4fd18e8
-- USC-MN-f4fd18e8 | Minn. Stat. § 297B.02
def r_f4fd18e8 (g : CanonGlobal) : List Charge :=
  match input g "mnMotorVehicleSales" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Minnesota motor vehicle sales tax" (pos (intField o "purchasePrice")) id
       (fun x => if boolField o "collectorVehicle" then 150 else if boolField o "olderPassengerAuto" then 10 else x * 6875 / 100000)
       (level := .state) (statute := s!"Minn. Stat. § 297B.02: 6.875% motor vehicle sales tax; {g.year}")]

-- snippet f53730a3
-- USC-VT-f53730a3 | 32 V.S.A. § 5832
def r_f53730a3 (g : CanonGlobal) : List Charge :=
  match input g "vtCorpIncome" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .cit s!"Vermont corporate income tax" (pos (intField o "netIncome")) id (fun x => max (bpOf (min x 10000) 600 + bpOf (min (max (x - 10000) 0) 15000) 700 + bpOf (max (x - 25000) 0) 850) (if boolField o "smallFarm" then 75 else if !(pos (intField o "grossReceipts" - 300000000) == 0) then 100000 else if !(pos (intField o "grossReceipts" - 5000000) == 0) then 6000 else if !(pos (intField o "grossReceipts" - 1000000) == 0) then 2000 else if !(pos (intField o "grossReceipts" - 499999) == 0) then 500 else 100))
       (level := .state) (statute := s!"32 V.S.A. § 5832; {g.year}")]

-- snippet f5c0a26b
-- USC-MN-f5c0a26b | Minn. Stat. § 297A.62 subd. 1, 1a
def r_f5c0a26b (g : CanonGlobal) : List Charge :=
  match input g "mnGeneralSales" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Minnesota general sales and use tax" (pos (intField o "taxablePurchases")) id (fun x => x * 6875 / 100000)
       (level := .state) (statute := s!"Minn. Stat. § 297A.62 subd. 1, 1a: 6.875%; {g.year}")]

-- snippet f5e50761
-- USC-CA-f5e50761 | Cal. Pub. Res. Code § 4629.5
def r_f5e50761 (g : CanonGlobal) : List Charge :=
  match input g "caLumberAssessment" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"California lumber products assessment" (pos (intField o "lumberPurchase")) id (fun x => bpOf x 100)
       (level := .state) (statute := s!"Cal. Pub. Res. Code § 4629.5: 1% on retail lumber purchases; {g.year}")]

-- snippet f8c94f40
-- USC-VT-f8c94f40 | 32 V.S.A. § 7402
def r_f8c94f40 (g : CanonGlobal) : List Charge :=
  match input g "vtEstate" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .estate s!"Vermont estate tax" (pos (intField o "taxableEstate")) id (fun x => bpOf (max (x - 5000000) 0) 1600)
       (level := .state) (statute := s!"32 V.S.A. §§ 7402, 7442a(b); {g.year}")]

-- snippet fd259c27
-- USC-ND-fd259c27 | N.D.C.C. Ch. 57-40.2
def r_fd259c27 (g : CanonGlobal) : List Charge :=
  match input g "ndUseTax" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"North Dakota state use tax" (pos (intField o "purchasePrice")) id (fun x => bpOf x (if boolField o "manufacturedHome" then 300 else 500))
       (level := .state) (statute := s!"N.D.C.C. § 57-40.2-02.1; {g.year}")]

-- snippet fd93f3cc
-- USC-CT-fd93f3cc | Conn. Gen. Stat. § 12-435
def r_fd93f3cc (g : CanonGlobal) : List Charge :=
  match input g "ctAlcoholExcise" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let beer := pos (intField o "beerGallons")
    let cider := pos (intField o "ciderGallons")
    let stillWine := pos (intField o "stillWineGallons")
    let sparklingWine := pos (intField o "sparklingWineGallons")
    let liquor := pos (intField o "liquorGallons")
    let coolers := pos (intField o "coolerGallons")
    let base := beer + cider + stillWine + sparklingWine + liquor + coolers
    [charge .excise s!"Connecticut alcoholic beverages excise tax" base id
       (fun _ => (beer * 20 + cider * 26 + stillWine * 79 + sparklingWine * 198 + liquor * 594 + coolers * 271) / 100)
       (level := .state) (statute := s!"Conn. Gen. Stat. § 12-435: beer $0.20/gal, cider $0.26/gal, still wine $0.79/gal, sparkling $1.98/gal, liquor $5.94/gal, coolers $2.71/gal; {g.year}")]

-- snippet ff1a39d9
-- USC-US-CITY-ff1a39d9 | Chicago Mun. Code Ch. 3-26, Ch. 3-43
def r_ff1a39d9 (g : CanonGlobal) : List Charge :=
  match input g "chicagoWaterTire" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Chicago bottled water tax" (pos (intField o "bottles")) id (fun x => x * 5 / 100)
       (level := .local) (statute := s!"Chicago Mun. Code Ch. 3-26; {g.year}"),
     charge .excise s!"Chicago tire fee" (pos (intField o "tires")) id (fun x => x)
       (level := .local) (statute := s!"Chicago Mun. Code Ch. 3-43; {g.year}")]

-- snippet ff2b6012
-- USC-NV-ff2b6012 | Nev. Rev. Stat. ch. 444A
def r_ff2b6012 (g : CanonGlobal) : List Charge :=
  match input g "nvTireSurcharge" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Nevada tire surcharge fee" (pos (intField o "tiresSold")) id (fun x => x)
       (level := .state) (statute := s!"NRS ch. 444A: $1.00 per new vehicle tire (12 in. or larger); {g.year}")]

-- snippet 14f21b32
-- USC-ND-14f21b32 | N.D.C.C. §§ 57-38.5-03, 57-38.6-03
def r_14f21b32 (g : CanonGlobal) : List Charge :=
  match input g "ndSeedAgCredits" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let taxBefore := pos (intField o "taxBeforeCredits")
    let seedCredit := min (bpOf (pos (intField o "seedCapitalInvestment")) 4500) 112500
    let agRemLifetime := pos (250000 - pos (intField o "priorAgLifetimeCredit"))
    let agCredit := min (min (bpOf (pos (intField o "agBusinessInvestment")) 3000) 50000) agRemLifetime
    [charge .cit s!"North Dakota corporate tax after seed and ag credits" taxBefore id
       (fun _ => pos (taxBefore - (seedCredit + agCredit)))
       (level := .state) (statute := s!"N.D.C.C. §§ 57-38.5-03, 57-38.6-03: 45% seed capital credit (max $112,500/yr) and 30% ag business investment credit (max $50,000/yr, $250,000 lifetime); {g.year}")]

-- snippet 15f69ea9
-- USC-ND-15f69ea9 | N.D.C.C. §§ 57-63-02, 57-63-03
def r_15f69ea9 (g : CanonGlobal) : List Charge :=
  match input g "ndIcfIidProviderAssessment" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let beds := pos (intField o "licensedBeds")
    let aggRev := pos (intField o "aggregateGrossRevenues")
    let totalBeds := pos (intField o "totalStateLicensedBeds")
    let reqRate := pos (intField o "annualPerBedAssessment")
    let capPerBed := if totalBeds > 0 then bpOf aggRev 150 / totalBeds else reqRate
    let ratePerBed := min reqRate capPerBed
    [charge .excise s!"North Dakota ICF-IID provider assessment" beds id
       (fun x => x * ratePerBed)
       (level := .state) (statute := s!"N.D.C.C. §§ 57-63-02, 57-63-03: ICF-IID per-bed assessment capped at 1.5% of aggregate gross revenues / total licensed beds; {g.year}")]

-- snippet 17b458f7
-- USC-NV-17b458f7 | NRS 362.100(1)(a), 362.140
def r_17b458f7 (g : CanonGlobal) : List Charge :=
  match input g "nvNetProceedsMinerals" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let net := pos (intField o "netProceeds")
    let gross := pos (intField o "grossProceeds")
    let localBp := pos (intField o "localRateBp")
    let tierBp : Int :=
      if gross == 0 then 500
      else if net * 100 < gross * 10 then 200
      else if net * 100 < gross * 18 then 250
      else if net * 100 < gross * 26 then 300
      else if net * 100 < gross * 34 then 350
      else if net * 100 < gross * 42 then 400
      else if net * 100 < gross * 50 then 450
      else 500
    let rateBp : Int :=
      if boolField o "isGeothermal" then localBp
      else if boolField o "isRoyalty" then 500
      else if net > 4000000 then 500
      else max tierBp localBp
    [charge .excise s!"Nevada net proceeds of minerals tax" net id (fun x => bpOf x rateBp)
       (level := .state) (statute := s!"NRS 362.100(1)(a), 362.140: 2%-5% tiered by net/gross ratio, flat 5% over $4M or royalties; {g.year}")]

-- snippet 1aa2ff9d
-- USC-AL-1aa2ff9d | Ala. Code §§ 40-14A-21 to 40-14A-29
def r_1aa2ff9d (g : CanonGlobal) : List Charge :=
  match input g "alBusinessPrivilege" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let nw := pos (intField o "alNetWorth")
    let inc := intField o "alFederalTaxableIncome"
    let ratePer100k :=
      if inc < 1 then 25
      else if inc < 200000 then 100
      else if inc < 500000 then 125
      else if inc < 2500000 then 150
      else 175
    let capAmt :=
      if boolField o "isFinancialOrInsurer" then 3000000
      else if boolField o "isElectingFlle" then 500
      else 15000
    let capped := min (nw * ratePer100k / 100000) capAmt
    let bpt := if capped <= 100 then 0 else capped
    [charge .cit s!"Alabama business privilege tax" nw id
       (fun _ => bpt)
       (level := .state) (statute := s!"Ala. Code §§ 40-14A-21 to 40-14A-29: $0.25-$1.75 per $1,000 AL net worth, exempt <= $100, cap $15,000 ($3M fin/$500 FLLE); {g.year}")]

-- snippet 1dcb6066
-- USC-ID-1dcb6066 | Idaho Code §§ 63-3623B, 63-3613
def r_1dcb6066 (g : CanonGlobal) : List Charge :=
  match input g "idAmusementVending" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let devices := pos (intField o "amusementDevices")
    let midCost := pos (intField o "vendingMidCost")
    let highSales := pos (intField o "vendingHighSales")
    let due := devices * 35 + midCost * 702 / 10000 + bpOf highSales 600
    [charge .salesTax s!"Idaho amusement device and vending machine tax" (devices + midCost + highSales) id
       (fun _ => due)
       (level := .state) (statute := s!"Idaho Code §§ 63-3623B, 63-3613: $35/amusement device; vending 6% on 117% cost ($0.12-$1.00) or 6% retail (>=$1.01); {g.year}")]

-- snippet 1f7583db
-- USC-MT-1f7583db | Mont. Code Ann. §§ 15-35-103, 15-36-304, 15-37-103
def r_1f7583db (g : CanonGlobal) : List Charge :=
  match input g "mtSeveranceTax" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let coalTons := pos (intField o "coalTons")
    let coalVal := pos (intField o "coalContractValue")
    let coalMethod := pos (intField o "coalMethod")
    let highBtu := boolField o "coalHighBtu"
    let coalBp :=
      if coalMethod == 0 then (if highBtu then 1500 else 1000)
      else if coalMethod == 1 then (if highBtu then 500 else 375)
      else (if highBtu then 400 else 300)
    let coalTax :=
      if coalTons <= 50000 then 0
      else bpOf (coalVal * (coalTons - 20000) / coalTons) coalBp
    let ogVal := pos (intField o "oilGasGrossValue")
    let ogBp :=
      if boolField o "isNonworkingInterest" then 1480
      else if boolField o "isFirstPeriod" then 50
      else if boolField o "isPre1999" then
        if boolField o "isGas" then (if boolField o "isStripper" then 1100 else 1480)
        else (if boolField o "isStripper" then 500 else 1250)
      else 900
    let metalVal := pos (intField o "metalGrossValue")
    let metalTax := bpOf (pos (metalVal - 250000)) 181
    let due := coalTax + bpOf ogVal ogBp + metalTax
    [charge .excise s!"Montana coal, oil/gas, and mineral severance tax" (coalVal + ogVal + metalVal) id
       (fun _ => due)
       (level := .state) (statute := s!"Mont. Code Ann. §§ 15-35-103, 15-36-304, 15-37-103: coal severance, oil/gas production, 1.81% metalliferous mines over $250k; {g.year}")]

-- snippet 22477714
-- USC-VT-22477714 | 32 V.S.A. Ch. 131; 32 V.S.A. Ch. 135
def r_22477714 (g : CanonGlobal) : List Charge :=
  match input g "vtMontpelierPropertyTax" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let rate := if boolField o "homestead" then 12385 else 13437
    [charge .propertyRecurrent s!"Vermont Montpelier education property tax" (pos (intField o "assessedValue")) id (fun x => x * rate / 1000000)
       (level := .local) (statute := s!"32 V.S.A. Ch. 131; 32 V.S.A. Ch. 135: FY2027 Montpelier education property tax (1.2385% homestead, 1.3437% nonhomestead); {g.year}")]

-- snippet 2673538d
-- USC-MP-2673538d | 4 CMC §§ 1823, 1301
def r_2673538d (g : CanonGlobal) : List Charge :=
  match input g "mpRealEstateTransferWithholding" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .transactions s!"Northern Mariana Islands real estate transfer withholding" (pos (intField o "salePrice")) id
       (fun x =>
         if x <= 5000 then 0
         else if x <= 50000 then bpOf x 150
         else if x <= 100000 then bpOf x 200
         else if x <= 250000 then bpOf x 250
         else if x <= 500000 then bpOf x 300
         else if x <= 750000 then bpOf x 400
         else bpOf x 500)
       (level := .state) (statute := s!"4 CMC §§ 1823, 1301: real estate transfer withholding; {g.year}")]

-- snippet 26d52e23
-- USC-NY-26d52e23 | N.Y.C. Admin. Code tit. 11 ch. 21
def r_26d52e23 (g : CanonGlobal) : List Charge :=
  match input g "nycRptt" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let price := pos (intField o "consideration")
    let isRes := boolField o "isResidential1To3"
    let due :=
      if boolField o "isExempt" || price <= 25000 then 0
      else if isRes then
        if price <= 500000 then bpOf price 100 else price * 1425 / 100000
      else
        if price <= 500000 then price * 1425 / 100000 else price * 2625 / 100000
    [charge .transactions s!"NYC real property transfer tax" price id
       (fun _ => due)
       (level := .local) (statute := s!"N.Y.C. Admin. Code tit. 11 ch. 21: 1%/1.425% residential 1-3 family, 1.425%/2.625% other over $25,000; {g.year}")]

-- snippet 37cf9104
-- USC-VI-37cf9104 | 33 V.I.C. Ch. 16, § 581; 13 V.I.C. Ch. 5, § 531 (Act No. 8027)
def r_37cf9104 (g : CanonGlobal) : List Charge :=
  match input g "viCorporateSurchargeFranchise" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let corpTax := pos (intField o "corporateIncomeTax")
    let capStock := pos (intField o "capitalStock")
    let surcharge := bpOf corpTax 1000
    let franchiseFee : Int :=
      if boolField o "isExemptCompany" then 1000
      else if boolField o "isVifsc" then 500
      else if boolField o "isLlc" then 300
      else if boolField o "isPartnership" then 150
      else if boolField o "isNonprofit" then 25
      else if capStock > 0 then 300
      else 0
    let base := if corpTax > 0 then corpTax else capStock
    [charge .cit s!"U.S. Virgin Islands corporate surcharge and franchise tax" base id
       (fun _ => surcharge + franchiseFee)
       (level := .state) (statute := s!"33 V.I.C. § 581 (10% corporate income tax surcharge); 13 V.I.C. § 531 (min $300 franchise tax <= $250k capital stock, $500 VIFSC, $1,000 exempt co, $300 LLC, $150 LP/LLP, $25 nonprofit); {g.year}")]

-- snippet 39dfed04
-- USC-MT-39dfed04 | Mont. Code Ann. § 61-3-321(2)(a)-(b)
def r_39dfed04 (g : CanonGlobal) : List Charge :=
  match input g "mtLightVehicleReg" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let age := pos (intField o "vehicleAgeYears")
    let msrp := pos (intField o "msrp")
    let baseFee := if age <= 4 then 217 else if age <= 10 then 87 else 28
    let lux := if msrp > 150000 && age <= 10 then 825 else 0
    let due := if boolField o "isPermanent" then 0 else baseFee + lux
    [charge .other s!"Montana light vehicle registration fee" age id
       (fun _ => due)
       (level := .state) (statute := s!"Mont. Code Ann. § 61-3-321(2)(a)-(b): $217 (<=4 yrs), $87 (5-10 yrs), $28 (>=11 yrs) + $825 luxury surcharge (MSRP >$150k, <=10 yrs); {g.year}")]

-- snippet 49376a89
-- USC-SD-49376a89 | SDCL ch. 10-45D
def r_49376a89 (g : CanonGlobal) : List Charge :=
  match input g "sdTourismTax" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let m := intField o "month"
    let seasonal := boolField o "isVisitorIntensive"
    let active := !seasonal || (m >= 6 && m <= 9)
    [charge .excise s!"South Dakota tourism tax" (pos (intField o "grossReceipts")) id
       (fun x => if active then bpOf x 150 else 0)
       (level := .state) (statute := s!"SDCL ch. 10-45D: 1.5% tourism tax; {g.year}")]

-- snippet 493e59c0
-- USC-VI-493e59c0 | 33 V.I.C. Ch. 3 (Gross Receipts Tax; no retail sales tax)
def r_493e59c0 (g : CanonGlobal) : List Charge :=
  match input g "viGrossReceipts" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    if boolField o "isExempt" then [] else
    let annual := pos (intField o "annualGrossReceipts")
    let monthly := pos (intField o "monthlyGrossReceipts")
    let base :=
      if annual >= 225000 then (if monthly > 0 then monthly else annual)
      else if monthly > 0 then pos (monthly - 9000)
      else pos (annual - 108000)
    [charge .salesTax s!"U.S. Virgin Islands gross receipts tax" base id (fun x => bpOf x 500)
       (level := .state) (statute := s!"33 V.I.C. Ch. 3: 5% gross receipts tax ($9,000/month exemption if annual gross receipts < $225,000; no retail sales tax); {g.year}")]

-- snippet 4bbb59c3
-- USC-CO-4bbb59c3 | Colo. Rev. Stat. § 7-90-501
def r_4bbb59c3 (g : CanonGlobal) : List Charge :=
  match input g "coPeriodicReportFee" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let entities := pos (intField o "entities")
    let perEntity := if boolField o "isLate" then 75 else 25
    [charge .other s!"Colorado Secretary of State periodic report fee" entities id
       (fun x => x * perEntity)
       (level := .state) (statute := s!"Colo. Rev. Stat. § 7-90-501: $25 annual periodic report fee (+ $50 late filing penalty); {g.year}")]

-- snippet 50ddd2f4
-- USC-ND-50ddd2f4 | N.D.C.C. § 57-60-02
def r_50ddd2f4 (g : CanonGlobal) : List Charge :=
  match input g "ndCoalConversion" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let genGr := pos (intField o "generalGrossReceipts")
    let capKw := pos (intField o "installedCapacityKw")
    let hrs := pos (intField o "operatingHours")
    let kwh := pos (intField o "kwhProducedForSale")
    let gasGr := pos (intField o "gasGrossReceipts")
    let sngMcf := pos (intField o "sngThousandCuFt")
    let elecTax := capKw * hrs * 39 / 100000 + kwh * 25 / 100000
    let gasTax := max (bpOf gasGr 200) (sngMcf * 135 / 1000)
    let due := bpOf genGr 200 + elecTax + gasTax
    [charge .excise s!"North Dakota coal conversion privilege tax" (genGr + kwh + gasGr) id
       (fun _ => due)
       (level := .state) (statute := s!"N.D.C.C. § 57-60-02: coal conversion facilities privilege tax; {g.year}")]

-- snippet 51c7d53d
-- USC-MP-51c7d53d | 4 CMC § 1701; 26 U.S.C. § 11(b)
def r_51c7d53d (g : CanonGlobal) : List Charge :=
  match input g "mpCorporateNmtit" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let inc := pos (intField o "corporateIncome")
    let cred := pos (intField o "bgrtCredit")
    [charge .cit s!"Northern Mariana Islands corporate NMTIT" inc id (fun x => max (bpOf x 2100 - cred) 0)
       (level := .state) (statute := s!"4 CMC § 1701; 26 U.S.C. § 11(b): 21% corporate NMTIT; {g.year}")]

-- snippet 55f91eac
-- USC-ND-55f91eac | N.D.C.C. §§ 57-61-01, 57-61-01.5
def r_55f91eac (g : CanonGlobal) : List Charge :=
  match input g "ndCoalSeverance" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"North Dakota coal severance tax" (pos (intField o "coalTons")) id
       (fun x => x * 395 / 1000)
       (level := .state) (statute := s!"N.D.C.C. §§ 57-61-01, 57-61-01.5: $0.375/ton severance + $0.02/ton lignite research tax; {g.year}")]

-- snippet 5d8d2d6b
-- USC-KY-5d8d2d6b | KRS 136.604; KRS 136.616
def r_5d8d2d6b (g : CanonGlobal) : List Charge :=
  match input g "kyTelecomVideoTax" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let mvpsRetail := pos (intField o "mvpsRetail")
    let mvpsGr := pos (intField o "mvpsGrossRev")
    let commGr := pos (intField o "commGrossRev")
    let due := bpOf mvpsRetail 300 + bpOf mvpsGr 240 + bpOf commGr 130
    [charge .excise s!"Kentucky communications and multichannel video tax" (mvpsRetail + mvpsGr + commGr) id
       (fun _ => due)
       (level := .state) (statute := s!"KRS 136.604; KRS 136.616: 3% MVPS retail excise, 2.4% MVPS gross revenues, 1.3% communications gross revenues; {g.year}")]

-- snippet 694d0f90
-- USC-AL-694d0f90 | Ala. Code § 40-8-1(a)
def r_694d0f90 (g : CanonGlobal) : List Charge :=
  match input g "alClassIUtilityProperty" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let assessed := bpOf (pos (intField o "marketValue")) 3000
    let millHundredths := pos (intField o "millRateHundredths")
    [charge .propertyRecurrent s!"Alabama Class I utility property tax" assessed id
       (fun x => x * millHundredths / 100000)
       (level := .state) (statute := s!"Ala. Code § 40-8-1(a): Class I utility property assessed at 30% of market value; {g.year}")]

-- snippet 6ad846f6
-- USC-MT-6ad846f6 | Mont. Code Ann. §§ 15-64-102, 15-53-130, 16-1-401, 16-11-111
def r_6ad846f6 (g : CanonGlobal) : List Charge :=
  match input g "mtExciseBundle" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let medMj := pos (intField o "medicalMarijuanaSales")
    let adultMj := pos (intField o "adultUseMarijuanaSales")
    let telecom := pos (intField o "retailTelecomSales")
    let liq := pos (intField o "liquorRetailSales")
    let pg := pos (intField o "priorYearProofGallons")
    let liqBp :=
      if pg < 20000 then 300
      else if pg <= 50000 then 800
      else if pg <= 200000 then 1380
      else 1600
    let cigPacks := pos (intField o "cigarettePacks")
    let otp := pos (intField o "otpWholesale")
    let premWh := pos (intField o "premiumCigarWholesale")
    let premCnt := pos (intField o "premiumCigars")
    let snuffOz := pos (intField o "moistSnuffOz")
    let premTax := min (bpOf premWh 5000) (premCnt * 35 / 100)
    let due := bpOf medMj 400 + bpOf adultMj 2000 + bpOf telecom 375 + bpOf liq liqBp + cigPacks * 170 / 100 + bpOf otp 5000 + premTax + snuffOz * 85 / 100
    [charge .excise s!"Montana cannabis, telecom, liquor, and tobacco excise tax" (medMj + adultMj + telecom + liq + cigPacks + otp + premWh + snuffOz) id
       (fun _ => due)
       (level := .state) (statute := s!"Mont. Code Ann. §§ 15-64-102, 15-53-130, 16-1-401, 16-11-111: 4%/20% marijuana, 3.75% telecom, 3%-16% liquor, $1.70/pack cigarettes; {g.year}")]

-- snippet 6b7ebed5
-- USC-MP-6b7ebed5 | 4 CMC § 1402(a)(12)-(13); 9 CMC § 2104(a)
def r_6b7ebed5 (g : CanonGlobal) : List Charge :=
  match input g "mpVehicleTax" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let val := pos (intField o "vehicleValue")
    let excise : Int := if val <= 30000 then bpOf val 500 else bpOf val 575
    let gvw := pos (intField o "gvwLbs")
    let regFee : Int :=
      if boolField o "isBicycle" then 3
      else if boolField o "isSmallMotorcycle" then 20
      else if boolField o "isLargeMotorcycle" then 30
      else if boolField o "isPassengerAuto" || boolField o "isLowBoy" then 60
      else if boolField o "isHeavyVehicle" then
        if gvw < 3000 then 60
        else if gvw < 5000 then 110
        else if gvw < 7500 then 220
        else 420
      else if boolField o "isOtherVehicle" then 110
      else 0
    [charge .excise s!"Northern Mariana Islands vehicle excise and registration fee" val id (fun _ => excise + regFee)
       (level := .state) (statute := s!"4 CMC § 1402(a)(12)-(13); 9 CMC § 2104(a); {g.year}")]

-- snippet 717cbb35
-- USC-ND-717cbb35 | N.D.C.C. §§ 40-57.3-01, 40-57.3-01.1
def r_717cbb35 (g : CanonGlobal) : List Charge :=
  match input g "ndCityLodgingRestaurant" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let lodging := pos (intField o "lodgingReceipts")
    let stayDays := pos (intField o "stayDays")
    let lodgingBp := min (pos (intField o "lodgingRateBp")) 300
    let restaurant := pos (intField o "restaurantReceipts")
    let restaurantBp := min (pos (intField o "restaurantRateBp")) 100
    let lodgingTax := if stayDays < 30 then bpOf lodging lodgingBp else 0
    let restaurantTax := bpOf restaurant restaurantBp
    [charge .salesTax s!"North Dakota city lodging and restaurant tax" (lodging + restaurant) id
       (fun _ => lodgingTax + restaurantTax)
       (level := .local) (statute := s!"N.D.C.C. §§ 40-57.3-01, 40-57.3-01.1: up to 3% city lodging tax (<30 days) and up to 1% restaurant tax; {g.year}")]

-- snippet 7562f461
-- USC-ND-7562f461 | N.D.C.C. § 57-38.4-02
def r_7562f461 (g : CanonGlobal) : List Charge :=
  match input g "ndWatersEdgeSurtax" with
  | none => []
  | some o =>
    if !yearOk g || !boolField o "watersEdgeElection" then [] else
    let base := pos (intField o "ndTaxableIncome") + bpOf (pos (intField o "foreignDividends") + pos (intField o "eightyTwentyIncome")) 3000
    [charge .cit s!"North Dakota water's-edge surtax" base id
       (fun x => bpOf x 350)
       (level := .state) (statute := s!"N.D.C.C. § 57-38.4-02: 3.5% water's-edge election surtax with 30% foreign dividends and 80/20 income inclusion; {g.year}")]

-- snippet 75df06b4
-- USC-NY-75df06b4 | N.Y. Tax Law art. 20-C
def r_75df06b4 (g : CanonGlobal) : List Charge :=
  match input g "nyAdultUseCannabis" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let wholesale := pos (intField o "wholesaleTransfer")
    let direct := pos (intField o "directRetailSales")
    let retail := pos (intField o "retailSales")
    let due := bpOf wholesale 900 + bpOf (bpOf direct 7500) 900 + bpOf direct 1300 + bpOf retail 1300
    [charge .excise s!"New York adult-use cannabis excise tax" (wholesale + direct + retail) id
       (fun _ => due)
       (level := .state) (statute := s!"N.Y. Tax Law art. 20-C: 9% distributor tax (9% on 75% for direct retail) + 13% retail tax; {g.year}")]

-- snippet 805e72ba
-- USC-ND-805e72ba | N.D.C.C. § 57-65-02
def r_805e72ba (g : CanonGlobal) : List Charge :=
  match input g "ndPotashProduction" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let salesPrice := pos (intField o "contractSalesPrice")
    let base := if salesPrice > 0 then salesPrice else pos (intField o "potashTons") * pos (intField o "ppiPricePerTon")
    [charge .excise s!"North Dakota potash production tax" base id
       (fun x => bpOf x 200)
       (level := .state) (statute := s!"N.D.C.C. § 57-65-02: 2% potash production tax; {g.year}")]

-- snippet 86bb9f0c
-- USC-ID-86bb9f0c | Idaho Code § 31-4813
def r_86bb9f0c (g : CanonGlobal) : List Charge :=
  match input g "idPrepaidWirelessE911" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let price := pos (intField o "retailPrice")
    let due := if boolField o "isDeMinimisExempt" then 0 else bpOf price 250
    [charge .salesTax s!"Idaho prepaid wireless E911 fee" price id
       (fun _ => due)
       (level := .state) (statute := s!"Idaho Code § 31-4813: 2.5% E911 prepaid wireless fee; {g.year}")]

-- snippet 87e61ca7
-- USC-VT-87e61ca7 | 8 V.S.A. § 6014; 32 V.S.A. Ch. 211
def r_87e61ca7 (g : CanonGlobal) : List Charge :=
  match input g "vtCaptiveInsurancePremium" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let d := pos (intField o "directPremiums")
    let r := pos (intField o "assumedReinsurancePremiums")
    let dTax :=
      (min d 20000000) * 380 / 100000 +
      (min (pos (d - 20000000)) 20000000) * 285 / 100000 +
      (min (pos (d - 40000000)) 20000000) * 190 / 100000 +
      (pos (d - 60000000)) * 72 / 100000
    let rTax :=
      (min r 20000000) * 214 / 100000 +
      (min (pos (r - 20000000)) 20000000) * 143 / 100000 +
      (min (pos (r - 40000000)) 20000000) * 48 / 100000 +
      (pos (r - 60000000)) * 24 / 100000
    let due := min (max (dTax + rTax) 7500) 200000
    [charge .excise s!"Vermont captive insurance premium tax" (d + r) id (fun _ => due)
       (level := .state) (statute := s!"8 V.S.A. § 6014; 32 V.S.A. Ch. 211: tiered captive direct/reinsurance premium tax ($7,500 min, $200,000 max); {g.year}")]

-- snippet 8a1c42f5
-- USC-VI-8a1c42f5 | 33 V.I.C. Ch. 3 (Highway User's Tax); 20 V.I.C. (BMV Fees)
def r_8a1c42f5 (g : CanonGlobal) : List Charge :=
  match input g "viVehicleHighwayTax" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let weight := pos (intField o "vehicleWeight")
    let highwayTax : Int :=
      if boolField o "isExempt" || weight == 0 then 0
      else max 25 (weight * 16 / 100)
    let titleFee : Int := if boolField o "includeTitle" && !boolField o "isSeniorOriginalTitle" then 54 else 0
    let plateFee : Int := if boolField o "personalizedPlates" then 49 else 0
    let cancelFee : Int := if boolField o "registrationCancellation" then 12 else 0
    let permitFee : Int := if boolField o "movingPermit" then 20 else 0
    [charge .other s!"U.S. Virgin Islands highway user tax and BMV fees" weight id
       (fun _ => highwayTax + titleFee + plateFee + cancelFee + permitFee)
       (level := .state) (statute := s!"33 V.I.C. Ch. 3 ($0.16/lb unladen weight, $25 min); 20 V.I.C. ($54 title, $49 personalized plates, $12 cancel, $20 moving permit); {g.year}")]

-- snippet 95e9382d
-- USC-US-CITY-95e9382d | Phila. Code § 19-1403
def r_95e9382d (g : CanonGlobal) : List Charge :=
  match input g "philaRealtyTransfer" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let c := pos (intField o "consideration")
    let base := if c > 0 then c else pos (intField o "computedValue")
    [charge .transactions s!"Philadelphia realty transfer tax" base id (fun x => x * 3578 / 100000)
       (level := .local) (statute := s!"Phila. Code § 19-1403: 3.578% Philadelphia City realty transfer tax on consideration or computed value; {g.year}")]

-- snippet 9bf150f7
-- USC-KY-9bf150f7 | KRS 142.010
def r_9bf150f7 (g : CanonGlobal) : List Charge :=
  match input g "kyLegalProcessRecording" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let marriages := pos (intField o "marriageLicenses")
    let instruments := pos (intField o "recordedInstruments")
    [charge .transactions s!"Kentucky legal process and recording tax" (marriages + instruments) id
       (fun _ => marriages * 450 / 100 + instruments * 4)
       (level := .state) (statute := s!"KRS 142.010: $4.50 per marriage license, $4.00 per recorded deed/mortgage/lien/POA/will; {g.year}")]

-- snippet 9c14b3af
-- USC-NV-9c14b3af | NRS 363C
def r_9c14b3af (g : CanonGlobal) : List Charge :=
  match input g "nvCommerceTax" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let gross := pos (intField o "grossRevenue")
    let ded := pos (intField o "deductions")
    let taxable := max (gross - 4000000 - ded) 0
    let naics := intField o "naicsCode"
    let ratePer100k : Int :=
      if naics == 11 then 63
      else if naics == 21 then 51
      else if naics == 22 || naics == 517 then 136
      else if naics == 23 then 83
      else if naics == 31 || naics == 32 || naics == 33 then 91
      else if naics == 42 then 101
      else if naics == 44 || naics == 45 then 111
      else if naics == 481 then 58
      else if naics == 484 then 202
      else if naics == 482 then 331
      else if naics == 483 || naics == 485 || naics == 486 || naics == 487 || naics == 488 || naics == 491 || naics == 492 then 129
      else if naics == 493 then 128
      else if naics == 512 || naics == 513 || naics == 516 || naics == 518 then 253
      else if naics == 52 then 111
      else if naics == 53 then 250
      else if naics == 54 then 181
      else if naics == 55 then 137
      else if naics == 561 then 154
      else if naics == 562 then 261
      else if naics == 61 then 281
      else if naics == 62 then 190
      else if naics == 71 then 240
      else if naics == 721 then 200
      else if naics == 722 then 194
      else if naics == 81 then 142
      else 128
    [charge .cit s!"Nevada commerce tax" taxable id (fun x => x * ratePer100k / 100000)
       (level := .state) (statute := s!"NRS 363C: gross revenue over $4,000,000 by NAICS category; {g.year}")]

-- snippet a070afdf
-- USC-ID-a070afdf | Idaho Code §§ 49-402, 49-457
def r_a070afdf (g : CanonGlobal) : List Charge :=
  match input g "idVehicleEvFee" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let ev := pos (intField o "electricVehicles")
    let phev := pos (intField o "pluginHybridVehicles")
    let moto := pos (intField o "motorcycles")
    let bus := pos (intField o "schoolBuses")
    let total := ev * 140 + phev * 75 + moto * 19 + bus * 24
    [charge .other s!"Idaho electric vehicle and registration fee" total id id
       (level := .state) (statute := s!"Idaho Code §§ 49-402, 49-457: EV $140, PHEV $75, motorcycle $19, school bus $24; {g.year}")]

-- snippet a39f275e
-- USC-VT-a39f275e | 32 V.S.A. Ch. 225
def r_a39f275e (g : CanonGlobal) : List Charge :=
  match input g "vtMealsRooms" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let meals := pos (intField o "meals")
    let lodging := pos (intField o "lodging")
    let strAmt := pos (intField o "shortTermRental")
    let alcohol := pos (intField o "alcohol")
    let base := meals + lodging + strAmt + alcohol
    let stateTax : Int := bpOf meals 900 + bpOf lodging 900 + bpOf strAmt 1200 + bpOf alcohol 1000
    let stateCharge : List Charge := [
      charge .excise s!"Vermont meals and rooms tax" base id (fun _ => stateTax)
        (level := .state) (statute := s!"32 V.S.A. Ch. 225: 9% meals/lodging, +3% short-term rental surcharge, 10% alcohol; {g.year}")
    ]
    if boolField o "localOption" then
      stateCharge ++ [
        charge .excise s!"Vermont local option meals and rooms tax" base id (fun x => bpOf x 100)
          (level := .local) (statute := s!"32 V.S.A. Ch. 225: 1% municipal local option tax; {g.year}")
      ]
    else stateCharge

-- snippet a6b5cb8a
-- USC-KY-a6b5cb8a | KRS 136.330, 136.340, 136.350, 136.392; KRS 142.303
def r_a6b5cb8a (g : CanonGlobal) : List Charge :=
  match input g "kyInsuranceHealthcareTax" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let life := pos (intField o "lifePremiums")
    let nonLife := pos (intField o "nonLifePremiums")
    let surcharge := pos (intField o "surchargePremiums")
    let hosp := pos (intField o "hospitalGrossRev")
    let due := bpOf life 150 + bpOf nonLife 200 + bpOf surcharge 180 + bpOf hosp 250
    [charge .excise s!"Kentucky insurance premiums and hospital provider tax" (life + nonLife + surcharge + hosp) id
       (fun _ => due)
       (level := .state) (statute := s!"KRS 136.330-392; KRS 142.303: 1.5% life, 2% non-life, 1.8% surcharge, 2.5% hospital provider tax; {g.year}")]

-- snippet b4f6debd
-- USC-DC-b4f6debd | D.C. Code § 50-1501.03(b)
def r_b4f6debd (g : CanonGlobal) : List Charge :=
  match input g "dcVehicleRegistration" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let w := pos (intField o "weightLbs")
    let isEv := boolField o "isElectric"
    let isNewEv := boolField o "isNewEvFirstTwoYears"
    let hasDis := boolField o "hasDisabilityTag"
    let isComm := boolField o "isCommercial"
    let isTrl := boolField o "isTrailer"
    let fee : Int :=
      if isTrl then
        if w <= 3499 then 85
        else if w <= 4999 then 175
        else if w <= 5999 then 275
        else if w <= 6999 then 400
        else if w <= 7999 then 650
        else 750 + (max (w - 8000) 0 / 1000) * 75
      else if isComm then
        let aw := if isEv then max (w - 1000) 0 else w
        if aw <= 3499 then 115
        else if aw <= 4999 then 225
        else if aw <= 5999 then 325
        else if aw <= 6999 then 450
        else if aw <= 7999 then 700
        else 800 + (max (aw - 8000) 0 / 1000) * 100
      else
        if isNewEv && w < 5000 then 40
        else if hasDis && w >= 3500 then 70
        else
          let aw := if isEv && w < 5000 then max (w - 1000) 0 else w
          if aw <= 3499 then 70
          else if aw <= 4999 then 175
          else if aw <= 5999 then 300
          else 550 + (max (aw - 10000) 0 / 1000) * 75
    [charge .other s!"District of Columbia motor vehicle registration fee" w id (fun _ => fee)
       (level := .state) (statute := s!"D.C. Code § 50-1501.03(b); {g.year}")]

-- snippet c295c80b
-- USC-CO-c295c80b | Colo. Const. art. XX, § 6; Colo. Rev. Stat. § 29-2-102
def r_c295c80b (g : CanonGlobal) : List Charge :=
  match input g "coDenverHomeRuleSales" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let gen := pos (intField o "generalSales")
    let food := pos (intField o "preparedFood")
    let mj := pos (intField o "retailMarijuana")
    let car := pos (intField o "shortTermCarRental")
    let lodg := pos (intField o "lodging")
    let tid := pos (intField o "tidLodging")
    let due := bpOf gen 515 + bpOf food 400 + bpOf mj 1065 + bpOf car 725 + bpOf lodg 1075 + bpOf tid 1175
    [charge .salesTax s!"Denver home-rule local sales tax" (gen + food + mj + car + lodg + tid) id
       (fun _ => due)
       (level := .local) (statute := s!"Colo. Const. art. XX, § 6; Colo. Rev. Stat. § 29-2-102: Denver 5.15% general, 4% food, 10.65% marijuana, 7.25% car rental, 10.75%/11.75% lodging; {g.year}")]

-- snippet c7d45c8f
-- USC-KY-c7d45c8f | KRS 143.020; KRS 143A.020
def r_c7d45c8f (g : CanonGlobal) : List Charge :=
  match input g "kySeveranceTax" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let coalVal := pos (intField o "coalGrossValue")
    let coalTons := pos (intField o "coalTons")
    let otherVal := pos (intField o "otherGrossValue")
    let coalTax := max (bpOf coalVal 450) (coalTons * 50 / 100)
    let due := coalTax + bpOf otherVal 450
    [charge .excise s!"Kentucky coal and natural resources severance tax" (coalVal + otherVal) id
       (fun _ => due)
       (level := .state) (statute := s!"KRS 143.020; KRS 143A.020: 4.5% of gross value ($0.50/ton coal minimum); {g.year}")]

-- snippet c8dfab24
-- USC-ND-c8dfab24 | N.D.C.C. §§ 11-09.2-01, 11-09.2-02
def r_c8dfab24 (g : CanonGlobal) : List Charge :=
  match input g "ndCountyLodgingRestaurant" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let lodging := pos (intField o "lodgingReceipts")
    let stayDays := pos (intField o "stayDays")
    let lodgingCap := if boolField o "inLevyingCity" then 100 else 300
    let lodgingBp := min (pos (intField o "lodgingRateBp")) lodgingCap
    let restaurant := pos (intField o "restaurantReceipts")
    let restaurantBp := min (pos (intField o "restaurantRateBp")) 100
    let lodgingTax := if stayDays < 30 then bpOf lodging lodgingBp else 0
    let restaurantTax := bpOf restaurant restaurantBp
    [charge .salesTax s!"North Dakota county lodging and restaurant tax" (lodging + restaurant) id
       (fun _ => lodgingTax + restaurantTax)
       (level := .local) (statute := s!"N.D.C.C. §§ 11-09.2-01, 11-09.2-02: up to 3% county lodging tax (<30 days, max 1% in levying city) and up to 1% restaurant tax; {g.year}")]

-- snippet cc113932
-- USC-CO-cc113932 | Colo. Rev. Stat. §§ 29-2-103, 32-9-119, 32-13-107
def r_cc113932 (g : CanonGlobal) : List Charge :=
  match input g "coSpecialDistrictSales" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let rtdBp := if boolField o "inRtd" then 100 else 0
    let scfdBp := if boolField o "inScfd" then 10 else 0
    let localBp := pos (intField o "localRateBp")
    [charge .salesTax s!"Colorado RTD and SCFD special district sales tax" (pos (intField o "taxableSales")) id
       (fun x => bpOf x (rtdBp + scfdBp + localBp))
       (level := .local) (statute := s!"Colo. Rev. Stat. §§ 29-2-103, 32-9-119, 32-13-107: 1.00% RTD + 0.10% SCFD special district sales tax; {g.year}")]

-- snippet cce342df
-- USC-KY-cce342df | KRS 132.487; KRS 132.020(1)(b), (g)
def r_cce342df (g : CanonGlobal) : List Charge :=
  match input g "kyMotorVehiclePropertyTax" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let stateBp := if boolField o "isHistoric" then 25 else 45
    let localBp := pos (intField o "localRateBp")
    [charge .propertyRecurrent s!"Kentucky motor vehicle property tax" (pos (intField o "assessedValue")) id
       (fun x => bpOf x (stateBp + localBp))
       (level := .state) (statute := s!"KRS 132.487; KRS 132.020(1)(b), (g): $0.45/$100 standard ($0.25/$100 historic) state motor vehicle property tax; {g.year}")]

-- snippet d0fee519
-- USC-ND-d0fee519 | N.D.C.C. §§ 57-40.6-02, 57-40.6-14
def r_d0fee519 (g : CanonGlobal) : List Charge :=
  match input g "ndEmergency911Fee" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let lines := pos (intField o "phoneLines")
    let rawM := pos (intField o "months")
    let months := if rawM == 0 then 12 else rawM
    let localCents := min (pos (intField o "localMonthlyCents")) 150
    let prepaid := pos (intField o "prepaidWirelessRetail")
    let due := lines * months * (localCents + 50) / 100 + bpOf prepaid 250
    [charge .excise s!"North Dakota emergency 911 communication fee" (lines + prepaid) id
       (fun _ => due)
       (level := .state) (statute := s!"N.D.C.C. §§ 57-40.6-02, 57-40.6-14: up to $1.50/mo local + $0.50/mo SIRN per line, 2.5% prepaid wireless; {g.year}")]

-- snippet d2d61b9f
-- USC-SD-d2d61b9f | SD DOR Coin-Op & Telecom Surcharges
def r_d2d61b9f (g : CanonGlobal) : List Charge :=
  match input g "sdSpecializedExcise" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let machines := pos (intField o "coinOpMachines")
    let coinOpRate : Int := if boolField o "smallMunicipality" then 16 else 20
    let lines := min (pos (intField o "telecomLines")) 100
    let mRaw := pos (intField o "months")
    let months : Int := if mRaw > 0 then mRaw else 12
    let prepaid := pos (intField o "prepaidWirelessReceipts")
    let tax : Int := machines * coinOpRate + lines * months * 2 + bpOf prepaid 200
    [charge .excise s!"South Dakota coin-op laundry and 911 surcharge" tax id id
       (level := .state) (statute := s!"SD DOR Coin-Op & Telecom Surcharges; {g.year}")]

-- snippet d62a852a
-- USC-MP-d62a852a | 4 CMC §§ 1402(a)(16)-(20), 1403, 1405, 1501
def r_d62a852a (g : CanonGlobal) : List Charge :=
  match input g "mpExciseTaxes" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let fuelGal := pos (intField o "fuelGallons")
    let avFuel := pos (intField o "aviationFuelValue")
    let cigPacks := pos (intField o "cigarettePacks")
    let otpVal := pos (intField o "otherTobaccoValue")
    let beerOz := pos (intField o "beerFlOz")
    let spiritsOz := pos (intField o "spiritsFlOz")
    let wineOz := pos (intField o "wineFlOz")
    let containers := pos (intField o "beverageContainers")
    let barCharges := pos (intField o "barCharges")
    let tax : Int :=
      fuelGal * 15 / 100 +
      bpOf avFuel 300 +
      cigPacks * 375 / 100 +
      bpOf otpVal 6000 +
      beerOz * 2 / 100 +
      spiritsOz * 18 / 100 +
      wineOz * 5 / 100 +
      containers * 5 / 100 +
      bpOf barCharges 1000
    [charge .excise s!"Northern Mariana Islands fuel, tobacco, alcohol, container, and bar excise tax" tax id id
       (level := .state) (statute := s!"4 CMC §§ 1402(a)(16)-(20), 1403, 1405, 1501; {g.year}")]

-- snippet d7e95c62
-- USC-NY-d7e95c62 | N.Y. Tax Law art. 20
def r_d7e95c62 (g : CanonGlobal) : List Charge :=
  match input g "nyTobaccoExcise" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let packs := pos (intField o "cigarettePacks")
    let cigCents := if boolField o "inNyc" then 685 else 535
    let wholesale := pos (intField o "tobaccoWholesale")
    let littleCigars := pos (intField o "littleCigars")
    let snuffSmall := pos (intField o "snuffSmallContainers")
    let snuffOz := pos (intField o "snuffOz")
    let due := packs * cigCents / 100 + bpOf wholesale 7500 + littleCigars * 2675 / 10000 + (snuffSmall + snuffOz) * 2
    [charge .excise s!"New York cigarette and tobacco excise tax" (packs + wholesale + littleCigars + snuffSmall + snuffOz) id
       (fun _ => due)
       (level := .state) (statute := s!"N.Y. Tax Law art. 20: $5.35/pack state (+ $1.50 NYC), 75% wholesale tobacco, $0.2675/little cigar, $2/oz snuff; {g.year}")]

-- snippet dd5af5be
-- USC-ND-dd5af5be | N.D.C.C. § 57-40.5-02
def r_dd5af5be (g : CanonGlobal) : List Charge :=
  match input g "ndAircraftExcise" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let netPrice := pos (pos (intField o "purchasePrice") - pos (intField o "tradeIn"))
    let rateBp := if boolField o "isAgricultural" then 300 else 500
    [charge .excise s!"North Dakota aircraft excise tax" netPrice id
       (fun x => bpOf x rateBp)
       (level := .state) (statute := s!"N.D.C.C. § 57-40.5-02: 5% aircraft excise tax (3% agricultural aircraft); {g.year}")]

-- snippet de256287
-- USC-MP-de256287 | 4 CMC § 1301
def r_de256287 (g : CanonGlobal) : List Charge :=
  match input g "mpBusinessGrossRevenue" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .cit s!"Northern Mariana Islands business gross revenue tax" (pos (intField o "grossReceipts")) id
       (fun x =>
         if x <= 5000 then 0
         else if x <= 50000 then bpOf x 150
         else if x <= 100000 then bpOf x 200
         else if x <= 250000 then bpOf x 250
         else if x <= 500000 then bpOf x 300
         else if x <= 750000 then bpOf x 400
         else bpOf x 500)
       (level := .state) (statute := s!"4 CMC § 1301: CNMI Business Gross Revenue Tax; {g.year}")]

-- snippet e11e400c
-- USC-NV-e11e400c | NRS Ch. 371 (371.040, 371.050, 371.060); NRS 482.480
def r_e11e400c (g : CanonGlobal) : List Charge :=
  match input g "nvVehicleTax" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let msrp := pos (intField o "msrp")
    let age := pos (intField o "vehicleAgeYears")
    let dmvVal := msrp * 35 / 100
    let depPct : Int := if age <= 1 then 100 else max 15 (95 - (age - 2) * 10)
    let depVal := dmvVal * depPct / 100
    let basicGst : Int := if msrp > 0 then max 16 (bpOf depVal 400) else 0
    let suppGst : Int := if boolField o "supplementalCounty" then (if msrp > 0 then bpOf depVal 100 else 0) else 0
    let wt := pos (intField o "weightLbs")
    let regFee : Int :=
      if boolField o "isMotorcycle" then 39
      else if boolField o "isTravelTrailer" then 27
      else if boolField o "isTrailer" then (if wt <= 1000 then 12 else 24)
      else if boolField o "isTruck" then
        if wt < 6000 then 33
        else if wt < 8500 then 38
        else if wt <= 10000 then 48
        else ((wt + 999) / 1000) * 12
      else 33
    let baseCharges : List Charge := [
      charge .other s!"Nevada vehicle governmental services tax" depVal id (fun _ => basicGst)
        (level := .state) (statute := s!"NRS 371.040-371.060: 4% of depreciated 35% MSRP valuation, min $16; {g.year}"),
      charge .other s!"Nevada vehicle registration fee" 1 id (fun _ => regFee)
        (level := .state) (statute := s!"NRS 482.480: annual vehicle registration fee; {g.year}")
    ]
    if suppGst > 0 then
      baseCharges ++ [charge .other s!"Nevada vehicle supplemental governmental services tax" depVal id (fun _ => suppGst)
        (level := .local) (statute := s!"NRS Ch. 371: 1% supplemental GST in Clark and Churchill counties; {g.year}")]
    else baseCharges

-- snippet e21ac31a
-- USC-SD-e21ac31a | SDCL ch. 10-47B, ch. 10-50
def r_e21ac31a (g : CanonGlobal) : List Charge :=
  match input g "sdFuelTobaccoExcise" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let cig20 := pos (intField o "cigPacks20")
    let cig25 := pos (intField o "cigPacks25")
    let otp := pos (intField o "otpWholesalePrice")
    let gas := pos (intField o "gasolineGallons")
    let diesel := pos (intField o "dieselGallons")
    let lpg := pos (intField o "lpgGallons")
    let alc := pos (intField o "alcoholFuelGallons")
    let cng := pos (intField o "cngGallons")
    let avgas := pos (intField o "avgasGallons")
    let jet := pos (intField o "jetFuelGallons")
    let petroGal := gas + diesel + avgas + jet
    let tax : Int :=
      cig20 * 153 / 100 +
      cig25 * 192 / 100 +
      bpOf otp 3500 +
      gas * 28 / 100 +
      diesel * 28 / 100 +
      lpg * 20 / 100 +
      alc * 14 / 100 +
      cng * 10 / 100 +
      avgas * 6 / 100 +
      jet * 4 / 100 +
      petroGal * 2 / 100
    [charge .excise s!"South Dakota motor fuel and tobacco excise tax" tax id id
       (level := .state) (statute := s!"SDCL ch. 10-47B, ch. 10-50; {g.year}")]

-- snippet e64d0cdf
-- USC-MP-e64d0cdf | 4 CMC § 1502
def r_e64d0cdf (g : CanonGlobal) : List Charge :=
  match input g "mpHotelOccupancy" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Northern Mariana Islands hotel occupancy tax" (pos (intField o "lodgingCharges")) id (fun x => bpOf x 1500)
       (level := .state) (statute := s!"4 CMC § 1502: 15% hotel occupancy tax; {g.year}")]

-- snippet e7be9e32
-- USC-NY-e7be9e32 | N.Y. Tax Law art. 28-C
def r_e7be9e32 (g : CanonGlobal) : List Charge :=
  match input g "nyVaporSupplemental" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let sales := pos (intField o "retailSales")
    let locs := pos (intField o "dealerLocations")
    [charge .excise s!"New York vapor products supplemental tax" sales id
       (fun x => bpOf x 2000 + locs * 300)
       (level := .state) (statute := s!"N.Y. Tax Law art. 28-C: 20% retail supplemental tax on vapor products + $300/location dealer registration; {g.year}")]

-- snippet ebc7cb1e
-- USC-ND-ebc7cb1e | N.D.C.C. §§ 57-33.2-02, 57-33.2-03, 57-33.2-04
def r_ebc7cb1e (g : CanonGlobal) : List Charge :=
  match input g "ndElectricGenDist" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let distMwh := pos (intField o "distributionMwh")
    let windKw := pos (intField o "windCapacityKw")
    let windKwh := pos (intField o "windKwh")
    let otherKw := pos (intField o "otherCapacityKw")
    let otherKwh := pos (intField o "otherKwh")
    let distTax := distMwh * 80 / 100
    let windTax := windKw * 250 / 100 + windKwh * 5 / 10000
    let otherTax := if otherKw >= 100 then otherKw * 50 / 100 + otherKwh / 1000 else 0
    [charge .excise s!"North Dakota electric distribution and generation tax" (distMwh + windKwh + otherKwh) id
       (fun _ => distTax + windTax + otherTax)
       (level := .state) (statute := s!"N.D.C.C. §§ 57-33.2-02, 57-33.2-03, 57-33.2-04: $0.80/MWh distribution, $2.50/kW+0.5 mill/kWh wind, $0.50/kW+1 mill/kWh other >=100kW; {g.year}")]

-- snippet f53e616c
-- USC-VI-f53e616c | 33 V.I.C. Ch. 3, 4, 5 (Excise Tax, Hotel Room Tax, Fuel Tax)
def r_f53e616c (g : CanonGlobal) : List Charge :=
  match input g "viExcise" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let hotelReceipts := pos (intField o "hotelReceipts")
    let timeshareNights := pos (intField o "timeshareNights")
    let fuelGallons := pos (intField o "fuelGallons")
    let invoiceValue := pos (intField o "invoiceValue")
    let rawRateBp := pos (intField o "exciseRateBp")
    let exciseRateBp := if rawRateBp > 0 then rawRateBp else 400
    let entertainmentReceipts := pos (intField o "entertainmentReceipts")
    let rentalCarDays := pos (intField o "rentalCarDays")
    let hotelTax := bpOf hotelReceipts 1250
    let timeshareFee := timeshareNights * 25
    -- 2026: the ad valorem excise (33 V.I.C. s. 42) and the fuel tax (s. 94) are charged by viExcise26F (States.lean);
    -- this snippet keeps the hotel room, timeshare, entertainment and rental car parts so nothing is charged twice
    let fuelTax := if g.year == 2026 then 0 else fuelGallons * 14 / 100
    let generalExcise := if g.year == 2026 then 0 else bpOf (bpOf invoiceValue 10500) exciseRateBp
    let entertainmentTax := bpOf entertainmentReceipts 500
    let rentalCarTax := rentalCarDays * 375 / 100
    let totalBase := hotelReceipts + entertainmentReceipts + (if g.year == 2026 then 0 else fuelGallons + invoiceValue)
    [charge .excise s!"U.S. Virgin Islands excise, hotel room, and fuel tax" totalBase id
       (fun _ => hotelTax + timeshareFee + fuelTax + generalExcise + entertainmentTax + rentalCarTax)
       (level := .state) (statute := s!"33 V.I.C. Ch. 3, 4, 5: 12.5% hotel room tax, $25/night timeshare fee, $0.14/gal fuel tax, excise on invoice + 5% markup, 5% entertainment, $3.75/day rental car; {g.year}")]

-- snippet fd4b3402
-- USC-AL-fd4b3402 | Ala. Code §§ 40-13-2, 40-13-31, 9-13-80 to 9-13-110, 22-40A-1 to 22-40A-24
def r_fd4b3402 (g : CanonGlobal) : List Charge :=
  match input g "alSeveranceEnvironmental" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let coalTons := pos (intField o "coalTons")
    let pine := pos (intField o "pineLogTons")
    let other := pos (intField o "otherLogTons")
    let pulp := pos (intField o "pulpwoodTons")
    let stump := pos (intField o "stumpWoodTons")
    let poles := pos (intField o "polesPilingsTons")
    let chips := pos (intField o "pulpwoodChipsTons")
    let tires := pos (intField o "scrapTires")
    let forestMilli := pine * 100 + other * 65 + pulp * 100 + stump * 125 + poles * 205 + chips * 100
    let forestTax := (if boolField o "isManufacturer" then forestMilli * 3 / 2 else forestMilli) / 1000
    let due := coalTons * 335 / 1000 + forestTax + tires
    [charge .excise s!"Alabama severance and environmental excise tax" (coalTons + pine + other + pulp + stump + poles + chips + tires) id
       (fun _ => due)
       (level := .state) (statute := s!"Ala. Code §§ 40-13-2, 40-13-31, 9-13-80 to 9-13-110, 22-40A-1 to 22-40A-24: $0.335/ton coal, forest products severance, $1/scrap tire; {g.year}")]

-- snippet fe85e51c
-- USC-MP-fe85e51c | 4 CMC § 1402(a)
def r_fe85e51c (g : CanonGlobal) : List Charge :=
  match input g "mpImportExcise" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let gen := pos (intField o "importValue")
    let ess := pos (intField o "essentialValue")
    let con := pos (intField o "constructionValue")
    let lux := pos (intField o "luxuryValue")
    let can := pos (intField o "cannabisValue")
    let cos := pos (intField o "cosmeticsValue")
    let per := pos (intField o "perfumeryValue")
    let oz := pos (intField o "softDrinkFlOz")
    let base := gen + ess + con + lux + can + cos + per
    let tax : Int :=
      bpOf gen 500 + bpOf ess 100 + bpOf con 300 + bpOf lux 575 +
      bpOf can 1500 + bpOf cos 1725 + bpOf per 2300 + oz * 5 / 1000
    [charge .excise s!"Northern Mariana Islands import excise tax" (if base > 0 then base else oz) id (fun _ => tax)
       (level := .state) (statute := s!"4 CMC § 1402(a); {g.year}")]

-- snippet fed7c238
-- USC-KY-fed7c238 | KRS 142.050
def r_fed7c238 (g : CanonGlobal) : List Charge :=
  match input g "kyRealEstateTransfer" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let v := pos (intField o "deedValue")
    let units := if v == 0 then 0 else (v + 499) / 500
    [charge .transactions s!"Kentucky real estate transfer tax" v id
       (fun _ => units * 50 / 100)
       (level := .state) (statute := s!"KRS 142.050(2): $0.50 per $500 of deed value or fraction thereof; {g.year}")]


-- NV Modified Business Tax (uso13, 2026-12-04)
-- Sources (fetched 2026-12-04):
--   https://tax.nv.gov/tax-types/modified-business-tax/
--     "Every employer who is subject to Nevada Unemployment Compensation Law (NRS 612) is also subject to the
--      Modified Business Tax on total gross wages less employee health care benefits paid by the employer."
--     "Exceptions: Non-profit organizations / Indian Tribes / Political subdivisions / Employers with household employees only"
--     "Current rates effective July 1, 2023: General Business Modified Business Tax: Tax rate for most General Business
--      employers reduced to 1.17% from 1.378%. The first $50,000 of wages remains non-taxable under NRS 363B.110.
--      All employers must file a tax return regardless of tax due."
--     "Financial Institution Modified Business Tax: Tax rate for financial institutions is set at 1.554% on wages after
--      health benefit deductions. No wage exemption provided; tax applies to all wages at the 1.554% rate less deductions."
--     "SB 483 of the 78th Legislative Session included Taxpayers who are subject to the Net Proceeds of Minerals Tax,
--      NRS 362.100 to 362.240, in the definition of Financial Institutions and therefore liable for the tax at the 1.554% rate."
--   https://tax.nv.gov/faqs/commerce-tax-faqs/
--     "The Commerce Tax credit is a non-refundable credit applied toward a Modified Business Tax liability for your business.
--      It equals 50% of the Commerce Tax paid."
-- Years in force: 2025-2026 (rates effective July 1, 2023).
-- Conditions: subject to NRS 612 (input key nvMbt); exempt employerType (modelled); health care deduction (modelled);
-- businessType general vs financial/mining (modelled); Commerce Tax 50% non-refundable credit (modelled; multi-quarter carryforward not modelled).
def r_nv_mbt (g : CanonGlobal) : List Charge :=
  match input g "nvMbt" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let grossWages := pos (intField o "quarterlyWages")
    let healthDed := pos (intField o "employerHealthBenefits")
    let netWages := max (grossWages - healthDed) 0
    let empType := (strField o "employerType").toLower
    let isExempt :=
      empType == "nonprofit" || empType == "non-profit" || empType == "non_profit"
      || empType == "indiantribe" || empType == "indian_tribe" || empType == "indian tribe"
      || empType == "politicalsubdivision" || empType == "political_subdivision" || empType == "political subdivision"
      || empType == "householdonly" || empType == "household_only" || empType == "household"
    let bizType := (strField o "businessType").toLower
    let isFinOrMining :=
      bizType == "financial" || bizType == "financialinstitution" || bizType == "financial_institution"
      || bizType == "mining" || bizType == "minerals"
    let commerceCredit := divR .halfUp (pos (intField o "commerceTaxPaid")) 2
    if isExempt then
      [charge .payroll "Nevada Modified Business Tax" netWages (fun _ => 0) (fun _ => 0)
         (event := "quarter") (level := .state)
         (statute := s!"NRS 612 / NRS 363B (tax.nv.gov): exempt employer ({empType}); {g.year}")]
    else if isFinOrMining then
      [charge .payroll "Nevada Modified Business Tax" netWages id
         (fun x => divR .halfUp (pos x * 1554) 100000)
         (credit := commerceCredit) (refundable := false) (event := "quarter") (level := .state)
         (statute := s!"NRS 363A / NRS 362.100-362.240 (SB 483): 1.554% financial/mining MBT, no exemption, 50% Commerce Tax credit; {g.year}")]
    else
      [charge .payroll "Nevada Modified Business Tax" netWages (fun x => max (x - 50000) 0)
         (fun x => divR .halfUp (pos x * 117) 10000)
         (credit := commerceCredit) (refundable := false) (event := "quarter") (level := .state)
         (statute := s!"NRS 363B.110 / NAC 363C: 1.17% general business MBT over $50,000 quarterly net wages, 50% Commerce Tax credit; {g.year}")]

-- NV Local Transient Lodging Tax (uso13, 2026-12-04)
-- Source (fetched 2026-12-04):
--   https://tax.nv.gov/tax-types/lodging-tax/
--     "In Nevada, transient lodging tax and exemptions are set at the city/county level and varies by county."
--     "Tax on revenues from rental of transient lodging is imposed at the rate of at least 1 percent of the gross receipts
--      in a county with a population of less than 700,000."
--     "Tax on revenues from the rental of transient lodging is imposed at the rate of 2 percent of the gross receipts
--      in a county with a population of 700,000 or more."
--     "An additional tax rate of 3 percent of the gross receipts from the rental of transient lodging is imposed
--      in a county whose population is 300,000 or more."
-- Years in force: 2025-2026.
-- Conditions: county population statutory base (modelled: Clark >=700k => 2%+3%=5%; Washoe 300k-699,999 => 1%+3%=4%;
-- other counties <300k => 1% minimum); additional city/county ordinance rate optional input flag additionalLocalRateBp;
-- city/county-specific local exemptions not modelled.
def r_nv_lodging (g : CanonGlobal) : List Charge :=
  match input g "nvLodging" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let receipts := pos (intField o "lodgingCharge")
    let county := (strField o "county").toLower
    let pop := pos (intField o "countyPopulation")
    let baseBp : Int :=
      if county == "clark" || county == "clark county" || pop >= 700000 then 500
      else if county == "washoe" || county == "washoe county" || pop >= 300000 then 400
      else 100
    let extraBp := pos (intField o "additionalLocalRateBp")
    let totalBp := baseBp + extraBp
    [charge .excise "Nevada local transient lodging tax" receipts id (fun x => bpOf x totalBp)
       (level := .local)
       (statute := s!"Nevada Dept. of Taxation (tax.nv.gov/tax-types/lodging-tax/): statutory lodging base by county population ({baseBp} bp) + local ({extraBp} bp); {g.year}")]


-- CT Estate & Gift Tax rules (uso4, 4 Neon, 2026-12-04)
-- Sources (held official CGA 2025 statutory copies):
--   1. Conn. Gen. Stat. § 12-391(d)(1)(E), (g)(9) — Chapter 217 (2025), copy
--      (CGA docid 86482,
--      SHA256 861a01eb1844e1285bada9e8871aa9be2067e70f24a8f4816be2bde31b333dec):
--      "In no event shall the amount of tax payable under this section exceed fifteen million dollars.
--       Such fifteen-million-dollar limit shall be reduced by the amount of (I) any taxes paid to this state
--       pursuant to section 12-642 by the decedent or the decedent's estate for Connecticut taxable gifts made
--       on or after January 1, 2016..."
--   2. Conn. Gen. Stat. §§ 12-642(a)(11), (c)(2), 12-643(1), (3)(A) — Chapter 228c (2025), copy
--      (CGA docid 86494,
--      SHA256 87fd33fae9be5849067c34dd7cb2757de5ea9e8f18aabfbe1c7f4cd628629c61):
--      § 12-642(a)(11): "With respect to Connecticut taxable gifts, as defined in section 12-643, made by a
--      donor during a calendar year commencing on or after January 1, 2023, including the aggregate amount of
--      all Connecticut taxable gifts made by the donor during all calendar years commencing on or after
--      January 1, 2005, the tax imposed by section 12-640 for the calendar year shall be at the rate set forth
--      in the following schedule [Over the federal basic exclusion amount: 12% of the excess over the federal
--      basic exclusion amount], with a credit allowed against such tax for any tax previously paid to this state..."
--      § 12-642(c)(2): "the aggregate amount of tax imposed by section 12-640 for all calendar years commencing
--      on or after January 1, 2016, shall not exceed fifteen million dollars."
--      § 12-643(3)(A): "'Connecticut taxable gifts' means taxable gifts made during a calendar year commencing
--      on or after January 1, 2005, that are, (A) for residents of this state, taxable gifts, wherever located,
--      but excepting gifts of real estate or tangible personal property located outside this state..."
--   3. Federal basic exclusion & annual exclusion: IRS Rev. Proc. 2024-40 §§ 2.41, 2.43 (2025: $13,990,000 / $19,000);
--      P.L. 119-21 § 70106 & IRS Rev. Proc. 2025-32 §§ 2.14, 3.42 (2026: $15,000,000 / $19,000).
-- Years in force: 2025-2026.
-- Conditions:
--   - r_ct_10b3719a: resident CT estate with explicit priorCtGiftTaxPaidPost2016 (modelled); out-of-state apportionment /
--     private-fund reductions not modelled.
--   - r_ct_6e647025: resident CT gift with explicit priorCtTaxableGifts (modelled; stated current-year value is CT taxable
--     gift post-§2503(b) annual exclusion; optional priorCtGiftTaxPaid / priorCtGiftTaxPaidPost2016 input flags);
--     pre-2016 vs post-2016 split defaults to schedule tax on priorCtTaxableGifts unless explicit flag provided.
--   - r_ct_10c24848: resident CT gift with explicit situsState and propertyType (modelled); non-CT real estate or tangible
--     personal property excluded ($0); in-state or intangible property taxed at 12% above exclusion (after $19,000 annual
--     exclusion) up to $15M cap.

private def ctExclAmt (year : Nat) : Int :=
  if year == 2026 then 15000000 else 13990000

private def ctTransfers (g : CanonGlobal) : List Json :=
  match input g "transfers" with
  | none => []
  | some j => arr j

def r_ct_10b3719a (g : CanonGlobal) : List Charge :=
  if !yearOk g || strField g.household.raw "usState" != "CT" then [] else
  (ctTransfers g).zipIdx.flatMap fun (t, i) =>
    let k := strField t "kind"
    if (k != "estate" && k != "inheritance") || !has t "priorCtGiftTaxPaidPost2016" then [] else
    let val := pos (intField t "value")
    let priorPaid := pos (intField t "priorCtGiftTaxPaidPost2016")
    let cap := pos (15000000 - priorPaid)
    let excl := ctExclAmt g.year
    let rawTax := divR .halfUp (pos (val - excl) * 1200) 10000
    let due := min cap rawTax
    [charge .estate "Connecticut resident estate tax" val id (fun _ => due)
       (event := s!"transfer {i+1}") (level := .state)
       (statute := s!"Conn. Gen. Stat. § 12-391(d)(1)(E), (g)(9): 12% above ${excl}, $15,000,000 cap less ${priorPaid} post-2016 CT gift tax paid (cap ${cap}); {g.year}")]

def r_ct_6e647025 (g : CanonGlobal) : List Charge :=
  if !yearOk g || strField g.household.raw "usState" != "CT" then [] else
  (ctTransfers g).zipIdx.flatMap fun (t, i) =>
    if strField t "kind" != "gift" || !has t "priorCtTaxableGifts" then [] else
    if has t "situsState" && has t "propertyType" then [] else
    let curGift := pos (intField t "value")
    let priorGifts := pos (intField t "priorCtTaxableGifts")
    let excl := ctExclAmt g.year
    let aggTax := divR .halfUp (pos (curGift + priorGifts - excl) * 1200) 10000
    let priorSchedTax := min 15000000 (divR .halfUp (pos (priorGifts - excl) * 1200) 10000)
    let priorTaxCredit := if has t "priorCtGiftTaxPaid" then pos (intField t "priorCtGiftTaxPaid") else priorSchedTax
    let priorPost2016Paid := if has t "priorCtGiftTaxPaidPost2016" then pos (intField t "priorCtGiftTaxPaidPost2016") else priorTaxCredit
    let rawCurrent := pos (aggTax - priorTaxCredit)
    let remCap := pos (15000000 - priorPost2016Paid)
    let due := min rawCurrent remCap
    [charge .estate "Connecticut resident gift tax" curGift id (fun _ => due)
       (event := s!"transfer {i+1}") (level := .state)
       (statute := s!"Conn. Gen. Stat. § 12-642(a)(11), (c)(2): 12% on aggregate CT taxable gifts above ${excl}, credit ${priorTaxCredit} for prior CT gift tax, $15,000,000 aggregate cap since 2016 (remaining cap ${remCap}); {g.year}")]

def r_ct_10c24848 (g : CanonGlobal) : List Charge :=
  if !yearOk g || strField g.household.raw "usState" != "CT" then [] else
  (ctTransfers g).zipIdx.flatMap fun (t, i) =>
    if strField t "kind" != "gift" || !has t "situsState" || !has t "propertyType" then [] else
    let val := pos (intField t "value")
    let situs := (strField t "situsState").toUpper
    let ptype := (strField t "propertyType").toLower
    let isRealOrTang := ptype == "realestate" || ptype == "real_estate" || ptype == "real" ||
      ptype == "tangiblepersonalproperty" || ptype == "tangible_personal_property" || ptype == "tangible"
    if situs != "" && situs != "CT" && isRealOrTang then
      [charge .estate "Connecticut resident gift tax" val (fun _ => 0) (fun _ => 0)
         (event := s!"transfer {i+1}") (level := .state)
         (statute := s!"Conn. Gen. Stat. § 12-643(3)(A): resident gift of {ptype} located outside CT ({situs}) excluded from Connecticut taxable gifts; {g.year}")]
    else
      let taxable := pos (val - 19000)
      let excl := ctExclAmt g.year
      let due := min 15000000 (divR .halfUp (pos (taxable - excl) * 1200) 10000)
      [charge .estate "Connecticut resident gift tax" taxable id (fun _ => due)
         (event := s!"transfer {i+1}") (level := .state)
         (statute := s!"Conn. Gen. Stat. §§ 12-642(a)(11), (c)(2), 12-643(1), (3)(A): resident gift ({ptype}, situs {situs}) subject to 12% above ${excl} after $19,000 annual exclusion, $15,000,000 cap; {g.year}")]

def family : Family :=
  { name := "1200 usb1g rules (stated amounts)",
    covers := [],
    run := fun _ g _ => r_03553f83 g ++ r_044753d1 g ++ r_04e81bb6 g ++ r_092ac73d g ++ r_0e7c551c g ++ r_0f08c33c g ++ r_0f869291 g ++ r_142cd310 g ++ r_144d0de5 g ++ r_14b4ddb4 g ++ r_15e2843e g ++ r_162630b2 g ++ r_1791bd05 g ++ r_179c73b7 g ++ r_189ded73 g ++ r_18bd2ade g ++ r_1a3e5e99 g ++ r_1b00884d g ++ r_1ba85d5a g ++ r_1bf2d154 g ++ r_1e474c84 g ++ r_23670df9 g ++ r_23c6042f g ++ r_247b6e14 g ++ r_24ebaace g ++ r_26886a39 g ++ r_27fa344c g ++ r_284348ff g ++ r_29102169 g ++ r_3077c02c g ++ r_31503366 g ++ r_35dcf15c g ++ r_36f68967 g ++ r_372dd3c3 g ++ r_4548fba7 g ++ r_466b74bb g ++ r_4b5afb91 g ++ r_4ef90765 g ++ r_4f8ed043 g ++ r_52b14a49 g ++ r_55e48f20 g ++ r_589c0dc3 g ++ r_5965d8c6 g ++ r_5a4a485b g ++ r_5bd50e40 g ++ r_61620e44 g ++ r_63207aa0 g ++ r_648bedb8 g ++ r_64ec197a g ++ r_64f52735 g ++ r_6712f184 g ++ r_69136ba2 g ++ r_6a308214 g ++ r_6b115fab g ++ r_6dffba4a g ++ r_727d7a26 g ++ r_72ec0f8d g ++ r_796a01c0 g ++ r_809b27be g ++ r_815c39bd g ++ r_82d7bfad g ++ r_851a493b g ++ r_85aae615 g ++ r_86318630 g ++ r_86b7d30b g ++ r_8c44b805 g ++ r_8d62d0a8 g ++ r_8dfe9f46 g ++ r_8fb4312c g ++ r_9285c92a g ++ r_92b6aa53 g ++ r_946def7f g ++ r_968e6ee0 g ++ r_985267a4 g ++ r_997cbdb6 g ++ r_9a281933 g ++ r_9b06828c g ++ r_9fd13651 g ++ r_a1409efd g ++ r_a4f10e2a g ++ r_a64ba0f1 g ++ r_a7a279e3 g ++ r_aa14208b g ++ r_ab9f54cb g ++ r_b046da6f g ++ r_b4b9d1b3 g ++ r_b738c2eb g ++ r_b86f3d97 g ++ r_ba39040d g ++ r_bba2e57b g ++ r_bc0ac61d g ++ r_bd67e25a g ++ r_c1780e5e g ++ r_c2a5a15b g ++ r_c4570196 g ++ r_c4b78aa2 g ++ r_c62e0d7d g ++ r_c75b1509 g ++ r_c7ec450a g ++ r_c8568e0e g ++ r_cdc677aa g ++ r_d08c2418 g ++ r_d31e4953 g ++ r_d5a80f16 g ++ r_d7a7cf47 g ++ r_da97ea48 g ++ r_db93460c g ++ r_e26da004 g ++ r_e4ce8ba6 g ++ r_e5306ad3 g ++ r_e6f68742 g ++ r_e73b9bb4 g ++ r_e889d009 g ++ r_e8dcb535 g ++ r_ee188a1f g ++ r_ee5342ba g ++ r_f07aada5 g ++ r_f1fb9893 g ++ r_f23ca0c2 g ++ r_f4fd18e8 g ++ r_f53730a3 g ++ r_f5c0a26b g ++ r_f5e50761 g ++ r_f8c94f40 g ++ r_fd259c27 g ++ r_fd93f3cc g ++ r_ff1a39d9 g ++ r_ff2b6012 g ++ r_14f21b32 g ++ r_15f69ea9 g ++ r_17b458f7 g ++ r_1aa2ff9d g ++ r_1dcb6066 g ++ r_1f7583db g ++ r_22477714 g ++ r_2673538d g ++ r_26d52e23 g ++ r_37cf9104 g ++ r_39dfed04 g ++ r_49376a89 g ++ r_493e59c0 g ++ r_4bbb59c3 g ++ r_50ddd2f4 g ++ r_51c7d53d g ++ r_55f91eac g ++ r_5d8d2d6b g ++ r_694d0f90 g ++ r_6ad846f6 g ++ r_6b7ebed5 g ++ r_717cbb35 g ++ r_7562f461 g ++ r_75df06b4 g ++ r_805e72ba g ++ r_86bb9f0c g ++ r_87e61ca7 g ++ r_8a1c42f5 g ++ r_95e9382d g ++ r_9bf150f7 g ++ r_9c14b3af g ++ r_a070afdf g ++ r_a39f275e g ++ r_a6b5cb8a g ++ r_b4f6debd g ++ r_c295c80b g ++ r_c7d45c8f g ++ r_c8dfab24 g ++ r_cc113932 g ++ r_cce342df g ++ r_d0fee519 g ++ r_d2d61b9f g ++ r_d62a852a g ++ r_d7e95c62 g ++ r_dd5af5be g ++ r_de256287 g ++ r_e11e400c g ++ r_e21ac31a g ++ r_e64d0cdf g ++ r_e7be9e32 g ++ r_ebc7cb1e g ++ r_f53e616c g ++ r_fd4b3402 g ++ r_fe85e51c g ++ r_fed7c238 g ++ r_nv_mbt g ++ r_nv_lodging g ++ r_ct_10b3719a g ++ r_ct_6e647025 g ++ r_ct_10c24848 g }

def families : List Family := [family]

end UsGlobal.Usb1gTaxes
