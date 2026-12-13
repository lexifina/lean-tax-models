import UsGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# CA, NY, NJ: rules added by builder usb1g (30 Nov 2026)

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

/-! ## Rules: assembled by uscov/assemble.py; snippets in rowtasks/usb1g/ -/

-- snippet 03553f83
-- USC-NY-03553f83 | N.Y. Tax Law art. 28/29 (§§ 1109, 1210)
def r_03553f83 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«nyMctdSalesSurcharge» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"New York MCTD sales tax surcharge" (pos (TaxKernel.K.«retailPurchase».int o)) id (fun x => x * 375 / 100000)
       (level := .local) (statute := s!"N.Y. Tax Law §§ 1109, 1210: 0.375% MCTD sales tax surcharge; {g.year}")]

-- snippet 044753d1
-- USC-CA-044753d1 | Cal. Pub. Res. Code §§ 42464, 42464.3
def r_044753d1 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«caEwasteFee» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let ewaste := pos (TaxKernel.K.«smallCount».int o) * 4 + pos (TaxKernel.K.«mediumCount».int o) * 5 + pos (TaxKernel.K.«largeCount».int o) * 6
    let cbePrice := pos (TaxKernel.K.«cbeRetailPrice».int o)
    let cbeCount := max (pos (TaxKernel.K.«cbeCount».int o)) (if cbePrice > 0 then 1 else 0)
    let cbe := if g.year >= 2026 then min (bpOf cbePrice 150) (15 * cbeCount) else 0
    [charge .excise s!"California electronic waste and battery-embedded recycling fee" (ewaste + cbe) id id
       (level := .state) (statute := s!"Cal. Pub. Res. Code §§ 42464, 42464.3; {g.year}")]

-- snippet 04e81bb6
-- USC-NV-04e81bb6 | Nev. Rev. Stat. ch. 363D
def r_04e81bb6 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«nvGoldSilverExcise» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Nevada gold and silver excise tax" (pos (TaxKernel.K.«grossRevenue».int o)) id
       (fun x => bpOf (min (max (x - 20000000) 0) 130000000) 75 + bpOf (max (x - 150000000) 0) 110)
       (level := .state) (statute := s!"NRS ch. 363D: 0.75% $20M-$150M, 1.1% over $150M; {g.year}")]

-- snippet 092ac73d
-- USC-CO-092ac73d | Colo. Rev. Stat. §§ 39-28-103, 39-28.5-102, 39-28.6-103
def r_092ac73d (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«coCigaretteExcise» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Colorado cigarette excise tax" (pos (TaxKernel.K.«cigarettePacks».int o)) id (fun x => x * 224 / 100)
       (level := .state) (statute := s!"Colo. Rev. Stat. § 39-28-103: $2.24 per 20-pack; {g.year}")]

-- snippet 0e7c551c
-- USC-NV-0e7c551c | Nev. Rev. Stat. §§ 372A.080, 372A.105
def r_0e7c551c (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«nvCannabisExcise» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let wholesale := pos (TaxKernel.K.«wholesaleSales».int o)
    let retail := pos (TaxKernel.K.«retailSales».int o)
    [charge .excise s!"Nevada cannabis excise tax" (wholesale + retail) id (fun _ => bpOf wholesale 1500 + bpOf retail 1000)
       (level := .state) (statute := s!"NRS 372A.080, 372A.105: 15% wholesale, 10% retail; {g.year}")]

-- snippet 0f08c33c
-- USC-CT-0f08c33c | Conn. Gen. Stat. §§ 12-296, 12-330c
def r_0f08c33c (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ctTobaccoExcise» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let packs := pos (TaxKernel.K.«cigarettePacks».int o)
    let wholesale := pos (TaxKernel.K.«wholesaleValue».int o)
    let snuffOz := pos (TaxKernel.K.«snuffOunces».int o)
    let modRisk := TaxKernel.K.«modifiedRisk».bool o
    let cigCents := if modRisk then packs * 435 / 2 else packs * 435
    let base := packs + wholesale + snuffOz
    [charge .excise s!"Connecticut cigarette and tobacco products tax" base id
       (fun _ => (cigCents + snuffOz * 300) / 100 + bpOf wholesale 5000)
       (level := .state) (statute := s!"Conn. Gen. Stat. §§ 12-296, 12-330c: $4.35/pack cigarettes, 50% wholesale tobacco, $3.00/oz snuff; {g.year}")]

-- snippet 0f869291
-- USC-CA-0f869291 | Cal. Rev. & Tax. Code § 36011
def r_0f869291 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«caFirearmsExcise» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"California firearms and ammunition excise tax" (pos (TaxKernel.K.«firearmsRetailSpend».int o)) id (fun x => bpOf x 1100)
       (level := .state) (statute := s!"Cal. Rev. & Tax. Code § 36011: 11% of retail gross receipts; {g.year}")]

-- snippet 142cd310
-- USC-US-CITY-142cd310 | Juneau Code § 69.05.020; Oct 2025 Prop 3
def r_142cd310 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«juneauSales» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let m := TaxKernel.K.«month».int o
    let rateBp := if g.year == 2025 then 500 else if 4 <= m && m <= 9 then 650 else 200
    [charge .salesTax s!"Juneau sales tax" (pos (TaxKernel.K.«amount».int o)) id (fun x => bpOf x rateBp)
       (level := .local) (statute := s!"Juneau Code § 69.05.020; {g.year}")]

-- snippet 144d0de5
-- USC-US-LA-144d0de5 | La. R.S. 47:301(16)(h) (Act 11 of 2024 3rd ES)
def r_144d0de5 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«laCustomSoftwareSales» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Louisiana custom software sales tax" (pos (TaxKernel.K.«price».int o)) id (fun x => bpOf x 500)
       (level := .state) (statute := s!"La. R.S. 47:301(16)(h) (Act 11 of 2024 3rd ES); {g.year}")]

-- snippet 14b4ddb4
-- USC-SC-14b4ddb4 | S.C. Code §§ 12-36-70, 12-36-2691
def r_14b4ddb4 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«scRemoteSellerSales» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"South Carolina remote seller sales tax"
       (pos (if TaxKernel.K.«grossRevenue».int o > 100000 then TaxKernel.K.«taxableSales».int o else 0)) id (fun x => bpOf x 600)
       (level := .state) (statute := s!"S.C. Code §§ 12-36-70, 12-36-2691: remote seller 6% sales tax over 100000 nexus; {g.year}")]

-- snippet 15e2843e
-- USC-CT-15e2843e | Conn. Gen. Stat. § 12-71e
def r_15e2843e (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ctMotorVehicleCapTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let millHundredths := min (pos (TaxKernel.K.«localMillRateHundredths».int o)) 3246
    [charge .propertyRecurrent s!"Connecticut capped motor vehicle property tax" (pos (TaxKernel.K.«assessedValue».int o)) id
       (fun x => x * millHundredths / 100000)
       (level := .local) (statute := s!"Conn. Gen. Stat. § 12-71e: 32.46 mill motor vehicle property tax cap; {g.year}")]

-- snippet 162630b2
-- USC-CA-162630b2 | Cal. Rev. & Tax. Code §§ 30123(b), 30130.51(b), 30131.2(b)
def r_162630b2 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«caOtherTobacco» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"California other tobacco products excise tax" (pos (TaxKernel.K.«wholesaleCost».int o)) id
       (fun x => bpOf x (if g.year == 2025 then (if TaxKernel.K.«firstHalf».bool o then 5292 else 5427) else (if TaxKernel.K.«firstHalf».bool o then 5427 else 5108)))
       (level := .state) (statute := s!"Cal. Rev. & Tax. Code §§ 30123(b), 30130.51(b), 30131.2(b); {g.year}")]

-- snippet 1791bd05
-- USC-NV-1791bd05 | Nev. Rev. Stat. § 363A.130
def r_1791bd05 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«nvBankBranchExcise» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let branches := pos (TaxKernel.K.«branches».int o)
    let counties := max (pos (TaxKernel.K.«counties».int o)) 1
    let q := pos (TaxKernel.K.«quarters».int o)
    let quarters := if q == 0 then 4 else q
    let taxable := max (branches - counties) 0
    [charge .excise s!"Nevada bank branch excise tax" taxable id (fun x => x * quarters * 1750)
       (level := .state) (statute := s!"NRS 363A.130: $1,750 per additional branch per quarter; {g.year}")]

-- snippet 179c73b7
-- USC-CT-179c73b7 | Conn. Gen. Stat. §§ 12-494(a)-(b), 12-498(a)(1)-(22)
def r_179c73b7 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ctConveyanceExempt» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let c := pos (TaxKernel.K.«consideration».int o)
    let ex := c < 2000 || TaxKernel.K.«exemptDeed».bool o
    let nonres := TaxKernel.K.«nonResidential».bool o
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
  match input g TaxKernel.K.«akJuneauSales» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let total := pos (TaxKernel.K.«totalAmount».int o)
    let exempt := pos (TaxKernel.K.«essentialFoodAmount».int o) + pos (TaxKernel.K.«residentialUtilityAmount».int o)
    let taxable := pos (total - exempt)
    [charge .salesTax s!"Juneau municipal sales tax" taxable id (fun x => bpOf x 500)
       (level := .local) (statute := s!"Juneau Code § 69.05.040(44)-(45): 5% sales tax, 0% essential food and residential utilities; {g.year}")]

-- snippet 18bd2ade
-- USC-KY-18bd2ade | KRS 138.460
def r_18bd2ade (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«kyVehicleUsage» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .transactions s!"Kentucky motor vehicle usage tax" (pos (TaxKernel.K.«vehiclePurchasePrice».int o)) id (fun x => bpOf x 600)
       (level := .state) (statute := s!"KRS 138.460: 6%; {g.year}")]

-- snippet 1a3e5e99
-- USC-CT-1a3e5e99 | Conn. Gen. Stat. § 12-407(a)(12)(G), (a)(15)(A)(v)
def r_1a3e5e99 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ctRemoteSeller» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let receipts := pos (TaxKernel.K.«remoteSales».int o)
    let txns := pos (TaxKernel.K.«transactions».int o)
    if receipts < 100000 || txns < 200 then [] else
    [charge .salesTax s!"Connecticut remote seller sales tax" receipts id (fun x => bpOf x 635)
       (level := .state) (statute := s!"Conn. Gen. Stat. § 12-407(a)(12)(G), § 12-408(1)(A): $100k and 200 sales nexus; {g.year}")]

-- snippet 1b00884d
-- USC-GU-1b00884d | 11 GCA Ch. 26 (Form GRT-1)
def r_1b00884d (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«guGrossReceipts» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let receipts := pos (TaxKernel.K.«grossReceipts».int o)
    [charge .other s!"Guam gross receipts tax" receipts id
       (fun x => if TaxKernel.K.«lecsb».bool o then bpOf (min x 250000) 300 + bpOf (max (x - 250000) 0) 500 else bpOf x 500)
       (level := .state) (statute := s!"11 GCA Ch. 26 (Form GRT-1): 5% gross receipts (3% up to $250k LECSB); {g.year}")]

-- snippet 1ba85d5a
-- USC-CA-1ba85d5a | Cal. Const. Art. XIII A § 2(a); Cal. Rev. & Tax. Code §§ 60, 75.10
def r_1ba85d5a (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«caProp13Reassessment» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let mkt := pos (TaxKernel.K.«homePurchasePrice».int o)
    let prior := pos (TaxKernel.K.«priorAssessedValue».int o)
    let taxable := if TaxKernel.K.«ownershipChange».bool o then mkt else prior
    [charge .propertyRecurrent s!"California Prop 13 reassessed property tax" taxable id (fun x => bpOf x 100)
       (level := .local) (statute := s!"Cal. Const. Art. XIII A § 2(a); Cal. Rev. & Tax. Code §§ 60, 75.10: 1% on reassessed market value; {g.year}")]

-- snippet 1bf2d154
-- USC-MN-1bf2d154 | Minn. Stat. § 297A.62 subd. 3, 4
def r_1bf2d154 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«mnManufacturedHomeSales» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Minnesota manufactured home sales tax" (pos (TaxKernel.K.«price».int o)) id (fun x => (x * 65 / 100) * 6875 / 100000)
       (level := .state) (statute := s!"Minn. Stat. § 297A.62 subd. 3, 4: 6.875% on 65% of price; {g.year}")]

-- snippet 1e474c84
-- USC-CA-1e474c84 | Cal. Rev. & Tax. Code § 6357.7
def r_1e474c84 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«caMotorVehicleFuelSales» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"California motor vehicle fuel sales tax" (pos (TaxKernel.K.«gasolineSpend».int o)) id (fun x => bpOf x 225)
       (level := .state) (statute := s!"Cal. Rev. & Tax. Code § 6357.7: 2.25% state/local rate; {g.year}")]

-- snippet 23670df9
-- USC-MN-23670df9 | Minn. Stat. § 291.03 subd. 1, 1d
def r_23670df9 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«mnEstateApportionment» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .estate s!"Minnesota estate tax"
       (pos ((TaxKernel.K.«federalTaxableEstate».int o) - (pos (TaxKernel.K.«mnQtip».int o)) - 3000000)) id
       (fun x =>
         (bpOf (min x 7100000) 1300
          + bpOf (min (max (x - 7100000) 0) 1000000) 1360
          + bpOf (min (max (x - 8100000) 0) 1000000) 1440
          + bpOf (min (max (x - 9100000) 0) 1000000) 1520
          + bpOf (max (x - 10100000) 0) 1600)
         * (min (pos (TaxKernel.K.«mnGrossWithGifts».int o)) (pos (TaxKernel.K.«fedGrossWithGifts».int o)))
         / (max (pos (TaxKernel.K.«fedGrossWithGifts».int o)) 1))
       (level := .state) (statute := s!"Minn. Stat. § 291.03 subd. 1, 1d; {g.year}")]

-- snippet 23c6042f
-- USC-US-CITY-23c6042f | NYC Admin. Code §§ 11-2105, 11-2106(b)(9)
def r_23c6042f (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«nycRpttNonDeedFee» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let exempt := TaxKernel.K.«hdfcExempt».bool o || TaxKernel.K.«govExempt».bool o || TaxKernel.K.«mereChange».bool o
    let isDeed := TaxKernel.K.«deed».bool o
    [charge .transactions s!"New York City RPTT non-deed filing fee" (pos (TaxKernel.K.«price».int o)) id
       (fun _ => if isDeed || exempt then 0 else 100)
       (level := .local) (statute := s!"NYC Admin. Code §§ 11-2105, 11-2106(b)(9); {g.year}")]

-- snippet 247b6e14
-- USC-DC-247b6e14 | D.C. Code § 47-903
def r_247b6e14 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«dcDeedTransfer» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .transactions s!"District of Columbia deed transfer tax" (pos (TaxKernel.K.«consideration».int o)) id (fun x => if TaxKernel.K.«residential».bool o then (if pos (x - 399999) == 0 then bpOf x 110 else bpOf x 145) else bpOf x 145)
       (level := .state) (statute := s!"D.C. Code § 47-903(a)(1), (a-4); {g.year}")]

-- snippet 24ebaace
-- USC-CT-24ebaace | Conn. Gen. Stat. § 12-494(b)(1)
def r_24ebaace (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ctNonresidentialConveyance» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .transactions s!"Connecticut nonresidential conveyance tax"
       (pos (if TaxKernel.K.«unimprovedLand».bool o then 0 else TaxKernel.K.«consideration».int o)) id (fun x => bpOf x 125)
       (level := .state) (statute := s!"Conn. Gen. Stat. § 12-494(b)(1): 1.25% nonresidential conveyance tax; {g.year}")]

-- snippet 26886a39
-- USC-NE-26886a39 | Neb. Rev. Stat. ch. 77, art. 26
def r_26886a39 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«neCigaretteExcise» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Nebraska cigarette excise tax" (pos (TaxKernel.K.«cigarettePacks».int o)) id (fun x => x * 64 / 100)
       (level := .state) (statute := s!"Neb. Rev. Stat. ch. 77, art. 26: $0.64 per 20-pack; {g.year}")]

-- snippet 27fa344c
-- USC-NY-27fa344c | N.Y. Envtl. Conserv. Law § 27-2805
def r_27fa344c (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«nyPaperBagFee» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"New York paper carryout bag fee" (pos (TaxKernel.K.«bags».int o)) id (fun x => x * 5 / 100)
       (level := .state) (statute := s!"N.Y. Envtl. Conserv. Law § 27-2805: 5 cents per paper carryout bag; {g.year}")]

-- snippet 284348ff
-- USC-CA-284348ff | Cal. Rev. & Tax. Code §§ 6356.5, 6356.6, 6378
def r_284348ff (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«caQualifiedFarmEquip» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"California farm equipment sales tax" (pos (TaxKernel.K.«farmEquipmentPurchase».int o)) id (fun x => bpOf x 225)
       (level := .state) (statute := s!"Cal. Rev. & Tax. Code §§ 6356.5, 6356.6, 6378: 2.25% net after 5.00% state exemption; {g.year}")]

-- snippet 29102169
-- USC-KY-29102169 | KRS 138.462; KRS 138.463
def r_29102169 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«kyVehicleRental» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Kentucky motor vehicle rental excise tax" (pos (TaxKernel.K.«vehicleRentalReceipts».int o)) id (fun x => bpOf x 600)
       (level := .state) (statute := s!"KRS 138.462: 6% of gross receipts; {g.year}")]

-- snippet 3077c02c
-- USC-CT-3077c02c | Conn. Gen. Stat. § 12-391(d)(1)(E), (g)(9)
def r_3077c02c (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ctResidentEstateCredit» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let estateVal := pos (TaxKernel.K.«taxableEstate».int o)
    let post2005 := pos (TaxKernel.K.«priorCtGiftTaxPost2005».int o)
    let post2016 := pos (TaxKernel.K.«priorCtGiftTaxPost2016».int o)
    let excl := if g.year == 2025 then 13990000 else 15000000
    let cap := pos (15000000 - post2016)
    -- § 12-391(d)(1)(E): the gift-tax credit is taken against the schedule tax; the tax payable after the credit
    -- may not exceed $15,000,000 reduced by gift taxes paid for gifts on or after 1 Jan 2016.
    let scheduleTax := bpOf (pos (estateVal - excl)) 1200
    [charge .estate s!"Connecticut resident estate tax with gift credit" estateVal id
       (fun _ => min (pos (scheduleTax - post2005)) cap)
       (level := .state) (statute := s!"Conn. Gen. Stat. § 12-391(d)(1)(E), (g)(9); {g.year}")]

-- snippet 31503366
-- USC-CT-31503366 | Conn. Gen. Stat. § 12-391(f)(1)-(2)
def r_31503366 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ctEstateQtip» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let gross := pos (TaxKernel.K.«grossEstate».int o)
    let qtip := pos (TaxKernel.K.«ctQtipElection».int o)
    let taxable := pos (gross - qtip)
    let excl := if g.year == 2025 then 13990000 else 15000000
    [charge .estate s!"Connecticut estate tax after CT QTIP election" taxable id
       (fun x => min (bpOf (pos (x - excl)) 1200) 15000000)
       (level := .state) (statute := s!"Conn. Gen. Stat. § 12-391(f)(1)-(2); {g.year}")]

-- snippet 35dcf15c
-- USC-CT-35dcf15c | Conn. Gen. Stat. § 12-408(1)(B)-(I)
def r_35dcf15c (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ctSpecialSales» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let meals := pos (TaxKernel.K.«meals».int o)
    let veh := pos (TaxKernel.K.«luxuryVehicle».int o)
    let jew := pos (TaxKernel.K.«luxuryJewelry».int o)
    let cloth := pos (TaxKernel.K.«luxuryClothing».int o)
    let ves := pos (TaxKernel.K.«vessels».int o)
    let dp := pos (TaxKernel.K.«dataProcessing».int o)
    let car := pos (TaxKernel.K.«carRental».int o)
    let lodg := pos (TaxKernel.K.«lodging».int o)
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
  match input g TaxKernel.K.«guUseTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Guam use tax" (pos (TaxKernel.K.«landedValue».int o)) id (fun x => bpOf x 400)
       (level := .state) (statute := s!"11 GCA §§ 28103, 28104, 28105; {g.year}")]

-- snippet 372dd3c3
-- USC-US-CITY-372dd3c3 | Chicago Mun. Code Titles 3 & 4
def r_372dd3c3 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ilChicagoLocalExcise» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let amuse := pos (TaxKernel.K.«amusementReceipts».int o)
    let bottles := pos (TaxKernel.K.«waterBottles».int o)
    let tires := pos (TaxKernel.K.«tires».int o)
    let base := amuse + bottles + tires
    [charge .excise s!"Chicago local amusement, bottled water, and tire taxes" base id
       (fun _ => bpOf amuse 900 + bottles * 5 / 100 + tires)
       (level := .local) (statute := s!"Chicago Mun. Code Titles 3 & 4: 9% amusement, $0.05/bottle water, $1.00/tire; {g.year}")]

-- snippet 4548fba7
-- USC-MN-4548fba7 | Minn. Stat. § 291.016 subd. 2(1)-(3)
def r_4548fba7 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«mnEstateAdditions» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .estate s!"Minnesota estate tax"
       (pos ((TaxKernel.K.«federalTaxableEstate».int o) + (pos (TaxKernel.K.«stateDeathTaxes».int o)) + (pos (TaxKernel.K.«foreignDeathTaxes».int o)) + (pos (TaxKernel.K.«giftsWithin3Years».int o)) - 3000000)) id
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
  match input g TaxKernel.K.«laUlaExemption» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let exempt := TaxKernel.K.«affordableHousing».bool o || TaxKernel.K.«governmentTransferee».bool o ||
      (TaxKernel.K.«nonprofit501c3».bool o && TaxKernel.K.«yearsExisted».int o >= 10 && TaxKernel.K.«assets@amount».int o < 1000000000)
    if !exempt then [] else
    [charge .transactions s!"Los Angeles Measure ULA exemption" (pos (TaxKernel.K.«salePrice».int o)) id (fun _ => 0)
       (level := .local) (statute := s!"LAMC §§ 21.9.14, 21.9.15; {g.year}")]

-- snippet 4b5afb91
-- USC-CT-4b5afb91 | Conn. Gen. Stat. §§ 12-640, 12-642(a)(11), 12-643(3)(B)
def r_4b5afb91 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ctNonresidentGift» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let val := pos (TaxKernel.K.«giftValue».int o)
    let taxable := if TaxKernel.K.«ctSitusRealOrTangible».bool o then pos (val - 19000) else 0
    let excl := if g.year == 2025 then 13990000 else 15000000
    [charge .estate s!"Connecticut nonresident gift tax" taxable id
       (fun x => min (bpOf (pos (x - excl)) 1200) 15000000)
       (level := .state) (statute := s!"Conn. Gen. Stat. §§ 12-640, 12-642(a)(11), 12-643(3)(B); {g.year}")]

-- snippet 4ef90765
-- USC-CT-4ef90765 | Conn. Gen. Stat. § 12-458
def r_4ef90765 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ctMotorFuelExcise» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let gas := pos (TaxKernel.K.«gasolineGallons».int o)
    let diesel := pos (TaxKernel.K.«dieselGallons».int o)
    let alt := pos (TaxKernel.K.«altFuelGallons».int o)
    let base := gas + diesel + alt
    [charge .excise s!"Connecticut motor vehicle fuels tax" base id
       (fun _ => (gas * 250 + diesel * 499 + alt * 260) / 1000)
       (level := .state) (statute := s!"Conn. Gen. Stat. § 12-458: $0.25/gal gasoline, $0.499/gal diesel, $0.26/gal alternative fuel; {g.year}")]

-- snippet 4f8ed043
-- USC-US-CNTY-4f8ed043 | Wake County, NC FY 2027 Budget Ordinance; N.C. Gen. Stat. § 153A-149
def r_4f8ed043 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«wakeCountyPropertyFy27» with
  | none => []
  | some o =>
    if g.year != 2026 then [] else
    [charge .propertyRecurrent s!"Wake County General Fund property tax" (pos (TaxKernel.K.«assessedValue».int o)) id
       (fun x => x * 5371 / 1000000)
       (level := .local) (statute := s!"Wake County FY 2027 Budget Ordinance; N.C. Gen. Stat. § 153A-149; {g.year}")]

-- snippet 52b14a49
-- USC-CT-52b14a49 | Conn. Gen. Stat. §§ 12-408(1)(B), 12-330ll
def r_52b14a49 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ctOccupancyExcise» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let lodging := pos (TaxKernel.K.«lodgingAmount».int o)
    let isBnb := TaxKernel.K.«bedAndBreakfast».bool o
    let cannabis := pos (TaxKernel.K.«cannabisReceipts».int o)
    let lodgingRate := if isBnb then 1100 else 1500
    let base := lodging + cannabis
    [charge .excise s!"Connecticut room occupancy and cannabis tax" base id
       (fun _ => bpOf lodging lodgingRate + bpOf cannabis 1075)
       (level := .state) (statute := s!"Conn. Gen. Stat. §§ 12-408(1)(B), 12-330ll: 15% lodging (11% B&B), 10.75% cannabis; {g.year}")]

-- snippet 55e48f20
-- USC-WV-55e48f20 | W. Va. Code ch. 11 art. 16
def r_55e48f20 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«wvHktSales» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"West Virginia hemp-derived cannabinoid and kratom tax" (pos (TaxKernel.K.«hktRetailSales».int o)) id (fun x => bpOf x 600)
       (level := .state) (statute := s!"W. Va. Code ch. 11 art. 16: 6%; {g.year}")]

-- snippet 589c0dc3
-- USC-CT-589c0dc3 | Hartford FY26 Tax Levy Ordinance
def r_589c0dc3 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ctHartfordPropertyFy26» with
  | none => []
  | some o =>
    if !yearOk g || g.year != 2025 then [] else
    [charge .propertyRecurrent s!"Connecticut Hartford FY26 property tax" (pos (TaxKernel.K.«assessedValue».int o)) id (fun x => x * 6895 / 100000)
       (level := .local) (statute := s!"Hartford FY26 Tax Levy Ordinance: 68.95 mills; {g.year}")]

-- snippet 5965d8c6
-- USC-CO-5965d8c6 | Colo. Rev. Stat. §§ 39-28.8-202, 39-28.8-302
def r_5965d8c6 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«coRetailMarijuana» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Colorado retail marijuana tax" (pos (TaxKernel.K.«retailMarijuanaSales».int o)) id (fun x => bpOf x 1500)
       (level := .state) (statute := s!"Colo. Rev. Stat. § 39-28.8-202: 15%; {g.year}")]

-- snippet 5a4a485b
-- USC-CT-5a4a485b | Conn. Gen. Stat. § 12-494(c)
def r_5a4a485b (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ctTargetedConveyance» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .transactions s!"Connecticut targeted community extra conveyance tax"
       (pos (if TaxKernel.K.«consideration».int o >= 2000 then TaxKernel.K.«consideration».int o else 0)) id (fun x => bpOf x 25)
       (level := .local) (statute := s!"Conn. Gen. Stat. § 12-494(c): 0.25% extra targeted community conveyance tax; {g.year}")]

-- snippet 5bd50e40
-- USC-ND-5bd50e40 | N.D.C.C. Ch. 57-39.2
def r_5bd50e40 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ndRetailSales» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"North Dakota retail sales tax" (pos (TaxKernel.K.«taxableSales».int o)) id (fun x => bpOf x (if TaxKernel.K.«manufacturedHome».bool o then 300 else 500))
       (level := .state) (statute := s!"N.D.C.C. § 57-39.2-02.1; {g.year}")]

-- snippet 61620e44
-- USC-KY-61620e44 | KRS 139.310; KRS 139.330
def r_61620e44 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«kyConsumerUse» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let gross := bpOf (pos (TaxKernel.K.«outOfStatePurchases».int o)) 600
    let credit := pos (TaxKernel.K.«otherStateTaxPaid».int o)
    [charge .salesTax s!"Kentucky consumer use tax" (max (gross - credit) 0) id id
       (level := .state) (statute := s!"KRS 139.310; KRS 139.330; {g.year}")]

-- snippet 63207aa0
-- USC-CT-63207aa0 | Hartford FY27 Tax Levy Ordinance
def r_63207aa0 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ctHartfordPropertyFy27» with
  | none => []
  | some o =>
    if !yearOk g || g.year != 2026 then [] else
    [charge .propertyRecurrent s!"Connecticut Hartford FY27 property tax" (pos (TaxKernel.K.«assessedValue».int o)) id (fun x => x * 6995 / 100000)
       (level := .local) (statute := s!"Hartford FY27 Tax Levy Ordinance: 69.95 mills; {g.year}")]

-- snippet 648bedb8
-- USC-NY-648bedb8 | N.Y. Tax Law § 1105(e)
def r_648bedb8 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«nyHotelOccupancyState» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"New York hotel occupancy state sales tax" (pos (TaxKernel.K.«hotelRent».int o)) id (fun x => bpOf x 400)
       (level := .state) (statute := s!"N.Y. Tax Law § 1105(e): 4% state hotel room occupancy sales tax; {g.year}")]

-- snippet 64ec197a
-- USC-CA-64ec197a | Cal. Const. Art. XIII A § 2.1(b); Cal. Rev. & Tax. Code § 69.6
def r_64ec197a (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«caProp19BaseTransfer» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let sold := pos (TaxKernel.K.«soldHomeValue».int o)
    let oldBase := pos (TaxKernel.K.«oldBaseValue».int o)
    let newVal := pos (TaxKernel.K.«newHomeValue».int o)
    let eligible := TaxKernel.K.«age».int o >= 55 || TaxKernel.K.«severelyDisabled».bool o || TaxKernel.K.«disasterVictim».bool o
    let taxable := if eligible then oldBase + max (newVal - sold) 0 else newVal
    [charge .propertyRecurrent s!"California Prop 19 base transfer property tax" taxable id (fun x => bpOf x 100)
       (level := .local) (statute := s!"Cal. Const. Art. XIII A § 2.1(b); Cal. Rev. & Tax. Code § 69.6: 1% on transferred base value; {g.year}")]

-- snippet 64f52735
-- USC-MN-64f52735 | Minn. Stat. § 291.03 subd. 1(b)
def r_64f52735 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«mnEstateBrackets» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .estate s!"Minnesota estate tax" (pos (TaxKernel.K.«taxableEstate».int o)) id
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
  match input g TaxKernel.K.«ctMv20PlusProperty» with
  | none => []
  | some o =>
    if g.year < 2026 then [] else
    let msrp := pos (TaxKernel.K.«vehicleMsrp».int o)
    let age := pos (TaxKernel.K.«vehicleAgeYears».int o)
    let opt := TaxKernel.K.«optionalSchedule».bool o
    let pct :=
      if age >= 20 then (if opt then 15 else 10)
      else if age <= 1 then (if opt then 90 else 85)
      else if age <= 14 then (if opt then 95 else 90) - 5 * age
      else if opt then 20 else 15
    let assessed :=
      if msrp == 0 then 0
      else if age <= 19 then max (bpOf msrp (pct * 100)) 500
      else min (bpOf msrp (pct * 100)) 500
    let millHundredths := min (pos (TaxKernel.K.«localMillRateHundredths».int o)) 3246
    [charge .propertyRecurrent s!"Connecticut 20-plus year motor vehicle property tax" assessed id
       (fun x => x * millHundredths / 100000)
       (level := .local) (statute := s!"Conn. Gen. Stat. § 12-63(b)(7)(A)-(B); P.A. 26-114 § 11; {g.year}")]

-- snippet 69136ba2
-- USC-CA-69136ba2 | Cal. Rev. & Tax. Code §§ 6201, 6275
def r_69136ba2 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«caUseTaxAcquisition» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"California use tax" (pos (TaxKernel.K.«purchasePrice».int o)) id (fun x => bpOf x 725)
       (level := .state) (statute := s!"Cal. Rev. & Tax. Code §§ 6201, 6275: 7.25% statewide use tax; {g.year}")]

-- snippet 6a308214
-- USC-CA-6a308214 | Cal. Rev. & Tax. Code § 34011.2
def r_6a308214 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«caCannabisRetailExcise» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let rateBp := if g.year == 2025 && TaxKernel.K.«quarter».int o == 3 then 1900 else 1500
    [charge .excise s!"California cannabis retail excise tax" (pos (TaxKernel.K.«cannabisRetailSpend».int o)) id (fun x => bpOf x rateBp)
       (level := .state) (statute := s!"Cal. Rev. & Tax. Code § 34011.2: 15% retail excise (19% Q3 2025); {g.year}")]

-- snippet 6b115fab
-- USC-MN-6b115fab | Minn. Stat. § 291.016 subd. 3(a)(2), (b)(4)
def r_6b115fab (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«mnEstateFarmSub» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .estate s!"Minnesota estate tax"
       (pos ((TaxKernel.K.«grossEstate».int o) - 3000000 - min (pos (TaxKernel.K.«qualifiedFarmProperty».int o)) 2000000)) id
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
  match input g TaxKernel.K.«mnDeedTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .transactions s!"Minnesota deed tax" (pos (TaxKernel.K.«netConsideration».int o)) id
       (fun x => if TaxKernel.K.«designatedTransfer».bool o || x <= 3000 then 1 else x * 33 / 10000)
       (level := .state) (statute := s!"Minn. Stat. § 287.21 subd. 1(b): 0.0033 of net consideration over 3000; {g.year}")]

-- snippet 727d7a26
-- USC-CA-727d7a26 | Cal. Rev. & Tax. Code § 40016; Cal. Pub. Util. Code § 890
def r_727d7a26 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«caEnergySurcharge» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let elec := pos (TaxKernel.K.«electricityKwh».int o) * 3 / 10000
    let gas := pos (TaxKernel.K.«gasTherms».int o) * (if g.year == 2025 then 14324 else 12103) / 100000
    [charge .excise s!"California electrical energy and natural gas surcharge" (elec + gas) id id
       (level := .state) (statute := s!"Cal. Rev. & Tax. Code § 40016; Cal. Pub. Util. Code § 890; {g.year}")]

-- snippet 72ec0f8d
-- USC-NE-72ec0f8d | Neb. Rev. Stat. ch. 66, art. 4
def r_72ec0f8d (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«neMotorFuel» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Nebraska motor fuels excise tax" (pos (TaxKernel.K.«motorFuelGallons».int o)) id (fun x => x * 318 / 1000)
       (level := .state) (statute := s!"Neb. Rev. Stat. ch. 66, art. 4: 31.8 cents/gal; {g.year}")]

-- snippet 796a01c0
-- USC-GU-796a01c0 | Guam Pub. L. 36-81; 11 GCA Ch. 26
def r_796a01c0 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«guBusinessPrivilege» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Guam business privilege tax" (pos (TaxKernel.K.«grossReceipts».int o)) id (fun x => if TaxKernel.K.«poker».bool o then bpOf x 800 else if TaxKernel.K.«lecsbEligible».bool o then bpOf (min x 500000) 300 + bpOf (max (x - 500000) 0) 500 else bpOf x 500)
       (level := .state) (statute := s!"11 GCA §§ 26201, 26202(a), 26203.2; Guam Pub. L. 36-81; {g.year}")]

-- snippet 809b27be
-- USC-CA-809b27be | Cal. Rev. & Tax. Code §§ 6051.8, 6357.1
def r_809b27be (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«caDieselSales» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let rateBp := if TaxKernel.K.«qualifiedAg».bool o then 225 else 1300
    [charge .salesTax s!"California diesel fuel sales tax" (pos (TaxKernel.K.«dieselSpend».int o)) id (fun x => bpOf x rateBp)
       (level := .state) (statute := s!"Cal. Rev. & Tax. Code §§ 6051.8, 6357.1: 13.00% diesel (2.25% ag); {g.year}")]

-- snippet 815c39bd
-- USC-US-CNTY-815c39bd | Wake County, NC Fire Tax District Ord. (FY26-FY27); N.C. Gen. Stat. § 69-25.4
def r_815c39bd (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«wakeCountyFireDistrict» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    if !TaxKernel.K.«fireDistrict».bool o then [] else
    [charge .propertyRecurrent s!"Wake County Fire Tax District property tax" (pos (TaxKernel.K.«assessedValue».int o)) id
       (fun x => x * 1225 / 1000000)
       (level := .local) (statute := s!"Wake County Fire Tax District Ord.; N.C. Gen. Stat. § 69-25.4; {g.year}")]

-- snippet 82d7bfad
-- USC-NV-82d7bfad | Nev. Rev. Stat. § 680B.027
def r_82d7bfad (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«nvInsurancePremium» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let rate := if TaxKernel.K.«isRiskRetentionGroup».bool o then 200 else 350
    [charge .excise s!"Nevada insurance premium tax" (pos (TaxKernel.K.«netDirectPremiums».int o)) id (fun x => bpOf x rate)
       (level := .state) (statute := s!"NRS 680B.027: 3.5% net direct premiums, 2% qualified RRG; {g.year}")]

-- snippet 851a493b
-- USC-CA-851a493b | Cal. Const. Art. XIII A § 2(b); Cal. Rev. & Tax. Code § 51(a)(2)
def r_851a493b (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«caProp8DeclineValue» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let base := pos (TaxKernel.K.«factoredBaseValue».int o)
    let mkt := pos (TaxKernel.K.«marketValue».int o)
    [charge .propertyRecurrent s!"California Prop 8 property tax" (min base mkt) id (fun x => bpOf x 100)
       (level := .local) (statute := s!"Cal. Const. Art. XIII A § 2(b); Cal. Rev. & Tax. Code § 51(a)(2): 1% on lesser of factored base or market value; {g.year}")]

-- snippet 85aae615
-- USC-GU-85aae615 | 11 GCA Ch. 26, Ch. 30
def r_85aae615 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«guHotelOccupancy» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    -- 11 GCA § 30101(a)(2)-(3) (Global law united-states-guam-law, current text): 11 % of the rental price from 1 April 1995;
    -- 4 % only for a registered bed and breakfast (A21, 12 Dec 2026; the rule charged 4 % on every hotel stay)
    let rate : Int := if TaxKernel.K.«bedAndBreakfast».bool o then 400 else 1100
    [charge .excise s!"Guam hotel occupancy tax" (pos (TaxKernel.K.«hotelRoomCharges».int o)) id (fun x => bpOf x rate)
       (level := .state) (statute := s!"11 GCA § 30101(a)(2)-(3): 11 % (registered bed and breakfast 4 %); {g.year}")]

-- snippet 86318630
-- USC-US-CITY-86318630 | Nashville Metro Levy Ordinances BL2025 / BL2026
def r_86318630 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«nashvilleProperty» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let ratePer100k := if TaxKernel.K.«usd».bool o then 2814 else 2782
    [charge .propertyRecurrent s!"Nashville-Davidson property tax" (pos (TaxKernel.K.«assessedValue».int o)) id (fun x => x * ratePer100k / 100000)
       (level := .local) (statute := s!"Nashville Metro Levy Ordinances BL2025 / BL2026; {g.year}")]

-- snippet 86b7d30b
-- USC-CA-86b7d30b | Cal. Const. Art. XIII § 1; Cal. Rev. & Tax. Code §§ 106, 441
def r_86b7d30b (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«caBusinessPersonalProperty» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .propertyRecurrent s!"California business personal property tax" (pos (TaxKernel.K.«businessPersonalPropertyValue».int o)) id (fun x => bpOf x 100)
       (level := .local) (statute := s!"Cal. Const. Art. XIII § 1; Cal. Rev. & Tax. Code §§ 106, 441: 1% unsecured roll property tax; {g.year}")]

-- snippet 8c44b805
-- USC-VT-8c44b805 | 24 V.S.A. § 138
def r_8c44b805 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«vtLocalOptionSales» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Vermont municipal local option tax" (pos (TaxKernel.K.«taxableSales».int o)) id (fun x => bpOf x 100)
       (level := .local) (statute := s!"24 V.S.A. § 138; {g.year}")]

-- snippet 8d62d0a8
-- USC-CT-8d62d0a8 | Conn. Gen. Stat. § 12-494(b)(3)
def r_8d62d0a8 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ctDelinquentMortgageConveyance» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .transactions s!"Connecticut delinquent mortgage conveyance tax" (pos (TaxKernel.K.«consideration».int o)) id (fun x => bpOf x 75)
       (level := .state) (statute := s!"Conn. Gen. Stat. § 12-494(b)(3): 0.75% delinquent mortgage deed conveyance tax; {g.year}")]

-- snippet 8dfe9f46
-- USC-CA-8dfe9f46 | Cal. Rev. & Tax. Code § 31002
def r_8dfe9f46 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«caElectronicCigaretteExcise» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"California electronic cigarette excise tax" (pos (TaxKernel.K.«eCigaretteRetailSpend».int o)) id (fun x => bpOf x 1250)
       (level := .state) (statute := s!"Cal. Rev. & Tax. Code § 31002: 12.5% retail sales price; {g.year}")]

-- snippet 8fb4312c
-- USC-ND-8fb4312c | N.D.C.C. Ch. 57-39.5
def r_8fb4312c (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ndFarmMachinery» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"North Dakota farm machinery gross receipts tax" (pos (TaxKernel.K.«grossReceipts».int o)) id (fun x => if TaxKernel.K.«usedEquipment».bool o then 0 else bpOf x 300)
       (level := .state) (statute := s!"N.D.C.C. § 57-39.5-02; {g.year}")]

-- snippet 9285c92a
-- USC-CT-9285c92a | Conn. Gen. Stat. §§ 12-494(a)(1), (b), 12-498(b)(1)-(3)
def r_9285c92a (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ctConveyanceStateExempt» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let c := pos (TaxKernel.K.«consideration».int o)
    let underMin := c < 2000
    let stateEx := TaxKernel.K.«stateOnlyExempt».bool o
    let nonres := TaxKernel.K.«nonResidential».bool o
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
  match input g TaxKernel.K.«caPhoneSurcharge» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"California 911 and 988 telephone surcharge" (pos (TaxKernel.K.«accessLines».int o)) id
       (fun x => x * (if g.year == 2025 then 49 else 46) / 100)
       (level := .state) (statute := s!"Cal. Rev. & Tax. Code §§ 41020, 41028, 42010; {g.year}")]

-- snippet 946def7f
-- USC-SC-946def7f | S.C. Code Title 12 Ch. 20
def r_946def7f (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«scInitialCorporateLicense» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .cit s!"South Carolina initial corporate license fee" (pos (TaxKernel.K.«filings».int o)) id (fun _ => 25)
       (level := .state) (statute := s!"S.C. Code Title 12 Ch. 20: 25 initial corporate license fee Form CL-1; {g.year}")]

-- snippet 968e6ee0
-- USC-CA-968e6ee0 | Cal. Const. Art. XIII § 3(k); Cal. Rev. & Tax. Code § 218
def r_968e6ee0 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«caHomeownersExemption» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let val := pos (TaxKernel.K.«assessedValue».int o)
    let taxable := if TaxKernel.K.«ownerOccupied».bool o then max (val - 7000) 0 else val
    [charge .propertyRecurrent s!"California homeowners exemption property tax" taxable id (fun x => bpOf x 100)
       (level := .local) (statute := s!"Cal. Const. Art. XIII § 3(k); Cal. Rev. & Tax. Code § 218: 1% after $7,000 homeowners exemption; {g.year}")]

-- snippet 985267a4
-- USC-CT-985267a4 | Conn. Gen. Stat. § 12-646a(a)-(b)
def r_985267a4 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ctFarmLandGift» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let fmv := pos (TaxKernel.K.«fairMarketValue».int o)
    let farm := pos (TaxKernel.K.«farmUseValue».int o)
    let lin := TaxKernel.K.«linealDescendant».bool o
    let recapture := TaxKernel.K.«soldWithin10Years».bool o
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
  match input g TaxKernel.K.«scRentalCommunicationsSales» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"South Carolina rental and communications sales tax"
       (pos (TaxKernel.K.«rentalReceipts».int o + TaxKernel.K.«communicationsReceipts».int o + TaxKernel.K.«leaseReceipts».int o)) id (fun x => bpOf x 600)
       (level := .state) (statute := s!"S.C. Code Title 12 Ch. 36: 6% tax on rentals, leases, communications; {g.year}")]

-- snippet 9a281933
-- USC-CT-9a281933 | Conn. Gen. Stat. § 12-391(d)(2), (g)(9)
def r_9a281933 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ctResidentEstateApportioned» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let gross := pos (TaxKernel.K.«grossEstate».int o)
    let outState := min (pos (TaxKernel.K.«outOfStateRealAndTangible».int o)) gross
    let excl := if g.year == 2025 then 13990000 else 15000000
    let preCredit := min (bpOf (pos (gross - excl)) 1200) 15000000
    let reduction := if gross > 0 then preCredit * outState / gross else 0
    [charge .estate s!"Connecticut resident estate tax with out-of-state property reduction" gross id
       (fun _ => pos (preCredit - reduction))
       (level := .state) (statute := s!"Conn. Gen. Stat. § 12-391(d)(2), (g)(9); {g.year}")]

-- snippet 9b06828c
-- USC-NY-9b06828c | N.Y. Tax Law art. 28 (§ 1105)
def r_9b06828c (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«nyStateSalesTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"New York state sales and use tax" (pos (TaxKernel.K.«retailPurchase».int o)) id (fun x => bpOf x 400)
       (level := .state) (statute := s!"N.Y. Tax Law § 1105: 4% state sales and use tax; {g.year}")]

-- snippet 9fd13651
-- USC-NY-9fd13651 | N.Y. Tax Law art. 29 (§§ 1201-1210)
def r_9fd13651 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«nyLocalSales» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let amt := pos (TaxKernel.K.«retailPurchase».int o)
    let num :=
      if TaxKernel.K.«isNycOrYonkers».bool o then 4875
      else if TaxKernel.K.«isErie».bool o then 4750
      else if TaxKernel.K.«isSaratogaWarrenWashington».bool o then 3000
      else 4000
    [charge .salesTax s!"New York local county and city sales tax" amt id (fun x => x * num / 100000)
       (level := .local) (statute := s!"N.Y. Tax Law §§ 1201-1210; NY DTF Pub 718 (2/25); {g.year}")]

-- snippet a1409efd
-- USC-CT-a1409efd | Conn. Gen. Stat. § 12-214(a)-(b)
def r_a1409efd (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ctCorpIncomeTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let netInc := pos (TaxKernel.K.«netIncome».int o)
    let fedGross := pos (TaxKernel.K.«federalGrossIncome».int o)
    let baseTax := bpOf netInc 750
    let surtax := if baseTax > 250 && fedGross >= 100000000 then bpOf baseTax 1000 else 0
    [charge .cit s!"Connecticut corporation business income tax" netInc id
       (fun _ => max (baseTax + surtax) 250)
       (level := .state) (statute := s!"Conn. Gen. Stat. § 12-214(a)-(b): 7.5% net income, 10% surtax if >= $100M gross income, $250 minimum; {g.year}")]

-- snippet a4f10e2a
-- USC-NY-a4f10e2a | N.Y. Tax Law § 1104
def r_a4f10e2a (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«nyNycHotelUnitFee» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"New York City hotel unit fee" (pos (TaxKernel.K.«unitDays».int o)) id (fun x => x * 150 / 100)
       (level := .state) (statute := s!"N.Y. Tax Law § 1104: $1.50 per hotel unit per day in NYC; {g.year}")]

-- snippet a64ba0f1
-- USC-NV-a64ba0f1 | Nev. Rev. Stat. § 370.165
def r_a64ba0f1 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«nvCigaretteTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let p20 := pos (TaxKernel.K.«packs20».int o)
    let p25 := pos (TaxKernel.K.«packs25».int o)
    [charge .excise s!"Nevada cigarette tax" (p20 + p25) id (fun _ => (p20 * 180 + p25 * 225) / 100)
       (level := .state) (statute := s!"NRS 370.165: $1.80/20-pack, $2.25/25-pack; {g.year}")]

-- snippet a7a279e3
-- USC-KY-a7a279e3 | KRS 132.020(1)(a)
def r_a7a279e3 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«kyStateRealProperty» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .propertyRecurrent s!"Kentucky state real property tax" (pos (TaxKernel.K.«assessedValue».int o)) id (fun x => x * 109 / 100000)
       (level := .state) (statute := s!"KRS 132.020(1)(a): 10.9 cents per 100; {g.year}")]

-- snippet aa14208b
-- USC-CT-aa14208b | Conn. Gen. Stat. § 12-391(e)(1)(D), (g)(9)
def r_aa14208b (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ctNonresidentEstate» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let gross := pos (TaxKernel.K.«grossEstate».int o)
    let ctSitus := min (pos (TaxKernel.K.«ctSitusProperty».int o)) gross
    let priorGift := pos (TaxKernel.K.«priorCtGiftTaxPost2005».int o)
    let post2016 := pos (TaxKernel.K.«priorCtGiftTaxPost2016».int o)
    let cap := pos (15000000 - post2016)
    let excl := if g.year == 2025 then 13990000 else 15000000
    -- § 12-391(e)(1)(D): the schedule tax is multiplied by the Connecticut fraction, the gift-tax credit is taken,
    -- and the tax payable may not exceed $15,000,000 reduced by gift taxes paid for gifts on or after 1 Jan 2016.
    let scheduleTax := bpOf (pos (gross - excl)) 1200
    let apportioned := if gross > 0 then scheduleTax * ctSitus / gross else 0
    [charge .estate s!"Connecticut nonresident estate tax" ctSitus id
       (fun _ => min (pos (apportioned - priorGift)) cap)
       (level := .state) (statute := s!"Conn. Gen. Stat. § 12-391(e)(1)(D), (g)(9); {g.year}")]

-- snippet ab9f54cb
-- USC-VT-ab9f54cb | 32 V.S.A. Ch. 231
def r_ab9f54cb (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«vtPropertyTransfer» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .transactions s!"Vermont property transfer tax" (pos (TaxKernel.K.«price».int o)) id (fun x => if TaxKernel.K.«primaryResidence».bool o then bpOf (min x 200000) 50 + bpOf (max (x - 200000) 0) 147 else if TaxKernel.K.«secondHome».bool o then bpOf x 362 else bpOf x 147)
       (level := .state) (statute := s!"32 V.S.A. Ch. 231 (§§ 9602, 9602a); {g.year}")]

-- snippet b046da6f
-- USC-GU-b046da6f | 11 GCA §§ 20101, 20103, 20104
def r_b046da6f (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«guDocumentsTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .transactions s!"Guam realty conveyance documents tax" (pos (TaxKernel.K.«netConsideration».int o)) id (fun x => if x == 0 then 0 else ((x + 999) / 1000) * 5 / 2)
       (level := .state) (statute := s!"11 GCA §§ 20101, 20103, 20104; {g.year}")]

-- snippet b4b9d1b3
-- USC-CA-b4b9d1b3 | Cal. Rev. & Tax. Code §§ 38115, 47010; Cal. Health & Safety Code § 25215.25
def r_b4b9d1b3 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«caResourceExcise» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let timber := bpOf (pos (TaxKernel.K.«timberStumpageValue».int o)) 290
    let battery := pos (TaxKernel.K.«leadAcidBatteries».int o) * 2 + pos (TaxKernel.K.«leadAcidBatteriesMfr».int o) * 2
    let ust := pos (TaxKernel.K.«ustGallons».int o) * 2 / 100
    let mt := pos (TaxKernel.K.«lithiumMetricTons».int o)
    let r1 := if g.year == 2025 then 413 else 425
    let r2 := if g.year == 2025 then 620 else 638
    let r3 := if g.year == 2025 then 826 else 851
    let lithium := min mt 20000 * r1 + min (max (mt - 20000) 0) 10000 * r2 + max (mt - 30000) 0 * r3
    [charge .excise s!"California timber, battery, UST, and lithium excise" (timber + battery + ust + lithium) id id
       (level := .state) (statute := s!"Cal. Rev. & Tax. Code §§ 38115, 47010; Cal. Health & Safety Code § 25215.25; {g.year}")]

-- snippet b738c2eb
-- USC-CT-b738c2eb | Hartford FY26 & FY27 Tax Levy Ordinances
def r_b738c2eb (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ctHartfordMotorVehicle» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .propertyRecurrent s!"Connecticut Hartford motor vehicle property tax" (pos (TaxKernel.K.«assessedValue».int o)) id (fun x => x * 3246 / 100000)
       (level := .local) (statute := s!"Hartford FY26 & FY27 Tax Levy Ordinances: 32.46 mills MV tax; {g.year}")]

-- snippet b86f3d97
-- USC-DC-b86f3d97 | D.C. Code § 47-1807.02
def r_b86f3d97 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«dcCorpFranchise» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .cit s!"District of Columbia corporation franchise tax" (pos (TaxKernel.K.«taxableIncome».int o)) id (fun x => max (bpOf x 825) (if pos (TaxKernel.K.«grossReceipts».int o - 1000000) == 0 then 250 else 1000))
       (level := .state) (statute := s!"D.C. Code § 47-1807.02(a)(8), (b); {g.year}")]

-- snippet ba39040d
-- USC-CT-ba39040d | Conn. Gen. Stat. § 12-408(1)(A), § 12-411(1)(A)
def r_ba39040d (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ctGeneralSales» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Connecticut general sales and use tax" (pos (TaxKernel.K.«grossReceipts».int o)) id (fun x => bpOf x 635)
       (level := .state) (statute := s!"Conn. Gen. Stat. §§ 12-408(1)(A), 12-411(1)(A): 6.35%; {g.year}")]

-- snippet bba2e57b
-- USC-SC-bba2e57b | S.C. Code Title 12 Ch. 36
def r_bba2e57b (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«scGeneralSales» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"South Carolina general sales and use tax" (pos (TaxKernel.K.«taxableSales».int o)) id (fun x => bpOf x 600)
       (level := .state) (statute := s!"S.C. Code Title 12 Ch. 36: 6% statewide sales and use tax; {g.year}")]

-- snippet bc0ac61d
-- USC-IA-bc0ac61d | Iowa Code § 423.2(2)
def r_bc0ac61d (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«iaUtilitiesCommunicationsSales» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Iowa utilities and communications sales tax" (pos (TaxKernel.K.«price».int o)) id (fun x => bpOf x 600)
       (level := .state) (statute := s!"Iowa Code § 423.2(2): 6% utilities and communications sales tax; {g.year}")]

-- snippet bd67e25a
-- USC-CT-bd67e25a | Conn. Gen. Stat. § 12-63(b)(7)(A); P.A. 25-2 § 2
def r_bd67e25a (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ctDefaultMvProperty» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let msrp := pos (TaxKernel.K.«vehicleMsrp».int o)
    let age := pos (TaxKernel.K.«vehicleAgeYears».int o)
    let pct :=
      if age <= 1 then 85
      else if age <= 14 then 90 - 5 * age
      else 15
    let assessed :=
      if msrp == 0 then 0
      else if g.year <= 2025 || age <= 19 then max (bpOf msrp (pct * 100)) 500
      else min (bpOf msrp 1000) 500
    let millHundredths := min (pos (TaxKernel.K.«localMillRateHundredths».int o)) 3246
    [charge .propertyRecurrent s!"Connecticut default motor vehicle property tax" assessed id
       (fun x => x * millHundredths / 100000)
       (level := .local) (statute := s!"Conn. Gen. Stat. § 12-63(b)(7)(A); P.A. 25-2 § 2; {g.year}")]

-- snippet c1780e5e
-- USC-NV-c1780e5e | Nev. Rev. Stat. § 369.330
def r_c1780e5e (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«nvLiquorTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let malt := pos (TaxKernel.K.«maltGallons».int o)
    let lowW := pos (TaxKernel.K.«lowWineGallons».int o)
    let highW := pos (TaxKernel.K.«highWineGallons».int o)
    let spirits := pos (TaxKernel.K.«spiritsGallons».int o)
    [charge .excise s!"Nevada liquor excise tax" (malt + lowW + highW + spirits) id
       (fun _ => (malt * 16 + lowW * 70 + highW * 130 + spirits * 360) / 100)
       (level := .state) (statute := s!"NRS 369.330: $0.16 malt, $0.70/1.30/3.60 per gallon; {g.year}")]

-- snippet c2a5a15b
-- USC-CT-c2a5a15b | Conn. Gen. Stat. § 7-339r; Hartford FY26 & FY27 Levy Ordinances
def r_c2a5a15b (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ctHartfordSsd» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .propertyRecurrent s!"Connecticut Hartford special services district tax" (pos (TaxKernel.K.«assessedValue».int o)) id
       (fun x =>
         if TaxKernel.K.«columbiaSt».bool o then (if g.year == 2025 then x * 307 / 100000 else x * 230 / 100000)
         else if TaxKernel.K.«bid».bool o then (if g.year == 2025 then x * 16648 / 10000000 else x * 17294 / 10000000)
         else if TaxKernel.K.«parkville».bool o then (if g.year == 2025 then x * 200 / 100000 else 0)
         else x * 350 / 100000)
       (level := .local) (statute := s!"Conn. Gen. Stat. § 7-339r; Hartford SSD Levy Ordinances; {g.year}")]

-- snippet c4570196
-- USC-CA-c4570196 | Cal. Const. Art. XIII A § 2.1(c); Cal. Rev. & Tax. Code § 63.2
def r_c4570196 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«caProp19ParentChild» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let mkt := pos (TaxKernel.K.«inheritedHomeValue».int o)
    let base := pos (TaxKernel.K.«parentBaseValue».int o)
    let taxable := if TaxKernel.K.«childOccupies».bool o then base + max (mkt - base - 1044586) 0 else mkt
    [charge .propertyRecurrent s!"California Prop 19 parent-child property tax" taxable id (fun x => bpOf x 100)
       (level := .local) (statute := s!"Cal. Const. Art. XIII A § 2.1(c); Cal. Rev. & Tax. Code § 63.2: 1% on Prop 19 taxable value; {g.year}")]

-- snippet c4b78aa2
-- USC-CT-c4b78aa2 | Conn. Gen. Stat. § 12-63(b)(7)(B); Hartford Mun. Code § 32-29
def r_c4b78aa2 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ctOptionalMvProperty» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let msrp := pos (TaxKernel.K.«vehicleMsrp».int o)
    let age := pos (TaxKernel.K.«vehicleAgeYears».int o)
    let pct :=
      if age <= 1 then 90
      else if age <= 14 then 95 - 5 * age
      else 20
    let assessed :=
      if msrp == 0 then 0
      else if g.year <= 2025 || age <= 19 then max (bpOf msrp (pct * 100)) 500
      else min (bpOf msrp 1500) 500
    let rawMill := pos (TaxKernel.K.«localMillRateHundredths».int o)
    let millHundredths := if rawMill == 0 then 3246 else min rawMill 3246
    [charge .propertyRecurrent s!"Connecticut optional motor vehicle property tax" assessed id
       (fun x => x * millHundredths / 100000)
       (level := .local) (statute := s!"Conn. Gen. Stat. § 12-63(b)(7)(B); Hartford Mun. Code § 32-29; {g.year}")]

-- snippet c62e0d7d
-- USC-ME-c62e0d7d | 36 M.R.S. § 4365
def r_c62e0d7d (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«meCigaretteExcise» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Maine cigarette excise tax" (pos (TaxKernel.K.«cigarettePacks».int o)) id
       (fun x => if g.year == 2025 then x * 2 else x * 350 / 100)
       (level := .state) (statute := s!"36 M.R.S. § 4365 (PL 2025 c. 388 Pt. E § 1); {g.year}")]

-- snippet c75b1509
-- USC-US-CITY-c75b1509 | NYC Admin. Code § 11-2102(a); N.Y. Tax Law § 1201(b)
def r_c75b1509 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«nycRpttResidential» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .transactions s!"New York City residential real property transfer tax" (pos (TaxKernel.K.«price».int o)) id
       (fun x => if x <= 25000 then 0 else if x <= 500000 then x / 100 else x * 1425 / 100000)
       (level := .local) (statute := s!"NYC Admin. Code § 11-2102(a); N.Y. Tax Law § 1201(b); {g.year}")]

-- snippet c7ec450a
-- USC-CA-c7ec450a | Cal. Rev. & Tax. Code § 6480.1
def r_c7ec450a (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«caFuelSalesPrepayment» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let mills := if TaxKernel.K.«isDiesel».bool o then (if g.year == 2025 then 385 else 425) else (if g.year == 2025 then 75 else 80)
    [charge .salesTax s!"California fuel sales tax prepayment" (pos (TaxKernel.K.«wholesaleGallons».int o)) id (fun x => x * mills / 1000)
       (level := .state) (statute := s!"Cal. Rev. & Tax. Code § 6480.1: fuel sales tax prepayment per gallon; {g.year}")]

-- snippet c8568e0e
-- USC-IA-c8568e0e | Iowa Code § 423.2(1)(a)(1)-(5)
def r_c8568e0e (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«iaSpecifiedServicesSales» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Iowa specified services and warranties sales tax" (pos (TaxKernel.K.«price».int o)) id (fun x => bpOf x 600)
       (level := .state) (statute := s!"Iowa Code § 423.2(1)(a)(1)-(5): 6% sales tax; {g.year}")]

-- snippet cdc677aa
-- USC-VT-cdc677aa | 32 V.S.A. § 5836
def r_cdc677aa (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«vtBankFranchise» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .cit s!"Vermont bank franchise tax" (pos (TaxKernel.K.«monthlyDeposits».int o)) id (fun x => x * 1152 / 1000000)
       (level := .state) (statute := s!"32 V.S.A. § 5836; {g.year}")]

-- snippet d08c2418
-- USC-US-CNTY-d08c2418 | Wake County, NC FY 2026 Budget Ordinance; N.C. Gen. Stat. § 153A-149
def r_d08c2418 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«wakeCountyPropertyFy26» with
  | none => []
  | some o =>
    if g.year != 2025 then [] else
    [charge .propertyRecurrent s!"Wake County General Fund property tax" (pos (TaxKernel.K.«assessedValue».int o)) id
       (fun x => x * 5171 / 1000000)
       (level := .local) (statute := s!"Wake County FY 2026 Budget Ordinance; N.C. Gen. Stat. § 153A-149; {g.year}")]

-- snippet d31e4953
-- USC-CT-d31e4953 | Conn. Gen. Stat. § 12-494(a)(2)
def r_d31e4953 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ctMunicipalConveyance» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .transactions s!"Connecticut municipal real estate conveyance tax"
       (pos (if TaxKernel.K.«consideration».int o >= 2000 then TaxKernel.K.«consideration».int o else 0)) id (fun x => bpOf x 25)
       (level := .local) (statute := s!"Conn. Gen. Stat. § 12-494(a)(2): 0.25% municipal conveyance tax; {g.year}")]

-- snippet d5a80f16
-- USC-CT-d5a80f16 | Conn. Gen. Stat. § 12-504a(b)
def r_d5a80f16 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ctOpenSpaceRecapture» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let yr := TaxKernel.K.«ownershipYear».int o
    let rateBp := if yr >= 1 && yr <= 10 then (11 - yr) * 100 else 0
    [charge .transactions s!"Connecticut open space land recapture conveyance tax"
       (pos (if rateBp > 0 then TaxKernel.K.«consideration».int o else 0)) id (fun x => bpOf x rateBp)
       (level := .state) (statute := s!"Conn. Gen. Stat. § 12-504a(b): 10-year declining recapture tax; {g.year}")]

-- snippet d7a7cf47
-- USC-US-CITY-d7a7cf47 | N.Y. Tax Law § 1210; NYC Admin. Code § 11-2002
def r_d7a7cf47 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«nycLocalSales» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"New York City local sales and use tax" (pos (TaxKernel.K.«amount».int o)) id (fun x => bpOf x 450)
       (level := .local) (statute := s!"N.Y. Tax Law § 1210; NYC Admin. Code § 11-2002; {g.year}")]

-- snippet da97ea48
-- USC-DC-da97ea48 | D.C. Code § 47-2202(a); § 47-2002(a)(1)-(8)
def r_da97ea48 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«dcCompensatingUse» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    -- D.C. Code § 47-2202(a)(1) (current text): use tax on parking "12% of the gross receipt" (A9 law fix 2026-12-11: was
    -- 18 %, the sales tax rate of § 47-2002(a)(1))
    [charge .salesTax s!"District of Columbia compensating use tax" (pos (TaxKernel.K.«amount».int o)) id (fun x => bpOf x (if TaxKernel.K.«parking».bool o then 1200 else if TaxKernel.K.«offPremAlcohol».bool o then 1025 else if TaxKernel.K.«lodging@flag».bool o then 1020 else if TaxKernel.K.«meals@flag».bool o then 900 else 600))
       (level := .state) (statute := s!"D.C. Code §§ 47-2202(a), 47-2002(a); {g.year}")]

-- snippet db93460c
-- USC-US-CITY-db93460c | Chicago Mun. Code Ch. 4-156
def r_db93460c (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«chicagoAmusement» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Chicago amusement tax" (pos (TaxKernel.K.«ticketPrice».int o)) id (fun x => bpOf x 900)
       (level := .local) (statute := s!"Chicago Mun. Code Ch. 4-156; {g.year}")]

-- snippet e26da004
-- USC-CO-e26da004 | Colo. Rev. Stat. § 39-27-102
def r_e26da004 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«coMotorFuel» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Colorado gasoline excise tax" (pos (TaxKernel.K.«gasolineGallons».int o)) id (fun x => x * 22 / 100)
       (level := .state) (statute := s!"Colo. Rev. Stat. § 39-27-102: $0.22/gal; {g.year}")]

-- snippet e4ce8ba6
-- USC-SC-e4ce8ba6 | S.C. Code §§ 12-36-2620 to 12-36-2646
def r_e4ce8ba6 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«scSeniorPersonalSales» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"South Carolina senior personal-use sales tax" (pos (TaxKernel.K.«taxableSales».int o)) id
       (fun x => bpOf x (if TaxKernel.K.«age».int o >= 85 then 500 else 600))
       (level := .state) (statute := s!"S.C. Code §§ 12-36-2620 to 12-36-2646: 5% age 85+ personal-use sales tax; {g.year}")]

-- snippet e5306ad3
-- USC-US-CITY-e5306ad3 | Culver City Mun. Code § 3.08.400 (Measure RE)
def r_e5306ad3 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«culverCityRptt» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .transactions s!"Culver City real property transfer tax" (pos (TaxKernel.K.«price».int o)) id
       (fun x =>
         if TaxKernel.K.«nonprofitAffordable».bool o then bpOf x 45
         else
           bpOf (min x 1500000) 45
           + bpOf (min (max (x - 1500000) 0) 1500000) 150
           + bpOf (min (max (x - 3000000) 0) 7000000) 300
           + bpOf (max (x - 10000000) 0) 400)
       (level := .local) (statute := s!"Culver City Mun. Code § 3.08.400(A)-(C); {g.year}")]

-- snippet e6f68742
-- USC-NV-e6f68742 | Nev. Rev. Stat. § 368A.200
def r_e6f68742 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«nvLiveEntertainment» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    if TaxKernel.K.«capacity».int o < 200 then [] else
    [charge .excise s!"Nevada live entertainment tax" (pos (TaxKernel.K.«admissionCharges».int o)) id (fun x => bpOf x 900)
       (level := .state) (statute := s!"NRS 368A.200: 9% admission charge (200+ capacity); {g.year}")]

-- snippet e73b9bb4
-- USC-CA-e73b9bb4 | Cal. Pub. Res. Code § 42885
def r_e73b9bb4 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«caTireFee» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"California tire fee" (pos (TaxKernel.K.«newTiresPurchased».int o)) id (fun x => x * 175 / 100)
       (level := .state) (statute := s!"Cal. Pub. Res. Code § 42885: $1.75 per new tire; {g.year}")]

-- snippet e889d009
-- USC-CA-e889d009 | Cal. Rev. & Tax. Code §§ 6203(c)(4), 6041, 7262
def r_e889d009 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«caRemoteSellerSales» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let sales := pos (TaxKernel.K.«caSales».int o)
    if sales <= 500000 then [] else
    [charge .salesTax s!"California remote seller use tax" sales id (fun x => bpOf x 725)
       (level := .state) (statute := s!"Cal. Rev. & Tax. Code §§ 6203(c)(4), 6041, 7262: 7.25% above $500,000 CA sales; {g.year}")]

-- snippet e8dcb535
-- USC-KY-e8dcb535 | KRS 138.140; KRS 138.143
def r_e8dcb535 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«kyCigaretteExcise» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Kentucky cigarette excise tax" (pos (TaxKernel.K.«cigarettePacks».int o)) id (fun x => x * 110 / 100)
       (level := .state) (statute := s!"KRS 138.140: $1.10 per 20-pack; {g.year}")]

-- snippet ee188a1f
-- USC-US-KY-ee188a1f | KRS 139.200(2)(c)1; 103 KAR 28:010
def r_ee188a1f (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«kyAdmissions» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Kentucky admissions sales tax" (pos (TaxKernel.K.«admissions».int o)) id
       (fun x => if TaxKernel.K.«horseTrackKrs230».bool o then 0 else bpOf x 600)
       (level := .state) (statute := s!"KRS 139.200(2)(c)1; 103 KAR 28:010; {g.year}")]

-- snippet ee5342ba
-- USC-CA-ee5342ba | Cal. Rev. & Tax. Code §§ 64(c), 64(d)
def r_ee5342ba (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«caEntityChangeInControl» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let mkt := pos (TaxKernel.K.«realEstateValue».int o)
    let base := pos (TaxKernel.K.«priorBaseValue».int o)
    let taxable := if TaxKernel.K.«entityOwnershipAcquiredPct».int o > 50 then mkt else base
    [charge .propertyRecurrent s!"California entity reassessment property tax" taxable id (fun x => bpOf x 100)
       (level := .local) (statute := s!"Cal. Rev. & Tax. Code §§ 64(c), 64(d): 1% property tax after >50% control transfer; {g.year}")]

-- snippet f07aada5
-- USC-NV-f07aada5 | Nev. Rev. Stat. §§ 375.020, 375.070
def r_f07aada5 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«nvRealPropertyTransfer» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let val := pos (TaxKernel.K.«value».int o)
    if val <= 100 then [] else
    let rateCents := if TaxKernel.K.«isClark».bool o then 255 else if TaxKernel.K.«isWashoeOrChurchill».bool o then 205 else 195
    [charge .transactions s!"Nevada real property transfer tax" val id (fun x => ((x + 499) / 500) * rateCents / 100)
       (level := .state) (statute := s!"NRS 375.020, 375.070: $1.95/$2.05/$2.55 per $500; {g.year}")]

-- snippet f1fb9893
-- USC-CT-f1fb9893 | Conn. Gen. Stat. § 12-219(a)
def r_f1fb9893 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ctCorpCapitalTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let capBase := pos (TaxKernel.K.«capitalBase».int o)
    let netInc := pos (TaxKernel.K.«netIncome».int o)
    -- A9, 11 Dec 2026: C.G.S. § 12-219(a)(1)(C)-(F) (cga.ct.gov current text): 2.1 mills for the 2025 income year,
    -- 1.6 mills for 2026, 1.1 mills for 2027, zero from 2028 (was 2.1 mills for every year)
    let capBp := if g.year ≤ 2025 then 21 else if g.year == 2026 then 16 else if g.year == 2027 then 11 else 0
    let capTax := min (bpOf capBase capBp) 1000000
    let incTax := bpOf netInc 750
    [charge .cit s!"Connecticut corporation capital base tax" capBase id
       (fun _ => max (max capTax incTax) 250)
       (level := .state) (statute := s!"Conn. Gen. Stat. § 12-219(a)(1): {capBp / 10}.{capBp % 10} mills/$1 capital base capped at $1,000,000, $250 minimum; {g.year}")]

-- snippet f23ca0c2
-- USC-CA-f23ca0c2 | Cal. Rev. & Tax. Code § 6377.1
def r_f23ca0c2 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«caQualifiedMfgEquip» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"California manufacturing equipment sales tax" (pos (TaxKernel.K.«qualifiedMfgEquipment».int o)) id
       (fun x => (min x 200000000) * 33125 / 1000000 + bpOf (max (x - 200000000) 0) 725)
       (level := .state) (statute := s!"Cal. Rev. & Tax. Code § 6377.1: 3.3125% up to $200M (3.9375% exemption from 7.25%); {g.year}")]

-- snippet f4fd18e8
-- USC-MN-f4fd18e8 | Minn. Stat. § 297B.02
def r_f4fd18e8 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«mnMotorVehicleSales» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Minnesota motor vehicle sales tax" (pos (TaxKernel.K.«purchasePrice».int o)) id
       (fun x => if TaxKernel.K.«collectorVehicle».bool o then 150 else if TaxKernel.K.«olderPassengerAuto».bool o then 10 else x * 6875 / 100000)
       (level := .state) (statute := s!"Minn. Stat. § 297B.02: 6.875% motor vehicle sales tax; {g.year}")]

-- snippet f53730a3
-- USC-VT-f53730a3 | 32 V.S.A. § 5832
def r_f53730a3 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«vtCorpIncome» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    -- 32 V.S.A. § 5832(2)(C)-(D) (current text): "$0.00–$500,000.00" -> $100, "$500,001.00–$1,000,000.00" -> $500 (A9 law
    -- fix 2026-12-11: the $500 tier started at 500,000 instead of 500,001)
    [charge .cit s!"Vermont corporate income tax" (pos (TaxKernel.K.«netIncome».int o)) id (fun x => max (bpOf (min x 10000) 600 + bpOf (min (max (x - 10000) 0) 15000) 700 + bpOf (max (x - 25000) 0) 850) (if TaxKernel.K.«smallFarm».bool o then 75 else if !(pos (TaxKernel.K.«grossReceipts».int o - 300000000) == 0) then 100000 else if !(pos (TaxKernel.K.«grossReceipts».int o - 5000000) == 0) then 6000 else if !(pos (TaxKernel.K.«grossReceipts».int o - 1000000) == 0) then 2000 else if !(pos (TaxKernel.K.«grossReceipts».int o - 500000) == 0) then 500 else 100))
       (level := .state) (statute := s!"32 V.S.A. § 5832; {g.year}")]

-- snippet f5c0a26b
-- USC-MN-f5c0a26b | Minn. Stat. § 297A.62 subd. 1, 1a
def r_f5c0a26b (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«mnGeneralSales» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Minnesota general sales and use tax" (pos (TaxKernel.K.«taxablePurchases».int o)) id (fun x => x * 6875 / 100000)
       (level := .state) (statute := s!"Minn. Stat. § 297A.62 subd. 1, 1a: 6.875%; {g.year}")]

-- snippet f5e50761
-- USC-CA-f5e50761 | Cal. Pub. Res. Code § 4629.5
def r_f5e50761 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«caLumberAssessment» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"California lumber products assessment" (pos (TaxKernel.K.«lumberPurchase».int o)) id (fun x => bpOf x 100)
       (level := .state) (statute := s!"Cal. Pub. Res. Code § 4629.5: 1% on retail lumber purchases; {g.year}")]

-- snippet f8c94f40
-- USC-VT-f8c94f40 | 32 V.S.A. § 7402
def r_f8c94f40 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«vtEstate» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .estate s!"Vermont estate tax" (pos (TaxKernel.K.«taxableEstate».int o)) id (fun x => bpOf (max (x - 5000000) 0) 1600)
       (level := .state) (statute := s!"32 V.S.A. §§ 7402, 7442a(b); {g.year}")]

-- snippet fd259c27
-- USC-ND-fd259c27 | N.D.C.C. Ch. 57-40.2
def r_fd259c27 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ndUseTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"North Dakota state use tax" (pos (TaxKernel.K.«purchasePrice».int o)) id (fun x => bpOf x (if TaxKernel.K.«manufacturedHome».bool o then 300 else 500))
       (level := .state) (statute := s!"N.D.C.C. § 57-40.2-02.1; {g.year}")]

-- snippet fd93f3cc
-- USC-CT-fd93f3cc | Conn. Gen. Stat. § 12-435
def r_fd93f3cc (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ctAlcoholExcise» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let beer := pos (TaxKernel.K.«beerGallons».int o)
    let cider := pos (TaxKernel.K.«ciderGallons».int o)
    let stillWine := pos (TaxKernel.K.«stillWineGallons».int o)
    let sparklingWine := pos (TaxKernel.K.«sparklingWineGallons».int o)
    let liquor := pos (TaxKernel.K.«liquorGallons».int o)
    let coolers := pos (TaxKernel.K.«coolerGallons».int o)
    let base := beer + cider + stillWine + sparklingWine + liquor + coolers
    [charge .excise s!"Connecticut alcoholic beverages excise tax" base id
       (fun _ => (beer * 20 + cider * 26 + stillWine * 79 + sparklingWine * 198 + liquor * 594 + coolers * 271) / 100)
       (level := .state) (statute := s!"Conn. Gen. Stat. § 12-435: beer $0.20/gal, cider $0.26/gal, still wine $0.79/gal, sparkling $1.98/gal, liquor $5.94/gal, coolers $2.71/gal; {g.year}")]

-- snippet ff1a39d9
-- USC-US-CITY-ff1a39d9 | Chicago Mun. Code Ch. 3-26, Ch. 3-43
def r_ff1a39d9 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«chicagoWaterTire» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Chicago bottled water tax" (pos (TaxKernel.K.«bottles».int o)) id (fun x => x * 5 / 100)
       (level := .local) (statute := s!"Chicago Mun. Code Ch. 3-26; {g.year}"),
     charge .excise s!"Chicago tire fee" (pos (TaxKernel.K.«tires».int o)) id (fun x => x)
       (level := .local) (statute := s!"Chicago Mun. Code Ch. 3-43; {g.year}")]

-- snippet ff2b6012
-- USC-NV-ff2b6012 | Nev. Rev. Stat. ch. 444A
def r_ff2b6012 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«nvTireSurcharge» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Nevada tire surcharge fee" (pos (TaxKernel.K.«tiresSold».int o)) id (fun x => x)
       (level := .state) (statute := s!"NRS ch. 444A: $1.00 per new vehicle tire (12 in. or larger); {g.year}")]

-- snippet 14f21b32
-- USC-ND-14f21b32 | N.D.C.C. §§ 57-38.5-03, 57-38.6-03
def r_14f21b32 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ndSeedAgCredits» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let taxBefore := pos (TaxKernel.K.«taxBeforeCredits».int o)
    let seedCredit := min (bpOf (pos (TaxKernel.K.«seedCapitalInvestment».int o)) 4500) 112500
    let agRemLifetime := pos (250000 - pos (TaxKernel.K.«priorAgLifetimeCredit».int o))
    let agCredit := min (min (bpOf (pos (TaxKernel.K.«agBusinessInvestment».int o)) 3000) 50000) agRemLifetime
    [charge .cit s!"North Dakota corporate tax after seed and ag credits" taxBefore id
       (fun _ => pos (taxBefore - (seedCredit + agCredit)))
       (level := .state) (statute := s!"N.D.C.C. §§ 57-38.5-03, 57-38.6-03: 45% seed capital credit (max $112,500/yr) and 30% ag business investment credit (max $50,000/yr, $250,000 lifetime); {g.year}")]

-- snippet 15f69ea9
-- USC-ND-15f69ea9 | N.D.C.C. §§ 57-63-02, 57-63-03
def r_15f69ea9 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ndIcfIidProviderAssessment» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let beds := pos (TaxKernel.K.«licensedBeds».int o)
    let aggRev := pos (TaxKernel.K.«aggregateGrossRevenues».int o)
    let totalBeds := pos (TaxKernel.K.«totalStateLicensedBeds».int o)
    let reqRate := pos (TaxKernel.K.«annualPerBedAssessment».int o)
    let capPerBed := if totalBeds > 0 then bpOf aggRev 150 / totalBeds else reqRate
    let ratePerBed := min reqRate capPerBed
    [charge .excise s!"North Dakota ICF-IID provider assessment" beds id
       (fun x => x * ratePerBed)
       (level := .state) (statute := s!"N.D.C.C. §§ 57-63-02, 57-63-03: ICF-IID per-bed assessment capped at 1.5% of aggregate gross revenues / total licensed beds; {g.year}")]

-- snippet 17b458f7
-- USC-NV-17b458f7 | NRS 362.100(1)(a), 362.140
def r_17b458f7 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«nvNetProceedsMinerals» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let net := pos (TaxKernel.K.«netProceeds».int o)
    let gross := pos (TaxKernel.K.«grossProceeds».int o)
    let localBp := pos (TaxKernel.K.«localRateBp».int o)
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
      if TaxKernel.K.«isGeothermal».bool o then localBp
      else if TaxKernel.K.«isRoyalty».bool o then 500
      else if net > 4000000 then 500
      else max tierBp localBp
    [charge .excise s!"Nevada net proceeds of minerals tax" net id (fun x => bpOf x rateBp)
       (level := .state) (statute := s!"NRS 362.100(1)(a), 362.140: 2%-5% tiered by net/gross ratio, flat 5% over $4M or royalties; {g.year}")]

-- snippet 1aa2ff9d
-- USC-AL-1aa2ff9d | Ala. Code §§ 40-14A-21 to 40-14A-29
def r_1aa2ff9d (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«alBusinessPrivilege» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let nw := pos (TaxKernel.K.«alNetWorth».int o)
    let inc := TaxKernel.K.«alFederalTaxableIncome».int o
    let ratePer100k :=
      if inc < 1 then 25
      else if inc < 200000 then 100
      else if inc < 500000 then 125
      else if inc < 2500000 then 150
      else 175
    let capAmt :=
      if TaxKernel.K.«isFinancialOrInsurer».bool o then 3000000
      else if TaxKernel.K.«isElectingFlle».bool o then 500
      else 15000
    let capped := min (nw * ratePer100k / 100000) capAmt
    let bpt := if capped <= 100 then 0 else capped
    [charge .cit s!"Alabama business privilege tax" nw id
       (fun _ => bpt)
       (level := .state) (statute := s!"Ala. Code §§ 40-14A-21 to 40-14A-29: $0.25-$1.75 per $1,000 AL net worth, exempt <= $100, cap $15,000 ($3M fin/$500 FLLE); {g.year}")]

-- snippet 1dcb6066
-- USC-ID-1dcb6066 | Idaho Code §§ 63-3623B, 63-3613
def r_1dcb6066 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«idAmusementVending» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let devices := pos (TaxKernel.K.«amusementDevices».int o)
    let midCost := pos (TaxKernel.K.«vendingMidCost».int o)
    let highSales := pos (TaxKernel.K.«vendingHighSales».int o)
    let due := devices * 35 + midCost * 702 / 10000 + bpOf highSales 600
    [charge .salesTax s!"Idaho amusement device and vending machine tax" (devices + midCost + highSales) id
       (fun _ => due)
       (level := .state) (statute := s!"Idaho Code §§ 63-3623B, 63-3613: $35/amusement device; vending 6% on 117% cost ($0.12-$1.00) or 6% retail (>=$1.01); {g.year}")]

-- snippet 1f7583db
-- USC-MT-1f7583db | Mont. Code Ann. §§ 15-35-103, 15-36-304, 15-37-103
def r_1f7583db (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«mtSeveranceTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let coalTons := pos (TaxKernel.K.«coalTons».int o)
    let coalVal := pos (TaxKernel.K.«coalContractValue».int o)
    let coalMethod := pos (TaxKernel.K.«coalMethod».int o)
    let highBtu := TaxKernel.K.«coalHighBtu».bool o
    let coalBp :=
      if coalMethod == 0 then (if highBtu then 1500 else 1000)
      else if coalMethod == 1 then (if highBtu then 500 else 375)
      else (if highBtu then 400 else 300)
    let coalTax :=
      if coalTons <= 50000 then 0
      else bpOf (coalVal * (coalTons - 20000) / coalTons) coalBp
    let ogVal := pos (TaxKernel.K.«oilGasGrossValue».int o)
    let ogBp :=
      if TaxKernel.K.«isNonworkingInterest».bool o then 1480
      else if TaxKernel.K.«isFirstPeriod».bool o then 50
      else if TaxKernel.K.«isPre1999».bool o then
        if TaxKernel.K.«isGas».bool o then (if TaxKernel.K.«isStripper».bool o then 1100 else 1480)
        else (if TaxKernel.K.«isStripper».bool o then 500 else 1250)
      else 900
    let metalVal := pos (TaxKernel.K.«metalGrossValue».int o)
    let metalTax := bpOf (pos (metalVal - 250000)) 181
    let due := coalTax + bpOf ogVal ogBp + metalTax
    [charge .excise s!"Montana coal, oil/gas, and mineral severance tax" (coalVal + ogVal + metalVal) id
       (fun _ => due)
       (level := .state) (statute := s!"Mont. Code Ann. §§ 15-35-103, 15-36-304, 15-37-103: coal severance, oil/gas production, 1.81% metalliferous mines over $250k; {g.year}")]

-- snippet 22477714
-- USC-VT-22477714 | 32 V.S.A. Ch. 131; 32 V.S.A. Ch. 135
def r_22477714 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«vtMontpelierPropertyTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let rate := if TaxKernel.K.«homestead».bool o then 12385 else 13437
    [charge .propertyRecurrent s!"Vermont Montpelier education property tax" (pos (TaxKernel.K.«assessedValue».int o)) id (fun x => x * rate / 1000000)
       (level := .local) (statute := s!"32 V.S.A. Ch. 131; 32 V.S.A. Ch. 135: FY2027 Montpelier education property tax (1.2385% homestead, 1.3437% nonhomestead); {g.year}")]

-- snippet 2673538d
-- USC-MP-2673538d | 4 CMC §§ 1823, 1301
def r_2673538d (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«mpRealEstateTransferWithholding» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .transactions s!"Northern Mariana Islands real estate transfer withholding" (pos (TaxKernel.K.«salePrice».int o)) id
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
  match input g TaxKernel.K.«nycRptt» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let price := pos (TaxKernel.K.«consideration».int o)
    let isRes := TaxKernel.K.«isResidential1To3».bool o
    let due :=
      if TaxKernel.K.«isExempt».bool o || price <= 25000 then 0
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
  match input g TaxKernel.K.«viCorporateSurchargeFranchise» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let corpTax := pos (TaxKernel.K.«corporateIncomeTax».int o)
    let capStock := pos (TaxKernel.K.«capitalStock».int o)
    let surcharge := bpOf corpTax 1000
    let franchiseFee : Int :=
      if TaxKernel.K.«isExemptCompany».bool o then 1000
      else if TaxKernel.K.«isVifsc».bool o then 500
      else if TaxKernel.K.«isLlc».bool o then 300
      else if TaxKernel.K.«isPartnership».bool o then 150
      else if TaxKernel.K.«isNonProfit».bool o then 25
      else if capStock > 0 then 300
      else 0
    let base := if corpTax > 0 then corpTax else capStock
    [charge .cit s!"U.S. Virgin Islands corporate surcharge and franchise tax" base id
       (fun _ => surcharge + franchiseFee)
       (level := .state) (statute := s!"33 V.I.C. § 581 (10% corporate income tax surcharge); 13 V.I.C. § 531 (min $300 franchise tax <= $250k capital stock, $500 VIFSC, $1,000 exempt co, $300 LLC, $150 LP/LLP, $25 nonprofit); {g.year}")]

-- snippet 39dfed04
-- USC-MT-39dfed04 | Mont. Code Ann. § 61-3-321(2)(a)-(b)
def r_39dfed04 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«mtLightVehicleReg» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let age := pos (TaxKernel.K.«vehicleAgeYears».int o)
    let msrp := pos (TaxKernel.K.«msrp».int o)
    let baseFee := if age <= 4 then 217 else if age <= 10 then 87 else 28
    let lux := if msrp > 150000 && age <= 10 then 825 else 0
    let due := if TaxKernel.K.«isPermanent».bool o then 0 else baseFee + lux
    [charge .other s!"Montana light vehicle registration fee" age id
       (fun _ => due)
       (level := .state) (statute := s!"Mont. Code Ann. § 61-3-321(2)(a)-(b): $217 (<=4 yrs), $87 (5-10 yrs), $28 (>=11 yrs) + $825 luxury surcharge (MSRP >$150k, <=10 yrs); {g.year}")]

-- snippet 49376a89
-- USC-SD-49376a89 | SDCL ch. 10-45D
def r_49376a89 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«sdTourismTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let m := TaxKernel.K.«month».int o
    let seasonal := TaxKernel.K.«isVisitorIntensive».bool o
    let active := !seasonal || (m >= 6 && m <= 9)
    [charge .excise s!"South Dakota tourism tax" (pos (TaxKernel.K.«grossReceipts».int o)) id
       (fun x => if active then bpOf x 150 else 0)
       (level := .state) (statute := s!"SDCL ch. 10-45D: 1.5% tourism tax; {g.year}")]

-- snippet 493e59c0
-- USC-VI-493e59c0 | 33 V.I.C. Ch. 3 (Gross Receipts Tax; no retail sales tax)
def r_493e59c0 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«viGrossReceipts» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    if TaxKernel.K.«isExempt».bool o then [] else
    let annual := pos (TaxKernel.K.«annualGrossReceipts».int o)
    let monthly := pos (TaxKernel.K.«monthlyGrossReceipts».int o)
    let base :=
      if annual >= 225000 then (if monthly > 0 then monthly else annual)
      else if monthly > 0 then pos (monthly - 9000)
      else pos (annual - 108000)
    [charge .salesTax s!"U.S. Virgin Islands gross receipts tax" base id (fun x => bpOf x 500)
       (level := .state) (statute := s!"33 V.I.C. Ch. 3: 5% gross receipts tax ($9,000/month exemption if annual gross receipts < $225,000; no retail sales tax); {g.year}")]

-- snippet 4bbb59c3
-- USC-CO-4bbb59c3 | Colo. Rev. Stat. § 7-90-501
def r_4bbb59c3 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«coPeriodicReportFee» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let entities := pos (TaxKernel.K.«entities».int o)
    let perEntity := if TaxKernel.K.«isLate».bool o then 75 else 25
    [charge .other s!"Colorado Secretary of State periodic report fee" entities id
       (fun x => x * perEntity)
       (level := .state) (statute := s!"Colo. Rev. Stat. § 7-90-501: $25 annual periodic report fee (+ $50 late filing penalty); {g.year}")]

-- snippet 50ddd2f4
-- USC-ND-50ddd2f4 | N.D.C.C. § 57-60-02
def r_50ddd2f4 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ndCoalConversion» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let genGr := pos (TaxKernel.K.«generalGrossReceipts».int o)
    let capKw := pos (TaxKernel.K.«installedCapacityKw».int o)
    let hrs := pos (TaxKernel.K.«operatingHours».int o)
    let kwh := pos (TaxKernel.K.«kwhProducedForSale».int o)
    let gasGr := pos (TaxKernel.K.«gasGrossReceipts».int o)
    let sngMcf := pos (TaxKernel.K.«sngThousandCuFt».int o)
    let elecTax := capKw * hrs * 39 / 100000 + kwh * 25 / 100000
    let gasTax := max (bpOf gasGr 200) (sngMcf * 135 / 1000)
    let due := bpOf genGr 200 + elecTax + gasTax
    [charge .excise s!"North Dakota coal conversion privilege tax" (genGr + kwh + gasGr) id
       (fun _ => due)
       (level := .state) (statute := s!"N.D.C.C. § 57-60-02: coal conversion facilities privilege tax; {g.year}")]

-- snippet 51c7d53d
-- USC-MP-51c7d53d | 4 CMC § 1701; 26 U.S.C. § 11(b)
def r_51c7d53d (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«mpCorporateNmtit» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let inc := pos (TaxKernel.K.«corporateIncome».int o)
    let cred := pos (TaxKernel.K.«bgrtCredit».int o)
    [charge .cit s!"Northern Mariana Islands corporate NMTIT" inc id (fun x => max (bpOf x 2100 - cred) 0)
       (level := .state) (statute := s!"4 CMC § 1701; 26 U.S.C. § 11(b): 21% corporate NMTIT; {g.year}")]

-- snippet 55f91eac
-- USC-ND-55f91eac | N.D.C.C. §§ 57-61-01, 57-61-01.5
def r_55f91eac (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ndCoalSeverance» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"North Dakota coal severance tax" (pos (TaxKernel.K.«coalTons».int o)) id
       (fun x => x * 395 / 1000)
       (level := .state) (statute := s!"N.D.C.C. §§ 57-61-01, 57-61-01.5: $0.375/ton severance + $0.02/ton lignite research tax; {g.year}")]

-- snippet 5d8d2d6b
-- USC-KY-5d8d2d6b | KRS 136.604; KRS 136.616
def r_5d8d2d6b (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«kyTelecomVideoTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let mvpsRetail := pos (TaxKernel.K.«mvpsRetail».int o)
    let mvpsGr := pos (TaxKernel.K.«mvpsGrossRev».int o)
    let commGr := pos (TaxKernel.K.«commGrossRev».int o)
    let due := bpOf mvpsRetail 300 + bpOf mvpsGr 240 + bpOf commGr 130
    [charge .excise s!"Kentucky communications and multichannel video tax" (mvpsRetail + mvpsGr + commGr) id
       (fun _ => due)
       (level := .state) (statute := s!"KRS 136.604; KRS 136.616: 3% MVPS retail excise, 2.4% MVPS gross revenues, 1.3% communications gross revenues; {g.year}")]

-- snippet 694d0f90
-- USC-AL-694d0f90 | Ala. Code § 40-8-1(a)
def r_694d0f90 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«alClassIUtilityProperty» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let assessed := bpOf (pos (TaxKernel.K.«marketValue».int o)) 3000
    let millHundredths := pos (TaxKernel.K.«millRateHundredths».int o)
    [charge .propertyRecurrent s!"Alabama Class I utility property tax" assessed id
       (fun x => x * millHundredths / 100000)
       (level := .state) (statute := s!"Ala. Code § 40-8-1(a): Class I utility property assessed at 30% of market value; {g.year}")]

-- snippet 6ad846f6
-- USC-MT-6ad846f6 | Mont. Code Ann. §§ 15-64-102, 15-53-130, 16-1-401, 16-11-111
def r_6ad846f6 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«mtExciseBundle» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let medMj := pos (TaxKernel.K.«medicalMarijuanaSales».int o)
    let adultMj := pos (TaxKernel.K.«adultUseMarijuanaSales».int o)
    let telecom := pos (TaxKernel.K.«retailTelecomSales».int o)
    let liq := pos (TaxKernel.K.«liquorRetailSales».int o)
    let pg := pos (TaxKernel.K.«priorYearProofGallons».int o)
    let liqBp :=
      if pg < 20000 then 300
      else if pg <= 50000 then 800
      else if pg <= 200000 then 1380
      else 1600
    let cigPacks := pos (TaxKernel.K.«cigarettePacks».int o)
    let otp := pos (TaxKernel.K.«otpWholesale».int o)
    let premWh := pos (TaxKernel.K.«premiumCigarWholesale».int o)
    let premCnt := pos (TaxKernel.K.«premiumCigars».int o)
    let snuffOz := pos (TaxKernel.K.«moistSnuffOz».int o)
    let premTax := min (bpOf premWh 5000) (premCnt * 35 / 100)
    let due := bpOf medMj 400 + bpOf adultMj 2000 + bpOf telecom 375 + bpOf liq liqBp + cigPacks * 170 / 100 + bpOf otp 5000 + premTax + snuffOz * 85 / 100
    [charge .excise s!"Montana cannabis, telecom, liquor, and tobacco excise tax" (medMj + adultMj + telecom + liq + cigPacks + otp + premWh + snuffOz) id
       (fun _ => due)
       (level := .state) (statute := s!"Mont. Code Ann. §§ 15-64-102, 15-53-130, 16-1-401, 16-11-111: 4%/20% marijuana, 3.75% telecom, 3%-16% liquor, $1.70/pack cigarettes; {g.year}")]

-- snippet 6b7ebed5
-- USC-MP-6b7ebed5 | 4 CMC § 1402(a)(12)-(13); 9 CMC § 2104(a)
def r_6b7ebed5 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«mpVehicleTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let val := pos (TaxKernel.K.«vehicleValue».int o)
    let excise : Int := if val <= 30000 then bpOf val 500 else bpOf val 575
    let gvw := pos (TaxKernel.K.«gvwLbs».int o)
    let regFee : Int :=
      if TaxKernel.K.«isBicycle».bool o then 3
      else if TaxKernel.K.«isSmallMotorcycle».bool o then 20
      else if TaxKernel.K.«isLargeMotorcycle».bool o then 30
      else if TaxKernel.K.«isPassengerAuto».bool o || TaxKernel.K.«isLowBoy».bool o then 60
      else if TaxKernel.K.«isHeavyVehicle».bool o then
        if gvw < 3000 then 60
        else if gvw < 5000 then 110
        else if gvw < 7500 then 220
        else 420
      else if TaxKernel.K.«isOtherVehicle».bool o then 110
      else 0
    [charge .excise s!"Northern Mariana Islands vehicle excise and registration fee" val id (fun _ => excise + regFee)
       (level := .state) (statute := s!"4 CMC § 1402(a)(12)-(13); 9 CMC § 2104(a); {g.year}")]

-- snippet 717cbb35
-- USC-ND-717cbb35 | N.D.C.C. §§ 40-57.3-01, 40-57.3-01.1
def r_717cbb35 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ndCityLodgingRestaurant» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let lodging := pos (TaxKernel.K.«lodgingReceipts».int o)
    let stayDays := pos (TaxKernel.K.«stayDays».int o)
    let lodgingBp := min (pos (TaxKernel.K.«lodgingRateBp».int o)) 300
    let restaurant := pos (TaxKernel.K.«restaurantReceipts».int o)
    let restaurantBp := min (pos (TaxKernel.K.«restaurantRateBp».int o)) 100
    let lodgingTax := if stayDays < 30 then bpOf lodging lodgingBp else 0
    let restaurantTax := bpOf restaurant restaurantBp
    [charge .salesTax s!"North Dakota city lodging and restaurant tax" (lodging + restaurant) id
       (fun _ => lodgingTax + restaurantTax)
       (level := .local) (statute := s!"N.D.C.C. §§ 40-57.3-01, 40-57.3-01.1: up to 3% city lodging tax (<30 days) and up to 1% restaurant tax; {g.year}")]

-- snippet 7562f461
-- USC-ND-7562f461 | N.D.C.C. § 57-38.4-02
def r_7562f461 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ndWatersEdgeSurtax» with
  | none => []
  | some o =>
    if !yearOk g || !TaxKernel.K.«watersEdgeElection».bool o then [] else
    let base := pos (TaxKernel.K.«ndTaxableIncome».int o) + bpOf (pos (TaxKernel.K.«foreignDividends».int o) + pos (TaxKernel.K.«eightyTwentyIncome».int o)) 3000
    [charge .cit s!"North Dakota water's-edge surtax" base id
       (fun x => bpOf x 350)
       (level := .state) (statute := s!"N.D.C.C. § 57-38.4-02: 3.5% water's-edge election surtax with 30% foreign dividends and 80/20 income inclusion; {g.year}")]

-- snippet 75df06b4
-- USC-NY-75df06b4 | N.Y. Tax Law art. 20-C
def r_75df06b4 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«nyAdultUseCannabis» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let wholesale := pos (TaxKernel.K.«wholesaleTransfer».int o)
    let direct := pos (TaxKernel.K.«directRetailSales».int o)
    let retail := pos (TaxKernel.K.«retailSales».int o)
    let due := bpOf wholesale 900 + bpOf (bpOf direct 7500) 900 + bpOf direct 1300 + bpOf retail 1300
    [charge .excise s!"New York adult-use cannabis excise tax" (wholesale + direct + retail) id
       (fun _ => due)
       (level := .state) (statute := s!"N.Y. Tax Law art. 20-C: 9% distributor tax (9% on 75% for direct retail) + 13% retail tax; {g.year}")]

-- snippet 805e72ba
-- USC-ND-805e72ba | N.D.C.C. § 57-65-02
def r_805e72ba (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ndPotashProduction» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let salesPrice := pos (TaxKernel.K.«contractSalesPrice».int o)
    let base := if salesPrice > 0 then salesPrice else pos (TaxKernel.K.«potashTons».int o) * pos (TaxKernel.K.«ppiPricePerTon».int o)
    [charge .excise s!"North Dakota potash production tax" base id
       (fun x => bpOf x 200)
       (level := .state) (statute := s!"N.D.C.C. § 57-65-02: 2% potash production tax; {g.year}")]

-- snippet 86bb9f0c
-- USC-ID-86bb9f0c | Idaho Code § 31-4813
def r_86bb9f0c (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«idPrepaidWirelessE911» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let price := pos (TaxKernel.K.«retailPrice».int o)
    let due := if TaxKernel.K.«isDeMinimisExempt».bool o then 0 else bpOf price 250
    [charge .salesTax s!"Idaho prepaid wireless E911 fee" price id
       (fun _ => due)
       (level := .state) (statute := s!"Idaho Code § 31-4813: 2.5% E911 prepaid wireless fee; {g.year}")]

-- snippet 87e61ca7
-- USC-VT-87e61ca7 | 8 V.S.A. § 6014; 32 V.S.A. Ch. 211
def r_87e61ca7 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«vtCaptiveInsurancePremium» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let d := pos (TaxKernel.K.«directPremiums».int o)
    let r := pos (TaxKernel.K.«assumedReinsurancePremiums».int o)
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
  match input g TaxKernel.K.«viVehicleHighwayTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let weight := pos (TaxKernel.K.«vehicleWeight».int o)
    let highwayTax : Int :=
      if TaxKernel.K.«isExempt».bool o || weight == 0 then 0
      else max 25 (weight * 16 / 100)
    let titleFee : Int := if TaxKernel.K.«includeTitle».bool o && !TaxKernel.K.«isSeniorOriginalTitle».bool o then 54 else 0
    let plateFee : Int := if TaxKernel.K.«personalizedPlates».bool o then 49 else 0
    let cancelFee : Int := if TaxKernel.K.«registrationCancellation».bool o then 12 else 0
    let permitFee : Int := if TaxKernel.K.«movingPermit».bool o then 20 else 0
    [charge .other s!"U.S. Virgin Islands highway user tax and BMV fees" weight id
       (fun _ => highwayTax + titleFee + plateFee + cancelFee + permitFee)
       (level := .state) (statute := s!"33 V.I.C. Ch. 3 ($0.16/lb unladen weight, $25 min); 20 V.I.C. ($54 title, $49 personalized plates, $12 cancel, $20 moving permit); {g.year}")]

-- snippet 95e9382d
-- USC-US-CITY-95e9382d | Phila. Code § 19-1403
def r_95e9382d (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«philaRealtyTransfer» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let c := pos (TaxKernel.K.«consideration».int o)
    let base := if c > 0 then c else pos (TaxKernel.K.«computedValue».int o)
    [charge .transactions s!"Philadelphia realty transfer tax" base id (fun x => x * 3578 / 100000)
       (level := .local) (statute := s!"Phila. Code § 19-1403: 3.578% Philadelphia City realty transfer tax on consideration or computed value; {g.year}")]

-- snippet 9bf150f7
-- USC-KY-9bf150f7 | KRS 142.010
def r_9bf150f7 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«kyLegalProcessRecording» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let marriages := pos (TaxKernel.K.«marriageLicenses».int o)
    let instruments := pos (TaxKernel.K.«recordedInstruments».int o)
    [charge .transactions s!"Kentucky legal process and recording tax" (marriages + instruments) id
       (fun _ => marriages * 450 / 100 + instruments * 4)
       (level := .state) (statute := s!"KRS 142.010: $4.50 per marriage license, $4.00 per recorded deed/mortgage/lien/POA/will; {g.year}")]

-- snippet 9c14b3af
-- USC-NV-9c14b3af | NRS 363C
def r_9c14b3af (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«nvCommerceTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let gross := pos (TaxKernel.K.«grossRevenue».int o)
    let ded := pos (TaxKernel.K.«deductions».int o)
    let taxable := max (gross - 4000000 - ded) 0
    let naics := TaxKernel.K.«naicsCode».int o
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
  match input g TaxKernel.K.«idVehicleEvFee» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let ev := pos (TaxKernel.K.«electricVehicles».int o)
    let phev := pos (TaxKernel.K.«pluginHybridVehicles».int o)
    let moto := pos (TaxKernel.K.«motorcycles».int o)
    let bus := pos (TaxKernel.K.«schoolBuses».int o)
    let total := ev * 140 + phev * 75 + moto * 19 + bus * 24
    [charge .other s!"Idaho electric vehicle and registration fee" total id id
       (level := .state) (statute := s!"Idaho Code §§ 49-402, 49-457: EV $140, PHEV $75, motorcycle $19, school bus $24; {g.year}")]

-- snippet a39f275e
-- USC-VT-a39f275e | 32 V.S.A. Ch. 225
def r_a39f275e (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«vtMealsRooms» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let meals := pos (TaxKernel.K.«meals».int o)
    let lodging := pos (TaxKernel.K.«lodging».int o)
    let strAmt := pos (TaxKernel.K.«shortTermRental».int o)
    let alcohol := pos (TaxKernel.K.«alcohol».int o)
    let base := meals + lodging + strAmt + alcohol
    let stateTax : Int := bpOf meals 900 + bpOf lodging 900 + bpOf strAmt 1200 + bpOf alcohol 1000
    let stateCharge : List Charge := [
      charge .excise s!"Vermont meals and rooms tax" base id (fun _ => stateTax)
        (level := .state) (statute := s!"32 V.S.A. Ch. 225: 9% meals/lodging, +3% short-term rental surcharge, 10% alcohol; {g.year}")
    ]
    if TaxKernel.K.«localOption».bool o then
      stateCharge ++ [
        charge .excise s!"Vermont local option meals and rooms tax" base id (fun x => bpOf x 100)
          (level := .local) (statute := s!"32 V.S.A. Ch. 225: 1% municipal local option tax; {g.year}")
      ]
    else stateCharge

-- snippet a6b5cb8a
-- USC-KY-a6b5cb8a | KRS 136.330, 136.340, 136.350, 136.392; KRS 142.303
def r_a6b5cb8a (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«kyInsuranceHealthcareTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let life := pos (TaxKernel.K.«lifePremiums».int o)
    let nonLife := pos (TaxKernel.K.«nonLifePremiums».int o)
    let surcharge := pos (TaxKernel.K.«surchargePremiums».int o)
    let hosp := pos (TaxKernel.K.«hospitalGrossRev».int o)
    let due := bpOf life 150 + bpOf nonLife 200 + bpOf surcharge 180 + bpOf hosp 250
    [charge .excise s!"Kentucky insurance premiums and hospital provider tax" (life + nonLife + surcharge + hosp) id
       (fun _ => due)
       (level := .state) (statute := s!"KRS 136.330-392; KRS 142.303: 1.5% life, 2% non-life, 1.8% surcharge, 2.5% hospital provider tax; {g.year}")]

-- snippet b4f6debd
-- USC-DC-b4f6debd | D.C. Code § 50-1501.03(b)
def r_b4f6debd (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«dcVehicleRegistration» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let w := pos (TaxKernel.K.«weightLbs».int o)
    let isEv := TaxKernel.K.«isElectric».bool o
    let isNewEv := TaxKernel.K.«isNewEvFirstTwoYears».bool o
    let hasDis := TaxKernel.K.«hasDisabilityTag».bool o
    let isComm := TaxKernel.K.«isCommercial».bool o
    let isTrl := TaxKernel.K.«isTrailer».bool o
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
  match input g TaxKernel.K.«coDenverHomeRuleSales» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let gen := pos (TaxKernel.K.«generalSales».int o)
    let food := pos (TaxKernel.K.«preparedFood@amount».int o)
    let mj := pos (TaxKernel.K.«retailMarijuana».int o)
    let car := pos (TaxKernel.K.«shortTermCarRental».int o)
    let lodg := pos (TaxKernel.K.«lodging».int o)
    let tid := pos (TaxKernel.K.«tidLodging».int o)
    let due := bpOf gen 515 + bpOf food 400 + bpOf mj 1065 + bpOf car 725 + bpOf lodg 1075 + bpOf tid 1175
    [charge .salesTax s!"Denver home-rule local sales tax" (gen + food + mj + car + lodg + tid) id
       (fun _ => due)
       (level := .local) (statute := s!"Colo. Const. art. XX, § 6; Colo. Rev. Stat. § 29-2-102: Denver 5.15% general, 4% food, 10.65% marijuana, 7.25% car rental, 10.75%/11.75% lodging; {g.year}")]

-- snippet c7d45c8f
-- USC-KY-c7d45c8f | KRS 143.020; KRS 143A.020
def r_c7d45c8f (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«kySeveranceTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let coalVal := pos (TaxKernel.K.«coalGrossValue».int o)
    let coalTons := pos (TaxKernel.K.«coalTons».int o)
    let otherVal := pos (TaxKernel.K.«otherGrossValue».int o)
    let coalTax := max (bpOf coalVal 450) (coalTons * 50 / 100)
    let due := coalTax + bpOf otherVal 450
    [charge .excise s!"Kentucky coal and natural resources severance tax" (coalVal + otherVal) id
       (fun _ => due)
       (level := .state) (statute := s!"KRS 143.020; KRS 143A.020: 4.5% of gross value ($0.50/ton coal minimum); {g.year}")]

-- snippet c8dfab24
-- USC-ND-c8dfab24 | N.D.C.C. §§ 11-09.2-01, 11-09.2-02
def r_c8dfab24 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ndCountyLodgingRestaurant» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let lodging := pos (TaxKernel.K.«lodgingReceipts».int o)
    let stayDays := pos (TaxKernel.K.«stayDays».int o)
    let lodgingCap := if TaxKernel.K.«inLevyingCity».bool o then 100 else 300
    let lodgingBp := min (pos (TaxKernel.K.«lodgingRateBp».int o)) lodgingCap
    let restaurant := pos (TaxKernel.K.«restaurantReceipts».int o)
    let restaurantBp := min (pos (TaxKernel.K.«restaurantRateBp».int o)) 100
    let lodgingTax := if stayDays < 30 then bpOf lodging lodgingBp else 0
    let restaurantTax := bpOf restaurant restaurantBp
    [charge .salesTax s!"North Dakota county lodging and restaurant tax" (lodging + restaurant) id
       (fun _ => lodgingTax + restaurantTax)
       (level := .local) (statute := s!"N.D.C.C. §§ 11-09.2-01, 11-09.2-02: up to 3% county lodging tax (<30 days, max 1% in levying city) and up to 1% restaurant tax; {g.year}")]

-- snippet cc113932
-- USC-CO-cc113932 | Colo. Rev. Stat. §§ 29-2-103, 32-9-119, 32-13-107
def r_cc113932 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«coSpecialDistrictSales» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let rtdBp := if TaxKernel.K.«inRtd».bool o then 100 else 0
    let scfdBp := if TaxKernel.K.«inScfd».bool o then 10 else 0
    let localBp := pos (TaxKernel.K.«localRateBp».int o)
    [charge .salesTax s!"Colorado RTD and SCFD special district sales tax" (pos (TaxKernel.K.«taxableSales».int o)) id
       (fun x => bpOf x (rtdBp + scfdBp + localBp))
       (level := .local) (statute := s!"Colo. Rev. Stat. §§ 29-2-103, 32-9-119, 32-13-107: 1.00% RTD + 0.10% SCFD special district sales tax; {g.year}")]

-- snippet cce342df
-- USC-KY-cce342df | KRS 132.487; KRS 132.020(1)(b), (g)
def r_cce342df (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«kyMotorVehiclePropertyTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let stateBp := if TaxKernel.K.«isHistoric».bool o then 25 else 45
    let localBp := pos (TaxKernel.K.«localRateBp».int o)
    [charge .propertyRecurrent s!"Kentucky motor vehicle property tax" (pos (TaxKernel.K.«assessedValue».int o)) id
       (fun x => bpOf x (stateBp + localBp))
       (level := .state) (statute := s!"KRS 132.487; KRS 132.020(1)(b), (g): $0.45/$100 standard ($0.25/$100 historic) state motor vehicle property tax; {g.year}")]

-- snippet d0fee519
-- USC-ND-d0fee519 | N.D.C.C. §§ 57-40.6-02, 57-40.6-14
def r_d0fee519 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ndEmergency911Fee» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let lines := pos (TaxKernel.K.«phoneLines».int o)
    let rawM := pos (TaxKernel.K.«months».int o)
    let months := if rawM == 0 then 12 else rawM
    let localCents := min (pos (TaxKernel.K.«localMonthlyCents».int o)) 150
    let prepaid := pos (TaxKernel.K.«prepaidWirelessRetail».int o)
    let due := lines * months * (localCents + 50) / 100 + bpOf prepaid 250
    [charge .excise s!"North Dakota emergency 911 communication fee" (lines + prepaid) id
       (fun _ => due)
       (level := .state) (statute := s!"N.D.C.C. §§ 57-40.6-02, 57-40.6-14: up to $1.50/mo local + $0.50/mo SIRN per line, 2.5% prepaid wireless; {g.year}")]

-- snippet d2d61b9f
-- USC-SD-d2d61b9f | SD DOR Coin-Op & Telecom Surcharges
def r_d2d61b9f (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«sdSpecializedExcise» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let machines := pos (TaxKernel.K.«coinOpMachines».int o)
    let coinOpRate : Int := if TaxKernel.K.«smallMunicipality».bool o then 16 else 20
    let lines := min (pos (TaxKernel.K.«telecomLines».int o)) 100
    let mRaw := pos (TaxKernel.K.«months».int o)
    let months : Int := if mRaw > 0 then mRaw else 12
    let prepaid := pos (TaxKernel.K.«prepaidWirelessReceipts».int o)
    let tax : Int := machines * coinOpRate + lines * months * 2 + bpOf prepaid 200
    [charge .excise s!"South Dakota coin-op laundry and 911 surcharge" tax id id
       (level := .state) (statute := s!"SD DOR Coin-Op & Telecom Surcharges; {g.year}")]

-- snippet d62a852a
-- USC-MP-d62a852a | 4 CMC §§ 1402(a)(16)-(20), 1403, 1405, 1501
def r_d62a852a (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«mpExciseTaxes» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let fuelGal := pos (TaxKernel.K.«fuelGallons».int o)
    let avFuel := pos (TaxKernel.K.«aviationFuelValue».int o)
    let cigPacks := pos (TaxKernel.K.«cigarettePacks».int o)
    let otpVal := pos (TaxKernel.K.«otherTobaccoValue».int o)
    let beerOz := pos (TaxKernel.K.«beerFlOz».int o)
    let spiritsOz := pos (TaxKernel.K.«spiritsFlOz».int o)
    let wineOz := pos (TaxKernel.K.«wineFlOz».int o)
    let containers := pos (TaxKernel.K.«beverageContainers».int o)
    let barCharges := pos (TaxKernel.K.«barCharges».int o)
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
  match input g TaxKernel.K.«nyTobaccoExcise» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let packs := pos (TaxKernel.K.«cigarettePacks».int o)
    let cigCents := if TaxKernel.K.«inNyc».bool o then 685 else 535
    let wholesale := pos (TaxKernel.K.«tobaccoWholesale».int o)
    let littleCigars := pos (TaxKernel.K.«littleCigars@amount».int o)
    let snuffSmall := pos (TaxKernel.K.«snuffSmallContainers».int o)
    let snuffOz := pos (TaxKernel.K.«snuffOz».int o)
    let due := packs * cigCents / 100 + bpOf wholesale 7500 + littleCigars * 2675 / 10000 + (snuffSmall + snuffOz) * 2
    [charge .excise s!"New York cigarette and tobacco excise tax" (packs + wholesale + littleCigars + snuffSmall + snuffOz) id
       (fun _ => due)
       (level := .state) (statute := s!"N.Y. Tax Law art. 20: $5.35/pack state (+ $1.50 NYC), 75% wholesale tobacco, $0.2675/little cigar, $2/oz snuff; {g.year}")]

-- snippet dd5af5be
-- USC-ND-dd5af5be | N.D.C.C. § 57-40.5-02
def r_dd5af5be (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ndAircraftExcise» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let netPrice := pos (pos (TaxKernel.K.«purchasePrice».int o) - pos (TaxKernel.K.«tradeIn».int o))
    let rateBp := if TaxKernel.K.«isAgricultural».bool o then 300 else 500
    [charge .excise s!"North Dakota aircraft excise tax" netPrice id
       (fun x => bpOf x rateBp)
       (level := .state) (statute := s!"N.D.C.C. § 57-40.5-02: 5% aircraft excise tax (3% agricultural aircraft); {g.year}")]

-- snippet de256287
-- USC-MP-de256287 | 4 CMC § 1301
def r_de256287 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«mpBusinessGrossRevenue» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .cit s!"Northern Mariana Islands business gross revenue tax" (pos (TaxKernel.K.«grossReceipts».int o)) id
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
  match input g TaxKernel.K.«nvVehicleTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let msrp := pos (TaxKernel.K.«msrp».int o)
    let age := pos (TaxKernel.K.«vehicleAgeYears».int o)
    let dmvVal := msrp * 35 / 100
    let depPct : Int := if age <= 1 then 100 else max 15 (95 - (age - 2) * 10)
    let depVal := dmvVal * depPct / 100
    let basicGst : Int := if msrp > 0 then max 16 (bpOf depVal 400) else 0
    let suppGst : Int := if TaxKernel.K.«supplementalCounty».bool o then (if msrp > 0 then bpOf depVal 100 else 0) else 0
    let wt := pos (TaxKernel.K.«weightLbs».int o)
    let regFee : Int :=
      if TaxKernel.K.«isMotorcycle».bool o then 39
      else if TaxKernel.K.«isTravelTrailer».bool o then 27
      else if TaxKernel.K.«isTrailer».bool o then (if wt <= 1000 then 12 else 24)
      else if TaxKernel.K.«isTruck».bool o then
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
  match input g TaxKernel.K.«sdFuelTobaccoExcise» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let cig20 := pos (TaxKernel.K.«cigPacks20».int o)
    let cig25 := pos (TaxKernel.K.«cigPacks25».int o)
    let otp := pos (TaxKernel.K.«otpWholesalePrice».int o)
    let gas := pos (TaxKernel.K.«gasolineGallons».int o)
    let diesel := pos (TaxKernel.K.«dieselGallons».int o)
    let lpg := pos (TaxKernel.K.«lpgGallons».int o)
    let alc := pos (TaxKernel.K.«alcoholFuelGallons».int o)
    let cng := pos (TaxKernel.K.«cngGallons».int o)
    let avgas := pos (TaxKernel.K.«avgasGallons».int o)
    let jet := pos (TaxKernel.K.«jetFuelGallons».int o)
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
  match input g TaxKernel.K.«mpHotelOccupancy» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Northern Mariana Islands hotel occupancy tax" (pos (TaxKernel.K.«lodgingCharges».int o)) id (fun x => bpOf x 1500)
       (level := .state) (statute := s!"4 CMC § 1502: 15% hotel occupancy tax; {g.year}")]

-- snippet e7be9e32
-- USC-NY-e7be9e32 | N.Y. Tax Law art. 28-C
def r_e7be9e32 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«nyVaporSupplemental» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let sales := pos (TaxKernel.K.«retailSales».int o)
    let locs := pos (TaxKernel.K.«dealerLocations».int o)
    [charge .excise s!"New York vapor products supplemental tax" sales id
       (fun x => bpOf x 2000 + locs * 300)
       (level := .state) (statute := s!"N.Y. Tax Law art. 28-C: 20% retail supplemental tax on vapor products + $300/location dealer registration; {g.year}")]

-- snippet ebc7cb1e
-- USC-ND-ebc7cb1e | N.D.C.C. §§ 57-33.2-02, 57-33.2-03, 57-33.2-04
def r_ebc7cb1e (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ndElectricGenDist» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let distMwh := pos (TaxKernel.K.«distributionMwh».int o)
    let windKw := pos (TaxKernel.K.«windCapacityKw».int o)
    let windKwh := pos (TaxKernel.K.«windKwh».int o)
    let otherKw := pos (TaxKernel.K.«otherCapacityKw».int o)
    let otherKwh := pos (TaxKernel.K.«otherKwh».int o)
    let distTax := distMwh * 80 / 100
    let windTax := windKw * 250 / 100 + windKwh * 5 / 10000
    let otherTax := if otherKw >= 100 then otherKw * 50 / 100 + otherKwh / 1000 else 0
    [charge .excise s!"North Dakota electric distribution and generation tax" (distMwh + windKwh + otherKwh) id
       (fun _ => distTax + windTax + otherTax)
       (level := .state) (statute := s!"N.D.C.C. §§ 57-33.2-02, 57-33.2-03, 57-33.2-04: $0.80/MWh distribution, $2.50/kW+0.5 mill/kWh wind, $0.50/kW+1 mill/kWh other >=100kW; {g.year}")]

-- snippet f53e616c
-- USC-VI-f53e616c | 33 V.I.C. Ch. 3, 4, 5 (Excise Tax, Hotel Room Tax, Fuel Tax)
def r_f53e616c (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«viExcise» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let hotelReceipts := pos (TaxKernel.K.«hotelReceipts».int o)
    let timeshareNights := pos (TaxKernel.K.«timeshareNights».int o)
    let fuelGallons := pos (TaxKernel.K.«fuelGallons».int o)
    let invoiceValue := pos (TaxKernel.K.«invoiceValue».int o)
    let rawRateBp := pos (TaxKernel.K.«exciseRateBp».int o)
    let exciseRateBp := if rawRateBp > 0 then rawRateBp else 400
    let entertainmentReceipts := pos (TaxKernel.K.«entertainmentReceipts».int o)
    let rentalCarDays := pos (TaxKernel.K.«rentalCarDays».int o)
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
  match input g TaxKernel.K.«alSeveranceEnvironmental» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let coalTons := pos (TaxKernel.K.«coalTons».int o)
    let pine := pos (TaxKernel.K.«pineLogTons».int o)
    let other := pos (TaxKernel.K.«otherLogTons».int o)
    let pulp := pos (TaxKernel.K.«pulpwoodTons».int o)
    let stump := pos (TaxKernel.K.«stumpWoodTons».int o)
    let poles := pos (TaxKernel.K.«polesPilingsTons».int o)
    let chips := pos (TaxKernel.K.«pulpwoodChipsTons».int o)
    let tires := pos (TaxKernel.K.«scrapTires».int o)
    let forestMilli := pine * 100 + other * 65 + pulp * 100 + stump * 125 + poles * 205 + chips * 100
    let forestTax := (if TaxKernel.K.«isManufacturer».bool o then forestMilli * 3 / 2 else forestMilli) / 1000
    let due := coalTons * 335 / 1000 + forestTax + tires
    [charge .excise s!"Alabama severance and environmental excise tax" (coalTons + pine + other + pulp + stump + poles + chips + tires) id
       (fun _ => due)
       (level := .state) (statute := s!"Ala. Code §§ 40-13-2, 40-13-31, 9-13-80 to 9-13-110, 22-40A-1 to 22-40A-24: $0.335/ton coal, forest products severance, $1/scrap tire; {g.year}")]

-- snippet fe85e51c
-- USC-MP-fe85e51c | 4 CMC § 1402(a)
def r_fe85e51c (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«mpImportExcise» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let gen := pos (TaxKernel.K.«importValue».int o)
    let ess := pos (TaxKernel.K.«essentialValue».int o)
    let con := pos (TaxKernel.K.«constructionValue».int o)
    let lux := pos (TaxKernel.K.«luxuryValue».int o)
    let can := pos (TaxKernel.K.«cannabisValue».int o)
    let cos := pos (TaxKernel.K.«cosmeticsValue».int o)
    let per := pos (TaxKernel.K.«perfumeryValue».int o)
    let oz := pos (TaxKernel.K.«softDrinkFlOz».int o)
    let base := gen + ess + con + lux + can + cos + per
    let tax : Int :=
      bpOf gen 500 + bpOf ess 100 + bpOf con 300 + bpOf lux 575 +
      bpOf can 1500 + bpOf cos 1725 + bpOf per 2300 + oz * 5 / 1000
    [charge .excise s!"Northern Mariana Islands import excise tax" (if base > 0 then base else oz) id (fun _ => tax)
       (level := .state) (statute := s!"4 CMC § 1402(a); {g.year}")]

-- snippet fed7c238
-- USC-KY-fed7c238 | KRS 142.050
def r_fed7c238 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«kyRealEstateTransfer» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let v := pos (TaxKernel.K.«deedValue».int o)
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
  match input g TaxKernel.K.«nvMbt» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let grossWages := pos (TaxKernel.K.«quarterlyWages».int o)
    let healthDed := pos (TaxKernel.K.«employerHealthBenefits».int o)
    let netWages := max (grossWages - healthDed) 0
    let empType := (TaxKernel.K.«employerType».str o).toLower
    let isExempt :=
      empType == "nonprofit" || empType == "non-profit" || empType == "non_profit"
      || empType == "indiantribe" || empType == "indian_tribe" || empType == "indian tribe"
      || empType == "politicalsubdivision" || empType == "political_subdivision" || empType == "political subdivision"
      || empType == "householdonly" || empType == "household_only" || empType == "household"
    let bizType := (TaxKernel.K.«businessType».str o).toLower
    let isFinOrMining :=
      bizType == "financial" || bizType == "financialinstitution" || bizType == "financial_institution"
      || bizType == "mining" || bizType == "minerals"
    let commerceCredit := divR .halfUp (pos (TaxKernel.K.«commerceTaxPaid».int o)) 2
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
  match input g TaxKernel.K.«nvLodging» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let receipts := pos (TaxKernel.K.«lodgingCharges».int o)
    let county := (TaxKernel.K.«county».str o).toLower
    let pop := pos (TaxKernel.K.«countyPopulation».int o)
    let baseBp : Int :=
      if county == "clark" || county == "clark county" || pop >= 700000 then 500
      else if county == "washoe" || county == "washoe county" || pop >= 300000 then 400
      else 100
    let extraBp := pos (TaxKernel.K.«additionalLocalRateBp».int o)
    let totalBp := baseBp + extraBp
    [charge .excise "Nevada local transient lodging tax" receipts id (fun x => bpOf x totalBp)
       (level := .local)
       (statute := s!"Nevada Dept. of Taxation (tax.nv.gov/tax-types/lodging-tax/): statutory lodging base by county population ({baseBp} bp) + local ({extraBp} bp); {g.year}")]


-- CT Estate & Gift Tax rules (uso4, 4 Neon, 2026-12-04)
-- Sources (held official CGA 2025 statutory copies):
--   1. Conn. Gen. Stat. § 12-391(d)(1)(E), (g)(9) — Chapter 217 (2025), held copy
--      exchange/law/US/ct_estategift_chapter_2025_estate.body (CGA docid 86482,
--      SHA256 861a01eb1844e1285bada9e8871aa9be2067e70f24a8f4816be2bde31b333dec):
--      "In no event shall the amount of tax payable under this section exceed fifteen million dollars.
--       Such fifteen-million-dollar limit shall be reduced by the amount of (I) any taxes paid to this state
--       pursuant to section 12-642 by the decedent or the decedent's estate for Connecticut taxable gifts made
--       on or after January 1, 2016..."
--   2. Conn. Gen. Stat. §§ 12-642(a)(11), (c)(2), 12-643(1), (3)(A) — Chapter 228c (2025), held copy
--      exchange/law/US/ct_estategift_chapter_2025_gift.body (CGA docid 86494,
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
  match input g TaxKernel.K.«transfers@object» with
  | none => []
  | some j => arr j

def r_ct_10b3719a (g : CanonGlobal) : List Charge :=
  if !yearOk g || TaxKernel.K.«usState».str g.household.raw != "CT" then [] else
  (ctTransfers g).zipIdx.flatMap fun (t, i) =>
    let k := TaxKernel.K.«kind».str t
    if (k != "estate" && k != "inheritance") || !TaxKernel.K.«priorCtGiftTaxPaidPost2016».has t then [] else
    let val := pos (TaxKernel.K.«value».int t)
    let priorPaid := pos (TaxKernel.K.«priorCtGiftTaxPaidPost2016».int t)
    let cap := pos (15000000 - priorPaid)
    let excl := ctExclAmt g.year
    let rawTax := divR .halfUp (pos (val - excl) * 1200) 10000
    let due := min cap rawTax
    [charge .estate "Connecticut resident estate tax" val id (fun _ => due)
       (event := s!"transfer {i+1}") (level := .state)
       (statute := s!"Conn. Gen. Stat. § 12-391(d)(1)(E), (g)(9): 12% above ${excl}, $15,000,000 cap less ${priorPaid} post-2016 CT gift tax paid (cap ${cap}); {g.year}")]

def r_ct_6e647025 (g : CanonGlobal) : List Charge :=
  if !yearOk g || TaxKernel.K.«usState».str g.household.raw != "CT" then [] else
  (ctTransfers g).zipIdx.flatMap fun (t, i) =>
    if TaxKernel.K.«kind».str t != "gift" || !TaxKernel.K.«priorCtTaxableGifts».has t then [] else
    if TaxKernel.K.«situsState».has t && TaxKernel.K.«propertyType».has t then [] else
    let curGift := pos (TaxKernel.K.«value».int t)
    let priorGifts := pos (TaxKernel.K.«priorCtTaxableGifts».int t)
    let excl := ctExclAmt g.year
    let aggTax := divR .halfUp (pos (curGift + priorGifts - excl) * 1200) 10000
    let priorSchedTax := min 15000000 (divR .halfUp (pos (priorGifts - excl) * 1200) 10000)
    let priorTaxCredit := if TaxKernel.K.«priorCtGiftTaxPaid».has t then pos (TaxKernel.K.«priorCtGiftTaxPaid».int t) else priorSchedTax
    let priorPost2016Paid := if TaxKernel.K.«priorCtGiftTaxPaidPost2016».has t then pos (TaxKernel.K.«priorCtGiftTaxPaidPost2016».int t) else priorTaxCredit
    let rawCurrent := pos (aggTax - priorTaxCredit)
    let remCap := pos (15000000 - priorPost2016Paid)
    let due := min rawCurrent remCap
    [charge .estate "Connecticut resident gift tax" curGift id (fun _ => due)
       (event := s!"transfer {i+1}") (level := .state)
       (statute := s!"Conn. Gen. Stat. § 12-642(a)(11), (c)(2): 12% on aggregate CT taxable gifts above ${excl}, credit ${priorTaxCredit} for prior CT gift tax, $15,000,000 aggregate cap since 2016 (remaining cap ${remCap}); {g.year}")]

def r_ct_10c24848 (g : CanonGlobal) : List Charge :=
  if !yearOk g || TaxKernel.K.«usState».str g.household.raw != "CT" then [] else
  (ctTransfers g).zipIdx.flatMap fun (t, i) =>
    if TaxKernel.K.«kind».str t != "gift" || !TaxKernel.K.«situsState».has t || !TaxKernel.K.«propertyType».has t then [] else
    let val := pos (TaxKernel.K.«value».int t)
    let situs := (TaxKernel.K.«situsState».str t).toUpper
    let ptype := (TaxKernel.K.«propertyType».str t).toLower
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
