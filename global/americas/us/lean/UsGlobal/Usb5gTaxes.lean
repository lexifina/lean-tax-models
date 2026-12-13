import UsGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# IL, OH: rules added by builder usb5g (30 Nov 2026)

Rows from uscov/TODO.tsv. Every rule here charges only when its input key is present on the household, the
line or the company, so lines without the key are unchanged. Quote each provision in a comment above its rule.

| Key | Provision |
|---|---|
-/
namespace UsGlobal.Usb5gTaxes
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

/-! ## Rules: assembled by uscov/assemble.py; snippets in rowtasks/usb5g/ -/

-- snippet 02ad0a12
-- USC-IL-02ad0a12 | 35 ILCS 130/2, 135/2
def r_02ad0a12 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ilCigaretteTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let retailUseTax := bpOf (max (TaxKernel.K.«retailValue».int o) 0) 625
    [charge .excise s!"Illinois cigarette excise and use tax" (pos (TaxKernel.K.«packs».int o)) id (fun x => x * 298 / 100 + retailUseTax)
       (level := .state) (statute := s!"35 ILCS 130/2, 135/2; {g.year}")]

-- snippet 06732cce
-- USC-MS-06732cce | Miss. Code Ann. § 27-65-17(1)(e)-(f)
def r_06732cce (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«msManufacturingMachinerySales» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Mississippi manufacturing machinery sales tax" (pos (TaxKernel.K.«amount».int o)) id (fun x => bpOf x 150)
       (level := .state) (statute := s!"Miss. Code Ann. § 27-65-17(1)(e)-(f); {g.year}")]

-- snippet 06e7b8b7
-- USC-AK-06e7b8b7 | AS 43.65.010(a),(c); AS 43.65.018
def r_06e7b8b7 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«akMiningLicense» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let net := pos (TaxKernel.K.«netIncome».int o)
    let exempt := TaxKernel.K.«newMineExempt».bool o
    let edu := pos (TaxKernel.K.«educationContrib».int o)
    let gross :=
      if exempt || net <= 40000 then 0
      else if net <= 50000 then bpOf net 300
      else if net <= 100000 then 1500 + bpOf (net - 50000) 500
      else 4000 + bpOf (net - 100000) 700
    let credit := min (bpOf gross 10000) (min (bpOf edu 5000) 3000000)
    [charge .excise s!"Alaska mining license tax" net id (fun _ => max 0 (gross - credit))
       (level := .state) (statute := s!"AS 43.65.010(a),(c), AS 43.65.018; {g.year}")]

-- snippet 0936d55e
-- USC-IL-0936d55e | 35 ILCS 200/15-170
def r_0936d55e (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ilSeniorHomestead» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .propertyRecurrent s!"Illinois property tax after senior homestead exemption" (pos (TaxKernel.K.«eav».int o)) id
       (fun x =>
         let ex := if !(TaxKernel.K.«primaryResidence».bool o && TaxKernel.K.«age».int o >= 65) then 0 else if (TaxKernel.K.«cookCounty».bool o || TaxKernel.K.«contiguousToCook».bool o) then 8000 else 5000
         bpOf (pos (x - ex)) (pos (TaxKernel.K.«localRateBp».int o)))
       (level := .local) (statute := s!"35 ILCS 200/15-170; {g.year}")]

-- snippet 0a1402fc
-- USC-AK-0a1402fc | AS 43.52.200; AS 43.52.210; AS 43.52.255
def r_0a1402fc (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«akCruisePassengerTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Alaska commercial passenger vessel excise tax" (pos (TaxKernel.K.«passengers».int o)) id
       (fun x =>
         if TaxKernel.K.«vesselBerths».int o < 250 then 0
         else max (x * 345 / 10 - max (TaxKernel.K.«localLevies».int o) 0) 0)
       (level := .state) (statute := s!"AS 43.52.200; AS 43.52.210; AS 43.52.255: $34.50 per passenger; {g.year}")]

-- snippet 0a4fdebd
-- USC-MS-0a4fdebd | Miss. Code Ann. § 27-65-17(1)(b)-(c)
def r_0a4fdebd (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«msFarmLoggingSales» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Mississippi farm and logging equipment sales tax" (pos (TaxKernel.K.«amount».int o)) id (fun x => bpOf x 150)
       (level := .state) (statute := s!"Miss. Code Ann. § 27-65-17(1)(b)-(c); {g.year}")]

-- snippet 0c74c156
-- USC-MS-0c74c156 | Miss. Const. art. IV, § 112; Miss. Code Ann. § 27-35-4
def r_0c74c156 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«msClassifiedProperty» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let assdBp :=
      if TaxKernel.K.«class3Utility».bool o || TaxKernel.K.«class4Vehicle».bool o then 3000
      else if TaxKernel.K.«ownerOccupied».bool o then 1000
      else 1500
    [charge .propertyRecurrent s!"Mississippi classified property tax" (pos (TaxKernel.K.«marketValue».int o)) id (fun x => bpOf (bpOf x assdBp) (pos (TaxKernel.K.«localRateBp».int o)))
       (level := .local) (statute := s!"Miss. Const. art. IV, § 112; Miss. Code Ann. § 27-35-4; {g.year}")]

-- snippet 0daf649e
-- USC-IL-0daf649e | 35 ILCS 120/2-10
def r_0daf649e (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ilGeneralSalesTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Illinois retailers occupation tax" (pos (TaxKernel.K.«amount».int o)) id (fun x => bpOf x 625)
       (level := .state) (statute := s!"35 ILCS 120/2-10; {g.year}")]

-- snippet 0db3672c
-- USC-OR-0db3672c | ORS 803.645; OR DMV Fees 11/2026
def r_0db3672c (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«orTripSnoParkPermit» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    -- fee in cents (ODOT DMV vehicle fees page: registered vehicle trip permit $7.50)
    let fee :=
      if TaxKernel.K.«heavyVehicleTrip».bool o then 4300
      else if TaxKernel.K.«heavyTrailerTrip».bool o then 1000
      else if TaxKernel.K.«rvTrip».bool o then 3500
      else if TaxKernel.K.«registeredVehicleTrip».bool o then 750
      else if TaxKernel.K.«regWeightTrip».bool o then 500
      else if TaxKernel.K.«snowmobileTrip».bool o then 700
      else if TaxKernel.K.«snoParkDaily».bool o then 400
      else if TaxKernel.K.«snoPark3Day».bool o then 900
      else if TaxKernel.K.«snoParkAnnual».bool o then 2500
      else 3500
    [charge .other s!"Oregon vehicle trip and Sno-Park permit fee" (pos (TaxKernel.K.«permits».int o)) id (fun x => divR .halfUp (x * fee) 100)
       (level := .state) (statute := s!"ORS 803.645; {g.year}")]

-- snippet 0eef9cfe
-- USC-IL-0eef9cfe | 35 ILCS 5/201(c), (d)
def r_0eef9cfe (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ilCorpReplacementTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .cit s!"Illinois corporate personal property replacement tax" (pos (TaxKernel.K.«netIncome».int o)) id (fun x => bpOf x 250)
       (level := .state) (statute := s!"35 ILCS 5/201(c), (d); {g.year}")]

-- snippet 10ca8284
-- USC-MS-10ca8284 | Miss. Code Ann. § 27-65-19
def r_10ca8284 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«msUtilitySales» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let rateBp := if TaxKernel.K.«exemptResidentialOrIndustrial».bool o then 0 else 700
    [charge .salesTax s!"Mississippi commercial utility and telecommunications sales tax" (pos (TaxKernel.K.«amount».int o)) id (fun x => bpOf x rateBp)
       (level := .state) (statute := s!"Miss. Code Ann. § 27-65-19; {g.year}")]

-- snippet 15a02b86
-- USC-IL-15a02b86 | 35 ILCS 105/3-10
def r_15a02b86 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ilUseTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Illinois use tax" (pos (TaxKernel.K.«purchaseAmount».int o)) id
       (fun x => bpOf x (if TaxKernel.K.«qualifyingMedical».bool o then 100 else if TaxKernel.K.«grocery».bool o then (if g.year == 2025 then 100 else 0) else 625))
       (level := .state) (statute := s!"35 ILCS 105/3-10; {g.year}")]

-- snippet 15a926a5
-- USC-AK-15a926a5 | AS 43.50.200
def r_15a926a5 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«akNpmCigaretteSurcharge» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Alaska nonparticipating manufacturer cigarette surcharge" (pos (TaxKernel.K.«cigarettes».int o)) id
       (fun x => x * 125 / 10000)
       (level := .state) (statute := s!"AS 43.50.200: 12.5 mills per cigarette; {g.year}")]

-- snippet 1628264e
-- USC-AK-1628264e | AS 43.55.011(e)(3)
def r_1628264e (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«akOilGasProductionTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Alaska oil and gas production tax" (pos (TaxKernel.K.«taxableValue».int o)) id
       (fun x => bpOf x (if TaxKernel.K.«isGas».bool o then 1300 else 3500))
       (level := .state) (statute := s!"AS 43.55.011(e)(3): 35% oil production tax value, 13% gas gross value; {g.year}")]

-- snippet 17d97e31
-- USC-IL-17d97e31 | Cook County Code §§ 74-101, 74-102(e)
def r_17d97e31 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ilCookControllingTransfer» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let covered := TaxKernel.K.«landTrust».bool o || TaxKernel.K.«groundLeaseYears».int o >= 30 || TaxKernel.K.«controllingInterestPct».int o >= 50
    [charge .transactions s!"Illinois Cook County controlling interest transfer tax" (pos (TaxKernel.K.«transferValue».int o)) id (fun x => if covered then ((x + 499) / 500) * 25 / 100 else 0)
       (level := .local) (statute := s!"Cook County Code §§ 74-101, 74-102(e); {g.year}")]

-- snippet 1aedcf3a
-- USC-AK-1aedcf3a | AS 43.40.010(a)(3),(b)(3)
def r_1aedcf3a (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«akJetFuelExcise» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Alaska jet fuel excise tax" (pos (TaxKernel.K.«gallons».int o)) id
       (fun x => x * 32 / 1000)
       (level := .state) (statute := s!"AS 43.40.010(a)(3),(b)(3): $0.032 per gallon; {g.year}")]

-- snippet 1ba97b6c
-- USC-AK-1ba97b6c | AS 43.55.201; AS 43.55.300
def r_1ba97b6c (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«akOilConservationSurcharge» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Alaska oil conservation surcharge" (pos (TaxKernel.K.«barrels».int o)) id
       (fun x => x * (if TaxKernel.K.«excludeHazardousRelease».bool o then 1 else 5) / 100)
       (level := .state) (statute := s!"AS 43.55.201; AS 43.55.300: $0.01/bbl + $0.04/bbl surcharges; {g.year}")]

-- snippet 21604bb2
-- USC-AK-21604bb2 | AS 43.60.010(a)(1)
def r_21604bb2 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«akMaltBeverageExcise» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    -- AS 43.60.011: consigned shipments to state-licensed bonded warehouses exempt until removed for sale
    [charge .excise s!"Alaska malt beverage excise tax" (pos (TaxKernel.K.«gallons».int o)) id
       (fun x => if g.year == 2026 && TaxKernel.K.«bondedWarehouse».bool o && !TaxKernel.K.«removedFromWarehouse».bool o then 0 else x * 107 / 100)
       (level := .state) (statute := s!"AS 43.60.010(a)(1), 43.60.011: $1.07 per gallon (bonded warehouse exempt until removed); {g.year}")]

-- snippet 220a846f
-- USC-IL-220a846f | 35 ILCS 200/15-175
def r_220a846f (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ilGeneralHomestead» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .propertyRecurrent s!"Illinois property tax after general homestead exemption" (pos (TaxKernel.K.«eav».int o)) id
       (fun x =>
         let ex := if !TaxKernel.K.«primaryResidence».bool o then 0 else if TaxKernel.K.«cookCounty».bool o then 10000 else if TaxKernel.K.«contiguousToCook».bool o then 8000 else 6000
         bpOf (pos (x - ex)) (pos (TaxKernel.K.«localRateBp».int o)))
       (level := .local) (statute := s!"35 ILCS 200/15-175; {g.year}")]

-- snippet 26de87fa
-- USC-AK-26de87fa | AS 43.60.010(a)(2)
def r_26de87fa (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«akCiderExcise» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    -- AS 43.60.011: consigned shipments to state-licensed bonded warehouses exempt until removed for sale
    [charge .excise s!"Alaska cider excise tax" (pos (TaxKernel.K.«gallons».int o)) id
       (fun x => if g.year == 2026 && TaxKernel.K.«bondedWarehouse».bool o && !TaxKernel.K.«removedFromWarehouse».bool o then 0 else x * 107 / 100)
       (level := .state) (statute := s!"AS 43.60.010(a)(2), 43.60.011: $1.07 per gallon (bonded warehouse exempt until removed); {g.year}")]

-- snippet 28a44419
-- USC-OH-28a44419 | Ohio Rev. Code § 4301.43
def r_28a44419 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ohWineExcise» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let rateCents :=
      if TaxKernel.K.«cider».bool o then 24
      else if TaxKernel.K.«sparkling».bool o then 148
      else if TaxKernel.K.«vermouth».bool o then 108
      else if TaxKernel.K.«mixedBeverage».bool o then 120
      else if TaxKernel.K.«abvPct».int o > 14 then 98
      else 30
    [charge .excise s!"Ohio wine and mixed beverage excise tax" (pos (TaxKernel.K.«gallons».int o)) id (fun x => x * rateCents / 100)
       (level := .state) (statute := s!"Ohio Rev. Code § 4301.43(B)-(E); {g.year}")]

-- snippet 297afb96
-- USC-IL-297afb96 | 410 ILCS 705/60-10, 65-10
def r_297afb96 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ilCannabisExcise» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let rateBp :=
      if TaxKernel.K.«cultivation».bool o then 700
      else if TaxKernel.K.«infused».bool o then 2000
      else if TaxKernel.K.«thcPct».int o > 35 then 2500
      else 1000
    [charge .excise s!"Illinois cannabis excise tax" (pos (TaxKernel.K.«amount».int o)) id (fun x => bpOf x rateBp)
       (level := .state) (statute := s!"410 ILCS 705/60-10, 65-10; {g.year}")]

-- snippet 29dac68c
-- USC-AK-29dac68c | AS 43.75.015; AS 43.75.017; AS 43.75.037
def r_29dac68c (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«akFisheriesBusiness» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let shoreSalmon := pos (TaxKernel.K.«shoreCannedSalmonValue».int o)
    let shoreOther := pos (TaxKernel.K.«shoreOtherValue».int o)
    let floating := pos (TaxKernel.K.«floatingValue».int o)
    let devShore := pos (TaxKernel.K.«developingShoreValue».int o)
    let devFloat := pos (TaxKernel.K.«developingFloatingValue».int o)
    let exempt := TaxKernel.K.«vesselHGExempt».bool o
    let prodDev := pos (TaxKernel.K.«productDevExpenditures».int o)
    let totalVal := shoreSalmon + shoreOther + floating + devShore + devFloat
    let gross :=
      if exempt then 0
      else bpOf shoreSalmon 450 + bpOf shoreOther 300 + bpOf floating 500 + bpOf devShore 100 + bpOf devFloat 300
    let credit := min (bpOf gross 5000) (bpOf prodDev 5000)
    [charge .excise s!"Alaska fisheries business tax" totalVal id (fun _ => max 0 (gross - credit))
       (level := .state) (statute := s!"AS 43.75.015, AS 43.75.017, AS 43.75.037; {g.year}")]

-- snippet 2b4e806e
-- USC-IL-2b4e806e | Chicago Municipal Code § 3-33-060; 65 ILCS 5/8-3-19
def r_2b4e806e (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ilChicagoCtaResidentialTransfer» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .transactions s!"Illinois Chicago CTA residential transfer tax" (pos (TaxKernel.K.«price».int o)) id (fun x => if TaxKernel.K.«ownerOccupied».bool o && x <= 250000 then 0 else ((x + 499) / 500) * 150 / 100)
       (level := .local) (statute := s!"Chicago Municipal Code § 3-33-060; 65 ILCS 5/8-3-19; {g.year}")]

-- snippet 2f23ed5b
-- USC-IL-2f23ed5b | 415 ILCS 5/55.8
def r_2f23ed5b (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ilTireUserFee» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Illinois tire user fee" (pos (TaxKernel.K.«tiresSold».int o)) id
       (fun x => divR .halfUp (x * 250) 100)
       (level := .state) (statute := s!"415 ILCS 5/55.8; {g.year}")]

-- snippet 37617a77
-- USC-OH-37617a77 | Ohio Rev. Code § 5743.02
def r_37617a77 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ohCigaretteExcise» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Ohio cigarette excise tax" (pos (TaxKernel.K.«packs».int o)) id (fun x => x * 160 / 100)
       (level := .state) (statute := s!"Ohio Rev. Code § 5743.02; {g.year}")]

-- snippet 3802c764
-- USC-AK-3802c764 | AS 43.50.300
def r_3802c764 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«akOtpExcise» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Alaska other tobacco products excise tax" (pos (TaxKernel.K.«wholesalePrice».int o)) id
       (fun x => bpOf x 7500)
       (level := .state) (statute := s!"AS 43.50.300: 75% of wholesale price; {g.year}")]

-- snippet 39f19744
-- USC-IL-39f19744 | Cook County Code §§ 74-63, 74-64
def r_39f19744 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ilCookClass6bIncentive» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let assdBp := if TaxKernel.K.«finalYear».bool o then 2000 else if TaxKernel.K.«penultimateYear».bool o then 1500 else 1000
    [charge .propertyRecurrent s!"Illinois Cook County Class 6b incentive property tax" (pos (TaxKernel.K.«marketValue».int o)) id (fun x => bpOf (bpOf x assdBp) (pos (TaxKernel.K.«localRateBp».int o)))
       (level := .local) (statute := s!"Cook County Code §§ 74-63, 74-64; {g.year}")]

-- snippet 3af39984
-- USC-IL-3af39984 | 35 ILCS 120/2-10, 105/3-10
def r_3af39984 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ilRetailVehicleSales» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let netPrice := max (TaxKernel.K.«price».int o - max (TaxKernel.K.«tradeInValue».int o) 0) 0
    [charge .salesTax s!"Illinois retail vehicle sales tax" (pos netPrice) id (fun x => bpOf x 625)
       (level := .state) (statute := s!"35 ILCS 120/2-10, 105/3-10; {g.year}")]

-- snippet 3b7007cc
-- USC-MO-3b7007cc | RSMo § 144.020.1(1)-(8)
def r_3b7007cc (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«moRetailSales» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Missouri retail sales tax" (pos (TaxKernel.K.«retailPurchase».int o)) id (fun x => bpOf x 400)
       (level := .state) (statute := s!"RSMo § 144.020.1(1)-(8); {g.year}")]

-- snippet 3c5451a9
-- USC-MS-3c5451a9 | Miss. Code Ann. §§ 27-65-21, 27-65-18
def r_3c5451a9 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«msContractorSales» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let amt := pos (TaxKernel.K.«amount».int o)
    let floating := TaxKernel.K.«floatingStructure».bool o
    let mfgMach := pos (TaxKernel.K.«manufacturingMachineryAmount».int o)
    let base := if floating || amt > 10000 then amt else 0
    [charge .salesTax s!"Mississippi contractor and floating structure sales tax" base id
       (fun x =>
         let m := min x mfgMach
         bpOf (x - m) 350 + bpOf m 150)
       (level := .state) (statute := s!"Miss. Code Ann. §§ 27-65-21, 27-65-18; {g.year}")]

-- snippet 3d7bda5f
-- USC-AK-3d7bda5f | AS 43.50.540(c),(h); SLA 2026 SB 164 §§ 3, 5
def r_3d7bda5f (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«akCigaretteStamp» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Alaska cigarette stamp tax net of discount" (pos (TaxKernel.K.«stampValue».int o)) id
       (fun x =>
         let disc :=
           if g.year == 2025 || (g.year == 2026 && !TaxKernel.K.«afterJune30».bool o) then
             bpOf (min x 1000000) 300 + bpOf (max (min x 2000000 - 1000000) 0) 200
           else 0
         max (x - disc) 0)
       (level := .state) (statute := s!"AS 43.50.540(c),(h); SLA 2026 SB 164 §§ 3, 5; {g.year}")]

-- snippet 3ddc90f1
-- USC-WI-3ddc90f1 | Wis. Stat. § 77.70
def r_3ddc90f1 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«wiCountySales» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Wisconsin county sales and use tax" (pos (TaxKernel.K.«taxableSales».int o)) id (fun x => bpOf x 50)
       (level := .local) (statute := s!"Wis. Stat. § 77.70: 0.50% county sales and use tax; {g.year}")]

-- snippet 474b32bd
-- USC-IL-474b32bd | Cook County Code §§ 74-63(1), 74-64(1)
def r_474b32bd (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ilCookClass1Property» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .propertyRecurrent s!"Illinois Cook County Class 1 property tax" (pos (TaxKernel.K.«marketValue».int o)) id (fun x => bpOf (bpOf x 1000) (pos (TaxKernel.K.«localRateBp».int o)))
       (level := .local) (statute := s!"Cook County Code §§ 74-63(1), 74-64(1); {g.year}")]

-- snippet 4816e650
-- USC-IL-4816e650 | 35 ILCS 200/31-10
def r_4816e650 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ilRealEstateTransfer» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .transactions s!"Illinois real estate transfer tax" (pos (TaxKernel.K.«price».int o)) id (fun x => ((x + 499) / 500) * 50 / 100)
       (level := .state) (statute := s!"35 ILCS 200/31-10; {g.year}")]

-- snippet 48e3311a
-- USC-IL-48e3311a | 35 ILCS 120/3 (P.A. 103-0592)
def r_48e3311a (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ilRotNetRemittance» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Illinois retailers occupation tax net of retailer discount" (pos (TaxKernel.K.«monthlyTaxCollected».int o)) id (fun x => max (x - min (bpOf x 175) 1000) 0)
       (level := .state) (statute := s!"35 ILCS 120/3 (P.A. 103-0592); {g.year}")]

-- snippet 4bde006b
-- USC-AK-4bde006b | AS 43.52.010; AS 43.52.020; SLA 2025 HB 123 § 2
def r_4bde006b (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«akVehicleRentalTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Alaska passenger vehicle rental tax" (pos (TaxKernel.K.«rentalFee».int o)) id
       (fun x =>
         let rateBp :=
           if g.year == 2025 && TaxKernel.K.«beforeJuly2025».bool o then 1000
           else if TaxKernel.K.«platformRental».bool o then 700
           else 900
         bpOf x rateBp)
       (level := .state) (statute := s!"AS 43.52.010; AS 43.52.020; SLA 2025 HB 123 § 2; {g.year}")]

-- snippet 4d82a2ec
-- USC-IL-4d82a2ec | 35 ILCS 120/2-10 (P.A. 103-0781)
def r_4d82a2ec (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ilGrocerySalesTax» with
  | none => []
  | some o =>
    if !yearOk g || g.year >= 2026 then [] else
    [charge .salesTax s!"Illinois state grocery sales tax" (pos (TaxKernel.K.«amount».int o)) id (fun x => bpOf x 100)
       (level := .state) (statute := s!"35 ILCS 120/2-10 (P.A. 103-0781); {g.year}")]

-- snippet 4e6add8c
-- USC-AK-4e6add8c | AS 43.40.010(a)(2),(b)(2)
def r_4e6add8c (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«akWatercraftFuelExcise» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Alaska watercraft motor fuel excise tax" (pos (TaxKernel.K.«gallons».int o)) id
       (fun x => if TaxKernel.K.«residualFuelOil».bool o then 0 else x * 5 / 100)
       (level := .state) (statute := s!"AS 43.40.010(a)(2),(b)(2): $0.05 per gallon; {g.year}")]

-- snippet 54d052d1
-- USC-IL-54d052d1 | 35 ILCS 505/2
def r_54d052d1 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ilMotorFuelTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let postJul2025 := g.year >= 2026 || TaxKernel.K.«julyOrLater».bool o
    let rateMills :=
      if TaxKernel.K.«diesel».bool o then (if postJul2025 then 558 else 545)
      else (if postJul2025 then 483 else 470)
    [charge .excise s!"Illinois motor fuel tax" (pos (TaxKernel.K.«gallons».int o)) id (fun x => x * rateMills / 1000)
       (level := .state) (statute := s!"35 ILCS 505/2; {g.year}")]

-- snippet 569dcd30
-- USC-IL-569dcd30 | 35 ILCS 120/2-10
def r_569dcd30 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ilQualifyingFoodDrugSales» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    if g.year >= 2026 && !TaxKernel.K.«drugsOrMedical».bool o then [] else
    [charge .salesTax s!"Illinois qualifying food and drug sales tax" (pos (TaxKernel.K.«amount».int o)) id (fun x => bpOf x 100)
       (level := .state) (statute := s!"35 ILCS 120/2-10; {g.year}")]

-- snippet 5738fa2b
-- USC-AK-5738fa2b | AS 43.61.010(a)
def r_5738fa2b (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«akMarijuanaExcise» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Alaska marijuana excise tax" (pos (TaxKernel.K.«ounces».int o)) id
       (fun x => x * 50)
       (level := .state) (statute := s!"AS 43.61.010(a): $50 per ounce; {g.year}")]

-- snippet 58bfa158
-- USC-IL-58bfa158 | 235 ILCS 5/8-1
def r_58bfa158 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ilLiquorGallonage» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let rateMills :=
      if TaxKernel.K.«spirits».bool o then 8550
      else if TaxKernel.K.«wine».bool o then 1390
      else 231
    [charge .excise s!"Illinois liquor gallonage tax" (pos (TaxKernel.K.«gallons».int o)) id (fun x => x * rateMills / 1000)
       (level := .state) (statute := s!"235 ILCS 5/8-1; {g.year}")]

-- snippet 5a29166f
-- USC-IL-5a29166f | Cook County Code §§ 74-63(3), 74-64(3)
def r_5a29166f (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ilCookClass3Property» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .propertyRecurrent s!"Illinois Cook County Class 3 property tax" (pos (TaxKernel.K.«marketValue».int o)) id (fun x => bpOf (bpOf x 1000) (pos (TaxKernel.K.«localRateBp».int o)))
       (level := .local) (statute := s!"Cook County Code §§ 74-63(3), 74-64(3); {g.year}")]

-- snippet 5aea154f
-- USC-AK-5aea154f | AS 43.60.010(c)
def r_5aea154f (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«akSmallBrewerExcise» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    -- AS 43.60.011: consigned shipments to state-licensed bonded warehouses exempt until removed for sale
    [charge .excise s!"Alaska small brewer malt beverage excise tax" (pos (TaxKernel.K.«gallons».int o)) id
       (fun x => if g.year == 2026 && TaxKernel.K.«bondedWarehouse».bool o && !TaxKernel.K.«removedFromWarehouse».bool o then 0 else min x 1860000 * 35 / 100 + max (x - 1860000) 0 * 107 / 100)
       (level := .state) (statute := s!"AS 43.60.010(c), 43.60.011: $0.35/gal first 60,000 bbl (bonded warehouse exempt until removed); {g.year}")]

-- snippet 5eec7370
-- USC-OH-5eec7370 | Ohio Rev. Code § 5735.05
def r_5eec7370 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ohGasolineExcise» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Ohio gasoline motor fuel excise tax" (pos (TaxKernel.K.«gallons».int o)) id (fun x => x * 385 / 1000)
       (level := .state) (statute := s!"Ohio Rev. Code § 5735.05(E)(1); {g.year}")]

-- snippet 5f6b0bb4
-- USC-AK-5f6b0bb4 | AS 43.40.005
def r_5f6b0bb4 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«akRefinedFuelSurcharge» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Alaska refined fuel surcharge" (pos (TaxKernel.K.«gallons».int o)) id
       (fun x => if TaxKernel.K.«exempt».bool o then 0 else x * 95 / 10000)
       (level := .state) (statute := s!"AS 43.40.005: $0.0095 per gallon; {g.year}")]

-- snippet 6075be42
-- USC-IL-6075be42 | Cook County Code § 74-106
def r_6075be42 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ilCookExemptTransfer» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let exempt := TaxKernel.K.«exemptGovernment».bool o || TaxKernel.K.«exemptCharity».bool o || TaxKernel.K.«exemptDebtSecurity».bool o || TaxKernel.K.«pre1979Deed».bool o
    [charge .transactions s!"Illinois Cook County exempt transfer tax" (pos (TaxKernel.K.«price».int o)) id (fun x => if exempt then 0 else ((x + 499) / 500) * 25 / 100)
       (level := .local) (statute := s!"Cook County Code § 74-106; {g.year}")]

-- snippet 60e12f24
-- USC-OH-60e12f24 | Ohio Rev. Code § 4301.12
def r_60e12f24 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ohSpirituousLiquorExcise» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Ohio spirituous liquor gallonage tax" (pos (TaxKernel.K.«gallons».int o)) id (fun x => x * 338 / 100)
       (level := .state) (statute := s!"Ohio Rev. Code § 4301.12(B); {g.year}")]

-- snippet 615d0204
-- USC-OH-615d0204 | Ohio Rev. Code § 5727.81
def r_615d0204 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ohKilowattHourTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Ohio electricity kilowatt-hour tax" (pos (TaxKernel.K.«kwh».int o)) id
       (fun x => (min x 2000 * 465 + min (max (x - 2000) 0) 13000 * 419 + max (x - 15000) 0 * 363) / 100000)
       (level := .state) (statute := s!"Ohio Rev. Code § 5727.81(A), (C); {g.year}")]

-- snippet 624d07de
-- USC-AK-624d07de | AS 43.40.010(a)(1),(b)(1)
def r_624d07de (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«akAviationGasolineExcise» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Alaska aviation gasoline excise tax" (pos (TaxKernel.K.«gallons».int o)) id
       (fun x => x * 47 / 1000)
       (level := .state) (statute := s!"AS 43.40.010(a)(1),(b)(1): $0.047 per gallon; {g.year}")]

-- snippet 63391837
-- USC-IL-63391837 | Cook County Code § 74-102(a)
def r_63391837 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ilCookNetTransferTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .transactions s!"Illinois Cook County net transfer tax" (max (pos (TaxKernel.K.«price».int o) - pos (TaxKernel.K.«assumedMortgage».int o)) 0) id (fun x => ((x + 499) / 500) * 25 / 100)
       (level := .local) (statute := s!"Cook County Code § 74-102(a); {g.year}")]

-- snippet 68ac39d1
-- USC-IL-68ac39d1 | 35 ILCS 143/10-10
def r_68ac39d1 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ilTobaccoProductsTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let postJul2025 := g.year >= 2026 || TaxKernel.K.«julyOrLater».bool o
    let rateBp := if postJul2025 then 4500 else if TaxKernel.K.«eCig».bool o then 1500 else 3600
    [charge .excise s!"Illinois tobacco products excise tax" (pos (TaxKernel.K.«wholesalePrice».int o)) id (fun x => bpOf x rateBp)
       (level := .state) (statute := s!"35 ILCS 143/10-10; {g.year}")]

-- snippet 6a3b22cd
-- USC-OH-6a3b22cd | Ohio Rev. Code § 3780.22
def r_6a3b22cd (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ohCannabisExcise» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Ohio adult-use cannabis excise tax" (pos (TaxKernel.K.«retailSales».int o)) id (fun x => bpOf x 1000)
       (level := .state) (statute := s!"Ohio Rev. Code § 3780.22(B), (D); {g.year}")]

-- snippet 6b15401d
-- USC-IL-6b15401d | 35 ILCS 5/201(c), (d)
def r_6b15401d (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ilPassThroughReplacementTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .cit s!"Illinois pass-through personal property replacement tax" (pos (TaxKernel.K.«netIncome».int o)) id (fun x => bpOf x 150)
       (level := .state) (statute := s!"35 ILCS 5/201(c), (d); {g.year}")]

-- snippet 6dc2a206
-- USC-IL-6dc2a206 | Cook County Code §§ 74-63(5), 74-64(5)
def r_6dc2a206 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ilCookClass5aProperty» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .propertyRecurrent s!"Illinois Cook County Class 5a property tax" (pos (TaxKernel.K.«marketValue».int o)) id (fun x => bpOf (bpOf x 2500) (pos (TaxKernel.K.«localRateBp».int o)))
       (level := .local) (statute := s!"Cook County Code §§ 74-63(5), 74-64(5); {g.year}")]

-- snippet 6ebbc22f
-- USC-IL-6ebbc22f | 35 ILCS 200/31-10, 31-15
def r_6ebbc22f (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ilControllingInterestTransfer» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let netVal := max (TaxKernel.K.«price».int o - max (TaxKernel.K.«assumedMortgage».int o) 0) 0
    [charge .transactions s!"Illinois controlling interest transfer tax" (pos netVal) id (fun x => ((x + 499) / 500) * 50 / 100)
       (level := .state) (statute := s!"35 ILCS 200/31-10, 31-15; {g.year}")]

-- snippet 7164ec1c
-- USC-MS-7164ec1c | Miss. Code Ann. § 27-65-111
def r_7164ec1c (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«msSalesExemption» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let exempt := TaxKernel.K.«snapFood».bool o || TaxKernel.K.«prescriptionDrugs».bool o || TaxKernel.K.«agriculturalInputs».bool o || TaxKernel.K.«interstateCommerce».bool o
    [charge .salesTax s!"Mississippi retail sales tax exemption rule" (pos (TaxKernel.K.«amount».int o)) id (fun x => if exempt then 0 else bpOf x 700)
       (level := .state) (statute := s!"Miss. Code Ann. § 27-65-111; {g.year}")]

-- snippet 798375ea
-- USC-IL-798375ea | Cook County Code § 74-102(a), (d)
def r_798375ea (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ilCookTransferTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .transactions s!"Illinois Cook County grantor transfer tax" (pos (TaxKernel.K.«price».int o)) id (fun x => ((x + 499) / 500) * 25 / 100)
       (level := .local) (statute := s!"Cook County Code § 74-102(a), (d); {g.year}")]

-- snippet 7d1c552e
-- USC-OR-7d1c552e | ORS 803.570; OR DMV Fees 11/2026
def r_7d1c552e (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«orPlateVinFee» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let fee :=
      if TaxKernel.K.«plateTransfer».bool o then 30
      else if TaxKernel.K.«replacementTwoPlates».bool o then 38
      else if TaxKernel.K.«replacementOnePlate».bool o then 25
      else if TaxKernel.K.«onePlate».bool o then 13
      else if TaxKernel.K.«stickersOnly».bool o then 10
      else if TaxKernel.K.«vinInspection».bool o then 9
      else 26
    [charge .other s!"Oregon vehicle plate and VIN fee" (pos (TaxKernel.K.«count».int o)) id (fun x => x * fee)
       (level := .state) (statute := s!"ORS 803.570; {g.year}")]

-- snippet 7e04f2d8
-- USC-AK-7e04f2d8 | AS 43.40.010(a),(b)
def r_7e04f2d8 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«akMotorFuelExcise» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Alaska motor fuel excise tax" (pos (TaxKernel.K.«gallons».int o)) id
       (fun x => x * 8 / 100)
       (level := .state) (statute := s!"AS 43.40.010(a),(b): $0.08 per gallon; {g.year}")]

-- snippet 7f036c80
-- USC-AK-7f036c80 | AS 43.40.010(a)(4),(b)(4)
def r_7f036c80 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«akGasoholExcise» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Alaska alcohol-blended motor fuel excise tax" (pos (TaxKernel.K.«gallons».int o)) id
       (fun x => if TaxKernel.K.«coNonattainment».bool o then x * 2 / 100 else x * 8 / 100)
       (level := .state) (statute := s!"AS 43.40.010(a)(4),(b)(4): reduced by $0.06/gal in CO nonattainment months; {g.year}")]

-- snippet 7fea94fb
/-- AS 43.56.018(a),(b),(d)(2),(e) (sunset repealed by § 15 ch 15 SLA 2025; active 2025-2026):
    "The amount of the credit is 50 percent of contributions" against AS 43.56 oil and gas property tax,
    subject to a combined annual cap of "$3,000,000" per taxpayer or affiliated group across Title 43/21 education credits,
    nonrefundable and no carryforward ("may not reduce a person's tax liability under this chapter to below zero"). -/
def akEduCredit (o : Json) : Int :=
  let contrib := pos (TaxKernel.K.«akEducationContribution».int o) + pos (TaxKernel.K.«educationContribution».int o)
  let cap := pos (3000000 - pos (TaxKernel.K.«otherTitle43EduCredits».int o))
  min (divR .halfUp (contrib * 50) 100) cap

-- USC-AK-7fea94fb | AS 43.56.010(d); AS 43.56.018(a)-(e)
-- USC-AK-7fea94fb | AS 43.56.010(d)
def r_7fea94fb (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«akOilGasMunicipalCredit» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let eduCr := akEduCredit o
    [charge .propertyRecurrent s!"Alaska oil and gas property tax net of municipal credit" (pos (TaxKernel.K.«value».int o)) id
       (fun x => max (bpOf x 200 - max (TaxKernel.K.«municipalPropertyTax».int o) 0 - eduCr) 0)
       (level := .state) (statute := s!"AS 43.56.010(d): municipal property tax credit against 20-mill levy; AS 43.56.018(a)-(e): 50% education contribution credit ($3,000,000 cap, nonrefundable); {g.year}")]

-- snippet 81d25b6f
-- USC-AK-81d25b6f | AS 43.70.030(a)
def r_81d25b6f (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«akBusinessLicense» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .other s!"Alaska state business license fee" (pos (TaxKernel.K.«licenses».int o)) id
       (fun x =>
         let fee := if TaxKernel.K.«soleProprietor».bool o && (TaxKernel.K.«age».int o >= 65 || TaxKernel.K.«disabledVeteran».bool o) then 25 else 50
         x * fee)
       (level := .state) (statute := s!"AS 43.70.030(a): $50 annual fee ($25 sole proprietor age 65+ or disabled veteran); {g.year}")]

-- snippet 82f9cbe7
-- USC-AK-82f9cbe7 | AS 43.40.013; SLA 2026 SB 164 § 1
def r_82f9cbe7 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«akFuelDealerRemittance» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Alaska motor fuel tax net of dealer remittance deduction" (pos (TaxKernel.K.«fuelTaxDue».int o)) id
       (fun x =>
         let ded := if g.year == 2025 || (g.year == 2026 && !TaxKernel.K.«afterJune30».bool o) then min (bpOf x 100) 100 else 0
         max (x - ded) 0)
       (level := .state) (statute := s!"AS 43.40.013; SLA 2026 SB 164 § 1: 1% max $100/month through June 30, 2026; {g.year}")]

-- snippet 83856aaf
-- USC-OH-83856aaf | Ohio Rev. Code § 4301.42
def r_83856aaf (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ohBottledBeerExcise» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let over12 := TaxKernel.K.«over12Oz».bool o
    [charge .excise s!"Ohio bottled beer excise tax" (pos (TaxKernel.K.«ounces».int o)) id
       (fun x => if over12 then ((x + 5) / 6) * 84 / 10000 else x * 14 / 10000)
       (level := .state) (statute := s!"Ohio Rev. Code § 4301.42; {g.year}")]

-- snippet 883e0f19
-- USC-OR-883e0f19 | ORS 801.041; OR DMV Fees 11/2026
def r_883e0f19 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«orCountyVehicleReg» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let twoYr := if TaxKernel.K.«multnomah».bool o then 112 else if TaxKernel.K.«washington».bool o || TaxKernel.K.«clackamas».bool o then 60 else 0
    let mult := if TaxKernel.K.«registrationYears».int o == 4 then 2 else 1
    [charge .other s!"Oregon county vehicle registration fee" (pos (TaxKernel.K.«vehicles@count».int o)) id (fun x => x * twoYr * mult)
       (level := .local) (statute := s!"ORS 801.041; {g.year}")]

-- snippet 8a170bf6
-- USC-IL-8a170bf6 | Cook County Code §§ 74-63, 74-64 (Ord. 26-0936)
def r_8a170bf6 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ilCookClass8MicroProperty» with
  | none => []
  | some o =>
    if !yearOk g || g.year < 2026 then [] else
    let assdBp := if pos (TaxKernel.K.«incentiveYear».int o) <= 30 then 1000 else 2500
    [charge .propertyRecurrent s!"Illinois Cook County Class 8 MICRO property tax" (pos (TaxKernel.K.«marketValue».int o)) id (fun x => bpOf (bpOf x assdBp) (pos (TaxKernel.K.«localRateBp».int o)))
       (level := .local) (statute := s!"Cook County Code §§ 74-63, 74-64 (Ord. 26-0936); {g.year}")]

-- snippet 8c8d814a
-- USC-WI-8c8d814a | Wis. Stat. § 77.70
def r_8c8d814a (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«wiManitowocCountySales» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Wisconsin Manitowoc County sales and use tax" (pos (TaxKernel.K.«taxableSales».int o)) id (fun x => bpOf x 50)
       (level := .local) (statute := s!"Wis. Stat. § 77.70: 0.50% Manitowoc County sales and use tax; {g.year}")]

-- snippet 8d459971
-- USC-MS-8d459971 | Miss. Code Ann. § 27-65-17(1)(g)-(m)
def r_8d459971 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«msSpecialTppSales» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let rateBp :=
      if TaxKernel.K.«electricPowerAssoc».bool o then 100
      else if TaxKernel.K.«vendingFood».bool o then 800
      else if TaxKernel.K.«dairy».bool o then 350
      else if TaxKernel.K.«oilGasEquip».bool o then 450
      else 300
    [charge .salesTax s!"Mississippi special tangible personal property sales tax" (pos (TaxKernel.K.«amount».int o)) id (fun x => bpOf x rateBp)
       (level := .state) (statute := s!"Miss. Code Ann. § 27-65-17(1)(g)-(m); {g.year}")]

-- snippet 8f9da705
-- USC-IL-8f9da705 | Cook County Code §§ 74-63, 74-64
def r_8f9da705 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ilCookClass7cProperty» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let yr := pos (TaxKernel.K.«incentiveYear».int o)
    let assdBp := if yr <= 3 then 1000 else if yr == 4 then 1500 else if yr == 5 then 2000 else 2500
    [charge .propertyRecurrent s!"Illinois Cook County Class 7c property tax" (pos (TaxKernel.K.«marketValue».int o)) id (fun x => bpOf (bpOf x assdBp) (pos (TaxKernel.K.«localRateBp».int o)))
       (level := .local) (statute := s!"Cook County Code §§ 74-63, 74-64; {g.year}")]

-- snippet 925f9399
-- USC-SC-925f9399 | S.C. Code Title 4 Ch. 10; SCDOR /tax/sales
def r_925f9399 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«scLocalOptionSales» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"South Carolina county local option sales tax" (pos (TaxKernel.K.«taxableSales».int o)) id (fun x => bpOf x 100)
       (level := .local) (statute := s!"S.C. Code Title 4 Ch. 10: 1% county local option sales and use tax; {g.year}")]

-- snippet 95c90054
-- USC-IL-95c90054 | 35 ILCS 155/3, 4
def r_95c90054 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ilAutoRentalTax» with
  | none => []
  | some o =>
    if !yearOk g || TaxKernel.K.«exempt».bool o then [] else
    [charge .salesTax s!"Illinois automobile renting occupation tax" (pos (TaxKernel.K.«grossReceipts».int o)) id (fun x => bpOf x 500)
       (level := .state) (statute := s!"35 ILCS 155/3, 4; {g.year}")]

-- snippet 96685c78
-- USC-IL-96685c78 | 35 ILCS 5/207 (P.A. 103-0592)
def r_96685c78 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ilCorpNldCap» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let nol := pos (TaxKernel.K.«nolCarryforward».int o)
    [charge .cit s!"Illinois corporate income tax after NLD cap" (pos (TaxKernel.K.«netIncome».int o)) id
       (fun x =>
         let nld := min x (min nol 500000)
         bpOf (pos (x - nld)) 700)
       (level := .state) (statute := s!"35 ILCS 5/207 (P.A. 103-0592), 5/201(b)(8); {g.year}")]

-- snippet 9782fd9f
-- USC-MO-9782fd9f | RSMo § 149.015.1
def r_9782fd9f (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«moCigaretteExcise» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Missouri cigarette excise tax" (pos (TaxKernel.K.«cigarettePacks».int o)) id (fun x => x * 17 / 100)
       (level := .state) (statute := s!"RSMo § 149.015.1; {g.year}")]

-- snippet 9a4276d6
-- USC-IL-9a4276d6 | 35 ILCS 120/2, 105/3 (P.A. 103-0592)
def r_9a4276d6 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ilLeaseSalesTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Illinois lease sales tax" (pos (TaxKernel.K.«leasePayments».int o)) id
       (fun x => bpOf x (if TaxKernel.K.«excludedTitledProperty».bool o then 0 else 625))
       (level := .state) (statute := s!"35 ILCS 120/2, 105/3 (P.A. 103-0592); {g.year}")]

-- snippet 9fc30710
-- USC-MO-9fc30710 | RSMo § 137.115.1
def r_9fc30710 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«moPersonalProperty» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .propertyRecurrent s!"Missouri personal property tax" (pos (TaxKernel.K.«personalPropertyValue».int o)) id (fun x => bpOf (x / 3) (pos (TaxKernel.K.«localRateBp».int o)))
       (level := .local) (statute := s!"RSMo § 137.115.1; {g.year}")]

-- snippet 9fe44302
-- USC-MO-9fe44302 | RSMo § 144.020.1(9)
def r_9fe44302 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«moVehicleTitlingSales» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Missouri motor vehicle titling sales tax" (pos (TaxKernel.K.«vehiclePurchasePrice».int o)) id (fun x => bpOf x 400)
       (level := .state) (statute := s!"RSMo § 144.020.1(9); {g.year}")]

-- snippet a08acbb2
-- USC-AK-a08acbb2 | AS 43.50.330(b); SLA 2026 SB 164 § 2
def r_a08acbb2 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«akOtpRemittance» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Alaska OTP tax net of remittance deduction" (pos (TaxKernel.K.«otpTaxGross».int o)) id
       (fun x =>
         let ded := if g.year == 2025 || (g.year == 2026 && !TaxKernel.K.«afterJune30».bool o) then bpOf x 40 else 0
         max (x - ded) 0)
       (level := .state) (statute := s!"AS 43.50.330(b); SLA 2026 SB 164 § 2: 0.4% deduction through June 30, 2026; {g.year}")]

-- snippet a1c8a11a
-- USC-IL-a1c8a11a | Cook County Code §§ 74-63(4), 74-64(4)
def r_a1c8a11a (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ilCookClass4Property» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .propertyRecurrent s!"Illinois Cook County Class 4 property tax" (pos (TaxKernel.K.«marketValue».int o)) id (fun x => bpOf (bpOf x 2000) (pos (TaxKernel.K.«localRateBp».int o)))
       (level := .local) (statute := s!"Cook County Code §§ 74-63(4), 74-64(4); {g.year}")]

-- snippet a498efeb
-- USC-AK-a498efeb | AS 43.52.030; AS 43.52.040; AS 43.52.090
def r_a498efeb (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«akRvRentalTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Alaska recreational vehicle rental tax" (pos (TaxKernel.K.«rvRentalFee».int o)) id
       (fun x =>
         if TaxKernel.K.«government».bool o || TaxKernel.K.«rentalDays».int o > 90 then 0
         else bpOf x 300)
       (level := .state) (statute := s!"AS 43.52.030; AS 43.52.040; AS 43.52.090: 3% on rentals <= 90 days; {g.year}")]

-- snippet a500ab15
-- USC-OR-a500ab15 | ORS 803.090; OR DMV Fees 11/2026
def r_a500ab15 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«orVehicleTitle» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let mpg := TaxKernel.K.«combinedMpg».int o
    let fee :=
      if TaxKernel.K.«salvage».bool o then 27
      else if TaxKernel.K.«heavyVehicle».bool o then 90
      else if TaxKernel.K.«electric».bool o then 192
      else if mpg >= 40 then 116
      else if mpg >= 20 then 106
      else 101
    [charge .other s!"Oregon vehicle title fee" (pos (TaxKernel.K.«titles».int o)) id (fun x => x * fee)
       (level := .state) (statute := s!"ORS 803.090; {g.year}")]

-- snippet a7927b18
-- USC-OH-a7927b18 | Ohio Rev. Code § 5735.05
def r_a7927b18 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ohDieselExcise» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Ohio diesel motor fuel excise tax" (pos (TaxKernel.K.«gallons».int o)) id (fun x => x * 47 / 100)
       (level := .state) (statute := s!"Ohio Rev. Code § 5735.05(E)(2); {g.year}")]

-- snippet a99a80e3
-- USC-OH-a99a80e3 | Ohio Rev. Code § 5753.021
def r_a99a80e3 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ohSportsGamingTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Ohio sports gaming receipts tax" (pos (TaxKernel.K.«receipts».int o)) id (fun x => bpOf x 2000)
       (level := .state) (statute := s!"Ohio Rev. Code § 5753.021; {g.year}")]

-- snippet aa448519
-- USC-OR-aa448519 | OR DOR Revenue Measures Report 2025
def r_aa448519 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«orMetroPropertyTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .propertyRecurrent s!"Oregon Metro property tax" (pos (TaxKernel.K.«assessedValue».int o)) id (fun x => x * 5746 / 10000000)
       (level := .local) (statute := s!"OR DOR Revenue Measures Report 2025: $0.5746 per $1,000 AV; {g.year}")]

-- snippet aafa60e4
-- USC-WI-aafa60e4 | Wis. Stat. § 77.70
def r_aafa60e4 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«wiRacineCountySales» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Wisconsin Racine County sales and use tax" (pos (TaxKernel.K.«taxableSales».int o)) id (fun x => bpOf x 50)
       (level := .local) (statute := s!"Wis. Stat. § 77.70: 0.50% Racine County sales and use tax; {g.year}")]

-- snippet b1422ae2
-- USC-WI-b1422ae2 | Wis. Stat. § 77.701
def r_b1422ae2 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«wiMilwaukeeCitySales» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Wisconsin City of Milwaukee sales and use tax" (pos (TaxKernel.K.«taxableSales».int o)) id (fun x => bpOf x 200)
       (level := .local) (statute := s!"Wis. Stat. § 77.701: 2.0% City of Milwaukee sales and use tax; {g.year}")]

-- snippet b1f77913
-- USC-OH-b1f77913 | Ohio Rev. Code § 5743.51
def r_b1f77913 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ohOtherTobaccoExcise» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let rateBp := if TaxKernel.K.«littleCigars».bool o then 3700 else 1700
    let vaporTax := max (TaxKernel.K.«vaporMl».int o) 0 * 10 / 100
    let baseVal := max (TaxKernel.K.«wholesalePrice».int o) 0 + (if TaxKernel.K.«wholesalePrice».int o == 0 && vaporTax > 0 then 1 else 0)
    [charge .excise s!"Ohio other tobacco and vapor products tax" (pos baseVal) id
       (fun _ => bpOf (max (TaxKernel.K.«wholesalePrice».int o) 0) rateBp + vaporTax)
       (level := .state) (statute := s!"Ohio Rev. Code § 5743.51(A); {g.year}")]

-- snippet b263c1bb
-- USC-IL-b263c1bb | Cook County Code §§ 74-63(5), 74-64(5)
def r_b263c1bb (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ilCookClass5bProperty» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .propertyRecurrent s!"Illinois Cook County Class 5b property tax" (pos (TaxKernel.K.«marketValue».int o)) id (fun x => bpOf (bpOf x 2500) (pos (TaxKernel.K.«localRateBp».int o)))
       (level := .local) (statute := s!"Cook County Code §§ 74-63(5), 74-64(5); {g.year}")]

-- snippet b3965b8e
-- USC-OH-b3965b8e | Ohio Rev. Code § 5749.02
def r_b3965b8e (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ohSeveranceTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let rateMills :=
      if TaxKernel.K.«gas».bool o then 25
      else if TaxKernel.K.«salt».bool o then 40
      else if TaxKernel.K.«limestoneOrSand».bool o then 20
      else if TaxKernel.K.«clayOrShale».bool o then 10
      else 100
    [charge .excise s!"Ohio natural resources severance tax" (pos (TaxKernel.K.«units».int o)) id (fun x => x * rateMills / 1000)
       (level := .state) (statute := s!"Ohio Rev. Code § 5749.02(A)(1)-(9); {g.year}")]

-- snippet b84b3b77
-- USC-AK-b84b3b77 | AS 43.40.030(a)
def r_b84b3b77 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«akNonhighwayFuelExcise» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Alaska nonhighway motor fuel net excise tax" (pos (TaxKernel.K.«gallons».int o)) id
       (fun x => if TaxKernel.K.«nonhighway».bool o then x * 2 / 100 else x * 8 / 100)
       (level := .state) (statute := s!"AS 43.40.030(a): $0.06/gal nonhighway refund against $0.08/gal tax; {g.year}")]

-- snippet c01c807a
-- USC-IL-c01c807a | 805 ILCS 5/15.35, 15.45, 15.75
def r_c01c807a (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ilCorpFranchiseTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let cap := TaxKernel.K.«paidInCapital».int o
    if cap <= 0 then [] else
    let gross := min (max (bpOf cap 10) 25) 2000000
    let netTax := max (gross - 10000) 0
    [charge .cit s!"Illinois corporate franchise tax" (pos netTax) id id
       (level := .state) (statute := s!"805 ILCS 5/15.35, 15.45, 15.75; {g.year}")]

-- snippet c1142d48
-- USC-MO-c1142d48 | RSMo § 143.071.3
def r_c1142d48 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«moCorporateIncome@object» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .cit s!"Missouri corporate income tax" (pos (TaxKernel.K.«taxableIncome».int o)) id (fun x => bpOf x 400)
       (level := .state) (statute := s!"RSMo § 143.071.3; {g.year}")]

-- snippet c15aaa38
-- USC-IL-c15aaa38 | 35 ILCS 200/31-45
def r_c15aaa38 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ilRettExemptTransfer» with
  | none => []
  | some o =>
    if !yearOk g || TaxKernel.K.«exempt».bool o then [] else
    let basis := if TaxKernel.K.«actualExchange».bool o then TaxKernel.K.«boot».int o else TaxKernel.K.«price».int o
    if basis < 100 then [] else
    [charge .transactions s!"Illinois real estate transfer tax after exemptions" (pos basis) id (fun x => ((x + 499) / 500) * 50 / 100)
       (level := .state) (statute := s!"35 ILCS 200/31-45; {g.year}")]

-- snippet c9f3c944
-- USC-AK-c9f3c944 | AS 43.60.060; AS 43.60.010(a)
def r_c9f3c944 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«akDirectShipmentAlcohol» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let malt := pos (TaxKernel.K.«maltGallons».int o)
    let wine := pos (TaxKernel.K.«wineGallons».int o)
    let spirits := pos (TaxKernel.K.«spiritsGallons».int o)
    let tax := malt * 107 / 100 + wine * 250 / 100 + spirits * 1280 / 100
    [charge .excise s!"Alaska direct shipment alcohol excise" (malt + wine + spirits) id (fun _ => tax)
       (level := .state) (statute := s!"AS 43.60.060, AS 43.60.010(a); {g.year}")]

-- snippet ca439317
-- USC-WI-ca439317 | Wis. Stat. § 77.53
def r_ca439317 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«wiUseTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Wisconsin state use tax" (pos (TaxKernel.K.«taxablePurchases».int o)) id (fun x => bpOf x 500)
       (level := .state) (statute := s!"Wis. Stat. § 77.53: 5.0% state use tax; {g.year}")]

-- snippet cb4ef6cb
-- USC-OR-cb4ef6cb | ORS 803.105; OR DMV Fees 11/2026
def r_cb4ef6cb (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«orLateTitleTransfer» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .other s!"Oregon late title transfer fee" (pos (TaxKernel.K.«lateDays».int o)) id (fun d => if d > 60 then 50 else if d >= 31 then 25 else 0)
       (level := .state) (statute := s!"ORS 803.105; {g.year}")]

-- snippet d5c7c8c2
-- USC-AK-d5c7c8c2 | AS 43.40.100(2)
def r_d5c7c8c2 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«akMotorFuelExemptCheck» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Alaska motor fuel excise tax with exemptions" (pos (TaxKernel.K.«gallons».int o)) id
       (fun x =>
         if TaxKernel.K.«foreignExport».bool o || TaxKernel.K.«heatingFuel».bool o || TaxKernel.K.«government».bool o || TaxKernel.K.«utility».bool o then 0
         else x * 8 / 100)
       (level := .state) (statute := s!"AS 43.40.100(2): exemptions for foreign exports, heating fuel, govt, utilities; {g.year}")]

-- snippet d80d60c8
-- USC-IL-d80d60c8 | 35 ILCS 145/3
def r_d80d60c8 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ilHotelOperatorsTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Illinois hotel operators occupation tax" (pos (TaxKernel.K.«grossReceipts».int o)) id (fun x => bpOf x 564)
       (level := .state) (statute := s!"35 ILCS 145/3; {g.year}")]

-- snippet d8aff21d
-- USC-WI-d8aff21d | Wis. Stat. § 77.52
def r_d8aff21d (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«wiRetailSales» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Wisconsin retail sales tax" (pos (TaxKernel.K.«taxableSales».int o)) id (fun x => bpOf x 500)
       (level := .state) (statute := s!"Wis. Stat. § 77.52: 5.0% state retail sales tax; {g.year}")]

-- snippet da03fca1
-- USC-WI-da03fca1 | Wis. Stat. § 77.70(2)
def r_da03fca1 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«wiMilwaukeeCountySales» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Wisconsin Milwaukee County sales and use tax" (pos (TaxKernel.K.«taxableSales».int o)) id (fun x => bpOf x 90)
       (level := .local) (statute := s!"Wis. Stat. § 77.70(2): 0.90% Milwaukee County sales and use tax; {g.year}")]

-- snippet db1a19f2
-- USC-IL-db1a19f2 | 35 ILCS 5/201(b)(8)
def r_db1a19f2 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ilCorporateIncome» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let rateBp := if TaxKernel.K.«trustOrEstate».bool o then 495 else 700
    [charge .cit s!"Illinois corporate income tax" (pos (TaxKernel.K.«netIncome».int o)) id (fun x => bpOf x rateBp)
       (level := .state) (statute := s!"35 ILCS 5/201(b)(8); {g.year}")]

-- snippet e126bc1c
-- USC-OH-e126bc1c | Ohio Rev. Code § 5739.02(A)(1)
def r_e126bc1c (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ohStateSalesTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Ohio state sales tax" (pos (TaxKernel.K.«amount».int o)) id (fun x => bpOf x 575)
       (level := .state) (statute := s!"Ohio Rev. Code § 5739.02(A)(1); {g.year}")]

-- snippet e2d9b4f4
-- USC-MS-e2d9b4f4 | Miss. Code Ann. § 27-67-5
def r_e2d9b4f4 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«msUseTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let rateBp := if TaxKernel.K.«groceries@flag».bool o then 500 else 700
    [charge .salesTax s!"Mississippi state use tax" (pos (TaxKernel.K.«amount».int o)) id (fun x => bpOf x rateBp)
       (level := .state) (statute := s!"Miss. Code Ann. § 27-67-5; {g.year}")]

-- snippet e66bfcf9
-- USC-IL-e66bfcf9 | 35 ILCS 120/2(b), (c)
def r_e66bfcf9 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ilRemoteRetailerTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Illinois remote retailer sales tax" (pos (TaxKernel.K.«remoteSales».int o)) id
       (fun x => bpOf x (if (TaxKernel.K.«grossReceipts».int o >= 100000) || (g.year == 2025 && TaxKernel.K.«transactions».int o >= 200) then 625 else 0))
       (level := .state) (statute := s!"35 ILCS 120/2(b), (c); {g.year}")]

-- snippet ec992b82
-- USC-AK-ec992b82 | AS 43.56.010(a); AS 43.56.018(a)-(e)
-- USC-AK-ec992b82 | AS 43.56.010(a)
def r_ec992b82 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«akOilGasProperty» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let eduCr := akEduCredit o
    [charge .propertyRecurrent s!"Alaska oil and gas property tax" (pos (TaxKernel.K.«value».int o)) id
       (fun x => max (bpOf x 200 - eduCr) 0)
       (level := .state) (statute := s!"AS 43.56.010(a): 20 mills (2%) on full value; AS 43.56.018(a)-(e): 50% education contribution credit ($3,000,000 cap, nonrefundable); {g.year}")]

-- snippet ed8a8291
-- USC-IL-ed8a8291 | 35 ILCS 5/304(h)
def r_ed8a8291 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ilApportionedCit» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let ilS := pos (TaxKernel.K.«ilSales».int o)
    let totS := pos (TaxKernel.K.«totalSales».int o)
    [charge .cit s!"Illinois apportioned corporate income tax" (pos (TaxKernel.K.«baseIncome».int o)) id
       (fun x =>
         let app := if totS == 0 then 0 else divR .halfUp (x * ilS) totS
         bpOf app 700)
       (level := .state) (statute := s!"35 ILCS 5/304(h), 5/201(b)(8); {g.year}")]

-- snippet f2d4014a
-- USC-OR-f2d4014a | ORS 803.420; OR DMV Fees 11/2026
def r_f2d4014a (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«orNewVehicleMcoReg» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let mpg := TaxKernel.K.«combinedMpg».int o
    let stateTwoYr :=
      if TaxKernel.K.«oregoEnrolled».bool o then 86
      else if TaxKernel.K.«motorcycle».bool o then 88
      else if TaxKernel.K.«electric».bool o then (if g.year == 2025 then 316 else 376)
      else if mpg >= 40 then (if g.year == 2025 then 156 else 216)
      else if mpg >= 20 then 136
      else 126
    let countyTwoYr := if TaxKernel.K.«multnomah».bool o then 112 else if TaxKernel.K.«washington».bool o || TaxKernel.K.«clackamas».bool o then 60 else 0
    let mult := if TaxKernel.K.«registrationYears».int o == 4 then 2 else 1
    [charge .other s!"Oregon 4-year new vehicle registration fee" (pos (TaxKernel.K.«vehicles@count».int o)) id (fun x => x * (stateTwoYr + countyTwoYr) * mult)
       (level := .state) (statute := s!"ORS 803.420; {g.year}")]

-- snippet f4176f69
-- USC-IL-f4176f69 | 35 ILCS 505/2a, 2b
def r_f4176f69 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ilStorageTankEnvFee» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Illinois storage tank and environmental motor fuel fee" (pos (TaxKernel.K.«gallons».int o)) id (fun x => x * 11 / 1000)
       (level := .state) (statute := s!"35 ILCS 505/2a, 2b; {g.year}")]

-- snippet f42b248d
-- USC-MS-f42b248d | Miss. Admin. Code Title 35, Part VI, Ch. 05
def r_f42b248d (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«msAtvUtvProperty» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let rateBp := pos (TaxKernel.K.«localRateBp».int o)
    [charge .propertyRecurrent s!"Mississippi ATV and UTV property tax" (pos (TaxKernel.K.«marketValue».int o)) id
       (fun x => if g.year >= 2026 then 0 else bpOf (bpOf x 3000) rateBp)
       (level := .local) (statute := s!"Miss. Admin. Code Title 35, Part VI, Ch. 05; {g.year}")]

-- snippet f4d7543b
-- USC-MS-f4d7543b | Miss. Code Ann. §§ 27-33-1 to 27-33-75
def r_f4d7543b (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«msHomesteadProperty» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let rateBp := pos (TaxKernel.K.«localRateBp».int o)
    let vet100 := TaxKernel.K.«disabledVeteran100».bool o
    let age65Dis := TaxKernel.K.«age65OrDisabled».bool o
    [charge .propertyRecurrent s!"Mississippi homestead property tax" (pos (TaxKernel.K.«assessedValue».int o)) id
       (fun x =>
         if vet100 then 0
         else if age65Dis then bpOf (max (x - 7500) 0) rateBp
         else
           let gross := bpOf x rateBp
           let credit := min 300 (bpOf (min x 7500) 400)
           max (gross - credit) 0)
       (level := .local) (statute := s!"Miss. Code Ann. §§ 27-33-1 to 27-33-75; {g.year}")]

-- snippet f910ded8
-- USC-IL-f910ded8 | Chicago Municipal Code § 3-33-030(F); 65 ILCS 5/8-3-19
def r_f910ded8 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ilChicagoCtaTransfer» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .transactions s!"Illinois Chicago CTA seller transfer tax" (pos (TaxKernel.K.«price».int o)) id (fun x => ((x + 499) / 500) * 150 / 100)
       (level := .local) (statute := s!"Chicago Municipal Code § 3-33-030(F); 65 ILCS 5/8-3-19; {g.year}")]

-- snippet fd013ea9
-- USC-MS-fd013ea9 | Miss. Code Ann. §§ 27-65-22, 27-65-23, 27-65-231
def r_fd013ea9 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«msServicesRentalSales» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let rateBp :=
      if TaxKernel.K.«shortTermVehicleRental@flag».bool o then 1100
      else if TaxKernel.K.«publicColiseum».bool o then 300
      else 700
    [charge .salesTax s!"Mississippi admissions, services, and vehicle rental tax" (pos (TaxKernel.K.«amount».int o)) id (fun x => bpOf x rateBp)
       (level := .state) (statute := s!"Miss. Code Ann. §§ 27-65-22, 27-65-23, 27-65-231; {g.year}")]

-- snippet fd4e9c40
-- USC-IL-fd4e9c40 | Cook County Code §§ 74-63(2), 74-64(2)
def r_fd4e9c40 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ilCookClass2Property» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .propertyRecurrent s!"Illinois Cook County Class 2 property tax" (pos (TaxKernel.K.«marketValue».int o)) id (fun x => bpOf (bpOf x 1000) (pos (TaxKernel.K.«localRateBp».int o)))
       (level := .local) (statute := s!"Cook County Code §§ 74-63(2), 74-64(2); {g.year}")]

-- snippet 15d20725
-- USC-IL-15d20725 | Chicago Municipal Code § 3-33-060; 65 ILCS 5/8-3-19
def r_15d20725 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ilChicagoRett» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .transactions s!"Chicago real property transfer tax" (pos (TaxKernel.K.«homeSalePrice».int o)) id
       (fun x =>
         if TaxKernel.K.«exempt».bool o || x <= 0 then 0
         else divR .halfUp (((x + 499) / 500) * 525) 100)
       (level := .local) (statute := s!"Chicago Mun. Code § 3-33-030, § 3-33-060; {g.year}")]

-- snippet 34274969
-- USC-IL-34274969 | 35 ILCS 5/203(b)
def r_34274969 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ilBonusDeprCit» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let base := pos (TaxKernel.K.«federalTaxableIncome».int o + pos (TaxKernel.K.«bonusDepreciation».int o) - pos (TaxKernel.K.«depreciationSubtraction».int o))
    [charge .cit s!"Illinois bonus depreciation modified CIT" base id (fun x => bpOf x 700)
       (level := .state) (statute := s!"35 ILCS 5/203(b)(2)(E-10), (T), 5/201(b)(8); {g.year}")]

-- snippet 36a1517c
-- USC-IL-36a1517c | 35 ILCS 5/502(e), 5/1501(a)(27)
def r_36a1517c (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ilUnitaryCombinedCit» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let inc1 := TaxKernel.K.«netIncome».int o
    let inc2 := TaxKernel.K.«affiliateNetIncome».int o
    let combined := if TaxKernel.K.«unitaryGroup».bool o then pos (inc1 + inc2) else pos inc1 + pos inc2
    [charge .cit s!"Illinois unitary combined corporate income tax" combined id (fun x => bpOf x 700)
       (level := .state) (statute := s!"35 ILCS 5/502(e), 5/1501(a)(27), 5/201(b)(8); {g.year}")]

-- snippet 568b9aeb
-- USC-IL-568b9aeb | 35 ILCS 405/3(a), (b)
def r_568b9aeb (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ilEstateApportionment» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let gross := pos (TaxKernel.K.«grossEstate».int o)
    let ilSitus := min (pos (TaxKernel.K.«ilSitusProperty».int o)) gross
    let nonIl := max (gross - ilSitus) 0
    [charge .estate s!"Illinois apportioned estate tax" (pos (TaxKernel.K.«stateTaxCredit».int o)) id
       (fun credit =>
         if gross == 0 then 0
         else pos (credit - divR .halfUp (credit * nonIl) gross))
       (level := .state) (statute := s!"35 ILCS 405/3(a), (c); {g.year}")]

-- snippet 6459bf80
-- USC-OH-6459bf80 | Ohio Rev. Code § 5739.01(B)(3)
def r_6459bf80 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ohTaxableServices» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let total :=
      pos (TaxKernel.K.«repairService@amount».int o)
      + pos (TaxKernel.K.«installationService».int o)
      + pos (TaxKernel.K.«vehicleCleaningService».int o)
      + pos (TaxKernel.K.«industrialLaundry».int o)
      + pos (TaxKernel.K.«adpComputerService».int o)
      + pos (TaxKernel.K.«lodgingService».int o)
    [charge .salesTax s!"Ohio enumerated services sales tax" total id (fun x => bpOf x (575 + pos (TaxKernel.K.«localRateBp».int o)))
       (level := .state) (statute := s!"Ohio Rev. Code § 5739.01(B)(2)-(3), § 5739.02; {g.year}")]

-- snippet 7e50d723
-- USC-IL-7e50d723 | 230 ILCS 45/25-90 (P.A. 103-0592; (d-7) added by P.A. 104-6, eff. 6-16-25)
/-- 230 ILCS 45/25-90 (d-7) (text saved as law/il_ilcs230-45_s25-90_gl_20261212.txt): "Beginning on July 1, 2025, and each
month thereafter, ... this State shall impose a wager tax on each master sports licensee for each individual wager placed
with the master sports licensee for sports wagering over the Internet or through a mobile application. ... The tax shall be
$0.25 per wager for the first 20,000,000 annual combined Tier 1 and Tier 2 wagers. The tax shall be $0.50 per wager for each
wager in excess of 20,000,000 annual combined Tier 1 and Tier 2 wagers." ("annual combined Tier 1 and Tier 2 wagers" = all
individual wagers placed with the licensee in a given fiscal year.) Input `transactions` in the `ilSportsWagering` object:
the number of Internet / mobile wagers of one fiscal year (for 2025, those placed from July 1, 2025); dollars, rounded half
up to the dollar (reviewer MQ4). -/
def ilWagerTax (n : Int) : Int :=
  divR .halfUp (min n 20000000 * 25 + max (n - 20000000) 0 * 50) 100

def r_7e50d723 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ilSportsWagering» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let wagers := pos (TaxKernel.K.«transactions».int o)
    [charge .excise s!"Illinois sports wagering privilege tax" (pos (TaxKernel.K.«sportsbookAGR».int o)) id
       (fun x =>
         bpOf (min x 30000000) 2000
         + bpOf (min (max (x - 30000000) 0) 20000000) 2500
         + bpOf (min (max (x - 50000000) 0) 50000000) 3000
         + bpOf (min (max (x - 100000000) 0) 100000000) 3500
         + bpOf (max (x - 200000000) 0) 4000)
       (level := .state) (statute := s!"230 ILCS 45/25-90 (P.A. 103-0592); {g.year}")]
    ++ (if wagers == 0 then [] else
      [charge .excise s!"Illinois sports wagering per-wager tax" wagers id ilWagerTax
         (level := .state) (statute := s!"230 ILCS 45/25-90(d-7) (P.A. 104-6, from July 1, 2025): $0.25 per Internet / mobile wager to 20,000,000 wagers a fiscal year, $0.50 above; {g.year}")])

-- snippet 93cc9d47
-- USC-OH-93cc9d47 | Ohio Rev. Code § 5739.17
def r_93cc9d47 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ohVendorLicense» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let fee :=
      if TaxKernel.K.«remoteSeller».bool o || !TaxKernel.K.«retailVendor».bool o then 0
      else if g.year == 2025 && TaxKernel.K.«beforeApr9».bool o then 25
      else 50
    [charge .other s!"Ohio vendor's license fee" 1 id (fun _ => fee)
       (level := .state) (statute := s!"Ohio Rev. Code § 5739.17; {g.year}")]

-- snippet 96bdc37f
-- USC-OH-96bdc37f | Ohio Rev. Code § 5753.02
def r_96bdc37f (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ohGrossCasinoRevenue» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Ohio gross casino revenue tax" (pos (TaxKernel.K.«grossCasinoRevenue».int o)) id (fun x => bpOf x 3300)
       (level := .state) (statute := s!"Ohio Const. art. XV, § 6(C)(2); Ohio Rev. Code § 5753.02; {g.year}")]

-- snippet 9950499b
-- USC-IL-9950499b | 35 ILCS 405/4
def r_9950499b (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ilGstPickup» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .estate s!"Illinois generation-skipping transfer tax" (pos (TaxKernel.K.«gstTransfer».int o)) id (fun _ => 0)
       (level := .state) (statute := s!"35 ILCS 405/4; {g.year}")]

-- snippet 9daa646e
-- USC-IL-9daa646e | 215 ILCS 5/409; 230 ILCS 10/13, 40/60
def r_9daa646e (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ilGamingInsurancePriv» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let vgt := pos (TaxKernel.K.«videoGamingNTI».int o)
    let cas := pos (TaxKernel.K.«casinoNonTableAgr».int o)
    let prem := pos (TaxKernel.K.«insurancePremium».int o)
    let vgtTax := bpOf vgt 3500
    let casTax :=
      bpOf (min cas 25000000) 1500
      + bpOf (min (max (cas - 25000000) 0) 25000000) 2250
      + bpOf (min (max (cas - 50000000) 0) 25000000) 2750
      + bpOf (min (max (cas - 75000000) 0) 25000000) 3250
      + bpOf (min (max (cas - 100000000) 0) 50000000) 3750
      + bpOf (min (max (cas - 150000000) 0) 50000000) 4500
      + bpOf (max (cas - 200000000) 0) 5000
    let insRate := if TaxKernel.K.«healthOrHmo».bool o then 40 else 50
    let insTax := bpOf prem insRate
    [charge .excise s!"Illinois gaming and insurance privilege tax" (vgt + cas + prem) id (fun _ => vgtTax + casTax + insTax)
       (level := .state) (statute := s!"230 ILCS 40/60; 230 ILCS 10/13(a-5)(1); 215 ILCS 5/409; {g.year}")]

-- snippet a3bce1d6
-- USC-IL-a3bce1d6 | 625 ILCS 5/3-815, 3-818
def r_a3bce1d6 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ilCommercialTruckReg» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let w := pos (TaxKernel.K.«grossWeightLbs».int o)
    let fee :=
      if w <= 0 then 0
      else if w <= 8000 then 151
      else if w <= 10000 then 218
      else if w <= 12000 then 238
      else if w <= 16000 then 342
      else if w <= 26000 then 590
      else if w <= 28000 then 730
      else if w <= 32000 then 942
      else if w <= 36000 then 1082
      else if w <= 40000 then 1302
      else if w <= 45000 then 1490
      else if w <= 50000 then 1638
      else if w <= 54999 then 1798
      else if w <= 59500 then 1930
      else if w <= 64000 then 2070
      else if w <= 73280 then 2394
      else if w <= 77000 then 2722
      else 2890
    [charge .other s!"Illinois commercial truck flat weight registration tax" w id (fun _ => fee)
       (level := .state) (statute := s!"625 ILCS 5/3-815; {g.year}")]

-- snippet ad5c097f
-- USC-IL-ad5c097f | 625 ILCS 5/3-806
def r_ad5c097f (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ilPassengerVehicleReg» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let cnt := max (TaxKernel.K.«vehicles@count».int o) 1
    let fee :=
      if TaxKernel.K.«motorcycle».bool o then 41
      else if TaxKernel.K.«autocycle».bool o then 71
      else 151
    [charge .other s!"Illinois passenger vehicle registration fee" cnt id (fun x => x * fee)
       (level := .state) (statute := s!"625 ILCS 5/3-806; {g.year}")]

-- snippet b95eab0f
-- USC-IL-b95eab0f | 35 ILCS 120/1, 105/2
def r_b95eab0f (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ilTradeInRot» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let netPrice := max (TaxKernel.K.«vehiclePrice».int o - max (TaxKernel.K.«tradeInValue».int o) 0) 0
    [charge .salesTax s!"Illinois trade-in ROT sales tax" (pos netPrice) id (fun x => bpOf x 625)
       (level := .state) (statute := s!"35 ILCS 120/1, 105/2, 120/2-10; {g.year}")]

-- snippet e7411a21
-- USC-IL-e7411a21 | 625 ILCS 5/3-821
def r_e7411a21 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ilVehicleTitleFee» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let titleFee :=
      if TaxKernel.K.«motorHomeTitle».bool o then 250
      else if TaxKernel.K.«atvTitle».bool o then 30
      else if TaxKernel.K.«agAtvTitle».bool o then 13
      else if TaxKernel.K.«certificateOfTitle».bool o then 165
      else 0
    let otherFees :=
      (if TaxKernel.K.«registrationTransfer».bool o then 25 else 0)
      + (if TaxKernel.K.«duplicateTitle».bool o then 50 else 0)
      + (if TaxKernel.K.«duplicateCard».bool o then 3 else 0)
      + (if TaxKernel.K.«duplicateSticker».bool o then 20 else 0)
    [charge .other s!"Illinois vehicle title and transfer fee" 1 id (fun _ => titleFee + otherFees)
       (level := .state) (statute := s!"625 ILCS 5/3-821; {g.year}")]

-- snippet eb28bbf2
-- USC-IL-eb28bbf2 | 35 ILCS 5/201(k), 5/211; 35 ILCS 16/
def r_eb28bbf2 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ilRdCreditCit» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let inc := pos (TaxKernel.K.«netIncome».int o)
    let grossTax := bpOf inc 700
    let qualInc := pos (pos (TaxKernel.K.«ilResearchExpenses».int o) - pos (TaxKernel.K.«basePeriodResearch».int o))
    let credit := bpOf qualInc 650
    [charge .cit s!"Illinois corporate income tax after R&D credit" inc id (fun _ => max 0 (grossTax - credit))
       (level := .state) (statute := s!"35 ILCS 5/201(k), 5/201(b)(8); {g.year}")]

-- snippet fac94555
-- USC-OH-fac94555 | Ohio Rev. Code § 5741.01(I)
def r_fac94555 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ohRemoteSellerUse» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let sales := pos (TaxKernel.K.«remoteSellerOhSales».int o)
    let txns := pos (TaxKernel.K.«transactions».int o)
    [charge .salesTax s!"Ohio remote seller use tax" sales id
       (fun x => if x > 100000 || txns >= 200 then bpOf x 575 else 0)
       (level := .state) (statute := s!"Ohio Rev. Code § 5741.01(I)(2)(g)-(h), § 5741.02; {g.year}")]


/-- Parse a percentage JSON field (e.g. `10` for 10%, `3.1212` for 3.1212%) into 10^-8 units (`10% = 10_000_000`). -/
def pctE8? (j : Json) (k : String) : Option Int :=
  match j.getObjVal? k with
  | .ok (.num n) =>
    let d : Int := (10 : Int) ^ n.exponent
    some ((2 * n.mantissa * 1000000 + d) / (2 * d))
  | _ => none

def e8Of (x r : Int) : Int := divR .halfUp (pos x * r) 100000000

def rateE8 (o : Json) (pctKey bpKey : String) : Int :=
  match pctE8? o pctKey with
  | some v => pos v
  | none => pos (intField o bpKey) * 10000

/-- Arizona property tax: assessment ratios, Homeowner's Rebate, 1% constitutional cap, exemptions, and zero state levy.
Sources (fetched 2026-12-04):
- A.R.S. § 42-15001 (azleg.gov/ars/42/15001.htm): Class 1 commercial/industrial assessment ratio:
  "15. Sixteen percent beginning from and after December 31, 2024 through December 31, 2025."
  "16. Fifteen and one-half percent beginning from and after December 31, 2025 through December 31, 2026."
  "17. Fifteen percent beginning from and after December 31, 2026."
- A.R.S. § 42-15002 (Class 2, 15%), § 42-15003 (azleg.gov/ars/42/15003.htm, Class 3 primary residential:
  "ten per cent of its full cash value or limited valuation, as applicable"), § 42-15004 (Class 4, 10%).
- A.R.S. § 15-972(B),(D),(E) (azleg.gov/ars/15/00972.htm) & Ariz. Const. Art. IX § 18:
  Class 3 Homeowner's Rebate = "Fifty percent beginning from and after December 31, 2021" of school district primary
  tax up to the Qualifying Tax Rate (A.R.S. § 41-1276; JLBC 2025 Tax Handbook Table 8 p. 99: FY 2025 unified $3.1860 /
  non-unified $1.5930 per $100 NAV; FY 2026 unified $3.1212 / non-unified $1.5606 per $100 NAV), capped at $600 per
  parcel ("shall not exceed $600"); total Class 3 primary property taxes after rebate capped at 1% of limited property value.
- A.R.S. § 42-11111 (azleg.gov/ars/42/11111.htm; Laws 2025, Ch. 247):
  (C)/(F) beginning TY 2026: 100% service-connected disabled veteran primary residence is fully exempt.
  (D)/(E)/(G) TY 2025 indexed limits (JLBC 2025 Tax Handbook p. 97 nn. 2-3): max assessed exemption $4,748, max total
  assessed value $31,347, household income limit $38,843 ($46,600 with minor/disabled child); for TY 2026 indexed widow/
  partial-disabled exemptions, an explicit `exemptionAmount` input is accepted (azdor.gov returned HTTP 403).
- State property tax = 0% (repealed 1996; State Equalization Assistance Property Tax A.R.S. § 15-994 repealed FY 2023).
Conditions: AZ situs, tax year >= 2025, explicit `propertyClass`/`fullCashValue`/`limitedPropertyValue` or `azProperty`
input (so PropertyEngine26 `assets` rows are untouched); local primary/secondary rates are inputs (0 if omitted). -/
def r_az_property (g : CanonGlobal) : List Charge :=
  if g.year < 2025 then [] else
  let stTop := TaxKernel.K.«usState».str g.household.raw == "AZ" || TaxKernel.K.«usState».str g.raw == "AZ"
    || TaxKernel.K.«usState».str (g.raw.getObjValD TaxKernel.K.«company».name) == "AZ"
  let hasAzFields (o : Json) : Bool :=
    TaxKernel.K.«propertyClass».has o || TaxKernel.K.«fullCashValue».has o || TaxKernel.K.«limitedPropertyValue».has o
  let oOpt : Option Json :=
    match input g TaxKernel.K.«azProperty@object» with
    | some o => some o
    | none =>
      if !stTop then none
      else if hasAzFields g.household.raw then some g.household.raw
      else if hasAzFields g.raw then some g.raw
      else
        let c := g.raw.getObjValD TaxKernel.K.«company».name
        if hasAzFields c then some c else none
  match oOpt with
  | none => []
  | some o =>
    let val :=
      let lpv := pos (TaxKernel.K.«limitedPropertyValue».int o)
      if lpv > 0 then lpv else pos (TaxKernel.K.«fullCashValue».int o)
    if val == 0 then [] else
    let pClass :=
      let pc := TaxKernel.K.«propertyClass».int o
      if pc > 0 then pc else 3
    let ratioBp : Int :=
      if pClass == 1 then
        if g.year == 2025 then 1600
        else if g.year == 2026 then 1550
        else 1500
      else if pClass == 2 then 1500
      else if pClass == 3 || pClass == 4 then 1000
      else 1000
    let assessed := bpOf val ratioBp
    let vetPct := pos (TaxKernel.K.«veteranDisabilityPct».int o)
    let fullVetExempt := g.year >= 2026 && pClass == 3 && (TaxKernel.K.«disabledVeteran100».bool o || vetPct >= 100)
    let explicitEx := pos (TaxKernel.K.«exemptionAmount».int o)
    let statEx25 : Int :=
      if g.year != 2025 then 0 else
      let eligible := TaxKernel.K.«widowOrWidower».bool o || TaxKernel.K.«totallyDisabled».bool o || vetPct > 0
      if !eligible then 0 else
      let incLimit := if TaxKernel.K.«hasMinorOrDisabledChild».bool o then 46600 else 38843
      let hhInc := pos (TaxKernel.K.«householdIncome».int o)
      if assessed > 31347 || (hhInc > 0 && hhInc > incLimit) then 0 else
      if vetPct > 0 && vetPct < 100 && !(TaxKernel.K.«widowOrWidower».bool o || TaxKernel.K.«totallyDisabled».bool o) then
        divR .halfUp (4748 * vetPct) 100
      else 4748
    let exemption := if fullVetExempt then assessed else max explicitEx statEx25
    let netAssessed := pos (assessed - exemption)
    let primE8 :=
      let p := rateE8 o "primaryRatePct" "primaryRateBp"
      if p > 0 then p else rateE8 o "localRatePct" "localRateBp"
    let secE8 := rateE8 o "secondaryRatePct" "secondaryRateBp"
    let grossPrimary := e8Of netAssessed primE8
    let qtrE8 : Int :=
      let nonUnified := TaxKernel.K.«nonUnifiedSchool».bool o
      if g.year == 2025 then (if nonUnified then 1593000 else 3186000)
      else (if nonUnified then 1560600 else 3121200)
    let schoolE8 :=
      let s := rateE8 o "schoolPrimaryRatePct" "schoolPrimaryRateBp"
      if s > 0 then min s qtrE8 else min primE8 qtrE8
    let rebate : Int :=
      if pClass == 3 && primE8 > 0 && netAssessed > 0 && !(TaxKernel.K.«disableHomeownerRebate».bool o) then
        min 600 (divR .halfUp (netAssessed * schoolE8) 200000000)
      else 0
    let primaryAfterRebate := pos (grossPrimary - rebate)
    let onePctCap := divR .halfUp val 100
    let primaryDue :=
      if pClass == 3 && primE8 > 0 && !(TaxKernel.K.«disableOnePctCap».bool o) then
        min primaryAfterRebate onePctCap
      else primaryAfterRebate
    let secondaryDue := e8Of netAssessed secE8
    let due := primaryDue + secondaryDue
    let lvl : Level := if primE8 > 0 || secE8 > 0 then .local else .state
    [charge .propertyRecurrent s!"Arizona property tax (Class {pClass})" netAssessed id (fun _ => due)
       (level := lvl)
       (statute := s!"A.R.S. §§ 42-15001..15004, 15-972, 42-11111, Art. IX § 18 (Class {pClass}, ratio {ratioBp} bp, assessed {assessed}, exempt {exemption}, rebate {rebate}, state rate 0%); {g.year}")]


-- snippet 7fae710b
-- USC-AK-7fae710b | AS 43.55.011(f)(2)
-- Source: https://www.akleg.gov/basis/statutes.asp?media=print&type=fetch&secstart=43.55.000&secend=43.55.015 (fetched 2026-12-04T18:20Z, sha256 8c80273e4cc6f70a; TY 2025-2026)
-- Quote: "(2) oil produced on and after January 1, 2022, from leases or properties that include land north of 68 degrees North latitude, may not be less than (A) four percent of the gross value at the point of production when the average price per barrel for Alaska North Slope crude oil for sale on the United States West Coast during the calendar year for which the tax is due is more than $25; (B) three percent ... over $20 but not over $25; (C) two percent ... over $17.50 but not over $20; (D) one percent ... over $15 but not over $17.50; or (E) zero percent ... $15 or less."
def r_7fae710b (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«akNorthSlopeOilMinTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let gv := pos (TaxKernel.K.«grossValue».int o)
    let regTax := bpOf (pos (TaxKernel.K.«productionTaxValue».int o)) 3500
    let northOf68 := if TaxKernel.K.«northOf68».has o then TaxKernel.K.«northOf68».bool o else true
    let priceCents := if TaxKernel.K.«ansPriceCents».has o then TaxKernel.K.«ansPriceCents».int o else TaxKernel.K.«ansPrice».int o * 100
    let floorBp :=
      if !northOf68 then 0
      else if priceCents > 2500 then 400
      else if priceCents > 2000 then 300
      else if priceCents > 1750 then 200
      else if priceCents > 1500 then 100
      else 0
    let floorTax := bpOf gv floorBp
    let tax := max regTax floorTax
    [charge .excise s!"Alaska North Slope oil minimum production tax" gv id (fun _ => tax)
       (level := .state) (statute := s!"AS 43.55.011(f)(2), (e)(3): 0%-4% gross value minimum floor by ANS price; {g.year}")]

-- snippet dd3cc5a0
-- USC-AK-dd3cc5a0 | AS 43.20.011(e); AS 43.20.012(a); AS 43.20.021(a)
-- Source: https://www.akleg.gov/basis/statutes.asp?media=print&type=fetch&secstart=43.20.000&secend=43.20.015 (fetched 2026-12-04T18:20Z, sha256 7da08a2d7ed2dfa3; TY 2025-2026)
-- Quote: "(e) There is imposed for each taxable year upon the entire taxable income of every corporation derived from sources within the state a tax computed as follows: Less than $25,000 zero; $25,000 but less than $49,000 2 percent of the taxable income over $25,000 ... $222,000 or more $10,830 plus 9.4 percent of the taxable income over $222,000."
def r_dd3cc5a0 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«akCorporateIncomeTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let inc := pos (TaxKernel.K.«taxableIncome».int o)
    let et := (TaxKernel.K.«entityType».str o).toLower
    let exempt := TaxKernel.K.«isSCorp».bool o || et == "s_corp" || et == "scorp" || et == "individual" || et == "fiduciary"
    let tax :=
      if exempt || inc < 25000 then 0
      else if inc < 49000 then bpOf (inc - 25000) 200
      else if inc < 74000 then 480 + bpOf (inc - 49000) 300
      else if inc < 99000 then 1230 + bpOf (inc - 74000) 400
      else if inc < 124000 then 2230 + bpOf (inc - 99000) 500
      else if inc < 148000 then 3480 + bpOf (inc - 124000) 600
      else if inc < 173000 then 4920 + bpOf (inc - 148000) 700
      else if inc < 198000 then 6670 + bpOf (inc - 173000) 800
      else if inc < 222000 then 8670 + bpOf (inc - 198000) 900
      else 10830 + bpOf (inc - 222000) 940
    [charge .cit s!"Alaska corporate income tax" inc id (fun _ => tax)
       (level := .state) (statute := s!"AS 43.20.011(e), 43.20.012(a), 43.20.021(a): 10-bracket 0%-9.4% corporate net income tax; {g.year}")]

-- snippet ac0e2a27
-- USC-AK-ac0e2a27 | AS 29.45.080; AS 29.45.090; AS 43.56.010(b)-(c)
-- Source: https://www.akleg.gov/basis/statutes.asp?media=print&type=fetch&secstart=29.45.070&secend=29.45.095 (fetched 2026-12-04T18:20Z, sha256 67fc38754973a0cf; TY 2025-2026)
-- Quote: "Sec. 29.45.080. (a) A municipality may levy and collect taxes on taxable property taxable under AS 43.56 only by using one of the methods set out in (b) or (c) ... (b) ... revenue from the total municipal property tax equivalent to $1,500 a year for each person residing in its boundaries. (c) ... combined with the value of property otherwise taxable by the municipality, does not exceed the product of the percentage determined in (f) ... (f) Not more than 18.0 mills: 375 percent; More than 18.0 mills but not more than 19.0 mills: 300 percent; More than 19.0 mills: 225 percent. Sec. 29.45.090. (a) ... not ... in excess of three percent of the assessed value of property in the municipality."
def r_ac0e2a27 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«akMunicipalOilGasPropertyTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let ogVal := pos (TaxKernel.K.«oilGasValue».int o)
    let effRateBp := min (pos (TaxKernel.K.«millRateBp».int o)) 300
    let pop := pos (TaxKernel.K.«population».int o)
    let localBase := pos (TaxKernel.K.«localBase».int o)
    let totalOg := max (pos (TaxKernel.K.«totalOilGasBase».int o)) ogVal
    let method := (TaxKernel.K.«method».str o).toLower
    let tax :=
      if method == "b" then
        let rawTax := bpOf ogVal effRateBp
        let totBase := localBase + totalOg
        if pop > 0 && totBase > 0 then
          let revCap := pop * 1500
          let cappedTax := divR .halfUp (revCap * ogVal) totBase
          min rawTax cappedTax
        else rawTax
      else
        let pct : Int := if effRateBp <= 180 then 375 else if effRateBp <= 190 then 300 else 225
        let spc := pos (TaxKernel.K.«statePerCapitaValue».int o)
        if pop > 0 && spc > 0 && totalOg > 0 then
          let maxCombined := divR .halfUp (pct * spc * pop) 100
          let allowedTotalOg := max 0 (maxCombined - localBase)
          let taxableOg := if totalOg <= allowedTotalOg then ogVal else divR .halfUp (allowedTotalOg * ogVal) totalOg
          bpOf taxableOg effRateBp
        else bpOf ogVal effRateBp
    [charge .propertyRecurrent s!"Alaska municipal oil and gas property tax" ogVal id (fun _ => tax)
       (level := .local) (statute := s!"AS 29.45.080, 29.45.090, 43.56.010(b)-(c): municipal oil/gas property tax with method (b)/(c) cap; {g.year}")]

-- snippet 9f4c54c5
-- USC-US-CNTY-9f4c54c5 | Cook County, IL Code § 74-64(11)
-- Source: Held official copy exchange/law/US/il_cook_board_24_3623_pdf.body (Cook County Board Ordinance 24-3623, adopted 2024-09-19, URL https://legistar1.granicus.com/Cook-County/attachments/f447cf1b-edab-4bb1-bf69-6ab52b6e3272.pdf, sha256 c69badbeb7293655) and live Cook County Legistar API https://webapi.legistar.com/v1/cook-county/matters (fetched 2026-12-04T18:27Z; TY 2025-2026)
-- Quote: "(11) Class 7c: Ten percent for first three years, 15 percent in year four and 20 percent in year five." (Class 5a commercial default: 25 percent.)
-- Conditions: qualified commercial urban relief property (input flag via key ilCookClass7cIncentive), incentiveYear 1-3 => 10% (1000 bp), year 4 => 15% (1500 bp), year 5 => 20% (2000 bp), year > 5 => Class 5a 25% (2500 bp); optional equalizerBp (default 10000 = 1.0000) and localRateBp applied to equalized assessed value.
def r_9f4c54c5 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ilCookClass7cIncentive» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let mv := pos (TaxKernel.K.«marketValue».int o)
    let yr := TaxKernel.K.«incentiveYear».int o
    let assdBp : Int :=
      if yr <= 3 then 1000
      else if yr == 4 then 1500
      else if yr == 5 then 2000
      else 2500
    let eqBp := let e := TaxKernel.K.«equalizerBp».int o; if e > 0 then e else 10000
    let assessed := bpOf mv assdBp
    let eav := bpOf assessed eqBp
    let tax := bpOf eav (pos (TaxKernel.K.«localRateBp».int o))
    [charge .propertyRecurrent s!"Cook County Class 7c incentive property tax" mv id (fun _ => tax)
       (level := .local) (statute := s!"Cook County, IL Code § 74-64(11): Class 7c assessment 10% yrs 1-3, 15% yr 4, 20% yr 5 (Class 5a 25% thereafter); {g.year}")]

-- snippet az_03b54e49
-- USC-AZ-03b54e49 | A.R.S. §§ 23-622(B)(1)(b), 23-729, 23-730(1)-(3)
-- Sources: https://www.azleg.gov/ars/23/00622.htm (fetched 2026-12-04T18:34Z, sha256 690fe971681cc00e),
--          https://www.azleg.gov/ars/23/00729.htm (fetched 2026-12-04T18:34Z, sha256 6009b8b5536860d8),
--          https://www.azleg.gov/ars/23/00730.htm (fetched 2026-12-04T18:34Z, sha256 0bc22d3f863a47a2); TY 2025-2026.
-- Quote 23-622(B)(1)(b): "Eight thousand dollars paid in any calendar year after December 31, 2022."
-- Quote 23-729: "an employer... shall pay contributions at the reduced rate of two per cent" (new employer 2.00%).
-- Quote 23-730(1): "If an employer's reserve equals zero, the employer's contribution rate for the ensuing calendar year
-- shall be two and seven-tenths per cent... Positive Reserve Ratio: Less than 3% 2.60%, 3-<4 2.40%, 4-<5 2.15%,
-- 5-<6 1.90%, 6-<7 1.65%, 7-<8 1.40%, 8-<9 1.15%, 9-<10 0.90%, 10-<11 0.65%, 11-<12 0.40%, 12-<13 0.15%, 13%+ 0.02%."
-- Quote 23-730(2): "Negative Reserve Ratio... subject to increases but not to reduction: Less than 3% 2.85%,
-- 3-<4 3.05%, 4-<5 3.30%, 5-<6 3.55%, 6-<7 3.80%, 7-<8 4.05%, 8-<9 4.30%, 9-<10 4.55%, 10-<11 4.80%, 11-<12 5.05%,
-- 12-<13 5.30%, 13%+ 5.40%."
-- Conditions: tax years 2025-2026 - modelled; $8,000 per-employee wage cap (optional employees count, default 1) - modelled;
-- newEmployer 2.0% rate (23-729) - input flag; experience reserve ratio (reserveRatioPct / reserveRatioBp /
-- negativeReserveRatioPct) - modelled; annual fund-yield adjustment (23-730(3), optional fundAdjustmentBp; cannot reduce
-- negative-reserve employer rate) - input flag; skipped when azUiWages already present to avoid double counting.
def azUiScheduleRateBp (o : Json) : Int × String :=
  if TaxKernel.K.«newEmployer».bool o then
    (200, "A.R.S. § 23-729 (2.00% new employer rate)")
  else
    let fundAdj := TaxKernel.K.«fundAdjustmentBp».int o
    let hasNegExplicit := TaxKernel.K.«negativeReserveRatioPct».has o
    let hasPosBp := TaxKernel.K.«reserveRatioBp».has o
    let hasPct := TaxKernel.K.«reserveRatioPct».has o
    if !hasNegExplicit && !hasPosBp && !hasPct then
      let adjRate := max 0 (270 + fundAdj)
      (adjRate, s!"A.R.S. § 23-730(1) (2.70% zero-reserve standard rate; adj {fundAdj} bp)")
    else
      let ratioBp : Int :=
        if hasNegExplicit then -(pos (TaxKernel.K.«negativeReserveRatioPct».int o) * 100)
        else if hasPosBp then TaxKernel.K.«reserveRatioBp».int o
        else TaxKernel.K.«reserveRatioPct».int o * 100
      if ratioBp == 0 then
        (max 0 (270 + fundAdj), s!"A.R.S. § 23-730(1) (2.70% zero-reserve standard rate; adj {fundAdj} bp)")
      else if ratioBp > 0 then
        let baseBp : Int :=
          if ratioBp < 300 then 260
          else if ratioBp < 400 then 240
          else if ratioBp < 500 then 215
          else if ratioBp < 600 then 190
          else if ratioBp < 700 then 165
          else if ratioBp < 800 then 140
          else if ratioBp < 900 then 115
          else if ratioBp < 1000 then 90
          else if ratioBp < 1100 then 65
          else if ratioBp < 1200 then 40
          else if ratioBp < 1300 then 15
          else 2
        (max 0 (baseBp + fundAdj), s!"A.R.S. § 23-730(1) (positive reserve {ratioBp} bp -> base {baseBp} bp, adj {fundAdj} bp)")
      else
        let negBp := -ratioBp
        let baseBp : Int :=
          if negBp < 300 then 285
          else if negBp < 400 then 305
          else if negBp < 500 then 330
          else if negBp < 600 then 355
          else if negBp < 700 then 380
          else if negBp < 800 then 405
          else if negBp < 900 then 430
          else if negBp < 1000 then 455
          else if negBp < 1100 then 480
          else if negBp < 1200 then 505
          else if negBp < 1300 then 530
          else 540
        -- 23-730(2): negative-reserve rate is "subject to increases but not to reduction"
        let adjRate := baseBp + max 0 fundAdj
        (adjRate, s!"A.R.S. § 23-730(2) (negative reserve {negBp} bp -> base {baseBp} bp, adj +{max 0 fundAdj} bp)")

def r_az_03b54e49 (g : CanonGlobal) : List Charge :=
  if !yearOk g then [] else
  match input g TaxKernel.K.«azUiWages» with
  | some _ => []
  | none =>
    let stTop := TaxKernel.K.«usState».str g.household.raw == "AZ" || TaxKernel.K.«usState».str g.raw == "AZ"
      || TaxKernel.K.«usState».str (g.raw.getObjValD TaxKernel.K.«company».name) == "AZ"
    let hasUiKeys (o : Json) : Bool :=
      TaxKernel.K.«wages».has o && (TaxKernel.K.«newEmployer».has o || TaxKernel.K.«reserveRatioPct».has o || TaxKernel.K.«reserveRatioBp».has o
        || TaxKernel.K.«negativeReserveRatioPct».has o || TaxKernel.K.«uiExperienced».bool o || TaxKernel.K.«entityType».str o == "employer")
    let oOpt : Option Json :=
      match input g TaxKernel.K.«azUiSchedule» with
      | some o => some o
      | none =>
        if !stTop then none
        else if hasUiKeys g.household.raw then some g.household.raw
        else if hasUiKeys g.raw then some g.raw
        else
          let c := g.raw.getObjValD TaxKernel.K.«company».name
          if hasUiKeys c then some c else none
    match oOpt with
    | none => []
    | some o =>
      let w := pos (TaxKernel.K.«wages».int o)
      if w == 0 then [] else
      let emps := max 1 (TaxKernel.K.«employees».int o)
      let taxable := min w (8000 * emps)
      let (rateBp, desc) := azUiScheduleRateBp o
      let due := bpOf taxable rateBp
      [charge .sscEmployer "Arizona unemployment insurance (employer)" taxable id (fun _ => due)
        (level := .state) (statute := s!"A.R.S. § 23-622(B)(1)(b) ($8,000 wage base); {desc}; {g.year}")]

-- snippet az_108f5017
-- USC-AZ-108f5017 | A.R.S. §§ 42-5010(A)(1), 42-5010.01(A), 42-6001, 42-6105, 42-6105.01, 42-6109.01; Phoenix City Code Ch. 14, Ord. G-7369
-- Sources: https://www.azleg.gov/ars/42/05010.htm (sha256 dd426a72f08516a4),
--          https://www.azleg.gov/ars/42/05010-01.htm (sha256 7cd17427691c86c7),
--          https://www.azleg.gov/ars/42/06105.htm (sha256 9776f2bcd0c7ed00),
--          https://www.azleg.gov/ars/42/06105-01.htm (sha256 13a7285c05fd800a),
--          https://www.azleg.gov/ars/42/06109-01.htm (sha256 90b24b19c5fee6c4),
--          https://www.phoenix.gov/content/dam/phoenix/financesite/documents/privilege-use-tax/PIO-Approved-Enclosure-Taxpayer-Bulletin-to-Filers-2025.pdf (sha256 701c000e8d67a7c0); fetched 2026-12-04T18:34Z-18:45Z; TY 2025-2026.
-- Quotes: 42-5010(A)(1) "Five per cent" retail TPT; 42-5010.01(A) "six-tenths of one per cent" additional education TPT (total 5.6%);
--         42-6105 / 42-6105.01 Maricopa County transportation excise "not more than ten per cent" of 5% = 0.5% (extended eff. Jan 1, 2026);
--         42-6109.01 Maricopa County jail facilities excise "four per cent" of 5% = 0.2% (total Maricopa County 0.7%);
--         Phoenix Taxpayer Bulletin 2025 (Ord. G-7369): effective July 1, 2025, Phoenix TPT Level 1 Retail rate increased from 2.3% to 2.8%;
--         two-level single-item threshold $13,886 (2025) and $14,338 (effective Jan 1, 2026), Level 2 above threshold 2.0%.
-- Conditions: tax years 2025-2026 - modelled; state retail TPT 5.6% - modelled; Maricopa County 0.7% (or explicit countyRateBp) - modelled;
-- Phoenix City 2.8% Level 1 (2.3% if 2025 beforeJuly2025) and 2.0% Level 2 above $14,338/$13,886 when singleItem=true (or explicit cityRateBp) - modelled;
-- other Arizona counties/cities without countyRateBp/cityRateBp not modelled (0 local tax unless rate given).
def r_az_108f5017 (g : CanonGlobal) : List Charge :=
  if !yearOk g then [] else
  let stTop := TaxKernel.K.«usState».str g.household.raw == "AZ" || TaxKernel.K.«usState».str g.raw == "AZ"
    || TaxKernel.K.«usState».str (g.raw.getObjValD TaxKernel.K.«company».name) == "AZ"
  let hasTpt (o : Json) : Bool := pos (TaxKernel.K.«taxableSales».int o) > 0
  let oOpt : Option Json :=
    match input g TaxKernel.K.«azTpt» with
    | some o => some o
    | none =>
      if !stTop then none
      else if hasTpt g.household.raw then some g.household.raw
      else if hasTpt g.raw then some g.raw
      else
        let c := g.raw.getObjValD TaxKernel.K.«company».name
        if hasTpt c then some c else none
  match oOpt with
  | none => []
  | some o =>
    let sales := pos (TaxKernel.K.«taxableSales».int o)
    if sales == 0 then [] else
    let stateDue := bpOf sales 560
    let county := (TaxKernel.K.«county».str o).toLower
    let countyBp : Int :=
      if TaxKernel.K.«countyRateBp».has o then pos (TaxKernel.K.«countyRateBp».int o)
      else if county == "maricopa" then 70
      else 0
    let countyDue := bpOf sales countyBp
    let city := (TaxKernel.K.«city».str o).toLower
    let cityDue : Int :=
      if TaxKernel.K.«cityRateBp».has o then bpOf sales (pos (TaxKernel.K.«cityRateBp».int o))
      else if city == "phoenix" then
        let lvl1Bp : Int := if g.year == 2025 && TaxKernel.K.«beforeJuly2025».bool o then 230 else 280
        if TaxKernel.K.«singleItem».bool o then
          let thr : Int := if g.year >= 2026 then 14338 else 13886
          let lvl1 := min sales thr
          let lvl2 := pos (sales - thr)
          bpOf lvl1 lvl1Bp + bpOf lvl2 200
        else bpOf sales lvl1Bp
      else 0
    let stateCh :=
      [charge .salesTax "Arizona transaction privilege tax (state)" sales id (fun _ => stateDue)
        (level := .state) (statute := s!"A.R.S. §§ 42-5010(A)(1), 42-5010.01(A): 5.6% state retail TPT; {g.year}")]
    let countyCh :=
      if countyBp == 0 then [] else
      [charge .salesTax s!"Arizona transaction privilege tax ({TaxKernel.K.«county».str o} county)" sales id (fun _ => countyDue)
        (level := .local) (statute := s!"A.R.S. §§ 42-6105, 42-6105.01, 42-6109.01: {countyBp} bp county TPT; {g.year}")]
    let cityCh :=
      if cityDue == 0 then [] else
      [charge .salesTax s!"Arizona transaction privilege tax ({TaxKernel.K.«city».str o} city)" sales id (fun _ => cityDue)
        (level := .local) (statute := s!"A.R.S. § 42-6001; Phoenix City Code Ch. 14, Ord. G-7369: municipal TPT; {g.year}")]
    stateCh ++ countyCh ++ cityCh


-- snippet 39c175c6
-- USC-NE-39c175c6 | Neb. Rev. Stat. §§ 77-3501 to 77-3529, 77-3506, 77-3506.02, 77-3506.03, 77-3507, 77-3508
-- Sources (revenue.nebraska.gov, fetched 2026-12-04):
--   - 2026 Income Table (2026%20Income%20Table.pdf), 2025 Homestead Income Table (2025%20Homestead%20Income%20Table.pdf)
--   - 2026 Homestead Category Requirements Table; Homestead Exemption Information Guide (Feb 19, 2026)
--   - 2026 Certified Average Residential Values (Sep-26, 93 counties; statewide average $259,507)
-- Quote (Guide p. 2, p. 9): "There are no income and homestead value limits for categories 4V, 4S, 5, and 7."
-- "For homesteads valued at or above the maximum value, the exempt amount shall be reduced by ten percent for each
-- $2,500.00 of value by which the homestead exceeds the maximum value. Any homestead which exceeds the maximum value
-- by $20,000.00 or more is not eligible for an exemption."
-- Age 65+ (Cat 1, § 77-3507): Max Exempt = max($40,000, 100% countyAvg); Max Value = max($95,000, 200% countyAvg).
-- Disabled (Cat 2, 3, 6, § 77-3508): Max Exempt = max($50,000, ceil(120% countyAvg)); Max Value = max($110,000, ceil(225% countyAvg)).
-- Conditions: owner-occupied homestead (explicit neHomestead input), category (1/2/3/6/4V/4S/5/7), marital status,
-- household income (2025/2026 sliding scale), county avg residential value (default $259,507), local tax rate (default 1.7244%).
def neHomesteadPct (inc : Int) (cuts : List Int) : Int :=
  match cuts with
  | [c100, c90, c80, c70, c60, c50, c40, c30, c20, c10] =>
    if inc <= c100 then 100
    else if inc <= c90 then 90
    else if inc <= c80 then 80
    else if inc <= c70 then 70
    else if inc <= c60 then 60
    else if inc <= c50 then 50
    else if inc <= c40 then 40
    else if inc <= c30 then 30
    else if inc <= c20 then 20
    else if inc <= c10 then 10
    else 0
  | _ => 0

def neCountyAvg2026 (county : String) : Int :=
  match county.toLower with
  | "douglas" => 302282
  | "lancaster" => 333050
  | "sarpy" => 344147
  | "buffalo" => 261650
  | "hall" => 231084
  | "cass" => 259084
  | "adams" => 217082
  | _ => 259507

def r_39c175c6 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«neHomestead» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let homeVal := pos (TaxKernel.K.«homeValue».int o) + pos (TaxKernel.K.«assessedValue».int o)
    if homeVal == 0 then [] else
    let cat := TaxKernel.K.«category».str o
    let married := TaxKernel.K.«married».bool o
    let inc := pos (TaxKernel.K.«householdIncome».int o) + pos (TaxKernel.K.«income».int o) + pos (TaxKernel.K.«wages».int o)
    let countyAvg :=
      let cIn := pos (TaxKernel.K.«countyAvgResValue».int o)
      if cIn > 0 then cIn else neCountyAvg2026 (TaxKernel.K.«county».str o)
    let rateE8 : Int :=
      let rBp := pos (TaxKernel.K.«effectiveRateBp».int o)
      if rBp > 0 then rBp * 10000 else 1724400
    let isUnlimited := cat == "4V" || cat == "4v" || cat == "4S" || cat == "4s" || cat == "5" || cat == "7"
    let isAge65 := cat == "1" || cat == "age65" || cat == "senior"
    let isDisabled := cat == "2" || cat == "3" || cat == "6" || cat == "disabled"
    let exemptVal : Int :=
      if isUnlimited then homeVal
      else if isAge65 || isDisabled then
        let maxExempt : Int :=
          if isAge65 then max 40000 countyAvg
          else max 50000 (divR .up (countyAvg * 120) 100)
        let maxValue : Int :=
          if isAge65 then max 95000 (countyAvg * 2)
          else max 110000 (divR .up (countyAvg * 225) 100)
        let cuts : List Int :=
          if g.year == 2025 then
            if isAge65 then
              if married then [42300, 44600, 46900, 49100, 51400, 53700, 56000, 58200, 60500, 62800]
              else [36000, 37900, 39800, 41600, 43500, 45400, 47300, 49100, 51000, 52900]
            else
              if married then [46500, 48700, 51000, 53300, 55600, 57800, 60100, 62400, 64700, 67000]
              else [40600, 42400, 44300, 46200, 48100, 49900, 51800, 53700, 55600, 57400]
          else
            if isAge65 then
              if married then [43400, 45800, 48100, 50400, 52800, 55100, 57500, 59800, 62100, 64500]
              else [37000, 38900, 40800, 42700, 44700, 46600, 48500, 50400, 52400, 54300]
            else
              if married then [47700, 50000, 52400, 54700, 57000, 59400, 61700, 64100, 66400, 68700]
              else [41600, 43600, 45500, 47400, 49300, 51300, 53200, 55100, 57000, 59000]
        let incPct := neHomesteadPct inc cuts
        let valPct : Int :=
          if homeVal < maxValue then 100
          else
            let excess := homeVal - maxValue
            if excess >= 20000 then 0
            else pos (100 - ((excess / 2500) + 1) * 10)
        let baseExempt := min homeVal maxExempt
        let afterVal := divR .halfUp (baseExempt * valPct) 100
        divR .halfUp (afterVal * incPct) 100
      else 0
    let taxable := pos (homeVal - exemptVal)
    let due := divR .halfUp (taxable * rateE8) 100000000
    [charge .propertyRecurrent "Nebraska local property tax after homestead exemption" taxable id (fun _ => due)
       (level := .local)
       (statute := s!"Neb. Rev. Stat. §§ 77-3506 to 77-3508 (Cat {cat}, exempt {exemptVal} of {homeVal}, taxable {taxable}); {g.year}")]

-- snippet a230b46f
-- USC-NE-a230b46f | Neb. Rev. Stat. §§ 77-2715.03, 77-2717 (fiduciary income tax); § 77-2753 (employer withholding)
-- Sources (revenue.nebraska.gov, fetched 2026-12-04):
--   - 2025 Nebraska Fiduciary Income Tax Booklet (Form 1041N): $0-660 (2.46%), $660-6,290 ($16.24 + 3.51%),
--     $6,290-20,300 ($213.85 + 5.01%), >$20,300 ($915.75 + 5.20%).
--   - 2026 Form 1040N-ES: "The tax year 2026 individual income tax rates for the third and fourth brackets are at
--     the same rate of 4.55% per Neb. Rev. Stat. § 77-2715.03(2)(c)(v)." (2026 Form 1041N indexed bracket cutoffs
--     unpublished as of Dec 2026; 2025 cutoffs carried with 2026 statutory rates 2.46%/3.51%/4.55%).
--   - 2025 Circular EN (2025cir_en_whole.pdf): Annual allowance $2,360; Table 7 Single/Married; flat supplemental 5%.
--   - 2026 Circular EN (2026cir_en_whole.pdf): Annual allowance $2,440; Table 7 Single/Married; flat supplemental 3.5%;
--     1.5% minimum withholding rule for employers with >24 employees.
def neFidTax (year ti : Int) : Int :=
  if ti <= 0 then 0 else
  let r3 : Int := if year == 2025 then 501 else 455
  let r4 : Int := if year == 2025 then 520 else 455
  -- Exact sum in 1/10000 dollars (basis-point products), then round halfUp to whole dollars
  let b1 := min ti 660
  let b2 := max 0 (min ti 6290 - 660)
  let b3 := max 0 (min ti 20300 - 6290)
  let b4 := max 0 (ti - 20300)
  let totalE4 := b1 * 246 + b2 * 351 + b3 * r3 + b4 * r4
  divR .halfUp totalE4 10000

def neWhTable7 (year : Int) (married : Bool) (adj : Int) : Int :=
  -- Each bracket entry: (floor, baseCents, rateBp). Computes exact cents then rounds halfUp to whole dollars.
  let cents : Int :=
    if year == 2025 then
      if !married then
        if adj <= 3310 then 0
        else if adj <= 6480 then divR .halfUp ((adj - 3310) * 226) 100
        else if adj <= 21050 then 7164 + divR .halfUp ((adj - 6480) * 322) 100
        else if adj <= 30510 then 54079 + divR .halfUp ((adj - 21050) * 491) 100
        else if adj <= 38740 then 100528 + divR .halfUp ((adj - 30510) * 507) 100
        else if adj <= 72750 then 142254 + divR .halfUp ((adj - 38740) * 523) 100
        else 320126 + divR .halfUp ((adj - 72750) * 537) 100
      else
        if adj <= 7910 then 0
        else if adj <= 12560 then divR .halfUp ((adj - 7910) * 226) 100
        else if adj <= 31270 then 10509 + divR .halfUp ((adj - 12560) * 322) 100
        else if adj <= 48650 then 70755 + divR .halfUp ((adj - 31270) * 491) 100
        else if adj <= 60360 then 156091 + divR .halfUp ((adj - 48650) * 507) 100
        else if adj <= 80040 then 215461 + divR .halfUp ((adj - 60360) * 523) 100
        else 318387 + divR .halfUp ((adj - 80040) * 537) 100
    else
      if !married then
        if adj <= 3430 then 0
        else if adj <= 6710 then divR .halfUp ((adj - 3430) * 226) 100
        else if adj <= 21810 then 7413 + divR .halfUp ((adj - 6710) * 322) 100
        else if adj <= 31610 then 56035 + divR .halfUp ((adj - 21810) * 421) 100
        else if adj <= 40130 then 97293 + divR .halfUp ((adj - 31610) * 435) 100
        else if adj <= 75370 then 134355 + divR .halfUp ((adj - 40130) * 448) 100
        else 292230 + divR .halfUp ((adj - 75370) * 460) 100
      else
        if adj <= 8190 then 0
        else if adj <= 13010 then divR .halfUp ((adj - 8190) * 226) 100
        else if adj <= 32400 then 10893 + divR .halfUp ((adj - 13010) * 322) 100
        else if adj <= 50400 then 73329 + divR .halfUp ((adj - 32400) * 421) 100
        else if adj <= 62530 then 149109 + divR .halfUp ((adj - 50400) * 435) 100
        else if adj <= 82920 then 201875 + divR .halfUp ((adj - 62530) * 448) 100
        else 293222 + divR .halfUp ((adj - 82920) * 460) 100
  divR .halfUp cents 100

def r_a230b46f (g : CanonGlobal) : List Charge :=
  if !yearOk g then [] else
  let fidCh : List Charge :=
    match input g TaxKernel.K.«neFiduciary» with
    | none => []
    | some o =>
      let ti := pos (TaxKernel.K.«taxableIncome».int o)
      if ti == 0 then [] else
      let rawTax := neFidTax g.year ti
      let neSrc := pos (TaxKernel.K.«neSourceIncome».int o)
      let totInc := pos (TaxKernel.K.«totalIncome».int o)
      let tax := if neSrc > 0 && totInc > 0 then divR .halfUp (rawTax * min neSrc totInc) totInc else rawTax
      [charge .pit "Nebraska fiduciary income tax" ti id (fun _ => tax)
         (level := .state)
         (statute := s!"Neb. Rev. Stat. §§ 77-2715.03, 77-2717 (Form 1041N fiduciary tax on taxable income {ti}); {g.year}")]
  let whCh : List Charge :=
    match input g TaxKernel.K.«neWithholding» with
    | none => []
    | some o =>
      let regWages := pos (TaxKernel.K.«wages».int o)
      let suppWages := pos (TaxKernel.K.«supplementalWages».int o)
      if regWages == 0 && suppWages == 0 then [] else
      let allowances := pos (TaxKernel.K.«allowances».int o)
      let allowAmt := if g.year == 2025 then 2360 else 2440
      let married := TaxKernel.K.«married».bool o
      let adj := pos (regWages - allowances * allowAmt)
      let regBase := if regWages > 0 then neWhTable7 g.year married adj else 0
      let regTax :=
        if regWages > 0 && TaxKernel.K.«employeeCount».int o > 24 && TaxKernel.K.«enforceMinimum».bool o then
          max regBase (bpOf regWages 150)
        else regBase
      let suppRateBp := if g.year == 2025 then 500 else 350
      let suppTax := bpOf suppWages suppRateBp
      [charge .pit "Nebraska employer income tax withholding" (regWages + suppWages) id (fun _ => regTax + suppTax)
         (level := .state)
         (statute := s!"Neb. Rev. Stat. § 77-2753, Circular EN Table 7 (allowances {allowances}, supplemental {suppRateBp} bp); {g.year}")]
  fidCh ++ whCh

/-- Nebraska elective pass-through entity tax (PTET), Neb. Rev. Stat. §§ 77-2727(6), 77-2734.01(8).
Source: Nebraska Department of Revenue PTET FAQs (revenue.nebraska.gov, updated 2026-08-17) and Form PTET-E.
Quote: "For tax years beginning on or after January 1, 2018... The PTET rate is equal to the highest individual income
tax rate in effect for the tax year: 2018-2022: 6.84%; 2023: 6.64%; 2024: 5.84%; 2025: 5.20%; 2026: 4.55%; 2027+: 3.99%."
Estimated payments required for tax years beginning after 2023 when PTET liability after credits is $400 or more.
Conditions: partnership (excluding PTP) or S corporation - input flag (C corp and disregarded LLC ineligible);
annual irrevocable election - input flag; Nebraska-sourced pass-through net income - input. -/
def r_43c7cd62 (g : CanonGlobal) : List Charge :=
  if g.year < 2018 then [] else
  let c := g.raw.getObjValD TaxKernel.K.«company».name
  let mOpt : Option Json :=
    match c.getObjVal? TaxKernel.K.«nePtet».name with
    | .ok m => some m
    | _ =>
      if TaxKernel.K.«usState».str c == "NE" && (TaxKernel.K.«ptetElection».bool c || TaxKernel.K.«nePtetElected».bool c) then some c
      else none
  match mOpt with
  | none => []
  | some m =>
    let elected := TaxKernel.K.«elected».bool m || TaxKernel.K.«ptetElection».bool m || TaxKernel.K.«nePtetElected».bool m
    let et := TaxKernel.K.«entityType».str m
    let badEntity := et == "c_corp" || et == "C_corp" || et == "corporation"
      || et == "disregardedLlc" || et == "disregarded_llc" || et == "smllc"
    if !elected || TaxKernel.K.«isPtp».bool m || badEntity then [] else
    let base := pos (TaxKernel.K.«passThroughIncome».int m) + pos (TaxKernel.K.«nebraskaNetIncome».int m)
      + pos (TaxKernel.K.«netIncome».int m) + pos (TaxKernel.K.«taxableIncome».int m)
    if base == 0 then [] else
    let rateBp : Int :=
      if g.year <= 2022 then 684
      else if g.year == 2023 then 664
      else if g.year == 2024 then 584
      else if g.year == 2025 then 520
      else if g.year == 2026 then 455
      else 399
    let gross := divR .halfUp (base * rateBp) 10000
    let credits := pos (TaxKernel.K.«credits».int m)
    let due := pos (gross - credits)
    let estNote := if g.year > 2023 && due >= 400 then "; estimated payments required (>= $400)" else ""
    [flatCharge .cit "Nebraska pass-through entity tax" due (level := .state) (base := base)
      (statute := s!"Neb. Rev. Stat. §§ 77-2727(6), 77-2734.01(8) ({rateBp} bp on NE pass-through income {base}{estNote}); tax year {g.year}")]

-- USC-AK-adccf9fc | AS 43.56.010(a),(d); AS 43.56.018(a),(b),(d)(2),(e) (§ 15 ch 15 SLA 2025)
-- AS 43.56.010(a): "An annual tax of 20 mills is levied each tax year ... on the full and true value of taxable property taxable under this chapter."
-- AS 43.56.018(b): "The amount of the credit is 50 percent of contributions." (d)(2): "$3,000,000" combined annual cap; (e): nonrefundable, no carryforward.
def r_adccf9fc (g : CanonGlobal) : List Charge :=
  if !yearOk g then [] else
  if (input g TaxKernel.K.«akOilGasProperty»).isSome || (input g TaxKernel.K.«akOilGasMunicipalCredit»).isSome then [] else
  let h := g.household.raw
  let c := g.raw.getObjValD TaxKernel.K.«company».name
  let oOpt : Option Json :=
    if TaxKernel.K.«oilGasPropertyValue».has h then some h
    else if TaxKernel.K.«oilGasPropertyValue».has g.raw then some g.raw
    else if TaxKernel.K.«oilGasPropertyValue».has c then some c
    else none
  match oOpt with
  | none => []
  | some o =>
    let st := TaxKernel.K.«usState».str h
    if st != "AK" && TaxKernel.K.«usState».str g.raw != "AK" && !TaxKernel.K.«akEducationContribution».has o then [] else
    let eduCr := akEduCredit o
    let muniCr := pos (TaxKernel.K.«municipalPropertyTax».int o)
    [charge .propertyRecurrent s!"Alaska oil and gas property tax" (pos (TaxKernel.K.«oilGasPropertyValue».int o)) id
       (fun x => max (bpOf x 200 - muniCr - eduCr) 0)
       (level := .state) (statute := s!"AS 43.56.010(a),(d): 20 mills (2%) on full and true value less municipal tax credit; AS 43.56.018(a)-(e): 50% education/child-care contribution credit ($3,000,000 combined annual cap, nonrefundable); {g.year}")]

-- USC-AK-27e1b4dc | AS 29.45.030(e),(i); AS 29.45.110(a) (tax year 2026)
-- AS 29.45.110(a): "The assessor shall assess property at its full and true value as of January 1 of the assessment year" (100% ratio).
-- AS 29.45.030(e): "The real property owned and occupied as the primary residence and permanent place of abode by a resident who is
--   (1) 65 years of age or older; (2) a disabled veteran; or (3) at least 60 years of age and the widow or widower of a person who
--   qualified for an exemption under (1) or (2) of this subsection is exempt from taxation on the first $150,000 of the assessed value
--   of the real property. ... Only one exemption may be granted for the same property..."
-- AS 29.45.030(i)(1): disabled veteran means 50% or more service-connected disability rated by military branch or VA.
-- Municipal mill rate is an input (localRatePct, localRateBp, or millRate; 0 if omitted since Alaska has no statewide residential levy
-- and commerce.alaska.gov returned HTTP 403).
def r_27e1b4dc (g : CanonGlobal) : List Charge :=
  if g.year != 2026 then [] else
  if (input g TaxKernel.K.«akJuneauPropertyTax»).isSome || (input g TaxKernel.K.«akOilGasProperty»).isSome
    || (input g TaxKernel.K.«akOilGasMunicipalCredit»).isSome then [] else
  let stTop := TaxKernel.K.«usState».str g.household.raw == "AK" || TaxKernel.K.«usState».str g.raw == "AK"
    || TaxKernel.K.«usState».str (g.raw.getObjValD TaxKernel.K.«company».name) == "AK"
  let hasVal (o : Json) : Bool := TaxKernel.K.«assessedValue».has o || TaxKernel.K.«fullTrueValue».has o
  let oOpt : Option Json :=
    match input g TaxKernel.K.«akMunicipalProperty» with
    | some o => some o
    | none =>
      if !stTop then none
      else if hasVal g.household.raw then some g.household.raw
      else if hasVal g.raw then some g.raw
      else
        let c := g.raw.getObjValD TaxKernel.K.«company».name
        if hasVal c then some c else none
  match oOpt with
  | none => []
  | some o =>
    let assessed :=
      let av := pos (TaxKernel.K.«assessedValue».int o)
      if av > 0 then av else pos (TaxKernel.K.«fullTrueValue».int o)
    if assessed == 0 then [] else
    let homeowner := TaxKernel.K.«homeowner».bool o || TaxKernel.K.«primaryResidence».bool o || TaxKernel.K.«homestead».bool o
    let age : Int :=
      if TaxKernel.K.«age».has o then TaxKernel.K.«age».int o
      else if TaxKernel.K.«ownerAge».has o then TaxKernel.K.«ownerAge».int o
      else (g.household.adults.head?.map (fun a => (a.age : Int))).getD 40
    let disVet := TaxKernel.K.«disabledVeteran».bool o || pos (TaxKernel.K.«veteranDisabilityPct».int o) >= 50
    let widow := age >= 60 && (TaxKernel.K.«qualifyingWidow».bool o || TaxKernel.K.«widowOfQualifying».bool o)
    let qualifies := homeowner && (age >= 65 || disVet || widow)
    let exemption := if qualifies then min 150000 assessed else 0
    let taxable := pos (assessed - exemption)
    let rate : Int :=
      let r1 := rateE8 o "localRatePct" "localRateBp"
      if r1 > 0 then r1
      else match pctE8? o "millRate" with
           | some m => pos (divR .halfUp m 10)
           | none => 0
    let due := e8Of taxable rate
    [charge .propertyRecurrent "Alaska municipal real property tax" taxable id (fun _ => due)
       (level := .local)
       (statute := s!"AS 29.45.030(e),(i); AS 29.45.110(a): 100% assessed {assessed}, mandatory senior/disabled-veteran/widow primary residence exemption {exemption} (max $150,000, non-stacking), taxable {taxable}, local rate {rate} x 1e-8; {g.year}")]


-- USC-UT-1c1397a2 | Utah Code § 59-2-103(2)-(6) (Effective 7/1/2025, Amended by Ch. 234, 2025 Gen. Sess., in force for tax year 2026)
-- Source: https://le.utah.gov/xcode/Title59/Chapter2/C59-2-S103_2025070120250507.html (fetched 2026-12-04).
-- Utah Code § 59-2-103(2): "All tangible taxable property located within the state shall be assessed and taxed at a uniform and equal rate
--   on the basis of its fair market value, as valued on January 1, unless otherwise provided by law." (100% fair market value).
-- Utah Code § 59-2-103(3): "for a calendar year, the fair market value of residential property located within the state is allowed a
--   residential exemption equal to a 45% reduction in the value of the property." (Taxable value = 55% of fair market value).
-- Conditions:
--   (1) Primary residence (owner or tenant, § 59-2-103(6)): input flag primaryResidence / tenantPrimaryResidence.
--   (2) Part-year residential property (§ 59-2-103(4)): >= 183 consecutive days if consecutiveResidentialDays is supplied.
--   (3) One-acre land cap (§ 59-2-103(5)): excessLandValue excluded from the 45% reduction if supplied.
--   (4) Local certified tax rate (§ 59-2-901 et seq.): input localRatePct / localRateBp / millRate (0 if omitted; no uniform statewide rate
--       is fixed in statute, and propertytax.utah.gov / tax.utah.gov returned HTTP 403 for county rate schedules and CPI-indexed
--       § 59-2a-305 homeowner circuit-breaker / § 59-2a-501 veteran limits, which are therefore not hardcoded for 2026).
def r_1c1397a2 (g : CanonGlobal) : List Charge :=
  if g.year != 2026 then [] else
  let stTop := TaxKernel.K.«usState».str g.household.raw == "UT" || TaxKernel.K.«usState».str g.raw == "UT"
    || TaxKernel.K.«usState».str (g.raw.getObjValD TaxKernel.K.«company».name) == "UT"
  let hasVal (o : Json) : Bool := TaxKernel.K.«propertyValue».has o || TaxKernel.K.«fairMarketValue».has o || TaxKernel.K.«marketValue».has o
  let oOpt : Option Json :=
    match input g TaxKernel.K.«utProperty» with
    | some o => some o
    | none =>
      if !stTop then none
      else if hasVal g.household.raw then some g.household.raw
      else if hasVal g.raw then some g.raw
      else
        let c := g.raw.getObjValD TaxKernel.K.«company».name
        if hasVal c then some c else none
  match oOpt with
  | none => []
  | some o =>
    let val :=
      let pv := pos (TaxKernel.K.«propertyValue».int o)
      if pv > 0 then pv
      else
        let fmv := pos (TaxKernel.K.«fairMarketValue».int o)
        if fmv > 0 then fmv else pos (TaxKernel.K.«marketValue».int o)
    if val == 0 then [] else
    let isPrimary := TaxKernel.K.«primaryResidence».bool o || TaxKernel.K.«tenantPrimaryResidence».bool o
    let daysOk := if TaxKernel.K.«consecutiveResidentialDays».has o then TaxKernel.K.«consecutiveResidentialDays».int o >= 183 else true
    let qualifiesRes := isPrimary && daysOk
    let excessLand := min val (pos (TaxKernel.K.«excessLandValue».int o))
    let qualVal := pos (val - excessLand)
    let exemption := if qualifiesRes then bpOf qualVal 4500 else 0
    let taxable := pos (val - exemption)
    let rate : Int :=
      let r1 := rateE8 o "localRatePct" "localRateBp"
      if r1 > 0 then r1
      else match pctE8? o "millRate" with
           | some m => pos (divR .halfUp m 10)
           | none => 0
    let due := e8Of taxable rate
    [charge .propertyRecurrent "Utah real property tax" taxable id (fun _ => due)
       (level := .local)
       (statute := s!"Utah Code § 59-2-103(2)-(6): FMV {val}, residential 45% exemption {exemption}, taxable {taxable}, local rate {rate} x 1e-8; {g.year}")]


-- snippet 30c3f7cf
-- USC-IL-30c3f7cf | 35 ILCS 200/15-172 (ilga.gov via an archived copy 2025-05-31)
-- (b) '"Maximum income limitation" means: ... (7) for taxable years 2018 and thereafter, $65,000 for all qualified
-- property.' (c) age >= 65, primary residence, liable for property tax; freeze reduces EAV by (EAV - base amount).
-- Guarded to tax year 2025 (2026 amendment to $75,000 not verified from an official source).
def r_30c3f7cf (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ilSeniorFreeze» with
  | none => []
  | some o =>
    if g.year != 2025 then [] else
    let eav := pos (TaxKernel.K.«eav».int o)
    let baseAmt := pos (TaxKernel.K.«baseYearEav».int o) + pos (TaxKernel.K.«addedImprovementsEav».int o)
    let primary := (o.getObjValD TaxKernel.K.«primaryResidence».name) != Json.bool false
    let qual := primary && TaxKernel.K.«age».int o >= 65
      && (TaxKernel.K.«householdIncome».int o <= 65000 || TaxKernel.K.«enrolledQualifyingProgram».bool o)
    let ex := if qual then pos (eav - baseAmt) else 0
    [charge .propertyRecurrent "Illinois property tax after senior citizens assessment freeze" eav id
       (fun x => bpOf (pos (x - ex)) (pos (TaxKernel.K.«localRateBp».int o)))
       (level := .local)
       (statute := s!"35 ILCS 200/15-172 ($65,000 income limit, freeze reduction {ex} from EAV {eav} to base {baseAmt}); {g.year}")]

-- snippet d1571c24
-- USC-IL-d1571c24 | 35 ILCS 200/15-168, 15-169, 15-176, 15-180 (ilga.gov via an archived copy 2025)
-- 15-168: disabled person $2,000 EAV (mutually exclusive with 15-169 under 15-168(e)).
-- 15-169(b-3.1): 2023+ disabled veteran 30-49% = $2,500; 50-69% = $5,000; 70%+ or qualifying surviving spouse = $250,000 EAV.
-- 15-169(b-4): 2024+ WWII veteran = full EAV exempt.
-- 15-176: county-elective alternative general homestead 7% annual cap above prior adjusted homestead value.
-- 15-180: home improvement exemption up to $75,000 fair cash value ($25,000 EAV at 1/3 assessment) for 4 years.
def r_d1571c24 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ilPropertyExemptions» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let eav := pos (TaxKernel.K.«eav».int o)
    let primary := (o.getObjValD TaxKernel.K.«primaryResidence».name) != Json.bool false
    let disEx := if primary && TaxKernel.K.«disabledPerson».bool o then 2000 else 0
    let vetPct := TaxKernel.K.«veteranDisabilityPct».int o
    let vetEx :=
      if !primary then 0
      else if TaxKernel.K.«wwiiVeteran».bool o then eav
      else if vetPct >= 70 || TaxKernel.K.«qualifyingSurvivingSpouse».bool o then 250000
      else if vetPct >= 50 then 5000
      else if vetPct >= 30 then 2500
      else 0
    let disOrVet := max disEx vetEx
    let altEx :=
      if primary && TaxKernel.K.«altGeneralHomestead».bool o && TaxKernel.K.«priorAdjustedEav».int o > 0 then
        let capEav := divR .halfUp (pos (TaxKernel.K.«priorAdjustedEav».int o) * 107) 100
        let rawAlt := pos (eav - capEav)
        let maxRed := pos (TaxKernel.K.«altMaxReduction».int o)
        if maxRed > 0 then min rawAlt maxRed else rawAlt
      else 0
    let hiEx :=
      if !primary then 0
      else if TaxKernel.K.«homeImprovementEav».int o > 0 then min (pos (TaxKernel.K.«homeImprovementEav».int o)) 25000
      else if TaxKernel.K.«homeImprovementFcv».int o > 0 then min (pos (TaxKernel.K.«homeImprovementFcv».int o)) 75000 / 3
      else 0
    let totalEx := disOrVet + altEx + hiEx
    [charge .propertyRecurrent "Illinois property tax after homestead exemptions" eav id
       (fun x => bpOf (pos (x - totalEx)) (pos (TaxKernel.K.«localRateBp».int o)))
       (level := .local)
       (statute := s!"35 ILCS 200/15-168, 15-169, 15-176, 15-180 (exemption {totalEx} EAV on {eav}); {g.year}")]

-- snippet 00247d97
-- USC-IL-00247d97 | 35 ILCS 115/3-10, 110/3-10 (ilga.gov via an archived copy 2025-06-21, P.A. 103-592)
-- "rate of 6.25% of the 'selling price' ... of the tangible personal property, including, on and after January 1, 2025,
-- tangible personal property transferred by lease"; never less than cost price; 50% of entire billing if not separately
-- stated; 1% on medicines/drugs/medical appliances; on and after January 1, 2026 groceries/off-premises food and
-- licensed-facility prepared food are exempt (0%, vs 1% in 2025).
def r_00247d97 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ilServiceOccupationTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let cost := pos (TaxKernel.K.«costPrice».int o)
    let basePrice :=
      if TaxKernel.K.«tangiblePartsValue».has o then max (pos (TaxKernel.K.«tangiblePartsValue».int o)) cost
      else max (pos (TaxKernel.K.«servicePurchase».int o) / 2) cost
    let cat := TaxKernel.K.«category».str o
    let rateBp : Int :=
      if cat == "medicine" || cat == "medicalAppliance" then 100
      else if cat == "grocery" || cat == "offPremisesFood" || cat == "preparedFacilityFood" then
        if g.year >= 2026 then 0 else 100
      else 625
    [charge .salesTax "Illinois service occupation tax" basePrice id (fun x => bpOf x rateBp)
       (level := .state)
       (statute := s!"35 ILCS 115/3-10, 110/3-10 ({rateBp} bp on selling price {basePrice}); {g.year}")]

-- snippet f88bc9f6
-- USC-IL-f88bc9f6 | 65 ILCS 5/8-11-1; 65 ILCS 5/8-11-24 (ilga.gov via an archived copy 2025)
-- 65 ILCS 5/8-11-1: Home Rule Municipal ROT "shall only be imposed in 1/4% increments" and "may not be imposed on
-- tangible personal property taxed at the 1% rate".
-- 65 ILCS 5/8-11-24(a): "on or after January 1, 2026, impose a tax upon all persons engaged in the business of selling
-- groceries at retail in the municipality... at the rate of 1% of the gross receipts".
-- Note: county/RTA schedules (55 ILCS 5/5-1006, 70 ILCS 3615/4.03) parameterized via localRateBp input.
def r_f88bc9f6 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ilLocalSalesTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let genAmt := pos (TaxKernel.K.«retailPurchase».int o) + pos (TaxKernel.K.«generalAmount».int o)
    let rawHrBp := pos (TaxKernel.K.«homeRuleRateBp».int o)
    let hrBp := (rawHrBp / 25) * 25
    let otherLocalBp := pos (TaxKernel.K.«localRateBp».int o)
    let rateBp := hrBp + otherLocalBp
    let grocAmt := pos (TaxKernel.K.«groceryAmount».int o)
    let grocTax := if g.year >= 2026 && TaxKernel.K.«localGroceryTaxAdopted».bool o then bpOf grocAmt 100 else 0
    let genTax := bpOf genAmt rateBp
    [charge .salesTax "Illinois local retailers occupation tax" (genAmt + grocAmt) id (fun _ => genTax + grocTax)
       (level := .local)
       (statute := s!"65 ILCS 5/8-11-1 ({rateBp} bp on general {genAmt}), 65 ILCS 5/8-11-24(a) (1% 2026 municipal grocery tax {grocTax} on {grocAmt}); {g.year}")]

def family : Family :=
  { name := "1200 usb5g rules (stated amounts)",
    covers := [],
    run := fun _ g _ => r_02ad0a12 g ++ r_06732cce g ++ r_06e7b8b7 g ++ r_0936d55e g ++ r_0a1402fc g ++ r_0a4fdebd g ++ r_0c74c156 g ++ r_0daf649e g ++ r_0db3672c g ++ r_0eef9cfe g ++ r_10ca8284 g ++ r_15a02b86 g ++ r_15a926a5 g ++ r_1628264e g ++ r_17d97e31 g ++ r_1aedcf3a g ++ r_1ba97b6c g ++ r_21604bb2 g ++ r_220a846f g ++ r_26de87fa g ++ r_28a44419 g ++ r_297afb96 g ++ r_29dac68c g ++ r_2b4e806e g ++ r_2f23ed5b g ++ r_37617a77 g ++ r_3802c764 g ++ r_39f19744 g ++ r_3af39984 g ++ r_3b7007cc g ++ r_3c5451a9 g ++ r_3d7bda5f g ++ r_3ddc90f1 g ++ r_474b32bd g ++ r_4816e650 g ++ r_48e3311a g ++ r_4bde006b g ++ r_4d82a2ec g ++ r_4e6add8c g ++ r_54d052d1 g ++ r_569dcd30 g ++ r_5738fa2b g ++ r_58bfa158 g ++ r_5a29166f g ++ r_5aea154f g ++ r_5eec7370 g ++ r_5f6b0bb4 g ++ r_6075be42 g ++ r_60e12f24 g ++ r_615d0204 g ++ r_624d07de g ++ r_63391837 g ++ r_68ac39d1 g ++ r_6a3b22cd g ++ r_6b15401d g ++ r_6dc2a206 g ++ r_6ebbc22f g ++ r_7164ec1c g ++ r_798375ea g ++ r_7d1c552e g ++ r_7e04f2d8 g ++ r_7f036c80 g ++ r_7fea94fb g ++ r_81d25b6f g ++ r_82f9cbe7 g ++ r_83856aaf g ++ r_883e0f19 g ++ r_8a170bf6 g ++ r_8c8d814a g ++ r_8d459971 g ++ r_8f9da705 g ++ r_925f9399 g ++ r_95c90054 g ++ r_96685c78 g ++ r_9782fd9f g ++ r_9a4276d6 g ++ r_9fc30710 g ++ r_9fe44302 g ++ r_a08acbb2 g ++ r_a1c8a11a g ++ r_a498efeb g ++ r_a500ab15 g ++ r_a7927b18 g ++ r_a99a80e3 g ++ r_aa448519 g ++ r_aafa60e4 g ++ r_b1422ae2 g ++ r_b1f77913 g ++ r_b263c1bb g ++ r_b3965b8e g ++ r_b84b3b77 g ++ r_c01c807a g ++ r_c1142d48 g ++ r_c15aaa38 g ++ r_c9f3c944 g ++ r_ca439317 g ++ r_cb4ef6cb g ++ r_d5c7c8c2 g ++ r_d80d60c8 g ++ r_d8aff21d g ++ r_da03fca1 g ++ r_db1a19f2 g ++ r_e126bc1c g ++ r_e2d9b4f4 g ++ r_e66bfcf9 g ++ r_ec992b82 g ++ r_ed8a8291 g ++ r_f2d4014a g ++ r_f4176f69 g ++ r_f42b248d g ++ r_f4d7543b g ++ r_f910ded8 g ++ r_fd013ea9 g ++ r_fd4e9c40 g ++ r_15d20725 g ++ r_34274969 g ++ r_36a1517c g ++ r_568b9aeb g ++ r_6459bf80 g ++ r_7e50d723 g ++ r_93cc9d47 g ++ r_96bdc37f g ++ r_9950499b g ++ r_9daa646e g ++ r_a3bce1d6 g ++ r_ad5c097f g ++ r_b95eab0f g ++ r_e7411a21 g ++ r_eb28bbf2 g ++ r_fac94555 g ++ r_az_property g ++ r_7fae710b g ++ r_dd3cc5a0 g ++ r_ac0e2a27 g ++ r_9f4c54c5 g ++ r_az_03b54e49 g ++ r_az_108f5017 g ++ r_39c175c6 g ++ r_a230b46f g ++ r_43c7cd62 g ++ r_adccf9fc g ++ r_27e1b4dc g ++ r_1c1397a2 g ++ r_30c3f7cf g ++ r_d1571c24 g ++ r_00247d97 g ++ r_f88bc9f6 g }

def families : List Family := [family]

end UsGlobal.Usb5gTaxes

-- MQ4 statute tests: begin (230 ILCS 45/25-90 (d), (d-7) as in law/il_ilcs230-45_s25-90_gl_20261212.txt; expected values by
-- arithmetic from the statute, not the model's output)
section MQ4Il
private def mq4il (agr wagers : Int) : TaxKernel.Global.CanonGlobal :=
  { id := "", year := 2026, household := default,
    raw := Lean.Json.mkObj [("ilSportsWagering", Lean.Json.mkObj [("sportsbookAGR", Lean.toJson agr), ("transactions", Lean.toJson wagers)])] }
/- (d-7): 1,000,000 wagers x $0.25 = $250,000; 20,000,000 x $0.25 = $5,000,000; 25,000,000 wagers: 20,000,000 x $0.25 +
   5,000,000 x $0.50 = $7,500,000; 3 wagers = $0.75 -> $1; (d) 20 % of $10,000,000 AGR = $2,000,000 alongside. -/
-- provenance: statute (230 ILCS 45/25-90 (d), (d-7), via anchor anchor_UsGlobal_Usb5gTaxes_ilWagerTax_mq4)
#guard ((UsGlobal.Usb5gTaxes.r_7e50d723 (mq4il 10000000 1000000)).map (·.due)) == [2000000, 250000]
#guard ((UsGlobal.Usb5gTaxes.r_7e50d723 (mq4il 10000000 20000000)).map (·.due)) == [2000000, 5000000]
#guard ((UsGlobal.Usb5gTaxes.r_7e50d723 (mq4il 10000000 25000000)).map (·.due)) == [2000000, 7500000]
#guard ((UsGlobal.Usb5gTaxes.r_7e50d723 (mq4il 0 3)).map (·.due)) == [0, 1]
-- no wager count stated: only the (d) privilege tax (as before)
#guard ((UsGlobal.Usb5gTaxes.r_7e50d723 (mq4il 10000000 0)).map (·.due)) == [2000000]
end MQ4Il
-- MQ4 statute tests: end

