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

-- snippet 0f869291
-- USC-CA-0f869291 | Cal. Rev. & Tax. Code § 36011
def r_0f869291 (g : CanonGlobal) : List Charge :=
  match input g "caFirearmsExcise" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"California firearms and ammunition excise tax" (pos (intField o "firearmsRetailSpend")) id (fun x => bpOf x 1100)
       (level := .state) (statute := s!"Cal. Rev. & Tax. Code § 36011: 11% of retail gross receipts; {g.year}")]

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

-- snippet 1e474c84
-- USC-CA-1e474c84 | Cal. Rev. & Tax. Code § 6357.7
def r_1e474c84 (g : CanonGlobal) : List Charge :=
  match input g "caMotorVehicleFuelSales" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"California motor vehicle fuel sales tax" (pos (intField o "gasolineSpend")) id (fun x => bpOf x 225)
       (level := .state) (statute := s!"Cal. Rev. & Tax. Code § 6357.7: 2.25% state/local rate; {g.year}")]

-- snippet 284348ff
-- USC-CA-284348ff | Cal. Rev. & Tax. Code §§ 6356.5, 6356.6, 6378
def r_284348ff (g : CanonGlobal) : List Charge :=
  match input g "caQualifiedFarmEquip" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"California farm equipment sales tax" (pos (intField o "farmEquipmentPurchase")) id (fun x => bpOf x 225)
       (level := .state) (statute := s!"Cal. Rev. & Tax. Code §§ 6356.5, 6356.6, 6378: 2.25% net after 5.00% state exemption; {g.year}")]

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

-- snippet 86b7d30b
-- USC-CA-86b7d30b | Cal. Const. Art. XIII § 1; Cal. Rev. & Tax. Code §§ 106, 441
def r_86b7d30b (g : CanonGlobal) : List Charge :=
  match input g "caBusinessPersonalProperty" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .propertyRecurrent s!"California business personal property tax" (pos (intField o "businessPersonalPropertyValue")) id (fun x => bpOf x 100)
       (level := .local) (statute := s!"Cal. Const. Art. XIII § 1; Cal. Rev. & Tax. Code §§ 106, 441: 1% unsecured roll property tax; {g.year}")]

-- snippet 8dfe9f46
-- USC-CA-8dfe9f46 | Cal. Rev. & Tax. Code § 31002
def r_8dfe9f46 (g : CanonGlobal) : List Charge :=
  match input g "caElectronicCigaretteExcise" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"California electronic cigarette excise tax" (pos (intField o "eCigaretteRetailSpend")) id (fun x => bpOf x 1250)
       (level := .state) (statute := s!"Cal. Rev. & Tax. Code § 31002: 12.5% retail sales price; {g.year}")]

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

-- snippet f5e50761
-- USC-CA-f5e50761 | Cal. Pub. Res. Code § 4629.5
def r_f5e50761 (g : CanonGlobal) : List Charge :=
  match input g "caLumberAssessment" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"California lumber products assessment" (pos (intField o "lumberPurchase")) id (fun x => bpOf x 100)
       (level := .state) (statute := s!"Cal. Pub. Res. Code § 4629.5: 1% on retail lumber purchases; {g.year}")]

def family : Family :=
  { name := "1200 usb1g rules (stated amounts)",
    covers := [],
    run := fun _ g _ => r_0f869291 g ++ r_1ba85d5a g ++ r_1e474c84 g ++ r_284348ff g ++ r_64ec197a g ++ r_69136ba2 g ++ r_6a308214 g ++ r_809b27be g ++ r_851a493b g ++ r_86b7d30b g ++ r_8dfe9f46 g ++ r_968e6ee0 g ++ r_c4570196 g ++ r_c7ec450a g ++ r_e73b9bb4 g ++ r_e889d009 g ++ r_ee5342ba g ++ r_f23ca0c2 g ++ r_f5e50761 g }

def families : List Family := [family]

end UsGlobal.Usb1gTaxes
