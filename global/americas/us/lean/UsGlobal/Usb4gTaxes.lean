import UsGlobal.Pit

/-!
# PA, MA: rules added (30 Nov 2026)

Rows from uscov/TODO.tsv. Every rule here charges only when its input key is present on the household, the
line or the company, so lines without the key are unchanged. Quote each provision in a comment above its rule.

| Key | Provision |
|---|---|
-/
namespace UsGlobal.Usb4gTaxes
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

/-! ## Rules: assembled by uscov/assemble.py; snippets in rowtasks/usb4g/ -/

-- snippet 18357203
-- USC-MA-18357203 | M.G.L. c. 64I, § 2
def r_18357203 (g : CanonGlobal) : List Charge :=
  match input g "maUseTax" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Massachusetts use tax" (pos (intField o "outOfStateUntaxedPurchase")) id (fun x => x * 625 / 10000)
       (level := .state) (statute := s!"M.G.L. c. 64I, § 2; {g.year}")]

-- snippet 524f24c9
-- USC-MA-524f24c9 | M.G.L. c. 64H, § 34; 830 CMR 64H.1.7
def r_524f24c9 (g : CanonGlobal) : List Charge :=
  match input g "maRemoteSellerSales" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Massachusetts remote seller sales tax"
       (pos (if intField o "annualMaSales" > 100000 then intField o "annualMaSales" else 0)) id (fun x => x * 625 / 10000)
       (level := .state) (statute := s!"M.G.L. c. 64H, § 34; 830 CMR 64H.1.7; {g.year}")]

-- snippet bc54fdaf
-- USC-MA-bc54fdaf | M.G.L. c. 64H, § 6A
def r_bc54fdaf (g : CanonGlobal) : List Charge :=
  match input g "maSalesTaxHoliday" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let p1 := max (intField o "retailPurchase") 0
    let p2 := max (intField o "secondItemPurchase") 0
    let hol := boolField o "salesTaxHoliday"
    let taxable := (if hol && p1 <= 2500 then 0 else p1) + (if hol && p2 <= 2500 then 0 else p2)
    [charge .salesTax s!"Massachusetts retail sales tax (holiday rule)"
       (pos taxable) id (fun x => x * 625 / 10000)
       (level := .state) (statute := s!"M.G.L. c. 64H, § 6A; {g.year}")]

-- snippet e55bfb40
-- USC-MA-e55bfb40 | M.G.L. c. 59, § 21C
def r_e55bfb40 (g : CanonGlobal) : List Charge :=
  match input g "maProp25LevyCap" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let prior := max (intField o "priorLevy") 0
    let growthCap := prior + prior * 250 / 10000
    [charge .propertyRecurrent s!"Massachusetts Proposition 2.5 maximum property levy"
       (pos (intField o "propertyValue")) id
       (fun x => if prior > 0 then min (x * 250 / 10000) growthCap else x * 250 / 10000)
       (level := .local) (statute := s!"M.G.L. c. 59, § 21C; {g.year}")]

-- snippet 128cb4bb
-- USC-PA-128cb4bb | 16 P.S. § 6152-B(a)
def r_128cb4bb (g : CanonGlobal) : List Charge :=
  match input g "paAlleghenySales" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Pennsylvania Allegheny County local sales tax" (pos (intField o "taxablePurchases")) id (fun x => x * 100 / 10000)
       (level := .local) (statute := s!"16 P.S. § 6152-B(a); {g.year}")]

-- snippet 16622a8c
-- USC-MA-16622a8c | M.G.L. c. 59; City of Worcester
def r_16622a8c (g : CanonGlobal) : List Charge :=
  match input g "maWorcesterProperty" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let ratePer100k := if boolField o "commercial" then 2906 else 1328
    [charge .propertyRecurrent s!"Massachusetts Worcester property tax" (pos (intField o "assessedValue")) id (fun x => x * ratePer100k / 100000)
       (level := .local) (statute := s!"M.G.L. c. 59; City of Worcester FY2026; {g.year}")]

-- snippet 21df6a5d
-- USC-PA-21df6a5d | 72 P.S. § 9111(u)
def r_21df6a5d (g : CanonGlobal) : List Charge :=
  match input g "paActiveDutyInheritance" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let persTaxable := if boolField o "activeDutyDeath" then 0 else max (intField o "personalPropertyEstate") 0
    let base := persTaxable + max (intField o "realPropertyEstate") 0
    let rateBp := if boolField o "otherHeir" then 1500 else if boolField o "sibling" then 1200 else 450
    [charge .estate s!"Pennsylvania active-duty inheritance tax" (pos base) id (fun x => x * rateBp / 10000)
       (level := .state) (statute := s!"72 P.S. § 9111(u); 72 P.S. § 9116; {g.year}")]

-- snippet 4b38da74
-- USC-PA-4b38da74 | 72 P.S. § 9111(c), (d), (m)
def r_4b38da74 (g : CanonGlobal) : List Charge :=
  match input g "paInheritanceExemptions" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let rateBp := if boolField o "otherHeir" then 1500 else if boolField o "sibling" then 1200 else 450
    [charge .estate s!"Pennsylvania inheritance tax" (pos (intField o "taxableBequest")) id (fun x => x * rateBp / 10000)
       (level := .state) (statute := s!"72 P.S. § 9111(c), (d), (m); 72 P.S. § 9116; {g.year}")]

-- snippet 60836450
-- USC-PA-60836450 | 72 P.S. § 9111(s), (t)
def r_60836450 (g : CanonGlobal) : List Charge :=
  match input g "paFamilyFarmBusinessInheritance" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let farmTaxable := if boolField o "qualifiedFamilyFarm" then 0 else max (intField o "familyFarmValue") 0
    let bizVal := max (intField o "familyBusinessValue") 0
    let bizTaxable := if boolField o "qualifiedFamilyBusiness" && intField o "fteEmployees" < 50 && bizVal < 5000000 then 0 else bizVal
    let base := farmTaxable + bizTaxable + max (intField o "otherTaxableEstate") 0
    let rateBp := if boolField o "otherHeir" then 1500 else if boolField o "sibling" then 1200 else 450
    [charge .estate s!"Pennsylvania family farm business inheritance tax" (pos base) id (fun x => x * rateBp / 10000)
       (level := .state) (statute := s!"72 P.S. § 9111(s), (t); 72 P.S. § 9116; {g.year}")]

-- snippet 7241fb81
-- USC-PA-7241fb81 | 72 P.S. § 7210
def r_7241fb81 (g : CanonGlobal) : List Charge :=
  match input g "paHotelOccupancy" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let days := intField o "stayDays"
    if days <= 0 || days >= 30 then [] else
    [charge .excise s!"Pennsylvania hotel occupancy tax" (pos (intField o "hotelCharges")) id (fun x => x * 600 / 10000)
       (level := .state) (statute := s!"72 P.S. § 7210; {g.year}")]

-- snippet 7dcef756
-- USC-PA-7dcef756 | 72 P.S. § 7227
def r_7dcef756 (g : CanonGlobal) : List Charge :=
  match input g "paVendorSalesRemittance" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let cap := if boolField o "quarterly" then 75 else 25
    let timely := boolField o "timelyFiled"
    [charge .salesTax s!"Pennsylvania vendor sales tax remittance" (pos (intField o "salesTaxCollected")) id
       (fun x => max (x - (if timely then min (x * 100 / 10000) cap else 0)) 0)
       (level := .state) (statute := s!"72 P.S. § 7227; {g.year}")]

-- snippet 98830275
-- USC-PA-98830275 | 72 P.S. § 7204(29)
def r_98830275 (g : CanonGlobal) : List Charge :=
  match input g "paFoodSales" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let taxable := max (intField o "softDrinkPurchases") 0 + max (intField o "preparedMealPurchases") 0
    [charge .salesTax s!"Pennsylvania food and beverage sales tax" (pos taxable) id (fun x => x * 600 / 10000)
       (level := .state) (statute := s!"72 P.S. § 7204(29); {g.year}")]

-- snippet a6b16c1a
-- USC-PA-a6b16c1a | 72 P.S. § 7202(m)
def r_a6b16c1a (g : CanonGlobal) : List Charge :=
  match input g "paDigitalGoodsSales" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Pennsylvania digital goods sales tax" (pos (intField o "digitalGoodsPurchases")) id (fun x => x * 600 / 10000)
       (level := .state) (statute := s!"72 P.S. § 7202(m); {g.year}")]

-- snippet bd01356f
-- USC-PA-bd01356f | 72 P.S. § 7202(b)
def r_bd01356f (g : CanonGlobal) : List Charge :=
  match input g "paUseTax" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Pennsylvania state use tax" (pos (intField o "untaxedUsePurchases")) id (fun x => x * 600 / 10000)
       (level := .state) (statute := s!"72 P.S. § 7202(b); {g.year}")]

-- snippet c2d6fdb9
-- USC-PA-c2d6fdb9 | 72 P.S. § 7204(17)
def r_c2d6fdb9 (g : CanonGlobal) : List Charge :=
  match input g "paMedicalSales" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Pennsylvania medical exemption retail sales tax" (pos (intField o "nonExemptPurchases")) id (fun x => x * 600 / 10000)
       (level := .state) (statute := s!"72 P.S. § 7204(17); {g.year}")]

-- snippet ce1fc927
-- USC-PA-ce1fc927 | 53 P.S. § 12720.503(a)-(b)
def r_ce1fc927 (g : CanonGlobal) : List Charge :=
  match input g "paPhiladelphiaSales" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Pennsylvania Philadelphia local sales tax" (pos (intField o "taxablePurchases")) id (fun x => x * 200 / 10000)
       (level := .local) (statute := s!"53 P.S. § 12720.503(a)-(b); {g.year}")]

-- snippet cf795790
-- USC-MA-cf795790 | M.G.L. c. 59; City of Boston
def r_cf795790 (g : CanonGlobal) : List Charge :=
  match input g "maBostonProperty" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let ratePer100k := if boolField o "commercial" then 2696 else 1240
    [charge .propertyRecurrent s!"Massachusetts Boston property tax" (pos (intField o "assessedValue")) id (fun x => x * ratePer100k / 100000)
       (level := .local) (statute := s!"M.G.L. c. 59; City of Boston FY2026; {g.year}")]

-- snippet d316202c
-- USC-PA-d316202c | 72 P.S. § 7204(5)
def r_d316202c (g : CanonGlobal) : List Charge :=
  match input g "paUtilitySales" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Pennsylvania commercial utility sales tax" (pos (intField o "commercialUtilityBills")) id (fun x => x * 600 / 10000)
       (level := .state) (statute := s!"72 P.S. § 7204(5); {g.year}")]

-- snippet dd065eff
-- USC-PA-dd065eff | 72 P.S. § 7202(a)
def r_dd065eff (g : CanonGlobal) : List Charge :=
  match input g "paSalesTax" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Pennsylvania state sales tax" (pos (intField o "taxablePurchases")) id (fun x => x * 600 / 10000)
       (level := .state) (statute := s!"72 P.S. § 7202(a); {g.year}")]

-- snippet e0b60486
-- USC-PA-e0b60486 | 72 P.S. § 7204(26)
def r_e0b60486 (g : CanonGlobal) : List Charge :=
  match input g "paClothingSales" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Pennsylvania non-exempt apparel sales tax" (pos (intField o "nonExemptApparel")) id (fun x => x * 600 / 10000)
       (level := .state) (statute := s!"72 P.S. § 7204(26); {g.year}")]

-- snippet feea9f1d
-- USC-PA-feea9f1d | 72 P.S. § 7213.1
def r_feea9f1d (g : CanonGlobal) : List Charge :=
  match input g "paRemoteSellerSales" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    if intField o "remoteSellerPaSales" < 100000 then [] else
    [charge .salesTax s!"Pennsylvania remote seller sales tax" (pos (intField o "remoteSellerPaSales")) id (fun x => x * 600 / 10000)
       (level := .state) (statute := s!"72 P.S. § 7213.1; {g.year}")]

def family : Family :=
  { name := "1200 usb4g rules (stated amounts)",
    covers := [],
    run := fun _ g _ => r_18357203 g ++ r_524f24c9 g ++ r_bc54fdaf g ++ r_e55bfb40 g ++ r_128cb4bb g ++ r_16622a8c g ++ r_21df6a5d g ++ r_4b38da74 g ++ r_60836450 g ++ r_7241fb81 g ++ r_7dcef756 g ++ r_98830275 g ++ r_a6b16c1a g ++ r_bd01356f g ++ r_c2d6fdb9 g ++ r_ce1fc927 g ++ r_cf795790 g ++ r_d316202c g ++ r_dd065eff g ++ r_e0b60486 g ++ r_feea9f1d g }

def families : List Family := [family]

end UsGlobal.Usb4gTaxes
