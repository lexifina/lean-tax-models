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

-- snippet 0fa2b7ea
-- USC-MA-0fa2b7ea | M.G.L. c. 62, § 4(a)(2)
def r_0fa2b7ea (g : CanonGlobal) : List Charge :=
  match input g "maCollectiblesGains" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .pit s!"Massachusetts Part A collectibles gains tax" (pos (intField o "gains")) id (fun x => x * 1200 / 10000)
       (level := .state) (statute := s!"M.G.L. c. 62, § 4(a)(2); {g.year}")]

-- snippet 105cffe3
-- USC-MA-105cffe3 | M.G.L. c. 62, § 3(B)(b)(1A)
def r_105cffe3 (g : CanonGlobal) : List Charge :=
  match input g "maHohPersonalExemption" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .pit s!"Massachusetts Part B income tax (HOH exemption)"
       (pos (max (intField o "wages") 0 - 6800)) id (fun x => x * 500 / 10000)
       (level := .state) (statute := s!"M.G.L. c. 62, § 3(B)(b)(1A); {g.year}")]

-- snippet 15ef8894
-- USC-MA-15ef8894 | M.G.L. c. 62, § 6(a)
def r_15ef8894 (g : CanonGlobal) : List Charge :=
  match input g "maOtherStateCredit" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let otherWages := min (max (intField o "otherStateWages") 0) (max (intField o "wages") 0)
    let maTaxOther := otherWages * 500 / 10000
    let credit := min (max (intField o "otherStateTaxPaid") 0) maTaxOther
    [charge .pit s!"Massachusetts Part B income tax (other-state tax credit)"
       (pos (intField o "wages")) id (fun x => max (x * 500 / 10000 - credit) 0)
       (level := .state) (statute := s!"M.G.L. c. 62, § 6(a); {g.year}")]

-- snippet 18357203
-- USC-MA-18357203 | M.G.L. c. 64I, § 2
def r_18357203 (g : CanonGlobal) : List Charge :=
  match input g "maUseTax" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Massachusetts use tax" (pos (intField o "outOfStateUntaxedPurchase")) id (fun x => x * 625 / 10000)
       (level := .state) (statute := s!"M.G.L. c. 64I, § 2; {g.year}")]

-- snippet 3962361c
-- USC-MA-3962361c | M.G.L. c. 62, § 3(B)(a)(6)
def r_3962361c (g : CanonGlobal) : List Charge :=
  match input g "maBankInterestExemption" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let ex := if boolField o "marriedJoint" then 200 else 100
    [charge .pit s!"Massachusetts Part B bank interest tax"
       (pos (max (intField o "maBankInterest") 0 - ex)) id (fun x => x * 500 / 10000)
       (level := .state) (statute := s!"M.G.L. c. 62, § 3(B)(a)(6); {g.year}")]

-- snippet 3b52d921
-- USC-MA-3b52d921 | M.G.L. c. 62, § 4(a)(3)
def r_3b52d921 (g : CanonGlobal) : List Charge :=
  match input g "maPartAIntDiv" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .pit s!"Massachusetts Part A interest and dividends tax"
       (pos (max (intField o "dividends") 0 + max (intField o "interest") 0)) id (fun x => x * 500 / 10000)
       (level := .state) (statute := s!"M.G.L. c. 62, § 4(a)(3); {g.year}")]

-- snippet 3dace520
-- USC-MA-3dace520 | M.G.L. c. 62, § 2(a)(2)(E),(H)
def r_3dace520 (g : CanonGlobal) : List Charge :=
  match input g "maExemptBenefits" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .pit s!"Massachusetts income tax (exempt Social Security and public pensions)"
       (pos (intField o "wages")) id (fun x => x * 500 / 10000)
       (level := .state) (statute := s!"M.G.L. c. 62, § 2(a)(2)(E),(H); {g.year}")]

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

-- snippet 641e5be0
-- USC-MA-641e5be0 | M.G.L. c. 62, § 3(B)(b)(2)
def r_641e5be0 (g : CanonGlobal) : List Charge :=
  match input g "maMfjPersonalExemption" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .pit s!"Massachusetts Part B income tax (MFJ exemption)"
       (pos (max (intField o "wages") 0 - 8800)) id (fun x => x * 500 / 10000)
       (level := .state) (statute := s!"M.G.L. c. 62, § 3(B)(b)(2); {g.year}")]

-- snippet 65e831a6
-- USC-MA-65e831a6 | M.G.L. c. 62, § 2(c)(2)
def r_65e831a6 (g : CanonGlobal) : List Charge :=
  match input g "maPartALossOffset" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let loss := max (- intField o "shortTermCapitalGains") 0
    let offset := min loss 2000
    let partAIntDiv := max (intField o "dividends") 0 + max (intField o "interest") 0
    [charge .pit s!"Massachusetts Part A interest and dividends (loss offset)"
       (pos (partAIntDiv - offset)) id (fun x => x * 500 / 10000)
       (level := .state) (statute := s!"M.G.L. c. 62, § 2(c)(2); {g.year}")]

-- snippet 6f86b0de
-- USC-MA-6f86b0de | M.G.L. c. 62, § 3(B)(b)(1)(C),(2)(C)
def r_6f86b0de (g : CanonGlobal) : List Charge :=
  match input g "maBlindExemption" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let ex := (if boolField o "blind" then 2200 else 0) + (if boolField o "spouseBlind" then 2200 else 0)
    [charge .pit s!"Massachusetts Part B income tax (blind exemption)"
       (pos (max (intField o "wages") 0 - ex)) id (fun x => x * 500 / 10000)
       (level := .state) (statute := s!"M.G.L. c. 62, § 3(B)(b)(1)(C),(2)(C); {g.year}")]

-- snippet 740b50da
-- USC-MA-740b50da | M.G.L. c. 62, § 3(B)(a)(4)
def r_740b50da (g : CanonGlobal) : List Charge :=
  match input g "maFicaDeduction" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let cap := if boolField o "marriedJoint" then 4000 else 2000
    let ded := min (max (intField o "ficaPaid") 0) cap
    [charge .pit s!"Massachusetts Part B income tax (FICA deduction)"
       (pos (max (intField o "wages") 0 - ded)) id (fun x => x * 500 / 10000)
       (level := .state) (statute := s!"M.G.L. c. 62, § 3(B)(a)(4); {g.year}")]

-- snippet 74bec609
-- USC-MA-74bec609 | M.G.L. c. 62, § 3(B)(b)(3)
def r_74bec609 (g : CanonGlobal) : List Charge :=
  match input g "maDependentExemption" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let ex := 1000 * max (intField o "dependents") 0
    [charge .pit s!"Massachusetts Part B income tax (dependent exemption)"
       (pos (max (intField o "wages") 0 - ex)) id (fun x => x * 500 / 10000)
       (level := .state) (statute := s!"M.G.L. c. 62, § 3(B)(b)(3); {g.year}")]

-- snippet 7c122d79
-- USC-MA-7c122d79 | M.G.L. c. 62, § 6(h)
def r_7c122d79 (g : CanonGlobal) : List Charge :=
  match input g "maEitc" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let credit := max (intField o "federalEitc") 0 * 4000 / 10000
    [charge .pit s!"Massachusetts Part B income tax (MA EITC)"
       (pos (intField o "wages")) id (fun x => max (x * 500 / 10000 - credit) 0)
       (level := .state) (statute := s!"M.G.L. c. 62, § 6(h); {g.year}")]

-- snippet 7dc4cdd6
-- USC-MA-7dc4cdd6 | M.G.L. c. 62, § 4(b)
def r_7dc4cdd6 (g : CanonGlobal) : List Charge :=
  match input g "maPartBIncome" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .pit s!"Massachusetts Part B income tax" (pos (intField o "taxableIncome")) id (fun x => x * 500 / 10000)
       (level := .state) (statute := s!"M.G.L. c. 62, § 4(b); {g.year}")]

-- snippet 9373c073
-- USC-MA-9373c073 | M.G.L. c. 62, § 4(c)
def r_9373c073 (g : CanonGlobal) : List Charge :=
  match input g "maLongTermCapGains" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .pit s!"Massachusetts Part C long-term capital gains tax" (pos (intField o "gains")) id (fun x => x * 500 / 10000)
       (level := .state) (statute := s!"M.G.L. c. 62, § 4(c); {g.year}")]

-- snippet 9b327868
-- USC-MA-9b327868 | M.G.L. c. 62, § 3(B)(b)(1)(B),(2)(B)
def r_9b327868 (g : CanonGlobal) : List Charge :=
  match input g "maSeniorExemption" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let ex := (if intField o "age" >= 65 then 700 else 0) + (if intField o "spouseAge" >= 65 then 700 else 0)
    [charge .pit s!"Massachusetts Part B income tax (age 65 exemption)"
       (pos (max (intField o "wages") 0 - ex)) id (fun x => x * 500 / 10000)
       (level := .state) (statute := s!"M.G.L. c. 62, § 3(B)(b)(1)(B),(2)(B); {g.year}")]

-- snippet a012048f
-- USC-MA-a012048f | M.G.L. c. 62, § 5(a)
def r_a012048f (g : CanonGlobal) : List Charge :=
  match input g "maLimitedIncomeCredit" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let agi := max (intField o "wages") 0
    let deps := max (intField o "dependents") 0
    let ntsBase := if boolField o "marriedJoint" then 16400 else if boolField o "headOfHousehold" then 14400 else 8000
    let nts := ntsBase + 1000 * deps
    let pEx := (if boolField o "marriedJoint" then 8800 else if boolField o "headOfHousehold" then 6800 else 4400) + 1000 * deps
    let regTax := max (agi - pEx) 0 * 500 / 10000
    let licCap := max (agi - nts) 0 * 1000 / 10000
    let finalTax := if agi <= nts then 0 else if agi * 100 <= nts * 175 then min regTax licCap else regTax
    [charge .pit s!"Massachusetts Part B income tax (Limited Income Credit)"
       (pos agi) id (fun _ => finalTax)
       (level := .state) (statute := s!"M.G.L. c. 62, § 5(a); {g.year}")]

-- snippet a2550110
-- USC-MA-a2550110 | M.G.L. c. 62, § 4(a)(1)
def r_a2550110 (g : CanonGlobal) : List Charge :=
  match input g "maShortTermCapGains" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .pit s!"Massachusetts Part A short-term capital gains tax" (pos (intField o "gains")) id (fun x => x * 850 / 10000)
       (level := .state) (statute := s!"M.G.L. c. 62, § 4(a)(1); {g.year}")]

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

-- snippet c3e878f2
-- USC-MA-c3e878f2 | M.G.L. c. 62, § 3(B)(b)(1)
def r_c3e878f2 (g : CanonGlobal) : List Charge :=
  match input g "maSinglePersonalExemption" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .pit s!"Massachusetts Part B income tax (single/MFS exemption)"
       (pos (max (intField o "wages") 0 - 4400)) id (fun x => x * 500 / 10000)
       (level := .state) (statute := s!"M.G.L. c. 62, § 3(B)(b)(1); {g.year}")]

-- snippet d337583d
-- USC-MA-d337583d | M.G.L. c. 62, § 3(B)(a)(15)
def r_d337583d (g : CanonGlobal) : List Charge :=
  match input g "maCommuterDeduction" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let ded := min (max (max (intField o "transitExpenses") 0 - 150) 0) 750
    [charge .pit s!"Massachusetts Part B income tax (commuter deduction)"
       (pos (max (intField o "wages") 0 - ded)) id (fun x => x * 500 / 10000)
       (level := .state) (statute := s!"M.G.L. c. 62, § 3(B)(a)(15); {g.year}")]

-- snippet d6c41b34
-- USC-MA-d6c41b34 | M.G.L. c. 62, § 6(x)
def r_d6c41b34 (g : CanonGlobal) : List Charge :=
  match input g "maChildFamilyCredit" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let credit := 440 * max (intField o "qualifyingDependents") 0
    [charge .pit s!"Massachusetts Part B income tax (Child and Family credit)"
       (pos (intField o "wages")) id (fun x => max (x * 500 / 10000 - credit) 0)
       (level := .state) (statute := s!"M.G.L. c. 62, § 6(x); {g.year}")]

-- snippet dd920a72
-- USC-MA-dd920a72 | M.G.L. c. 62, § 3(B)(a)(11),(19)
def r_dd920a72 (g : CanonGlobal) : List Charge :=
  match input g "maEducationDeduction" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let wages := max (intField o "wages") 0
    let tuitionDed := max (max (intField o "collegeTuition") 0 - wages / 4) 0
    let cap529 := if boolField o "marriedJoint" then 2000 else 1000
    let ded529 := min (max (intField o "ma529Contribution") 0) cap529
    [charge .pit s!"Massachusetts Part B income tax (529 and tuition deduction)"
       (pos (wages - tuitionDed - ded529)) id (fun x => x * 500 / 10000)
       (level := .state) (statute := s!"M.G.L. c. 62, § 3(B)(a)(11),(19); {g.year}")]

-- snippet e18eea18
-- USC-MA-e18eea18 | M.G.L. c. 62, § 3(B)(a)(9)
def r_e18eea18 (g : CanonGlobal) : List Charge :=
  match input g "maRentalDeduction" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let cap := if boolField o "marriedSeparate" then 2000 else 4000
    let ded := min (max (intField o "rentPaid") 0 / 2) cap
    [charge .pit s!"Massachusetts Part B income tax (rental deduction)"
       (pos (max (intField o "wages") 0 - ded)) id (fun x => x * 500 / 10000)
       (level := .state) (statute := s!"M.G.L. c. 62, § 3(B)(a)(9); {g.year}")]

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

-- snippet e5db2cf9
-- USC-MA-e5db2cf9 | M.G.L. c. 62, § 5(a)
def r_e5db2cf9 (g : CanonGlobal) : List Charge :=
  match input g "maNoTaxStatus" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let agi := max (intField o "wages") 0
    let baseThresh := if boolField o "marriedJoint" then 16400 else if boolField o "headOfHousehold" then 14400 else 8000
    let thresh := baseThresh + 1000 * max (intField o "dependents") 0
    [charge .pit s!"Massachusetts Part B income tax (No Tax Status)"
       (pos (if agi <= thresh then 0 else agi)) id (fun x => x * 500 / 10000)
       (level := .state) (statute := s!"M.G.L. c. 62, § 5(a); {g.year}")]

def family : Family :=
  { name := "1200 usb4g rules (stated amounts)",
    covers := [],
    run := fun _ g _ => r_0fa2b7ea g ++ r_105cffe3 g ++ r_15ef8894 g ++ r_18357203 g ++ r_3962361c g ++ r_3b52d921 g ++ r_3dace520 g ++ r_524f24c9 g ++ r_641e5be0 g ++ r_65e831a6 g ++ r_6f86b0de g ++ r_740b50da g ++ r_74bec609 g ++ r_7c122d79 g ++ r_7dc4cdd6 g ++ r_9373c073 g ++ r_9b327868 g ++ r_a012048f g ++ r_a2550110 g ++ r_bc54fdaf g ++ r_c3e878f2 g ++ r_d337583d g ++ r_d6c41b34 g ++ r_dd920a72 g ++ r_e18eea18 g ++ r_e55bfb40 g ++ r_e5db2cf9 g }

def families : List Family := [family]

end UsGlobal.Usb4gTaxes
