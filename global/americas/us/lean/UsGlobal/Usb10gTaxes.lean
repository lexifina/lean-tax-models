import UsGlobal.Pit

/-!
# Shared pool states: rules added by snippet writer slot usb10g (30 Nov 2026)

Rows from uscov/TODO.tsv, written as one small rule each and assembled by
uscov/assemble.py after a compile, a kept build and a case check. Every rule charges only when its input key is
present on the household, the line or the company, so lines without the key are unchanged.
-/
namespace UsGlobal.Usb10gTaxes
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

/-! ## Rules: assembled by uscov/assemble.py; snippets in rowtasks/usb10g/ -/

-- snippet 247b6e14
-- USC-DC-247b6e14 | D.C. Code § 47-903(a)(1), (a-4)
def r_247b6e14 (g : CanonGlobal) : List Charge :=
  match input g "dcDeedTransfer" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let isRes := boolField o "residential"
    [charge .transactions s!"District of Columbia deed transfer tax" (pos (intField o "consideration")) id (fun x => if isRes && x < 400000 then bpOf x 110 else bpOf x 145)
       (level := .state) (statute := s!"D.C. Code § 47-903(a)(1), (a-4); {g.year}")]

-- snippet 36f68967
-- USC-GU-36f68967 | 11 GCA §§ 28103, 28104, 28105
def r_36f68967 (g : CanonGlobal) : List Charge :=
  match input g "guUseTax" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Guam use tax" (pos (intField o "landedValue")) id (fun x => bpOf x 400)
       (level := .state) (statute := s!"11 GCA §§ 28103, 28104, 28105; {g.year}")]

-- snippet 5bd50e40
-- USC-ND-5bd50e40 | N.D.C.C. § 57-39.2-02.1
def r_5bd50e40 (g : CanonGlobal) : List Charge :=
  match input g "ndRetailSales" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let rate := if boolField o "manufacturedHome" then 300 else 500
    [charge .salesTax s!"North Dakota retail sales tax" (pos (intField o "taxableSales")) id (fun x => bpOf x rate)
       (level := .state) (statute := s!"N.D.C.C. § 57-39.2-02.1; {g.year}")]

-- snippet 796a01c0
-- USC-GU-796a01c0 | 11 GCA §§ 26201, 26202(a), 26203.2; Guam P.L. 36-81
def r_796a01c0 (g : CanonGlobal) : List Charge :=
  match input g "guBusinessPrivilege" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let lecsb := boolField o "lecsbEligible"
    [charge .salesTax s!"Guam business privilege tax" (pos (intField o "grossReceipts")) id (fun x => if lecsb then bpOf (min x 500000) 300 + bpOf (max (x - 500000) 0) 500 else bpOf x 500)
       (level := .state) (statute := s!"11 GCA §§ 26201, 26202(a), 26203.2; {g.year}")]

-- snippet 8c44b805
-- USC-VT-8c44b805 | 24 V.S.A. § 138
def r_8c44b805 (g : CanonGlobal) : List Charge :=
  match input g "vtLocalOption" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Vermont municipal local option tax" (pos (intField o "taxableSales")) id (fun x => bpOf x 100)
       (level := .local) (statute := s!"24 V.S.A. § 138; {g.year}")]

-- snippet 8fb4312c
-- USC-ND-8fb4312c | N.D.C.C. § 57-39.5-02
def r_8fb4312c (g : CanonGlobal) : List Charge :=
  match input g "ndFarmMachinery" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"North Dakota farm machinery gross receipts tax" (pos (intField o "grossReceipts")) id (fun x => bpOf x 300)
       (level := .state) (statute := s!"N.D.C.C. § 57-39.5-02; {g.year}")]

-- snippet ab9f54cb
-- USC-VT-ab9f54cb | 32 V.S.A. Ch. 231
def r_ab9f54cb (g : CanonGlobal) : List Charge :=
  match input g "vtPropertyTransfer" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let prim := boolField o "primaryResidence"
    let habNonRent := boolField o "habitableNonRental"
    [charge .transactions s!"Vermont property transfer tax" (pos (intField o "price")) id
       (fun x => if prim then bpOf (min x 200000) 50 + bpOf (max (x - 200000) 0) 147 else if habNonRent then bpOf x 362 else bpOf x 147)
       (level := .state) (statute := s!"32 V.S.A. Ch. 231; {g.year}")]

-- snippet b046da6f
-- USC-GU-b046da6f | 11 GCA §§ 20101, 20103, 20104
def r_b046da6f (g : CanonGlobal) : List Charge :=
  match input g "guDocumentsTax" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .transactions s!"Guam documents tax" (pos (intField o "netConsideration")) id (fun x => ((x + 999) / 1000) * 250 / 100)
       (level := .state) (statute := s!"11 GCA §§ 20101, 20103, 20104; {g.year}")]

-- snippet b86f3d97
-- USC-DC-b86f3d97 | D.C. Code § 47-1807.02(a)(8), (b)
def r_b86f3d97 (g : CanonGlobal) : List Charge :=
  match input g "dcCorpFranchise" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let minTax := if intField o "grossReceipts" > 1000000 then 1000 else 250
    [charge .cit s!"District of Columbia corporation franchise tax" (pos (intField o "taxableIncome")) id (fun x => max (bpOf x 825) minTax)
       (level := .state) (statute := s!"D.C. Code § 47-1807.02(a)(8), (b); {g.year}")]

-- snippet cdc677aa
-- USC-VT-cdc677aa | 32 V.S.A. § 5836
def r_cdc677aa (g : CanonGlobal) : List Charge :=
  match input g "vtBankFranchise" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .cit s!"Vermont bank franchise tax" (pos (intField o "avgMonthlyDeposits")) id (fun x => x * 1152 / 1000000)
       (level := .state) (statute := s!"32 V.S.A. § 5836 (12 x 0.000096/mo); {g.year}")]

-- snippet da97ea48
-- USC-DC-da97ea48 | D.C. Code §§ 47-2002(a), 47-2202(a)
def r_da97ea48 (g : CanonGlobal) : List Charge :=
  match input g "dcSalesUse" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"District of Columbia general sales and use tax" (pos (intField o "amount")) id (fun x => bpOf x 600)
       (level := .state) (statute := s!"D.C. Code §§ 47-2002(a), 47-2202(a); {g.year}")]

-- snippet f53730a3
-- USC-VT-f53730a3 | 32 V.S.A. § 5832
def r_f53730a3 (g : CanonGlobal) : List Charge :=
  match input g "vtCorpIncome" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let gr := intField o "grossReceipts"
    let minTax :=
      if gr < 500000 then 100
      else if gr <= 1000000 then 500
      else if gr <= 5000000 then 2000
      else if gr <= 300000000 then 6000
      else 100000
    [charge .cit s!"Vermont corporate income tax" (pos (intField o "netIncome")) id
       (fun x => max (bpOf (min x 10000) 600 + bpOf (min (max (x - 10000) 0) 15000) 700 + bpOf (max (x - 25000) 0) 850) minTax)
       (level := .state) (statute := s!"32 V.S.A. § 5832; {g.year}")]

-- snippet f8c94f40
-- USC-VT-f8c94f40 | 32 V.S.A. §§ 7402, 7442a(b)
def r_f8c94f40 (g : CanonGlobal) : List Charge :=
  match input g "vtEstate" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .estate s!"Vermont estate tax" (pos (intField o "grossEstate")) id (fun x => bpOf (max (x - 5000000) 0) 1600)
       (level := .state) (statute := s!"32 V.S.A. §§ 7402, 7442a(b); {g.year}")]

-- snippet fd259c27
-- USC-ND-fd259c27 | N.D.C.C. § 57-40.2-02.1
def r_fd259c27 (g : CanonGlobal) : List Charge :=
  match input g "ndUseTax" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let rate := if boolField o "manufacturedHome" then 300 else 500
    [charge .salesTax s!"North Dakota use tax" (pos (intField o "purchasePrice")) id (fun x => bpOf x rate)
       (level := .state) (statute := s!"N.D.C.C. § 57-40.2-02.1; {g.year}")]

def family : Family :=
  { name := "1200 usb10g rules (stated amounts)",
    covers := [],
    run := fun _ g _ => r_247b6e14 g ++ r_36f68967 g ++ r_5bd50e40 g ++ r_796a01c0 g ++ r_8c44b805 g ++ r_8fb4312c g ++ r_ab9f54cb g ++ r_b046da6f g ++ r_b86f3d97 g ++ r_cdc677aa g ++ r_da97ea48 g ++ r_f53730a3 g ++ r_f8c94f40 g ++ r_fd259c27 g }

def families : List Family := [family]

end UsGlobal.Usb10gTaxes
