import UsGlobal.Pit
import UsGlobal.StatePitUsb2c
import UsGlobal.PayrollParams26
import TaxKernel.Keys
import TaxKernel.KeyRead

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

/-! ## Rules: assembled by uscov/assemble.py; snippets in rowtasks/usb10g/ -/

-- snippet 247b6e14
-- USC-DC-247b6e14 | D.C. Code § 47-903(a)(1), (a-4)
def r_247b6e14 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«dcDeedTransfer» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let isRes := TaxKernel.K.«residential».bool o
    [charge .transactions s!"District of Columbia deed transfer tax" (pos (TaxKernel.K.«consideration».int o)) id (fun x => if isRes && x < 400000 then bpOf x 110 else bpOf x 145)
       (level := .state) (statute := s!"D.C. Code § 47-903(a)(1), (a-4); {g.year}")]

-- snippet 36f68967
-- USC-GU-36f68967 | 11 GCA §§ 28103, 28104, 28105
def r_36f68967 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«guUseTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Guam use tax" (pos (TaxKernel.K.«landedValue».int o)) id (fun x => bpOf x 400)
       (level := .state) (statute := s!"11 GCA §§ 28103, 28104, 28105; {g.year}")]

-- snippet 5bd50e40
-- USC-ND-5bd50e40 | N.D.C.C. § 57-39.2-02.1
def r_5bd50e40 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ndRetailSales» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let rate := if TaxKernel.K.«manufacturedHome».bool o then 300 else 500
    [charge .salesTax s!"North Dakota retail sales tax" (pos (TaxKernel.K.«taxableSales».int o)) id (fun x => bpOf x rate)
       (level := .state) (statute := s!"N.D.C.C. § 57-39.2-02.1; {g.year}")]

-- snippet 796a01c0
-- USC-GU-796a01c0 | 11 GCA §§ 26201, 26202(a), 26203.2; Guam P.L. 36-81
def r_796a01c0 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«guBusinessPrivilege» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let lecsb := TaxKernel.K.«lecsbEligible».bool o
    [charge .salesTax s!"Guam business privilege tax" (pos (TaxKernel.K.«grossReceipts».int o)) id (fun x => if lecsb then bpOf (min x 500000) 300 + bpOf (max (x - 500000) 0) 500 else bpOf x 500)
       (level := .state) (statute := s!"11 GCA §§ 26201, 26202(a), 26203.2; {g.year}")]

-- snippet 8c44b805
-- USC-VT-8c44b805 | 24 V.S.A. § 138
def r_8c44b805 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«vtLocalOption» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Vermont municipal local option tax" (pos (TaxKernel.K.«taxableSales».int o)) id (fun x => bpOf x 100)
       (level := .local) (statute := s!"24 V.S.A. § 138; {g.year}")]

-- snippet 8fb4312c
-- USC-ND-8fb4312c | N.D.C.C. § 57-39.5-02
def r_8fb4312c (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ndFarmMachinery» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"North Dakota farm machinery gross receipts tax" (pos (TaxKernel.K.«grossReceipts».int o)) id (fun x => bpOf x 300)
       (level := .state) (statute := s!"N.D.C.C. § 57-39.5-02; {g.year}")]

-- snippet ab9f54cb
-- USC-VT-ab9f54cb | 32 V.S.A. Ch. 231
def r_ab9f54cb (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«vtPropertyTransfer» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let prim := TaxKernel.K.«primaryResidence».bool o
    let habNonRent := TaxKernel.K.«habitableNonRental».bool o
    [charge .transactions s!"Vermont property transfer tax" (pos (TaxKernel.K.«price».int o)) id
       (fun x => if prim then bpOf (min x 200000) 50 + bpOf (max (x - 200000) 0) 147 else if habNonRent then bpOf x 362 else bpOf x 147)
       (level := .state) (statute := s!"32 V.S.A. Ch. 231; {g.year}")]

-- snippet b046da6f
-- USC-GU-b046da6f | 11 GCA §§ 20101, 20103, 20104
def r_b046da6f (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«guDocumentsTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .transactions s!"Guam documents tax" (pos (TaxKernel.K.«netConsideration».int o)) id (fun x => ((x + 999) / 1000) * 250 / 100)
       (level := .state) (statute := s!"11 GCA §§ 20101, 20103, 20104; {g.year}")]

-- snippet b86f3d97
-- USC-DC-b86f3d97 | D.C. Code § 47-1807.02(a)(8), (b)
def r_b86f3d97 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«dcCorpFranchise» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let minTax := if TaxKernel.K.«grossReceipts».int o > 1000000 then 1000 else 250
    [charge .cit s!"District of Columbia corporation franchise tax" (pos (TaxKernel.K.«taxableIncome».int o)) id (fun x => max (bpOf x 825) minTax)
       (level := .state) (statute := s!"D.C. Code § 47-1807.02(a)(8), (b); {g.year}")]

-- snippet cdc677aa
-- USC-VT-cdc677aa | 32 V.S.A. § 5836
def r_cdc677aa (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«vtBankFranchise» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .cit s!"Vermont bank franchise tax" (pos (TaxKernel.K.«avgMonthlyDeposits».int o)) id (fun x => x * 1152 / 1000000)
       (level := .state) (statute := s!"32 V.S.A. § 5836 (12 x 0.000096/mo); {g.year}")]

-- snippet da97ea48
-- USC-DC-da97ea48 | D.C. Code §§ 47-2002(a), 47-2202(a)
def r_da97ea48 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«dcSalesUse» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"District of Columbia general sales and use tax" (pos (TaxKernel.K.«amount».int o)) id (fun x => bpOf x 600)
       (level := .state) (statute := s!"D.C. Code §§ 47-2002(a), 47-2202(a); {g.year}")]

-- snippet f53730a3
-- USC-VT-f53730a3 | 32 V.S.A. § 5832
def r_f53730a3 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«vtCorpIncome» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let gr := TaxKernel.K.«grossReceipts».int o
    let minTax :=
      -- 32 V.S.A. § 5832(2)(C) (current text): gross receipts "$0.00–$500,000.00" -> $100 (A9 law fix 2026-12-11:
      -- was < 500000, so receipts of exactly $500,000 paid the $500 minimum of (D))
      if gr <= 500000 then 100
      else if gr <= 1000000 then 500
      else if gr <= 5000000 then 2000
      else if gr <= 300000000 then 6000
      else 100000
    [charge .cit s!"Vermont corporate income tax" (pos (TaxKernel.K.«netIncome».int o)) id
       (fun x => max (bpOf (min x 10000) 600 + bpOf (min (max (x - 10000) 0) 15000) 700 + bpOf (max (x - 25000) 0) 850) minTax)
       (level := .state) (statute := s!"32 V.S.A. § 5832; {g.year}")]

-- snippet f8c94f40
-- USC-VT-f8c94f40 | 32 V.S.A. §§ 7402, 7442a(b)
def r_f8c94f40 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«vtEstate» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .estate s!"Vermont estate tax" (pos (TaxKernel.K.«grossEstate».int o)) id (fun x => bpOf (max (x - 5000000) 0) 1600)
       (level := .state) (statute := s!"32 V.S.A. §§ 7402, 7442a(b); {g.year}")]

-- snippet fd259c27
-- USC-ND-fd259c27 | N.D.C.C. § 57-40.2-02.1
def r_fd259c27 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ndUseTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let rate := if TaxKernel.K.«manufacturedHome».bool o then 300 else 500
    [charge .salesTax s!"North Dakota use tax" (pos (TaxKernel.K.«purchasePrice».int o)) id (fun x => bpOf x rate)
       (level := .state) (statute := s!"N.D.C.C. § 57-40.2-02.1; {g.year}")]

-- r_247b6e14 r_36f68967 r_5bd50e40 r_796a01c0 r_8fb4312c r_ab9f54cb r_b046da6f r_b86f3d97 r_cdc677aa r_f53730a3 r_f8c94f40 r_fd259c27 also called from another slot file with the same input key (charged twice); dropped here, kept there; restored again by for: r_cdc677aa r_f8c94f40 (this copy is the one that reads the case keys)
def family : Family :=
  { name := "1200 usb10g rules (stated amounts)",
    covers := [],
    run := fun _ g _ => r_8c44b805 g ++ r_da97ea48 g ++ r_cdc677aa g ++ r_f8c94f40 g }


/-! ## Alabama 2026 Ad Valorem Property Tax (Ala. Code §§ 40-7-2.2, 40-8-1, 40-8-3, 40-9-19 to 40-9-21)

Sources verified 2026-12-04:
- ALDOR Property Tax Assessment (Ala. Code § 40-8-1(a)): https://www.revenue.alabama.gov/property-tax/property-tax-assessment/
- ALDOR Homestead Exemptions (Ala. Code §§ 40-9-19 to 40-9-21): https://www.revenue.alabama.gov/property-tax/homestead-exemptions/
- Act 2024-344 / HB73 (Ala. Code § 40-7-2.2) & Ala. Admin. Code r. 810-4-1-.28:
  https://alison.legislature.state.al.us/files/pdf/SearchableInstruments/2024RS/HB73-enr.pdf
- ALDOR Official Oct 2026 County Millage Rates (6.5 state mills + all 67 counties):
  https://www.revenue.alabama.gov/wp-content/uploads/2026/11/MILLS26-Formatted-11-19-2026.pdf
- ALDOR Vehicle Valuation: https://www.revenue.alabama.gov/property-tax/vehicle-valuation/
-/

private def alStr (j : Json) (k : String) : String :=
  match j.getObjVal? k with
  | .ok (.str s) => s
  | _ => ""

/-- ALDOR Oct 2026 unincorporated/general county & county-school millage rates in tenths of a mill (all 67 counties). -/
private def alCountyMillage26 (county : String) : Option (Int × Int) :=
  match county.toLower with
  | "autauga" => some (105, 100)
  | "baldwin" => some (115, 100)
  | "barbour" => some (90, 140)
  | "bibb" => some (95, 100)
  | "blount" => some (160, 100)
  | "bullock" => some (185, 215)
  | "butler" => some (115, 120)
  | "calhoun" => some (125, 200)
  | "chambers" => some (223, 137)
  | "cherokee" => some (135, 220)
  | "chilton" => some (225, 100)
  | "choctaw" => some (110, 100)
  | "clarke" => some (110, 155)
  | "clay" => some (110, 135)
  | "cleburne" => some (135, 170)
  | "coffee" => some (105, 170)
  | "colbert" => some (85, 150)
  | "conecuh" => some (180, 100)
  | "coosa" => some (75, 120)
  | "covington" => some (105, 100)
  | "crenshaw" => some (215, 100)
  | "cullman" => some (95, 100)
  | "dale" => some (140, 100)
  | "dallas" => some (160, 115)
  | "dekalb" => some (145, 145)
  | "elmore" => some (85, 100)
  | "escambia" => some (155, 170)
  | "etowah" => some (145, 150)
  | "fayette" => some (145, 100)
  | "franklin" => some (165, 100)
  | "geneva" => some (146, 110)
  | "greene" => some (270, 110)
  | "hale" => some (165, 100)
  | "henry" => some (185, 120)
  | "houston" => some (145, 100)
  | "jackson" => some (135, 100)
  | "jefferson" => some (135, 301)
  | "lamar" => some (150, 100)
  | "lauderdale" => some (105, 180)
  | "lawrence" => some (135, 100)
  | "lee" => some (135, 80)
  | "limestone" => some (135, 100)
  | "lowndes" => some (235, 150)
  | "macon" => some (125, 320)
  | "madison" => some (140, 160)
  | "marengo" => some (180, 100)
  | "marion" => some (105, 100)
  | "marshall" => some (135, 175)
  | "mobile" => some (205, 295)
  | "monroe" => some (145, 100)
  | "montgomery" => some (125, 220)
  | "morgan" => some (138, 171)
  | "perry" => some (255, 150)
  | "pickens" => some (164, 100)
  | "pike" => some (128, 107)
  | "randolph" => some (135, 120)
  | "russell" => some (120, 175)
  | "shelby" => some (75, 300)
  | "st clair" | "st. clair" | "saint clair" => some (110, 135)
  | "sumter" => some (170, 138)
  | "talladega" => some (95, 130)
  | "tallapoosa" => some (85, 150)
  | "tuscaloosa" => some (105, 100)
  | "walker" => some (90, 100)
  | "washington" => some (115, 120)
  | "wilcox" => some (195, 100)
  | "winston" => some (95, 120)
  | _ => none

private def alNormClass (o : Json) : String :=
  match (alStr o "propertyClass").toUpper with
  | "I" | "1" | "CLASS I" => "I"
  | "II" | "2" | "CLASS II" => "II"
  | "III" | "3" | "CLASS III" => "III"
  | "IV" | "4" | "CLASS IV" => "IV"
  | _ =>
    if TaxKernel.K.«vehicleValue».has o then "IV"
    else if TaxKernel.K.«ownerOccupied».bool o || TaxKernel.K.«homestead».bool o then "III"
    else "II"

private def alClassRatioBp (cls : String) : Int :=
  match cls with
  | "I" => 3000
  | "II" => 2000
  | "III" => 1000
  | "IV" => 1500
  | _ => 2000

private def alHasPropKey (o : Json) : Bool :=
  TaxKernel.K.«propertyClass».has o || TaxKernel.K.«marketValue».has o || TaxKernel.K.«appraisedValue».has o ||
  TaxKernel.K.«vehicleValue».has o || TaxKernel.K.«assessedValue».has o || TaxKernel.K.«priorAssessedValue».has o ||
  TaxKernel.K.«homestead».has o

/-- Compute Alabama 2026 state and local ad valorem property tax (Ala. Code §§ 40-7-2.2, 40-8-1, 40-8-3, 40-9-19 to 40-9-21). -/
def alPropertyCalc26 (o : Json) (adultMaxAge : Int) : Int × Int × Int × Int × String × String :=
  let cls := alNormClass o
  let ratioBp := alClassRatioBp cls
  let mv :=
    if TaxKernel.K.«vehicleValue».has o then pos (TaxKernel.K.«vehicleValue».int o)
    else if TaxKernel.K.«marketValue».has o then pos (TaxKernel.K.«marketValue».int o)
    else pos (TaxKernel.K.«appraisedValue».int o)
  let trueAssessed :=
    if TaxKernel.K.«assessedValue».has o then pos (TaxKernel.K.«assessedValue».int o)
    else divR .halfUp (mv * ratioBp) 10000
  -- 7% annual cap on assessed value increase for Class II and Class III (Ala. Code § 40-7-2.2; Act 2024-344 / HB73; r. 810-4-1-.28)
  let prior := pos (TaxKernel.K.«priorAssessedValue».int o)
  let capExcluded :=
    TaxKernel.K.«neverAssessed».bool o || TaxKernel.K.«newImprovement».bool o ||
    TaxKernel.K.«classChange».bool o || TaxKernel.K.«taxIncrementDistrict».bool o ||
    (TaxKernel.K.«ownershipChange».bool o && !(TaxKernel.K.«familyTransfer».bool o || TaxKernel.K.«foreclosureRedemption».bool o))
  let capApplies := (cls == "II" || cls == "III") && TaxKernel.K.«priorAssessedValue».has o && prior > 0 && !capExcluded
  let capLimit := ((prior * 107) / 2000) * 20
  let cappedAssessed := if capApplies then min trueAssessed capLimit else trueAssessed
  -- Homestead exemptions (Ala. Code §§ 40-9-19 to 40-9-21; Class III primary residence up to 160 acres)
  let isHomestead := TaxKernel.K.«homestead».bool o
  let acresOk := !TaxKernel.K.«acres».has o || TaxKernel.K.«acres».int o <= 160
  let homesteadEligible := isHomestead && cls == "III" && acresOk
  let age := if TaxKernel.K.«age».has o then TaxKernel.K.«age».int o else adultMaxAge
  let ht := (alStr o "homesteadType").toUpper
  let isDisabled := TaxKernel.K.«disabled».bool o || TaxKernel.K.«permanentlyDisabled».bool o
  let isBlind := TaxKernel.K.«blind».bool o
  let (stTaxable, coTaxable, schTaxable, muTaxable, hCode) :=
    if !homesteadEligible then
      (cappedAssessed, cappedAssessed, cappedAssessed, cappedAssessed, "none")
    else if ht == "H-3" || isDisabled || (age >= 65 && TaxKernel.K.«fedTaxableIncome».has o && TaxKernel.K.«fedTaxableIncome».int o <= 12000) then
      (0, 0, 0, 0, "H-3")
    else if ht == "BLIND" || isBlind then
      (0, pos (cappedAssessed - 5000), pos (cappedAssessed - 5000), cappedAssessed, "blind")
    else if ht == "H-2" || (age >= 65 && TaxKernel.K.«alAgi».has o && TaxKernel.K.«alAgi».int o < 12000) then
      (0, pos (cappedAssessed - 5000), pos (cappedAssessed - 5000), cappedAssessed, "H-2")
    else if ht == "H-4" || age >= 65 then
      (0, pos (cappedAssessed - 2000), cappedAssessed, cappedAssessed, "H-4")
    else
      let coEx := if TaxKernel.K.«localHomesteadExemption».has o then min 4000 (pos (TaxKernel.K.«localHomesteadExemption».int o)) else 2000
      (pos (cappedAssessed - 4000), pos (cappedAssessed - coEx), cappedAssessed, cappedAssessed, "H-1")
  -- State levy: 6.5 mills (3.0 school + 1.0 soldier + 2.5 general fund, Ala. Code § 40-8-3)
  let stateTax := divR .halfUp (stTaxable * 65) 10000
  -- County, school and municipal millage (ALDOR Oct 2026 County Millage Rates; tenths of a mill)
  let countyName := alStr o "county"
  let (baseCo10, baseSch10) :=
    match alCountyMillage26 countyName with
    | some p => p
    | none => (0, 0)
  let co10 := if TaxKernel.K.«countyMills10».has o then pos (TaxKernel.K.«countyMills10».int o) else baseCo10
  let sch10 := if TaxKernel.K.«schoolMills10».has o then pos (TaxKernel.K.«schoolMills10».int o) else baseSch10
  let mu10 := if TaxKernel.K.«municipalMills10».has o then pos (TaxKernel.K.«municipalMills10».int o) else 0
  let hasLocal := co10 + sch10 + mu10 > 0
  let localTax := if hasLocal then divR .halfUp (coTaxable * co10 + schTaxable * sch10 + muTaxable * mu10) 10000 else 0
  let grossBase := if TaxKernel.K.«assessedValue».has o then trueAssessed else mv
  (grossBase, cappedAssessed, stateTax, if hasLocal then localTax else -1, cls, hCode)

def r_al_property26 (g : CanonGlobal) : List Charge :=
  if g.year != 2026 then [] else
  let st :=
    let s1 := (alStr g.household.raw "usState").toUpper
    if s1 != "" then s1
    else let s2 := (alStr g.raw "usState").toUpper
    if s2 != "" then s2
    else (alStr g.household.raw "state").toUpper
  let optObj : Option Json :=
    match input g TaxKernel.K.«alProperty» with
    | some o => some o
    | none =>
      if st == "AL" && alHasPropKey g.household.raw then some g.household.raw
      else if st == "AL" && alHasPropKey g.raw then some g.raw
      else none
  match optObj with
  | none => []
  | some o =>
    let maxAge := g.household.adults.foldl (fun acc a => max acc a.age) 0
    let (grossBase, cappedAssessed, stateTax, localTaxOrNeg, cls, hCode) := alPropertyCalc26 o maxAge
    let stNote := s!"Ala. Code §§ 40-8-1(a) (Class {cls}), 40-8-3 (6.5 state mills), 40-7-2.2 (7% cap), 40-9-19 to 40-9-21 (homestead {hCode}); Oct 1, 2026 lien date"
    let stCharge :=
      charge .propertyRecurrent "Alabama state ad valorem property tax" grossBase
        (fun _ => cappedAssessed) (fun _ => stateTax) (level := .state) (statute := stNote)
    if localTaxOrNeg >= 0 then
      let countyName := alStr o "county"
      let locNote := s!"Ala. Code §§ 40-8-1, 40-8-3, 40-9-19 to 40-9-21; ALDOR Oct 2026 County Millage Rates ({countyName}); Class {cls}, homestead {hCode}"
      let locCharge :=
        charge .propertyRecurrent "Alabama local ad valorem property tax" grossBase
          (fun _ => cappedAssessed) (fun _ => localTaxOrNeg) (level := .local) (statute := locNote)
      [stCharge, locCharge]
    else
      [stCharge]

-- Unit guards for all 6 AL 2026 property tax rules
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (let (_, _, st, loc, _, _) := alPropertyCalc26 (Json.mkObj [("propertyClass", "II"), ("marketValue", 300000)]) 45; st == 390 && loc == -1)
#guard (let (_, _, st, loc, _, _) := alPropertyCalc26 (Json.mkObj [("propertyClass", "III"), ("ownerOccupied", true), ("marketValue", 250000)]) 45; st == 163 && loc == -1)
#guard (let (_, _, st, loc, _, _) := alPropertyCalc26 (Json.mkObj [("propertyClass", "IV"), ("vehicleValue", 25000)]) 45; st == 24 && loc == -1)
#guard (let (_, _, st, loc, _, _) := alPropertyCalc26 (Json.mkObj [("propertyClass", "III"), ("homestead", true), ("acres", 2), ("marketValue", 250000), ("county", "Jefferson")]) 45; st == 137 && loc == 1063)
#guard (let (_, _, st, loc, _, _) := alPropertyCalc26 (Json.mkObj [("propertyClass", "III"), ("homestead", true), ("acres", 2), ("marketValue", 250000), ("county", "Jefferson"), ("disabled", true)]) 45; st == 0 && loc == 0)
#guard (let (_, _, st, loc, _, _) := alPropertyCalc26 (Json.mkObj [("propertyClass", "III"), ("priorAssessedValue", 20000), ("marketValue", 250000)]) 45; st == 139 && loc == -1)
#guard (let (_, _, st, loc, _, _) := alPropertyCalc26 (Json.mkObj [("county", "Jefferson"), ("propertyClass", "III"), ("assessedValue", 25000)]) 45; st == 163 && loc == 1090)

def alPropertyF : Family :=
  { name := "Alabama 2026 ad valorem property tax",
    covers := [],
    run := fun _ g _ => r_al_property26 g }

/-!
# Vermont personal income tax, fiduciary income tax, and business entity tax (2025-2026)

Implemented from official Vermont Department of Taxes publications and Title 32 V.S.A.:
- 32 V.S.A. §§ 5811(21), 5822, 5822(a)(6): Form IN-111 Instructions (2025), 2025 Vermont Tax Rate Schedules,
  2026 Vermont Income Tax Withholding Tables & Instructions (GB-1210, Rev. 12/25), 2026 Form IN-114 Instructions.
- 32 V.S.A. § 5830e: Military retirement/survivor exemption & Social Security exemption (2025 Schedule IN-112).
- 32 V.S.A. § 5828b: Refundable Vermont EITC (38% of federal EITC with qualifying children; 100% without).
- 32 V.S.A. § 5830f: Refundable Vermont Child Tax Credit ($1,000/child age <=6, reduced $20 per $1,000 AGI over $125,000).
- 32 V.S.A. § 5828c: Refundable Vermont Child and Dependent Care Credit (72% of federal Form 2441 Line 11).
- 32 V.S.A. § 5811(21)(B)(ii): Capital gains exclusion (Form IN-153: greater of $5,000 or 40% eligible, capped at min(40% fed TI, $350,000)).
- 32 V.S.A. § 5825: Credit for income tax paid to another state or Canadian province (Schedule IN-117).
- 32 V.S.A. § 5822(d)(1): Nonrefundable Credit for Elderly or Permanently and Totally Disabled (24% of federal Schedule R, Schedule IN-119).
- 32 V.S.A. § 5811(21)(C)(iv): Medical expense deduction (excess over 7.5% fed AGI minus VT std ded + exemptions, Schedule IN-112).
- 32 V.S.A. §§ 5822(d)(3), 5825a: Nonrefundable Charitable Contribution Credit (5% up to $20,000) & VT529 VHEIP Credit (10% up to $2,500/beneficiary, $5,000 MFJ).
- 32 V.S.A. § 6066a: Refundable Renter Credit Claim (Form RCC-146; 2025 official 14-county limits and Table 1 credits, carried to 2026).
- 32 V.S.A. §§ 5822(a)(5), 5823: Fiduciary income tax (Form FIT-161, 2025 brackets carried provisionally to 2026).
- 32 V.S.A. Ch. 151, §§ 5914, 5920: Business Entity Tax (Form BI-471: $250 minimum; 7.6% composite tax when >50 nonresident owners or elected; no elective PTET).
-/

private structure VtFed where
  agi : Int
  ti : Int
  eitc : Int
  regular : Int
  itemized : Int
  std : Int
  deriving Inhabited

private def vtFed? (g : CanonGlobal) (raw : Json) : Option VtFed :=
  let a := routedAdd g
  if g.year == 2026 then
    match Compare26.parseCanon raw with
    | .error _ => none
    | .ok c =>
      let c := { c with
        interest := c.interest + a.interest
        dividends := c.dividends + a.dividends
        capitalGains := c.capitalGains + a.capitalGains
        rentalIncome := c.rentalIncome + a.rentalIncome }
      let r := Compare26.Us.compute c
      some { agi := r.agi, ti := r.ti, eitc := r.eitc, regular := r.regular, itemized := r.itemized, std := r.std }
  else if g.year == 2025 then
    match Compare.parseCanon raw with
    | .error _ => none
    | .ok c =>
      let c := { c with
        interest := c.interest + a.interest
        dividends := c.dividends + a.dividends
        capitalGains := c.capitalGains + a.capitalGains
        rentalIncome := c.rentalIncome + a.rentalIncome }
      let r := Compare.Us.compute c
      some { agi := r.agi, ti := r.ti, eitc := r.eitc, regular := r.regular, itemized := r.itemized, std := r.std }
  else none

private def vtStateCode (g : CanonGlobal) : String :=
  let s1 := (TaxKernel.K.«usState».str g.household.raw).trimAscii.toString.toUpper
  if s1 != "" then s1
  else
    let s2 := (TaxKernel.K.«usState».str g.raw).trimAscii.toString.toUpper
    if s2 != "" then s2
    else (TaxKernel.K.«usState».str (g.raw.getObjValD TaxKernel.K.«company».name)).trimAscii.toString.toUpper

private def vtEntityType (g : CanonGlobal) : String :=
  let c := g.raw.getObjValD TaxKernel.K.«company».name
  let e1 := (TaxKernel.K.«entityType».str c).trimAscii.toString.toLower
  if e1 != "" then e1
  else
    let e2 := (TaxKernel.K.«entityType».str g.household.raw).trimAscii.toString.toLower
    if e2 != "" then e2
    else (TaxKernel.K.«entityType».str g.raw).trimAscii.toString.toLower

private def vtBracketTax (ti t1 t2 t3 : Int) : Int :=
  let x := pos ti
  let b1 := min x t1
  let b2 := min (pos (x - t1)) (t2 - t1)
  let b3 := min (pos (x - t2)) (t3 - t2)
  let b4 := pos (x - t3)
  divR .halfUp (b1 * 335 + b2 * 660 + b3 * 760 + b4 * 875) 10000

private def vtPitBrackets (yr : Nat) (isMfj isMfs isHoh : Bool) : Int × Int × Int :=
  if yr == 2026 then
    if isMfj then (84700, 204750, 312050)
    else if isMfs then (42350, 102375, 156025)
    else if isHoh then (68000, 175500, 284150)
    else (50750, 122850, 256300)
  else
    if isMfj then (82500, 199450, 304000)
    else if isMfs then (41250, 99725, 152000)
    else if isHoh then (66200, 171000, 276850)
    else (49400, 119700, 249700)

private def vtStdDed (yr : Nat) (isMfj isMfs isHoh : Bool) (n65Blind : Int) : Int :=
  let base :=
    if yr == 2026 then
      if isMfj then 15700 else if isMfs then 7850 else if isHoh then 11775 else 7850
    else
      if isMfj then 15300 else if isMfs then 7650 else if isHoh then 11450 else 7650
  let add := if yr == 2026 then 1300 else 1250
  base + n65Blind * add

private def vtPersEx (yr : Nat) (nExempt : Int) : Int :=
  let per := if yr == 2026 then 5400 else 5300
  nExempt * per

private def vtCtcPerChild (fedAgi : Int) : Int :=
  if fedAgi <= 125000 then 1000
  else if fedAgi > 174000 then 0
  else
    let steps := (fedAgi - 125001) / 1000 + 1
    pos (1000 - 20 * steps)

private def vtRenterCountyLimits (county : String) (famIdx : Nat) (bedIdx : Nat) : Int × Int × Int :=
  let c := county.trimAscii.toString.toLower
  let fullArr : Array Int :=
    if c == "addison" then #[24400, 27900, 31400, 34850, 37650, 43150, 48650, 54150]
    else if c == "bennington" then #[22900, 26150, 29400, 32650, 37650, 43150, 48650, 54150]
    else if c == "franklin" || c == "grand isle" then #[22790, 26030, 29280, 33130, 38020, 43320, 48650, 54150]
    else if c == "washington" then #[23200, 26500, 29800, 33100, 37650, 43150, 48650, 54150]
    else if c == "windsor" then #[23050, 26350, 29650, 32900, 37650, 43150, 48650, 54150]
    else if c == "caledonia" || c == "essex" || c == "lamoille" || c == "orange" || c == "orleans" || c == "rutland" || c == "windham" then
      #[21800, 24900, 28000, 32150, 37650, 43150, 48650, 54150]
    else #[27300, 31200, 35100, 38950, 42100, 45200, 48650, 54150] -- Chittenden default
  let partArr : Array Int :=
    if c == "addison" then #[52850, 60390, 67930, 75470, 81510, 87560, 93600, 99650]
    else if c == "bennington" then #[49530, 56620, 63700, 70790, 76440, 82100, 87820, 93470]
    else if c == "franklin" || c == "grand isle" then #[49340, 56390, 63410, 70460, 76100, 81740, 87390, 93030]
    else if c == "washington" then #[50250, 57460, 64610, 71760, 77550, 83270, 88880, 94770]
    else if c == "windsor" then #[49920, 57070, 64220, 71310, 77030, 82750, 88470, 94190]
    else if c == "caledonia" || c == "essex" || c == "lamoille" || c == "orange" || c == "orleans" || c == "rutland" || c == "windham" then
      #[47190, 53950, 60650, 67410, 72800, 78200, 83590, 88990]
    else #[59090, 67540, 75990, 84370, 91130, 97890, 104650, 111410] -- Chittenden default
  let maxArr : Array Int :=
    if c == "addison" then #[1324, 1692, 2112, 2394]
    else if c == "bennington" then #[1283, 1470, 2051, 2383]
    else if c == "caledonia" then #[1091, 1310, 1765, 1873]
    else if c == "essex" then #[1025, 1135, 1591, 1621]
    else if c == "franklin" || c == "grand isle" then #[1269, 1558, 2025, 2195]
    else if c == "lamoille" then #[1169, 1534, 2064, 2071]
    else if c == "orange" then #[1241, 1511, 1976, 2072]
    else if c == "orleans" then #[1146, 1319, 1717, 1894]
    else if c == "rutland" then #[1198, 1508, 1861, 2330]
    else if c == "washington" then #[1298, 1703, 2116, 2372]
    else if c == "windham" then #[1334, 1625, 2022, 2154]
    else if c == "windsor" then #[1352, 1561, 2030, 2088]
    else #[1771, 2323, 2500, 2500] -- Chittenden default
  let fi := min famIdx 7
  let bi := min bedIdx 3
  (fullArr.getD fi 27300, partArr.getD fi 59090, maxArr.getD bi 1771)

private def r_vtFiduciary (g : CanonGlobal) : List Charge :=
  if vtStateCode g != "VT" || !yearOk g then [] else
  let h := g.household.raw
  let c := g.raw.getObjValD TaxKernel.K.«company».name
  let et := vtEntityType g
  let isFid := et == "trust" || et == "estate" ||
    TaxKernel.K.«trustIncome».hasEntry h ||
    TaxKernel.K.«trustIncome».hasEntry g.raw ||
    TaxKernel.K.«trustIncome».hasEntry c
  if !isFid then [] else
  let ti := pos (max (TaxKernel.K.«trustIncome».int h)
    (max (TaxKernel.K.«trustIncome».int g.raw)
      (max (TaxKernel.K.«trustIncome».int c)
        (max (TaxKernel.K.«netIncome».int c) (TaxKernel.K.«taxableIncome».int h)))))
  let bTax := vtBracketTax ti 3300 7750 11900
  let fagi := let v := max (TaxKernel.K.«fedAgi».int h) (TaxKernel.K.«fedAgi».int c); if v > 0 then v else ti
  let fidTax := if fagi > 150000 then max bTax (divR .halfUp (fagi * 300) 10000) else bTax
  [charge .pit "Vermont fiduciary income tax" ti (fun _ => ti) (fun _ => fidTax)
    (level := .state) (statute := s!"32 V.S.A. §§ 5822(a)(5), 5823; Form FIT-161 ({g.year})")]

private def r_vtBusinessEntity (g : CanonGlobal) : List Charge :=
  if vtStateCode g != "VT" || !yearOk g then [] else
  let h := g.household.raw
  let c := g.raw.getObjValD TaxKernel.K.«company».name
  let et := vtEntityType g
  let isPte := et == "s_corp" || et == "partnership" || et == "llc"
  if !isPte then [] else
  let netInc := pos (max (TaxKernel.K.«netIncome».int c) (max (TaxKernel.K.«netIncome».int h) (TaxKernel.K.«netIncome».int g.raw)))
  let nonresOwners := max (TaxKernel.K.«nonresidentOwners».int c) (max (TaxKernel.K.«nonresidentOwners».int h) (TaxKernel.K.«nonresidentOwners».int g.raw))
  let compRet := TaxKernel.K.«compositeReturn».bool c || TaxKernel.K.«compositeReturn».bool h || TaxKernel.K.«compositeReturn».bool g.raw
  let nonresInc :=
    let v := max (TaxKernel.K.«nonresidentIncome».int c) (max (TaxKernel.K.«nonresidentIncome».int h) (TaxKernel.K.«nonresidentIncome».int g.raw))
    if v > 0 then v else netInc
  let biTax := if nonresOwners > 50 || compRet then max 250 (divR .halfUp (nonresInc * 760) 10000) else 250
  [charge .cit "Vermont business entity tax" netInc (fun _ => netInc) (fun _ => biTax)
    (level := .state) (statute := s!"32 V.S.A. Ch. 151, §§ 5914, 5920; Form BI-471 ({g.year})")]

private def r_vtPit (g : CanonGlobal) : List Charge :=
  if g.entity != .household || vtStateCode g != "VT" || !yearOk g then [] else
  let h := g.household.raw
  let et := vtEntityType g
  if et == "trust" || et == "estate" || et == "s_corp" || et == "partnership" || et == "llc" ||
     TaxKernel.K.«trustIncome».hasEntry h || TaxKernel.K.«trustIncome».hasEntry g.raw then [] else
  match vtFed? g g.raw with
  | none => []
  | some f =>
    let adults := g.household.adults
    let married := g.household.married
    let fs := (TaxKernel.K.«filingStatus».str h).trimAscii.toString.toLower
    let isMfs := fs == "mfs" || fs == "marriedfilingseparately" || fs == "married_filing_separately" || TaxKernel.K.«filingSeparately».bool h
    let isMfj := !isMfs && (married || fs == "mfj" || fs == "marriedfilingjointly" || fs == "married_filing_jointly")
    let nDeps : Int := max g.household.children.length (pos (TaxKernel.K.«dependents».int h))
    let isHoh := !isMfs && !isMfj && (fs == "hoh" || fs == "headofhousehold" || fs == "head_of_household" || nDeps > 0)
    let nFilers : Int := if isMfj then 2 else 1
    let filers := if isMfj then adults.take 2 else adults.take 1
    let n65Blind : Int :=
      (List.range filers.length).foldl (fun acc i =>
        let age65 := match filers[i]? with | some a => if a.age >= 65 then 1 else 0 | none => 0
        let blind := if UsGlobal.StatePitB3.adultBool h i "blind" then 1 else 0
        acc + age65 + blind) 0
    let fedAgi := f.agi
    let nonVtMuni := pos (TaxKernel.K.«nonVtMuniInterest».int h) + pos (TaxKernel.K.«municipalBondInterestOutOfState».int h)
    let usBond := min (pos (TaxKernel.K.«usBondInterest».int h) + pos (TaxKernel.K.«usTreasuryInterest».int h)) (pos fedAgi)
    -- Taxable Social Security (federal Form 1040 Line 6b)
    let ssTaxable :=
      match vtFed? g (UsGlobal.StatePitB2.zeroKeys ["socialSecurity"] g.raw) with
      | some fNoSs => pos (fedAgi - fNoSs.agi)
      | none => 0
    -- Military retirement/survivor exemption (32 V.S.A. § 5830e)
    let milFromFlag : Int :=
      (List.range filers.length).foldl (fun acc i =>
        let isMil := TaxKernel.K.«military».bool h || UsGlobal.StatePitB3.adultBool h i "military"
        match filers[i]? with
        | some a => acc + (if isMil then pos a.pension else 0)
        | none => acc) 0
    let milInc := min (pos fedAgi)
      (UsGlobal.StatePitB.hhAdultSum h "militaryRetirement" +
       UsGlobal.StatePitB.hhAdultSum h "militaryPension" + milFromFlag)
    let milEx :=
      if fedAgi <= 125000 then milInc
      else if fedAgi < 175000 then divR .halfUp (milInc * (175000 - fedAgi)) 50000
      else 0
    -- Social Security exemption (32 V.S.A. § 5830e; mutually exclusive with military exemption)
    let ssLim := if isMfj then 70000 else 55000
    let ssEx :=
      if fedAgi <= ssLim then ssTaxable
      else if fedAgi < ssLim + 10000 then divR .halfUp (ssTaxable * (ssLim + 10000 - fedAgi)) 10000
      else 0
    let milOrSsEx := max milEx ssEx
    -- Capital gains exclusion (32 V.S.A. § 5811(21)(B)(ii); Form IN-153)
    let ltcg := max (pos (g.household.capitalGains + (routedAdd g).capitalGains))
                    (pos (TaxKernel.K.«longTermCapitalGains».int h))
    let flatEx := min 5000 ltcg
    let eligCg :=
      if TaxKernel.K.«vtEligibleCapitalGains».hasEntry h then min (pos (TaxKernel.K.«vtEligibleCapitalGains».int h)) ltcg
      else if TaxKernel.K.«vtCapGainPctEligible».bool h then ltcg
      else 0
    let pctEx := divR .halfUp (eligCg * 40) 100
    let capGainCap := min (divR .halfUp (pos f.ti * 40) 100) 350000
    let capGainEx := min (max flatEx pctEx) capGainCap
    -- VT Standard Deduction & Personal Exemptions (32 V.S.A. §§ 5811(21), 5822)
    let stdDed := vtStdDed g.year isMfj isMfs isHoh n65Blind
    let persEx := vtPersEx g.year (nFilers + nDeps)
    -- Medical Expense Deduction (32 V.S.A. § 5811(21)(C)(iv); Schedule IN-112)
    let medExp := UsGlobal.StatePitB.hhAdultSum h "medicalExpenses"
    let medFloor := divR .halfUp (pos fedAgi * 750) 10000
    let medDed := pos (pos (medExp - medFloor) - (stdDed + persEx))
    -- VT AGI & VT Taxable Income
    let vtAgi := pos (fedAgi + nonVtMuni - usBond - milOrSsEx - capGainEx - medDed)
    let vtTaxable := pos (vtAgi - stdDed - persEx)
    let (t1, t2, t3) := vtPitBrackets g.year isMfj isMfs isHoh
    let bTax := vtBracketTax vtTaxable t1 t2 t3
    -- 3% Minimum Tax when federal AGI > $150,000 (32 V.S.A. § 5822(a)(6))
    let vtTax :=
      if fedAgi > 150000 then max bTax (divR .halfUp (pos (fedAgi - usBond) * 300) 10000)
      else bTax
    -- Nonrefundable credits (Form IN-111 / Schedule IN-119 / Schedule IN-117)
    let charit := max (pos g.household.charitable) (pos (TaxKernel.K.«charitableContributions».int h))
    let charitCredit := divR .halfUp (min 20000 charit * 5) 100
    -- Elderly or Permanently & Totally Disabled Credit (32 V.S.A. § 5822(d)(1); 24% of IRC § 22 Schedule R)
    let qualEld :=
      (List.range filers.length).foldl (fun acc i =>
        let okAge := match filers[i]? with | some a => a.age >= 65 | none => false
        let okDis := UsGlobal.StatePitB3.adultBool h i "permanentlyDisabled"
        acc + (if okAge || okDis then 1 else 0)) 0
    let fedEld :=
      if TaxKernel.K.«fedElderlyCredit».hasEntry h then pos (TaxKernel.K.«fedElderlyCredit».int h)
      else if qualEld == 0 then 0
      else
        let initAmt : Int := if isMfs then 3750 else if isMfj && qualEld >= 2 then 7500 else 5000
        let grossSS := UsGlobal.StatePitB.hhAdultSum h "socialSecurity"
        let nontaxSS := pos (grossSS - ssTaxable)
        let agiBase : Int := if isMfs then 5000 else if isMfj then 10000 else 7500
        let schedRBase := pos (initAmt - nontaxSS - divR .halfUp (pos (fedAgi - agiBase)) 2)
        min (pos f.regular) (divR .halfUp (schedRBase * 15) 100)
    let elderlyCredit := divR .halfUp (fedEld * 24) 100
    let taxAfterLine14 := pos (vtTax - charitCredit - elderlyCredit)
    -- Credit for Income Tax Paid to Other State / Canadian Province (32 V.S.A. § 5825; Schedule IN-117)
    let otherTax := pos (TaxKernel.K.«otherStateTaxPaid».int h) + pos (TaxKernel.K.«otherStateTax».int h)
    let otherInc := max (pos (TaxKernel.K.«otherStateIncome».int h)) (pos (TaxKernel.K.«outOfStateIncome».int h))
    let vtModAgi := pos (fedAgi + nonVtMuni - usBond)
    let otherStateCredit :=
      if otherTax > 0 && otherInc > 0 && vtModAgi > 0 then
        min otherTax (divR .halfUp (taxAfterLine14 * min otherInc vtModAgi) vtModAgi)
      else 0
    -- VT529 VHEIP Credit (32 V.S.A. § 5825a)
    let v529 := UsGlobal.StatePitB.hhAdultSum h "vt529Contribution" + UsGlobal.StatePitB.hhAdultSum h "vheipContribution"
    let benef := max 1 (TaxKernel.K.«vt529Beneficiaries».int h)
    let v529Cap := 2500 * benef * (if isMfj then 2 else 1)
    let v529Credit := divR .halfUp (min v529Cap v529 * 10) 100
    let taxAfterNonRef := pos (taxAfterLine14 - otherStateCredit - v529Credit)
    -- Refundable credits
    -- 1. VT EITC (32 V.S.A. § 5828b): 38% of fed EITC with children, 100% without
    let vtEitc := if nDeps > 0 then divR .halfUp (pos f.eitc * 38) 100 else pos f.eitc
    -- 2. VT Child Tax Credit (32 V.S.A. § 5830f): $1,000/child age <= 6, reduced $20/$1,000 AGI > $125,000
    let nYoung : Int := max (g.household.children.filter (fun c => c.age <= 6)).length (pos (TaxKernel.K.«youngChildren».int h))
    let vtCtc := vtCtcPerChild fedAgi * nYoung
    -- 3. VT Child and Dependent Care Credit (32 V.S.A. § 5828c): 72% of federal Form 2441 Line 11
    let care := pos (TaxKernel.K.«childCareExpenses».int h)
    let kids13 := (g.household.children.filter (fun c => c.age < 13)).length
    let fedCdcc :=
      if care == 0 || kids13 == 0 then 0
      else
        let filing : TaxCode.Individual.Filing :=
          if isMfj then .mfj else if g.household.children.isEmpty then .single else .hoh
        let eh := match filers[0]? with | some a => pos (a.wages + a.selfEmployment) | none => 0
        let es := if isMfj then (match filers[1]? with | some a => pos (a.wages + a.selfEmployment) | none => 0) else 0
        if g.year == 2026 then TaxCode.Individual.D.cdcc2026 filing kids13 care 0 eh es fedAgi
        else TaxCode.Individual.D.cdcc2025 filing kids13 care 0 eh es fedAgi
    let vtCdcc := divR .halfUp (min fedCdcc (pos f.regular) * 72) 100
    -- 4. VT Renter Credit Claim (32 V.S.A. § 6066a; Form RCC-146)
    let rentPaid := pos (TaxKernel.K.«rentPaid».int h)
    let isRenter := TaxKernel.K.«renter».bool h || TaxKernel.K.«vtRenterCredit».bool h || rentPaid > 0
    let vtRenter :=
      if !isRenter then 0
      else
        let famSize := max 1 (min 8 (nFilers + nDeps)).toNat
        let bedsRaw := TaxKernel.K.«bedrooms».int h
        let beds := max 1 (min 8 (if bedsRaw > 0 then bedsRaw.toNat else famSize))
        let months := if TaxKernel.K.«monthsRented».hasEntry h then pos (TaxKernel.K.«monthsRented».int h) else 12
        let county := TaxKernel.K.«county».str h
        let (fullLim, partLim, maxCr) := vtRenterCountyLimits county (famSize - 1) (beds - 1)
        if months < 6 || fedAgi > partLim then 0
        else
          let rawCr :=
            if fedAgi <= fullLim then maxCr
            else divR .halfUp (maxCr * (partLim - fedAgi)) (partLim - fullLim)
          let proCr := divR .halfUp (rawCr * min 12 months) 12
          let rmCr := if TaxKernel.K.«roommate».bool h then divR .halfUp proCr 2 else proCr
          if rentPaid > 0 then min rmCr rentPaid else rmCr
    -- 5. VT Veteran Tax Credit (Act 71 of 2025 (S.51), Secs. 4-5; Schedule IN-112 Part II Lines 8-12; 2026)
    -- Official sources: https://tax.vermont.gov/sites/tax/files/documents/IN-112-Instr-2025.pdf (sha256 4cc7c402c590b687294c99da6a1edbd38c4460dd1daf96e68047098ce2672b26)
    -- and https://tax.vermont.gov/tax-law-and-guidance/tax-legislation/2025 (unchanged in 2026 per /tax-legislation/2026).
    -- Conditions: VT resident/part-year resident (usState="VT"), qualifying veteran discharge/separation (input flag veteran),
    -- AGI <= $25,000 -> $250 refundable; $25,000 < AGI < $30,000 -> $250 - floor((AGI - 25000)/100) * $5; AGI >= $30,000 -> $0.
    -- Part-year proration not modeled.
    let isVet := TaxKernel.K.«veteran».bool h || TaxKernel.K.«vtVeteran».bool h
      || (List.range filers.length).any (fun i => UsGlobal.StatePitB3.adultBool h i "veteran")
    let vtVetCredit :=
      if g.year != 2026 || !isVet || fedAgi >= 30000 then 0
      else if fedAgi <= 25000 then 250
      else pos (250 - divR .down (fedAgi - 25000) 100 * 5)
    let refCredits := vtEitc + vtCtc + vtCdcc + vtRenter + vtVetCredit
    [charge .pit "Vermont personal income tax" vtAgi (fun _ => vtTaxable) (fun _ => taxAfterNonRef)
      (credit := refCredits) (refundable := true) (level := .state)
      (statute := s!"32 V.S.A. §§ 5811(21), 5822, 5825, 5828b, 5828c, 5830e, 5830f, 6066a; Act 71 of 2025 Secs. 4-5 ({g.year})")]

-- Unit guards for Vermont brackets and CTC (verified against 2025/2026 official schedules)
-- provenance: official-example (cited, unverified)
#guard vtBracketTax 60050 49400 119700 249700 == 2358 -- Official 2025 VT Tax Table: Single $60,050 taxable = $2,358
#guard vtBracketTax 60050 82500 199450 304000 == 2012 -- Official 2025 VT Tax Table: MFJ $60,050 taxable = $2,012
#guard vtBracketTax 46750 50750 122850 256300 == 1566 -- 2026 Single $60k wages: TI $46,750 -> $1,566
#guard vtBracketTax 40000 3300 7750 11900 == 3178     -- 2025 FIT-161 Fiduciary: $40,000 taxable -> $3,178
#guard vtCtcPerChild 80000 == 1000 && vtCtcPerChild 125001 == 980 && vtCtcPerChild 174000 == 20 && vtCtcPerChild 174001 == 0

/-- Helper for Vermont Veteran Tax Credit formula (Act 71 of 2025, Secs. 4-5; Schedule IN-112 Part II Lines 8-12). -/
private def vtVetCreditAmt (fedAgi : Int) : Int :=
  if fedAgi >= 30000 then 0
  else if fedAgi <= 25000 then 250
  else pos (250 - divR .down (fedAgi - 25000) 100 * 5)

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard vtVetCreditAmt 20000 == 250
#guard vtVetCreditAmt 25000 == 250
#guard vtVetCreditAmt 27550 == 125
#guard vtVetCreditAmt 29999 == 5
#guard vtVetCreditAmt 30000 == 0
#guard vtVetCreditAmt 50000 == 0

/-- Vermont Health Care Fund Contribution Assessment (HCFCA), 32 V.S.A. Ch. 245 (Act 182 of 2018; Form HC-1 Rev. 10/25).
Official sources (read 2026-12-04):
- https://tax.vermont.gov/sites/tax/files/documents/WHT-436-2025.pdf (Form HC-1 Rev. 10/25, sha256 d74e2df55bf6e281f93d65436b2bda369c4cbb362ed5f3c45567c8d0e4c93e78):
  "03/31/2026 - 12/31/2026: $301.99" per reportable FTE per quarter after 4 exempt FTEs; 520 hrs/FTE/quarter rounded down.
- https://tax.vermont.gov/sites/tax/files/documents/GB-1158.pdf (sha256 3be7e123fe01e360b16f2284227eb1409f575fdb3fad540b33f6ef7a880c7a0a)
- https://tax.vermont.gov/business/hcfca/assessment-calculation
Conditions: VT employer (usState="VT"), 2026 tax year, explicit uncovered FTE count (`uncoveredFte`) or quarterly
uncovered hours (`uncoveredHours`, divided by 520 rounded down; per-employee 520-hr cap assumed in input), first 4 FTEs exempt.
Annualized to 4 quarters by default unless `quarterly: true` or `quarters` (1..4) is specified. -/
private def r_vtHcfca (g : CanonGlobal) : List Charge :=
  if g.year != 2026 || vtStateCode g != "VT" then [] else
  let c := g.raw.getObjValD TaxKernel.K.«company».name
  let h := g.household.raw
  let hasK (k : String) : Bool :=
    UsGlobal.StatePitB2.hasKey c k || UsGlobal.StatePitB2.hasKey h k || UsGlobal.StatePitB2.hasKey g.raw k
  if !["uncoveredFte", "hcfcaUncoveredFte", "uncoveredHours", "hcfcaUncoveredHours"].any hasK then [] else
  let pickInt (k : String) : Int :=
    if UsGlobal.StatePitB2.hasKey c k then intField c k
    else if UsGlobal.StatePitB2.hasKey h k then intField h k
    else intField g.raw k
  let pickBool (k : String) : Bool :=
    boolField c k || boolField h k || boolField g.raw k
  let hrs := max (pos (pickInt "uncoveredHours")) (pos (pickInt "hcfcaUncoveredHours"))
  let fteRaw := max (pos (pickInt "uncoveredFte")) (pos (pickInt "hcfcaUncoveredFte"))
  let unadjFte := if hrs > 0 then divR .down hrs 520 else fteRaw
  let adjFte := pos (unadjFte - 4)
  let qtrsRaw := pickInt "quarters"
  let qtrs := if qtrsRaw > 0 then min 4 qtrsRaw else if pickBool "quarterly" then 1 else 4
  let due := divR .halfUp (adjFte * 30199 * qtrs) 100
  [charge .payroll "Vermont health care fund contribution assessment" unadjFte (fun _ => adjFte) (fun _ => due)
    (level := .state)
    (statute := s!"32 V.S.A. Ch. 245 (Act 182 of 2018; VT Form HC-1 Rev. 10/25, 2026): {adjFte} reportable FTEs (after 4 exempt) * $301.99/qtr * {qtrs} qtr(s)")]

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard divR .halfUp (pos (5 - 4) * 30199 * 4) 100 == 1208
#guard divR .halfUp (pos (10 - 4) * 30199 * 4) 100 == 7248
#guard divR .halfUp (pos (4 - 4) * 30199 * 4) 100 == 0
#guard divR .halfUp (pos (5 - 4) * 30199 * 1) 100 == 302

def vtIncomeF : Family :=
  { name := "Vermont personal, fiduciary, business entity, and HCFCA taxes (2025-2026)",
    covers := [],
    run := fun _ g _ => r_vtPit g ++ r_vtFiduciary g ++ r_vtBusinessEntity g ++ r_vtHcfca g }


/-! ## Colorado local and vehicle taxes (2026; uso62)
Official sources read 2026-12-04 (
1. USC-CO-88424eec (Denver Occupational Privilege Tax / OPT, Colo. Const. art. XX, § 6; Denver Rev. Mun. Code ch. 53):
   - Source: https://www.denvergov.org/Government/Agencies-Departments-Offices/Agencies-Departments-Offices-Directory/Department-of-Finance/Our-Divisions/Treasury/Business-Tax-Information
     (sha256 d2d7ca13d509f78acd66921340ed57920e407de02571a7575c667d0b2e3b50eb, cached 2026-12-04).
   - Verbatim quotes: "Occupational Privilege Tax - $4.00 per month from employer and $5.75 per month from employee."
     "Occupational Privilege Tax (OPT)/Head Tax: A monthly tax paid by both employers and employees when work is performed in Denver."
     "Employers and employees; employer withholds the employee portion. Owners/partners owe the employer portion even if earnings are below $500."
   - Year in force: 2026. Guarded to `g.year == 2026`.
   - Conditions: Denver work location (`coDenverOpt` input key, input flag); employee monthly earnings >= $500 (`monthlyWages`, modelled);
     owner/partner employer-portion liability regardless of $500 threshold (`isOwner` / `owners`, modelled); months worked (`months`, default 12, input flag);
     portion selection (`role`: "employee", "employer", or "both" default, input flag); 501(c)(3) employer exemption not modelled.
2. USC-CO-99877560 (Colorado local property tax mill levies, Colo. Rev. Stat. §§ 39-1-111, 29-1-301):
   - Source: https://www.denvergov.org/files/assets/public/v/2/finance/documents/treasury/real-property-insert.pdf
     (sha256 953293f57e870ee74718e587f3726120dbcede9d51cf7ed88ca5726469d51643, cached 2026-12-04).
   - Verbatim quotes: "Property Tax Due = Assessed Value x Mill Levy"
     "One mill equals one-thousandth of a dollar, or $1 of tax per $1,000 dollars of assessed value. Each taxing authority sets its own mill levy."
     "The actual value shown on your statement also serves as your 2026 Notice of Valuation."
   - Year in force: 2026. Guarded to `g.year == 2026`.
   - Conditions: assessed value (`assessedValue`, input) and taxing-authority mill levy (`millsMilli` / component `*MillsMilli` in thousandths of a mill,
     or integer `mills` / `countyMills` + `municipalMills` + `schoolMills` + `districtMills`, input); assessment-ratio derivation and homestead exemptions
     are not modelled in this rule (separate CO homestead rule exists in Usb3gTaxes).
3. USC-CO-aaead964 (Colorado EV registration and road usage equalization fee, Colo. Rev. Stat. §§ 42-3-304(25)(a), (25)(a.5), 43-4-217):
   - Source: U.S. DOE Alternative Fuels Data Center, https://afdc.energy.gov/laws/all?state=CO
     (sha256 47ed1a438f97b1b341f3c0e5bf34cbdbe886350fdd5ee6d79ada48d22dd5f737, fetched 2026-12-04).
   - Verbatim quotes: "EV owners must pay an annual fee of $ 60.05 in addition to other registration fees. The Colorado Department of Revenue is
     authorized to adjust the registration fee for inflation each fiscal year (FY). ... Additionally, the state may collect an EV road usage equalization
     fee at the time of registration." Table: "2025-2026: All-Electric Vehicle Fee $16, Plug-In Hybrid Electric Vehicle Fee $11";
     "2026-2027: All-Electric Vehicle Fee $26, Plug-In Hybrid Electric Vehicle Fee $13". "(Reference Colorado Revised Statutes 42-3-304 )".
   - Year in force: 2026 (covering FY 2025-2026 Jan–Jun 2026 and FY 2026-2027 Jul–Dec 2026). Guarded to `g.year == 2026`.
   - Conditions: electric vehicle registration (`coEvFee` input key); vehicle type (`vehicleType`: "BEV" default or "PHEV", input flag);
     fiscal year period (`fiscalYear`: "2025-2026" default or "2026-2027", input flag); vehicle count (`vehicles`, default 1);
     medium/heavy-duty GVWR additional fees and future FY CPI adjustments to the $60.05 base fee are not modelled.
-/

-- USC-CO-88424eec | Colo. Const. art. XX, § 6; Denver Rev. Mun. Code ch. 53
def coDenverOptCents (monthlyWages months employees owners : Int) (isOwner : Bool) (role : String) : Int :=
  let m := pos months
  let empCount := if employees > 0 then employees else if monthlyWages >= 500 then 1 else 0
  let ownCount := if owners > 0 then owners else if isOwner then 1 else 0
  let empPart := if role == "employer" then 0 else empCount * m * 575
  let erPart := if role == "employee" then 0 else (empCount + ownCount) * m * 400
  empPart + erPart

def r_coDenverOpt (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«coDenverOpt» with
  | none => []
  | some o =>
    if g.year != 2026 then [] else
    let mw := pos (TaxKernel.K.«monthlyWages».int o)
    let months := if TaxKernel.K.«months».has o then pos (TaxKernel.K.«months».int o) else 12
    let employees := pos (TaxKernel.K.«employees».int o)
    let owners := pos (TaxKernel.K.«owners@count».int o)
    let isOwner := TaxKernel.K.«isOwner».bool o
    let role := (TaxKernel.K.«role».str o).toLower
    let totalCents := coDenverOptCents mw months employees owners isOwner role
    let due := divR .halfUp totalCents 100
    [charge .other "Denver occupational privilege tax (OPT)" (mw * months) id (fun _ => due)
      (level := .local)
      (statute := "Colo. Const. art. XX, § 6; Denver Rev. Mun. Code ch. 53: $5.75/mo employee (>= $500/mo) and $4.00/mo employer/owner (2026)")]

-- USC-CO-99877560 | Colo. Rev. Stat. §§ 39-1-111, 29-1-301
-- USC-CO-220c977e | Colo. Rev. Stat. § 39-1-104.2 (2026 residential assessment rates & value reduction)
-- USC-CO-ffa3fe94 | Colo. Rev. Stat. § 39-1-104 (2026 non-residential assessment rates)
-- Source: Boulder County Assessor, Property Tax Calculation (fetched 2026-12-04T18:54Z,
-- https://bouldercounty.gov/property-and-land/assessor/assessment/tax-calculation/,
-- SHA256 0d64edbcfb67f123716afcf3e0e2f6183761c458a97bb27260c9ed05c7790a30):
--   "2025 and 2026 Assessment Rates and Value Reductions":
--   2026 Residential-school districts: 7.05%, $0 value adjustment;
--   2026 Residential-local government: 6.8%, 10% of the first $700k in actual value (max $70,000);
--   2026 Commercial / Agricultural / Renewable Energy: 25%, $0;
--   2026 Business Personal Property / Industrial / Vacant Land: 26%, $0;
--   2026 Oil & Gas Production: 87.5%, $0.
def coMillLevyTax (assessedValue millsMilli mills : Int) : Int :=
  let av := pos assessedValue
  if millsMilli > 0 then divR .halfUp (av * millsMilli) 1000000
  else divR .halfUp (av * pos mills) 1000

def coNonResRateBp26 (propClass : String) : Int :=
  let c := propClass.toLower
  if c == "commercial" || c == "agricultural" || c == "renewableenergy" || c == "renewable_energy" || c == "renewable" then
    2500
  else if c == "oilandgas" || c == "oil_and_gas" || c == "oilgas" || c == "oil&gas" then
    8750
  else
    -- industrial, businessPersonalProperty, vacantLand (26% in 2026)
    2600

def coIsResidentialClass (propClass : String) : Bool :=
  let c := propClass.toLower
  c == "" || c == "residential" || c == "multifamily" || c == "multi-family" || c == "multi_family"

def r_coLocalPropertyTax (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«coLocalPropertyTax» with
  | none => []
  | some o =>
    if g.year != 2026 then [] else
    let hasActual := !TaxKernel.K.«assessedValue».has o && (TaxKernel.K.«actualValue».has o || TaxKernel.K.«assessedMarketValue».has o)
    if !hasActual then
      let av := pos (TaxKernel.K.«assessedValue».int o)
      let millsMilli :=
        pos (TaxKernel.K.«millsMilli».int o) + pos (TaxKernel.K.«countyMillsMilli».int o) +
        pos (TaxKernel.K.«municipalMillsMilli».int o) + pos (TaxKernel.K.«schoolMillsMilli».int o) +
        pos (TaxKernel.K.«districtMillsMilli».int o)
      let mills :=
        pos (TaxKernel.K.«mills».int o) + pos (TaxKernel.K.«countyMills».int o) +
        pos (TaxKernel.K.«municipalMills».int o) + pos (TaxKernel.K.«schoolMills».int o) +
        pos (TaxKernel.K.«districtMills».int o)
      let due := coMillLevyTax av millsMilli mills
      [charge .propertyRecurrent "Colorado local property tax (mill levy)" av id (fun _ => due)
        (level := .local)
        (statute := "Colo. Rev. Stat. §§ 39-1-111, 29-1-301: Property Tax Due = Assessed Value x Mill Levy (1 mill = $0.001; 2026)")]
    else
      let actualVal := pos (if TaxKernel.K.«actualValue».has o then TaxKernel.K.«actualValue».int o else TaxKernel.K.«assessedMarketValue».int o)
      let propClass :=
        if TaxKernel.K.«propertyClass».has o then TaxKernel.K.«propertyClass».str o
        else if TaxKernel.K.«propertyType».has o then TaxKernel.K.«propertyType».str o
        else "residential"
      if coIsResidentialClass propClass then
        -- C.R.S. § 39-1-104.2 (2026): 7.05% school districts ($0 reduction);
        -- 6.8% local government after 10% reduction on first $700,000 of actual value (max $70,000).
        let schoolAv := divR .halfUp (actualVal * 705) 10000
        let valRed := min (divR .halfUp (actualVal * 10) 100) 70000
        let localAv := divR .halfUp (pos (actualVal - valRed) * 680) 10000
        let sMillsMilli := pos (TaxKernel.K.«schoolMillsMilli».int o)
        let sMills := pos (TaxKernel.K.«schoolMills».int o)
        let lMillsMilli :=
          pos (TaxKernel.K.«localMillsMilli».int o) + pos (TaxKernel.K.«countyMillsMilli».int o) +
          pos (TaxKernel.K.«municipalMillsMilli».int o) + pos (TaxKernel.K.«districtMillsMilli».int o)
        let lMills :=
          pos (TaxKernel.K.«localMills».int o) + pos (TaxKernel.K.«countyMills».int o) +
          pos (TaxKernel.K.«municipalMills».int o) + pos (TaxKernel.K.«districtMills».int o)
        let hasSplit := sMillsMilli > 0 || sMills > 0 || lMillsMilli > 0 || lMills > 0
        let due :=
          if hasSplit then
            coMillLevyTax schoolAv sMillsMilli sMills + coMillLevyTax localAv lMillsMilli lMills
          else
            coMillLevyTax localAv (pos (TaxKernel.K.«millsMilli».int o)) (pos (TaxKernel.K.«mills».int o))
        [charge .propertyRecurrent "Colorado local property tax (mill levy)" actualVal (fun _ => localAv) (fun _ => due)
          (level := .local)
          (statute := "Colo. Rev. Stat. §§ 39-1-104.2, 39-1-111, 29-1-301 (2026 residential): school AV = actual value x 7.05%; local gov AV = (actual value - min(10% actual value, $70,000)) x 6.8%; tax = school AV x school mills + local AV x local mills")]
      else
        -- C.R.S. § 39-1-104 (2026 non-residential): 25% commercial/agricultural/renewable energy,
        -- 26% industrial/business personal property/vacant land, 87.5% oil & gas production.
        let rateBp := coNonResRateBp26 propClass
        let av := divR .halfUp (actualVal * rateBp) 10000
        let millsMilli :=
          pos (TaxKernel.K.«millsMilli».int o) + pos (TaxKernel.K.«localMillsMilli».int o) +
          pos (TaxKernel.K.«countyMillsMilli».int o) + pos (TaxKernel.K.«municipalMillsMilli».int o) +
          pos (TaxKernel.K.«schoolMillsMilli».int o) + pos (TaxKernel.K.«districtMillsMilli».int o)
        let mills :=
          pos (TaxKernel.K.«mills».int o) + pos (TaxKernel.K.«localMills».int o) +
          pos (TaxKernel.K.«countyMills».int o) + pos (TaxKernel.K.«municipalMills».int o) +
          pos (TaxKernel.K.«schoolMills».int o) + pos (TaxKernel.K.«districtMills».int o)
        let due := coMillLevyTax av millsMilli mills
        [charge .propertyRecurrent "Colorado local property tax (mill levy)" actualVal (fun _ => av) (fun _ => due)
          (level := .local)
          (statute := "Colo. Rev. Stat. §§ 39-1-104, 39-1-111, 29-1-301 (2026 non-residential): 25% commercial/agricultural/renewable energy, 26% industrial/BPP/vacant land, 87.5% oil & gas; tax = assessed value x mill levy")]

-- USC-CO-aaead964 | Colo. Rev. Stat. §§ 42-3-304(25)(a), (25)(a.5), 43-4-217
def coEvFeeCents (vehicleType fiscalYear : String) (vehicles : Int) : Int :=
  let n := pos vehicles
  let isPhev := vehicleType.toUpper == "PHEV"
  let isFy2627 := fiscalYear == "2026-2027"
  let baseCents : Int := 6005
  let roadCents : Int :=
    if isFy2627 then (if isPhev then 1300 else 2600)
    else (if isPhev then 1100 else 1600)
  n * (baseCents + roadCents)

def r_coEvFee (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«coEvFee» with
  | none => []
  | some o =>
    if g.year != 2026 then [] else
    let vt := if TaxKernel.K.«vehicleType».has o then TaxKernel.K.«vehicleType».str o else "BEV"
    let fy := if TaxKernel.K.«fiscalYear».has o then TaxKernel.K.«fiscalYear@text».str o else "2025-2026"
    let n := if TaxKernel.K.«vehicles».has o then pos (TaxKernel.K.«vehicles@count».int o) else 1
    let due := divR .halfUp (coEvFeeCents vt fy n) 100
    [charge .other "Colorado electric vehicle registration and road usage fee" n id (fun _ => due)
      (level := .state)
      (statute := s!"Colo. Rev. Stat. §§ 42-3-304(25)(a), (25)(a.5), 43-4-217: $60.05 EV fee + road usage equalization fee ({vt}, FY {fy}; 2026)")]

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard divR .halfUp (coDenverOptCents 5000 12 0 0 false "both") 100 == 117
#guard divR .halfUp (coDenverOptCents 5000 12 0 0 false "employee") 100 == 69
#guard divR .halfUp (coDenverOptCents 400 12 0 0 true "both") 100 == 48
#guard divR .halfUp (coDenverOptCents 400 12 0 0 false "both") 100 == 0
#guard coMillLevyTax 50000 0 80 == 4000
#guard coMillLevyTax 40000 77500 0 == 3100
#guard divR .halfUp (coEvFeeCents "BEV" "2025-2026" 1) 100 == 76
#guard divR .halfUp (coEvFeeCents "PHEV" "2025-2026" 1) 100 == 71
#guard divR .halfUp (coEvFeeCents "BEV" "2026-2027" 1) 100 == 86
#guard divR .halfUp (coEvFeeCents "PHEV" "2026-2027" 1) 100 == 73

def coTaxesF : Family :=
  { name := "Colorado Denver OPT, local mill-levy property tax, and EV registration fee (2026)",
    covers := [],
    run := fun _ g _ => r_coDenverOpt g ++ r_coLocalPropertyTax g ++ r_coEvFee g }


-- USC-DC-e469a7c7 | D.C. Code §§ 47-2301(a-1)(1)-(3), 47-2302(24); DC OTR Motor Vehicle Fuel Tax page
-- Fetched 2026-12-04:
--   code.dccouncil.gov/us/dc/council/code/sections/47-2301 (sha256 3aa9572f2df95aba61cb9f63762ba9e3f6b754940a6e3beab01263e6e318d437)
--     § 47-2301(a-1)(1): "The District shall levy and collect a tax and surcharge on motor vehicle fuels sold or otherwise disposed of by an importer or by a user, or used for commercial purposes."
--     § 47-2301(a-1)(2)(A): "The rate of tax shall be $.235 per gallon"
--     § 47-2301(a-1)(3): "As of October 1, 2021, the surcharge shall be $.103 per gallon, increased annually, beginning with the fiscal year commencing on October 1, 2022, by the cost-of-living adjustment."
--   code.dccouncil.gov/us/dc/council/code/sections/47-2302 (sha256 96536f04622d0013eca4396ef76e167a8e262ec83f963a1f04d6a630241123a3)
--     § 47-2302(24): COLA = ratio of preceding calendar year Washington-Arlington-Alexandria MSA CPI-U to CY 2020 base year CPI-U.
--   otr.cfo.dc.gov/page/motor-vehicle-fuel-tax (sha256 5ef4080a545bf7db7b3ef4528ecc64e4a81494a86e2d710de2be5ef4df058cc6)
--     TY 2025 (beg. Oct 1, 2024): base tax $0.235/gal + surcharge $0.118/gal ($0.103 x CPI 1.1428) = $0.353/gal.
--     TY 2026 (beg. Oct 1, 2025): base tax $0.235/gal + surcharge $0.122/gal ($0.103 x CPI 1.1798) = $0.357/gal.
-- Conditions: importer/user sale, disposal, or commercial use of motor vehicle fuel in DC (input key `dcMotorFuel`
-- with `gallons` or `motorFuelGallons`; optional `exempt` flag for statutory exemptions, default false).
def dcMotorFuelRateMills (y : Nat) : Int × Int :=
  if y == 2025 then (235, 118) else (235, 122)

def r_dcMotorFuel (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«dcMotorFuel» with
  | none => []
  | some o =>
    if !(g.year == 2025 || g.year == 2026) then [] else
    if TaxKernel.K.«exempt».bool o then [] else
    let gal := max (pos (TaxKernel.K.«gallons».int o)) (pos (TaxKernel.K.«motorFuelGallons».int o))
    if gal == 0 then [] else
    let (baseMills, surMills) := dcMotorFuelRateMills g.year
    let baseTax := divR .halfUp (gal * baseMills) 1000
    let surTax := divR .halfUp (gal * surMills) 1000
    [charge .excise "District of Columbia motor vehicle fuel tax" gal id (fun _ => baseTax)
       (level := .state) (statute := s!"D.C. Code § 47-2301(a-1)(2)(A) ($0.235/gal; {g.year})"),
     charge .excise "District of Columbia motor vehicle fuel local transportation surcharge" gal id (fun _ => surTax)
       (level := .state) (statute := s!"D.C. Code §§ 47-2301(a-1)(3), 47-2302(24); DC OTR Motor Vehicle Fuel Tax ({g.year}: $0.{surMills}/gal)")]

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (let (b, s) := dcMotorFuelRateMills 2025; divR .halfUp (10000 * b) 1000 + divR .halfUp (10000 * s) 1000) == 3530
#guard (let (b, s) := dcMotorFuelRateMills 2026; divR .halfUp (10000 * b) 1000 + divR .halfUp (10000 * s) 1000) == 3570

def dcMotorFuelF : Family :=
  { name := "District of Columbia motor vehicle fuel tax and local transportation surcharge (2025-2026)",
    covers := [],
    run := fun _ g _ => r_dcMotorFuel g }

/-!
## North Dakota statutory rules (tax year 2026)
Official texts fetched from https://ndlegis.gov/cencode/:
- N.D.C.C. Ch. 40-57.1 (§ 40-57.1-03(1)) & Ch. 40-63 (§ 40-63-04(1)-(3)) [USC-ND-05d37bd7]
- N.D.C.C. Ch. 57-32 (§ 57-32-02) [USC-ND-42a88dc1]
- N.D.C.C. Ch. 40-05.1 (§ 40-05.1-06(5)) [USC-ND-e378deb2]
- N.D.C.C. Ch. 11-09.1 (§ 11-09.1-05(5)) [USC-ND-d01ab250]
- N.D.C.C. Ch. 39-04 (§§ 39-04-19(1), (2)(a), 39-04-19.2(1)) [USC-ND-506feb70]
-/

-- USC-ND-05d37bd7 | N.D.C.C. §§ 40-57.1-03(1), 40-63-04(1)-(3)
-- § 40-57.1-03(1): "a municipality may grant a partial or complete exemption from ad valorem taxation on all
--   buildings, structures, fixtures, and improvements used in or necessary to the operation of a project for
--   a period not exceeding five years from the date of commencement of project operations" (and "sixth year
--   through the tenth year" for "a project that produces or manufactures a product from agricultural commodities").
-- § 40-63-04(1): "An individual taxpayer who purchases or rehabilitates single-family residential property for
--   the individual's primary place of residence as a zone project is exempt from up to ten thousand dollars of
--   personal income tax liability as determined under section 57-38-30.3 for up to eight taxable years".
-- § 40-63-04(2)(a)-(b): business/investment zone project exempt on zone income up to $500,000/yr for up to
--   8 taxable years (physical expansion prorated by addedSqFt / totalSqFtAfter).
-- § 40-63-04(3): small city (pop <= 2,500) business project cost > $75,000 may elect up to $2,000 PIT credit.
def r_ndZoneIncentives (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ndZoneIncentives» with
  | none => []
  | some o =>
    if g.year != 2026 then [] else
    let yr := TaxKernel.K.«projectYear».int o
    let propVal := pos (TaxKernel.K.«improvementsTaxableValue».int o)
    let propCh : List Charge :=
      if propVal == 0 then [] else
      let mills := pos (TaxKernel.K.«mills».int o)
      let maxYr := if TaxKernel.K.«agProcessing».bool o then 10 else 5
      let exBp := if yr >= 1 && yr <= maxYr then min 10000 (pos (TaxKernel.K.«exemptPctBp».int o)) else 0
      let netVal := pos (propVal - bpOf propVal exBp)
      [charge .propertyRecurrent "North Dakota new/expanding business property tax (Ch. 40-57.1)"
         propVal (fun _ => netVal) (fun v => divR .halfUp (v * mills) 1000)
         (level := .local) (statute := "N.D.C.C. § 40-57.1-03(1); 2026")]
    let zt := TaxKernel.K.«zoneType».str o
    let zoneCh : List Charge :=
      if zt == "primaryResidence" then
        let pit := pos (TaxKernel.K.«pitLiability».int o)
        let cr := if yr >= 1 && yr <= 8 then min 10000 pit else 0
        [charge .pit "North Dakota Renaissance Zone primary residence income tax"
           pit id id (credit := cr) (level := .state) (statute := "N.D.C.C. § 40-63-04(1); 2026")]
      else if zt == "business" then
        let inc := pos (TaxKernel.K.«zoneIncome».int o)
        let rateBp := pos (TaxKernel.K.«taxRateBp».int o)
        let added := pos (TaxKernel.K.«addedSqFt».int o)
        let totSq := pos (TaxKernel.K.«totalSqFtAfter».int o)
        let eligInc := if added > 0 && totSq > 0 then divR .halfUp (inc * added) totSq else inc
        let exInc := if yr >= 1 && yr <= 8 then min 500000 eligInc else 0
        let netInc := pos (inc - exInc)
        [charge .pit "North Dakota Renaissance Zone business income tax"
           inc (fun _ => netInc) (fun x => bpOf x rateBp)
           (level := .state) (statute := "N.D.C.C. § 40-63-04(2)(a)-(b); 2026")]
      else if zt == "smallCityElection" then
        let pit := pos (TaxKernel.K.«pitLiability».int o)
        let cost := pos (TaxKernel.K.«projectCost».int o)
        let cr := if yr >= 1 && yr <= 8 && cost > 75000 then min 2000 pit else 0
        [charge .pit "North Dakota Renaissance Zone small-city income tax"
           pit id id (credit := cr) (level := .state) (statute := "N.D.C.C. § 40-63-04(3); 2026")]
      else []
    propCh ++ zoneCh

-- USC-ND-42a88dc1 | N.D.C.C. § 57-32-02
-- "The tax for air transportation companies must be computed by applying, to that portion of the valuation
--  which by law is subject to the tax, the average millage rate which is obtained by dividing the total taxable
--  valuation of all property for the current year, within all cities operating an airport served by scheduled
--  airlines in North Dakota, into the total of all state and local taxes assessed within all such cities on a
--  millage basis for the current year."
def r_ndAirTransportationTax (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ndAirTransportationTax» with
  | none => []
  | some o =>
    if g.year != 2026 then [] else
    let val := pos (TaxKernel.K.«taxableValuation».int o)
    if val == 0 then [] else
    let totTax := pos (TaxKernel.K.«airportCitiesTotalTaxes».int o)
    let totVal := pos (TaxKernel.K.«airportCitiesTotalValuation».int o)
    let avgHund := pos (TaxKernel.K.«avgMillageHundredths».int o)
    let due :=
      if totTax > 0 && totVal > 0 then divR .halfUp (val * totTax) totVal
      else divR .halfUp (val * avgHund) 100000
    [charge .propertyRecurrent "North Dakota air transportation company tax"
       val id (fun _ => due) (level := .state) (statute := "N.D.C.C. § 57-32-02; 2026")]

-- USC-ND-e378deb2 | N.D.C.C. § 40-05.1-06(5)
-- "To levy and collect excises, fees, charges, franchise and license taxes, sales and use taxes, farm machinery
--  gross receipts taxes, alcoholic beverage gross receipts taxes, a city lodging tax, and a city restaurant tax.
--  ... Sales and use taxes and gross receipts taxes levied under this section: a. Must conform in all respects
--  with regard to the taxable or exempt status of items under chapters 57-39.2, 57-39.5, 57-39.6, and 57-40.2"
def r_ndHomeRuleCityTax (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ndHomeRuleCityTax» with
  | none => []
  | some o =>
    if g.year != 2026 then [] else
    let sB := pos (TaxKernel.K.«taxableSales».int o)
    let fB := pos (TaxKernel.K.«farmMachineryReceipts».int o)
    let aB := pos (TaxKernel.K.«alcoholReceipts».int o)
    let lB := pos (TaxKernel.K.«lodgingReceipts».int o)
    let rB := pos (TaxKernel.K.«restaurantReceipts».int o)
    let totBase := sB + fB + aB + lB + rB
    if totBase == 0 then [] else
    let due :=
      bpOf sB (pos (TaxKernel.K.«salesUseRateBp».int o)) +
      bpOf fB (pos (TaxKernel.K.«farmMachineryRateBp».int o)) +
      bpOf aB (pos (TaxKernel.K.«alcoholRateBp».int o)) +
      bpOf lB (pos (TaxKernel.K.«lodgingRateBp».int o)) +
      bpOf rB (pos (TaxKernel.K.«restaurantRateBp».int o))
    [charge .salesTax "North Dakota home rule city local sales and excise tax"
       totBase id (fun _ => due) (level := .local) (statute := "N.D.C.C. § 40-05.1-06(5); 2026")]

-- USC-ND-d01ab250 | N.D.C.C. § 11-09.1-05(5)
-- "Levy and collect sales and use taxes, farm machinery gross receipts taxes, alcoholic beverage gross receipts
--  taxes, a county lodging tax, and a county restaurant tax. Sales and use taxes and gross receipts taxes levied
--  under this chapter: a. Must conform in all respects with regard to the taxable or exempt status of items
--  under chapters 57-39.2, 57-39.5, 57-39.6, and 57-40.2"
def r_ndHomeRuleCountyTax (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ndHomeRuleCountyTax» with
  | none => []
  | some o =>
    if g.year != 2026 then [] else
    let sB := pos (TaxKernel.K.«taxableSales».int o)
    let fB := pos (TaxKernel.K.«farmMachineryReceipts».int o)
    let aB := pos (TaxKernel.K.«alcoholReceipts».int o)
    let lB := pos (TaxKernel.K.«lodgingReceipts».int o)
    let rB := pos (TaxKernel.K.«restaurantReceipts».int o)
    let totBase := sB + fB + aB + lB + rB
    if totBase == 0 then [] else
    let due :=
      bpOf sB (pos (TaxKernel.K.«salesUseRateBp».int o)) +
      bpOf fB (pos (TaxKernel.K.«farmMachineryRateBp».int o)) +
      bpOf aB (pos (TaxKernel.K.«alcoholRateBp».int o)) +
      bpOf lB (pos (TaxKernel.K.«lodgingRateBp».int o)) +
      bpOf rB (pos (TaxKernel.K.«restaurantRateBp».int o))
    [charge .salesTax "North Dakota home rule county local sales and excise tax"
       totBase id (fun _ => due) (level := .local) (statute := "N.D.C.C. § 11-09.1-05(5); 2026")]

-- USC-ND-506feb70 | N.D.C.C. §§ 39-04-19(1), (2)(a), 39-04-19.2(1)
-- § 39-04-19(2)(a) Passenger motor vehicles annual fee schedule by gross weight and years registered:
--   <3,200 lbs: $73 / $65 / $57 / $49;  3,200-4,499: $93 / $81 / $69 / $57;
--   4,500-4,999: $111 / $94 / $79 / $63;  5,000-5,999: $142 / $120 / $98 / $76;
--   6,000-6,999: $175 / $146 / $117 / $89;  7,000-7,999: $208 / $172 / $137 / $102;
--   8,000-8,999: $241 / $199 / $157 / $115;  >=9,000: $274 / $225 / $177 / $128.
--   House car: 40% of weight, min 4,000 lbs. Monthly proration when <12 months, min $5.
-- § 39-04-19.2(1): Additional road use fee: EV $120, plug-in hybrid $50, electric motorcycle $20.
-- § 39-04-19(1): Nonresident 72-hour trip permit $20.
def ndPassengerRegFee (wt regYr : Int) : Int :=
  let tier := if regYr <= 6 then 0 else if regYr <= 9 then 1 else if regYr <= 12 then 2 else 3
  let row :=
    if wt < 3200 then (73, 65, 57, 49)
    else if wt <= 4499 then (93, 81, 69, 57)
    else if wt <= 4999 then (111, 94, 79, 63)
    else if wt <= 5999 then (142, 120, 98, 76)
    else if wt <= 6999 then (175, 146, 117, 89)
    else if wt <= 7999 then (208, 172, 137, 102)
    else if wt <= 8999 then (241, 199, 157, 115)
    else (274, 225, 177, 128)
  match tier with
  | 0 => row.1
  | 1 => row.2.1
  | 2 => row.2.2.1
  | _ => row.2.2.2

def r_ndVehicleRegistration (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ndVehicleRegistration» with
  | none => []
  | some o =>
    if g.year != 2026 then [] else
    if TaxKernel.K.«nonresidentTripPermit».bool o then
      [charge .useOfGoods "North Dakota motor vehicle registration fee" 1 id (fun _ => 20)
         (level := .state) (statute := "N.D.C.C. § 39-04-19(1) (72-hour trip permit); 2026")]
    else
      let rawWt := pos (TaxKernel.K.«grossWeight».int o)
      let effWt := if TaxKernel.K.«houseCar».bool o then max 4000 (divR .halfUp (rawWt * 40) 100) else rawWt
      let regYr := let y := TaxKernel.K.«registrationYear».int o; if y <= 0 then 1 else y
      let baseFee := ndPassengerRegFee effWt regYr
      let m := TaxKernel.K.«months».int o
      let prorated := if m >= 1 && m < 12 then max 5 (divR .halfUp (baseFee * m) 12) else baseFee
      let roadFee :=
        if TaxKernel.K.«electricVehicle».bool o then 120
        else if TaxKernel.K.«plugInHybrid».bool o then 50
        else if TaxKernel.K.«electricMotorcycle».bool o then 20
        else 0
      let total := prorated + roadFee
      [charge .useOfGoods "North Dakota motor vehicle registration fee" effWt id (fun _ => total)
         (level := .state) (statute := "N.D.C.C. §§ 39-04-19(2)(a), 39-04-19.2(1); 2026")]

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ndPassengerRegFee 4000 3 == 93
#guard ndPassengerRegFee 5500 8 == 120
#guard ndPassengerRegFee 4800 11 == 79
#guard ndPassengerRegFee 9500 14 == 128

def ndTaxesF : Family :=
  { name := "North Dakota local incentives, air transportation, home rule, and vehicle registration (2026)",
    covers := [],
    run := fun _ g _ =>
      r_ndZoneIncentives g ++ r_ndAirTransportationTax g ++
      r_ndHomeRuleCityTax g ++ r_ndHomeRuleCountyTax g ++ r_ndVehicleRegistration g }

-- Alaska cigarette personal import exemption (2026)
-- AS 43.50.090(a),(d); AS 43.50.190(a)(3),(c):
--   38 mills + 62 mills = 100 mills ($0.10) per cigarette.
--   "The tax imposed under (a) of this section does not apply to the first 400 cigarettes
--   personally transported into the state by an individual for that individual's personal
--   consumption during the calendar month."
-- Official held copy: exchange/law/US/ak_as4350.body (akleg.gov print).
def akCigaretteExciseCalc (cigs : Int) (personalImport : Bool) : Int :=
  let taxable := if personalImport then pos (cigs - 400) else pos cigs
  divR .halfUp (taxable * 10) 100

def r_akCigaretteExcise (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«akCigaretteExcise» with
  | none => []
  | some o =>
    if g.year != 2026 then [] else
    let cigs := pos (TaxKernel.K.«cigarettes».int o)
    let personal := TaxKernel.K.«personalImport».bool o
    let taxable := if personal then pos (cigs - 400) else cigs
    [charge .excise "Alaska cigarette excise tax" taxable id
       (fun _ => akCigaretteExciseCalc cigs personal)
       (level := .state)
       (statute := "AS 43.50.090(a),(d), 43.50.190(a)(3),(c): 100 mills/cigarette, first 400/month personal import exempt; 2026")]

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard akCigaretteExciseCalc 400 true == 0
#guard akCigaretteExciseCalc 500 true == 10
#guard akCigaretteExciseCalc 400 false == 40

-- Alaska alcohol bonded warehouse exemption (2026)
-- AS 43.60.010(a)(3)-(4): $2.50/gallon (21% ABV or less), $12.80/gallon (>21% ABV).
-- AS 43.60.011: "The tax imposed in AS 43.60.010 may not be levied on consigned shipments of
--   alcoholic beverages into the state if the consignments are to state licensed bonded
--   warehouses in this state until the alcoholic beverage is removed from the warehouse for
--   sale or consignment to retailers."
-- Official held copy: exchange/law/US/ak_as4360_intake.body (akleg.gov print).
def akAlcoholBondedCalc (gallons : Int) (highAbv : Bool) (bondedWarehouse removedFromWarehouse : Bool) : Int :=
  if bondedWarehouse && !removedFromWarehouse then 0
  else
    let centsPerGal := if highAbv then 1280 else 250
    divR .halfUp (pos gallons * centsPerGal) 100

def r_akAlcoholBondedExcise (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«akAlcoholBondedExcise» with
  | none => []
  | some o =>
    if g.year != 2026 then [] else
    let gals := pos (TaxKernel.K.«gallons».int o)
    let highAbv := TaxKernel.K.«abvBp».int o > 2100 || TaxKernel.K.«good».str o == "spirits"
    let bonded := TaxKernel.K.«bondedWarehouse».bool o
    let removed := TaxKernel.K.«removedFromWarehouse».bool o
    [charge .excise "Alaska alcoholic beverage excise tax" gals id
       (fun _ => akAlcoholBondedCalc gals highAbv bonded removed)
       (level := .state)
       (statute := "AS 43.60.010(a)(3)-(4), 43.60.011: $2.50/gal <=21% ABV, $12.80/gal >21% ABV; bonded warehouse exempt until removed; 2026")]

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard akAlcoholBondedCalc 10 false true false == 0
#guard akAlcoholBondedCalc 10 false true true == 25
#guard akAlcoholBondedCalc 10 true false false == 128

def akExciseF : Family :=
  { name := "Alaska cigarette personal import and alcohol bonded warehouse excises (2026)",
    covers := [],
    run := fun _ g _ => r_akCigaretteExcise g ++ r_akAlcoholBondedExcise g }

-- ============================================================================
-- Multi-state employer UI localization, transfer wage-base credit, mobile-workforce
-- withholding safe harbors, Virginia reciprocity, and MSRRA military spouse
-- duty-station withholding exemption (TY 2025-2026).
-- ============================================================================

/-- Enclosing JSON object containing key `k`: household first, then top-level, then company. -/
def findObj (g : CanonGlobal) (k : String) : Option Json :=
  if has g.household.raw k then some g.household.raw
  else if has g.raw k then some g.raw
  else
    let c := g.raw.getObjValD TaxKernel.K.«company».name
    if has c k then some c else none

/-- Extract a list of strings from a JSON array field. -/
def strListField (j : Json) (k : String) : List String :=
  (arr (j.getObjValD k)).filterMap fun x => match x with | .str s => some s | _ => none

/-- Look up 2026 employer UI `(wageBase, rateE8)` from `PayrollParams26.enabled`. -/
def uiParams26 (st : String) : Option (Int × Int) :=
  match UsGlobal.PayrollParams26.enabled.find? (fun p => p.1 == st) with
  | none => none
  | some (_, pp) =>
    match pp.contribs.find? (fun c => c.program == .ui && c.employer) with
    | none => none
    | some c => some (c.wageBase, c.rateE8)

/-- Progressive bracket tax calculator where `brackets` are `(upperBound, rateBp)` and `topBp` is above last bound. -/
def progTaxBp (inc : Int) (brackets : List (Int × Int)) (topBp : Int) : Int :=
  let rec go (prev : Int) (acc : Int) : List (Int × Int) → Int
    | [] => acc + pos (inc - prev) * topBp
    | (ub, bp) :: rest =>
      let slice := pos (min inc ub - prev)
      go ub (acc + slice * bp) rest
  divR .halfUp (go 0 0 brackets) 10000

-- 1. Four-tier UI localization cascade (Cal. Unemp. Ins. Code §§ 602-603; N.Y. Lab. Law § 511(2)-(3))
-- N.Y. Lab. Law § 511(2)-(3): (1) localized in state; (2) base of operations in state where some service
-- performed; (3) place of direction or control in state where some service performed; (4) employee residence
-- in state where some service performed.
def uiLocalizeState (loc base dir res : String) (workStates : List String) : String :=
  let inWork (s : String) : Bool := s != "" && (workStates.isEmpty || workStates.contains s)
  if loc != "" then loc
  else if inWork base then base
  else if inWork dir then dir
  else if inWork res then res
  else workStates.headD ""

def uiTaxCalc (wages wb rateE8 : Int) : Int :=
  divR .halfUp (min (pos wages) (pos wb) * pos rateE8) 100000000

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard uiLocalizeState "" "" "NY" "NJ" ["NY", "PA", "CT"] == "NY"
#guard uiLocalizeState "" "" "TX" "NJ" ["NJ", "PA"] == "NJ"
#guard uiTaxCalc 80000 17600 4025000 == 708
#guard uiTaxCalc 80000 44800 2682500 == 1202

def r_uiLocalization (g : CanonGlobal) : List Charge :=
  if !yearOk g then [] else
  let oOpt :=
    match findObj g "workStates" with
    | some o => some o
    | none =>
      match findObj g "localizedState" with
      | some o => some o
      | none =>
        match findObj g "baseOfOperationsState" with
        | some o => some o
        | none => findObj g "directionControlState"
  match oOpt with
  | none => []
  | some o =>
    if !TaxKernel.K.«employer».bool o then [] else
    let ws := strListField o "workStates"
    let st := uiLocalizeState (TaxKernel.K.«localizedState».str o) (TaxKernel.K.«baseOfOperationsState».str o)
                (TaxKernel.K.«directionControlState».str o) (TaxKernel.K.«employeeResidence».str o) ws
    if st == "" then [] else
    match uiParams26 st with
    | none => []
    | some (wb, r8) =>
      let wages := pos (TaxKernel.K.«wages».int o)
      let taxable := min wages wb
      let tax := uiTaxCalc wages wb r8
      [charge .sscEmployer s!"Multi-state employer UI localization ({st})" wages (fun _ => taxable) (fun _ => tax)
        (level := .state)
        (statute := s!"Cal. Unemp. Ins. Code §§ 602-603; N.Y. Lab. Law § 511(2)-(3): 4-tier UI localization cascade -> {st} (wage base ${wb}, rate {r8}/1e8); TY {g.year}")]

-- 2. Mid-year transfer SUTA wage-base credit (Cal. Unemp. Ins. Code §§ 930, 930.1, 930.5; N.Y. Lab. Law § 518(1)(a)-(b))
-- Cal. Unemp. Ins. Code § 930.1 / EDD DE 231D: credit granted for wages reported to another state in the same calendar year;
-- N.Y. Lab. Law § 518(1)(a): "The term 'employment' includes ... services constituting employment under any unemployment
-- compensation law of another state".
def uiTransferTaxCalc (newWages priorTaxed wb rateE8 : Int) : Int :=
  let remBase := pos (pos wb - pos priorTaxed)
  let taxable := min (pos newWages) remBase
  divR .halfUp (taxable * pos rateE8) 100000000

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard uiTransferTaxCalc 40000 12800 7000 3400000 == 0
#guard uiTransferTaxCalc 40000 4000 7000 3400000 == 102

def r_uiTransferCredit (g : CanonGlobal) : List Charge :=
  if !yearOk g then [] else
  match findObj g "priorStateUiTaxedWages" with
  | none => []
  | some o =>
    if !TaxKernel.K.«employer».bool o || !TaxKernel.K.«employeeTransferred».bool o then [] else
    let newSt := TaxKernel.K.«newState».str o
    if newSt == "" then [] else
    match uiParams26 newSt with
    | none => []
    | some (wb, r8) =>
      let priorPaid := pos (TaxKernel.K.«priorStateUiTaxedWages».int o)
      let newWages :=
        if TaxKernel.K.«caWages».has o then pos (TaxKernel.K.«caWages».int o)
        else if TaxKernel.K.«newStateWages».has o then pos (TaxKernel.K.«newStateWages».int o)
        else pos (TaxKernel.K.«wages».int o)
      let remBase := pos (wb - priorPaid)
      let taxable := min newWages remBase
      let tax := uiTransferTaxCalc newWages priorPaid wb r8
      [charge .sscEmployer s!"Multi-state employer UI transfer credit ({newSt})" newWages (fun _ => taxable) (fun _ => tax)
        (level := .state)
        (statute := s!"Cal. Unemp. Ins. Code §§ 930, 930.1, 930.5; N.Y. Lab. Law § 518(1)(a)-(b): prior-state UI-taxed wages ${priorPaid} credited against {newSt} ${wb} wage base; TY {g.year}")]

-- 3. New York 14-day nonresident employer wage-withholding safe harbor (20 NYCRR § 171.6(b); TSB-M-12(5)I)
-- TSB-M-12(5)I: "employer withholding on the wages paid to certain nonresident employees whose primary work location
-- is outside of New York State and who are expected to work 14 days or fewer in New York State during the calendar year."
-- N.Y. Tax Law § 601(c)(1)(B)(vi) (2023-2025) and (vii) ("after two thousand twenty-five and before two thousand
-- twenty-seven": 3.90 %, 4.40 %, 5.15 %, 5.40 %, 5.90 %, 6.85 %, 9.65 %, 10.30 %, 10.90 %).
def nyNrWhCalc (days nyWages : Int) (y : Nat := 2025) : Int :=
  if days ≤ 14 then 0 else PayrollEngine26.stepTax (PayrollEngine26.nyRows y) nyWages

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard nyNrWhCalc 10 6000 == 0
#guard nyNrWhCalc 20 10000 == 408

def r_nyNrWithholding14d (g : CanonGlobal) : List Charge :=
  if !yearOk g then [] else
  match findObj g "nyWorkDays" with
  | none => []
  | some o =>
    if !TaxKernel.K.«employer».bool o || TaxKernel.K.«employeeResidence».str o == "NY" then [] else
    let days := pos (TaxKernel.K.«nyWorkDays».int o)
    let totDays := max 1 (TaxKernel.K.«totalWorkDays».int o 260)
    let nyWages :=
      if TaxKernel.K.«annualNyWages».has o then pos (TaxKernel.K.«annualNyWages».int o)
      else divR .halfUp (pos (TaxKernel.K.«wages».int o) * days) totDays
    let wh := nyNrWhCalc days nyWages g.year
    [charge .pit "New York nonresident employer wage withholding" nyWages
      (fun _ => if days ≤ 14 then 0 else nyWages) (fun _ => wh) (level := .state)
      (statute := s!"20 NYCRR § 171.6(b); TSB-M-12(5)I: NY 14-day nonresident employer withholding safe harbor ({days} days); TY {g.year}")]

-- 4. Illinois 30-working-day nonresident mobile-workforce exemption (35 ILCS 5/701(a-5), 5/304(a)(2)(B)(iii), 5/201(b)(5.4))
-- 35 ILCS 5/304(a)(2)(B)(iii): "service is performed within this State for more than 30 working days during the tax year."
def ilNrWhCalc (days ilWages : Int) : Int :=
  if days ≤ 30 then 0 else divR .halfUp (pos ilWages * 495) 10000

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ilNrWhCalc 20 9231 == 0
#guard ilNrWhCalc 52 26000 == 1287

def r_ilNrWithholding30d (g : CanonGlobal) : List Charge :=
  if !yearOk g then [] else
  match findObj g "ilWorkDays" with
  | none => []
  | some o =>
    if !TaxKernel.K.«employer».bool o || TaxKernel.K.«employeeResidence».str o == "IL" then [] else
    let days := pos (TaxKernel.K.«ilWorkDays».int o)
    let totDays := max 1 (TaxKernel.K.«totalWorkDays».int o 260)
    let ilWages :=
      if TaxKernel.K.«annualIlWages».has o then pos (TaxKernel.K.«annualIlWages».int o)
      else divR .halfUp (pos (TaxKernel.K.«wages».int o) * days) totDays
    let wh := ilNrWhCalc days ilWages
    [charge .pit "Illinois nonresident employer wage withholding" ilWages
      (fun _ => if days ≤ 30 then 0 else ilWages) (fun _ => wh) (level := .state)
      (statute := s!"35 ILCS 5/701(a-5), 5/304(a)(2)(B)(iii), 5/201(b)(5.4): IL 30-working-day nonresident withholding exemption ({days} days, 4.95% rate); TY {g.year}")]

-- 5. Connecticut 15-day nonresident wage-withholding and sourcing exemption (Conn. Gen. Stat. § 12-711(b)(2)(A), § 12-700)
-- Conn. Gen. Stat. § 12-711(b)(2)(A): "present in this state for not more than fifteen days during a taxable year
-- shall not constitute income derived from sources within this state."
def ctNrWhCalc (days ctWages : Int) : Int :=
  if days ≤ 15 then 0
  else progTaxBp (pos ctWages) [(10000, 200), (50000, 450), (100000, 550), (200000, 600), (250000, 650), (500000, 690)] 699

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ctNrWhCalc 12 5077 == 0
#guard ctNrWhCalc 26 11000 == 245

def r_ctNrWithholding15d (g : CanonGlobal) : List Charge :=
  if !yearOk g then [] else
  match findObj g "ctWorkDays" with
  | none => []
  | some o =>
    if !TaxKernel.K.«employer».bool o || TaxKernel.K.«employeeResidence».str o == "CT" then [] else
    let days := pos (TaxKernel.K.«ctWorkDays».int o)
    let totDays := max 1 (TaxKernel.K.«totalWorkDays».int o 260)
    let ctWages :=
      if TaxKernel.K.«annualCtWages».has o then pos (TaxKernel.K.«annualCtWages».int o)
      else divR .halfUp (pos (TaxKernel.K.«wages».int o) * days) totDays
    let wh := ctNrWhCalc days ctWages
    [charge .pit "Connecticut nonresident employer wage withholding" ctWages
      (fun _ => if days ≤ 15 then 0 else ctWages) (fun _ => wh) (level := .state)
      (statute := s!"Conn. Gen. Stat. §§ 12-711(b)(2)(A), 12-700: CT 15-day nonresident sourcing and withholding exemption ({days} days); TY {g.year}")]

-- 6. Arizona (<60 days: A.R.S. § 43-403(A)(5), § 43-401(A)) and West Virginia (<=30 days: W. Va. Code § 11-21-31, § 11-21-4h)
-- A.R.S. § 43-403(A)(5): "Physically present in this state for less than sixty days in a calendar year..."
-- W. Va. Code § 11-21-31: exempt for nonresidents performing duties in WV for 30 days or fewer in the calendar year.
def azNrWhCalc (days azWages : Int) : Int :=
  if days < 60 then 0 else divR .halfUp (pos azWages * 200) 10000

def wvNrWhCalc (days wvWages : Int) : Int :=
  if days ≤ 30 then 0
  else progTaxBp (pos wvWages) [(10000, 211), (25000, 281), (40000, 316), (60000, 422)] 458

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard azNrWhCalc 45 17308 == 0
#guard azNrWhCalc 65 25000 == 500
#guard wvNrWhCalc 20 7692 == 0
#guard wvNrWhCalc 52 20000 == 492

def r_azWvNrWithholding (g : CanonGlobal) : List Charge :=
  if !yearOk g then [] else
  let azCh :=
    match findObj g "azWorkDays" with
    | none => []
    | some o =>
      if !TaxKernel.K.«employer».bool o || TaxKernel.K.«employeeResidence».str o == "AZ" then [] else
      let days := pos (TaxKernel.K.«azWorkDays».int o)
      let totDays := max 1 (TaxKernel.K.«totalWorkDays».int o 260)
      let azWages :=
        if TaxKernel.K.«annualAzWages».has o then pos (TaxKernel.K.«annualAzWages».int o)
        else divR .halfUp (pos (TaxKernel.K.«wages».int o) * days) totDays
      let wh := azNrWhCalc days azWages
      [charge .pit "Arizona nonresident employer wage withholding" azWages
        (fun _ => if days < 60 then 0 else azWages) (fun _ => wh) (level := .state)
        (statute := s!"Ariz. Rev. Stat. §§ 43-403(A)(5), 43-401(A): AZ <60-day nonresident withholding safe harbor ({days} days, 2.0% default rate); TY {g.year}")]
  let wvCh :=
    match findObj g "wvWorkDays" with
    | none => []
    | some o =>
      if !TaxKernel.K.«employer».bool o || TaxKernel.K.«employeeResidence».str o == "WV" then [] else
      let days := pos (TaxKernel.K.«wvWorkDays».int o)
      let totDays := max 1 (TaxKernel.K.«totalWorkDays».int o 260)
      let wvWages :=
        if TaxKernel.K.«annualWvWages».has o then pos (TaxKernel.K.«annualWvWages».int o)
        else divR .halfUp (pos (TaxKernel.K.«wages».int o) * days) totDays
      let wh := wvNrWhCalc days wvWages
      [charge .pit "West Virginia nonresident employer wage withholding" wvWages
        (fun _ => if days ≤ 30 then 0 else wvWages) (fun _ => wh) (level := .state)
        (statute := s!"W. Va. Code §§ 11-21-31, 11-21-4h: WV <=30-day nonresident withholding safe harbor ({days} days); TY {g.year}")]
  azCh ++ wvCh

-- 7. Virginia reciprocity withholding exemption (Va. Code §§ 58.1-461, 58.1-320; Form VA-4; Va. Tax Reciprocity)
-- Reciprocal states: DC, KY, MD, PA, WV. With Form VA-4 filed, employer is exempt from VA withholding.
def vaRecipWhCalc (res : String) (va4Filed : Bool) (wages : Int) : Int :=
  let recip := ["DC", "KY", "MD", "PA", "WV"].contains res
  if recip && va4Filed then 0
  else progTaxBp (pos (pos wages - 8750 - 930)) [(3000, 200), (5000, 300), (17000, 500)] 575

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard vaRecipWhCalc "MD" true 90000 == 0
#guard vaRecipWhCalc "NC" false 90000 == 4361

def r_vaReciprocityWh (g : CanonGlobal) : List Charge :=
  if !yearOk g then [] else
  let oOpt :=
    match findObj g "va4Filed" with
    | some o => some o
    | none =>
      match findObj g "workState" with
      | some o => if TaxKernel.K.«workState».str o == "VA" && TaxKernel.K.«employeeResidence».has o then some o else none
      | none => none
  match oOpt with
  | none => []
  | some o =>
    if !TaxKernel.K.«employer».bool o || TaxKernel.K.«workState».str o != "VA" then [] else
    let res := TaxKernel.K.«employeeResidence».str o
    let va4 := TaxKernel.K.«va4Filed».bool o
    let wages := pos (TaxKernel.K.«wages».int o)
    let recip := ["DC", "KY", "MD", "PA", "WV"].contains res
    let wh := vaRecipWhCalc res va4 wages
    [charge .pit "Virginia nonresident employer wage withholding" wages
      (fun _ => if recip && va4 then 0 else pos (wages - 8750 - 930)) (fun _ => wh) (level := .state)
      (statute := s!"Va. Code §§ 58.1-461, 58.1-320; Form VA-4: VA reciprocity withholding exemption for DC/KY/MD/PA/WV commuters (res={res}, va4={va4}); TY {g.year}")]

-- 8. MSRRA military spouse duty-station employer withholding exemption (50 U.S.C. § 4001(a)(2)-(3), (c); IRS Pub. 15)
-- 50 U.S.C. § 4001(c): income of a servicemember's spouse for services performed in a tax jurisdiction shall not
-- be deemed income from sources within that jurisdiction when the spouse elects a non-duty-station domicile.
def r_msrraMilitarySpouseWh (g : CanonGlobal) : List Charge :=
  if !yearOk g then [] else
  match findObj g "militarySpouse" with
  | none => []
  | some o =>
    if !TaxKernel.K.«employer».bool o || !TaxKernel.K.«militarySpouse».bool o then [] else
    let duty := TaxKernel.K.«dutyStationState».str o
    let dom := TaxKernel.K.«electedDomicileState».str o
    if duty == "" || dom == "" || duty == dom then [] else
    let wages := pos (TaxKernel.K.«wages».int o)
    [charge .pit s!"Military spouse duty-station employer withholding ({duty})" wages
      (fun _ => 0) (fun _ => 0) (level := .state)
      (statute := s!"50 U.S.C. § 4001(a)(2)-(3), (c); IRS Pub. 15 (2026): MSRRA duty-station withholding exemption (duty={duty}, domicile={dom}); TY {g.year}")]

def usMultiStatePayrollF : Family :=
  { name := "Multi-state employer UI localization/transfer, mobile-workforce withholding, VA reciprocity, and MSRRA (2025-2026)",
    covers := [],
    run := fun _ g _ =>
      r_uiLocalization g ++ r_uiTransferCredit g ++ r_nyNrWithholding14d g ++
      r_ilNrWithholding30d g ++ r_ctNrWithholding15d g ++ r_azWvNrWithholding g ++
      r_vaReciprocityWh g ++ r_msrraMilitarySpouseWh g }

def families : List Family := [family, alPropertyF, vtIncomeF, coTaxesF, dcMotorFuelF, ndTaxesF, akExciseF, usMultiStatePayrollF]

end UsGlobal.Usb10gTaxes

