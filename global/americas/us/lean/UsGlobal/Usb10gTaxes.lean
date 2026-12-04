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
    if has o "vehicleValue" then "IV"
    else if boolField o "ownerOccupied" || boolField o "homestead" then "III"
    else "II"

private def alClassRatioBp (cls : String) : Int :=
  match cls with
  | "I" => 3000
  | "II" => 2000
  | "III" => 1000
  | "IV" => 1500
  | _ => 2000

private def alHasPropKey (o : Json) : Bool :=
  has o "propertyClass" || has o "marketValue" || has o "appraisedValue" ||
  has o "vehicleValue" || has o "assessedValue" || has o "priorAssessedValue" ||
  has o "homestead"

/-- Compute Alabama 2026 state and local ad valorem property tax (Ala. Code §§ 40-7-2.2, 40-8-1, 40-8-3, 40-9-19 to 40-9-21). -/
def alPropertyCalc26 (o : Json) (adultMaxAge : Int) : Int × Int × Int × Int × String × String :=
  let cls := alNormClass o
  let ratioBp := alClassRatioBp cls
  let mv :=
    if has o "vehicleValue" then pos (intField o "vehicleValue")
    else if has o "marketValue" then pos (intField o "marketValue")
    else pos (intField o "appraisedValue")
  let trueAssessed :=
    if has o "assessedValue" then pos (intField o "assessedValue")
    else divR .halfUp (mv * ratioBp) 10000
  -- 7% annual cap on assessed value increase for Class II and Class III (Ala. Code § 40-7-2.2; Act 2024-344 / HB73; r. 810-4-1-.28)
  let prior := pos (intField o "priorAssessedValue")
  let capExcluded :=
    boolField o "neverAssessed" || boolField o "newImprovement" ||
    boolField o "classChange" || boolField o "taxIncrementDistrict" ||
    (boolField o "ownershipChange" && !(boolField o "familyTransfer" || boolField o "foreclosureRedemption"))
  let capApplies := (cls == "II" || cls == "III") && has o "priorAssessedValue" && prior > 0 && !capExcluded
  let capLimit := ((prior * 107) / 2000) * 20
  let cappedAssessed := if capApplies then min trueAssessed capLimit else trueAssessed
  -- Homestead exemptions (Ala. Code §§ 40-9-19 to 40-9-21; Class III primary residence up to 160 acres)
  let isHomestead := boolField o "homestead"
  let acresOk := !has o "acres" || intField o "acres" <= 160
  let homesteadEligible := isHomestead && cls == "III" && acresOk
  let age := if has o "age" then intField o "age" else adultMaxAge
  let ht := (alStr o "homesteadType").toUpper
  let isDisabled := boolField o "disabled" || boolField o "permanentlyDisabled"
  let isBlind := boolField o "blind"
  let (stTaxable, coTaxable, schTaxable, muTaxable, hCode) :=
    if !homesteadEligible then
      (cappedAssessed, cappedAssessed, cappedAssessed, cappedAssessed, "none")
    else if ht == "H-3" || isDisabled || (age >= 65 && has o "fedTaxableIncome" && intField o "fedTaxableIncome" <= 12000) then
      (0, 0, 0, 0, "H-3")
    else if ht == "BLIND" || isBlind then
      (0, pos (cappedAssessed - 5000), pos (cappedAssessed - 5000), cappedAssessed, "blind")
    else if ht == "H-2" || (age >= 65 && has o "alAgi" && intField o "alAgi" < 12000) then
      (0, pos (cappedAssessed - 5000), pos (cappedAssessed - 5000), cappedAssessed, "H-2")
    else if ht == "H-4" || age >= 65 then
      (0, pos (cappedAssessed - 2000), cappedAssessed, cappedAssessed, "H-4")
    else
      let coEx := if has o "localHomesteadExemption" then min 4000 (pos (intField o "localHomesteadExemption")) else 2000
      (pos (cappedAssessed - 4000), pos (cappedAssessed - coEx), cappedAssessed, cappedAssessed, "H-1")
  -- State levy: 6.5 mills (3.0 school + 1.0 soldier + 2.5 general fund, Ala. Code § 40-8-3)
  let stateTax := divR .halfUp (stTaxable * 65) 10000
  -- County, school and municipal millage (ALDOR Oct 2026 County Millage Rates; tenths of a mill)
  let countyName := alStr o "county"
  let (baseCo10, baseSch10) :=
    match alCountyMillage26 countyName with
    | some p => p
    | none => (0, 0)
  let co10 := if has o "countyMills10" then pos (intField o "countyMills10") else baseCo10
  let sch10 := if has o "schoolMills10" then pos (intField o "schoolMills10") else baseSch10
  let mu10 := if has o "municipalMills10" then pos (intField o "municipalMills10") else 0
  let hasLocal := co10 + sch10 + mu10 > 0
  let localTax := if hasLocal then divR .halfUp (coTaxable * co10 + schTaxable * sch10 + muTaxable * mu10) 10000 else 0
  let grossBase := if has o "assessedValue" then trueAssessed else mv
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
    match input g "alProperty" with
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

def families : List Family := [family, alPropertyF]

end UsGlobal.Usb10gTaxes
