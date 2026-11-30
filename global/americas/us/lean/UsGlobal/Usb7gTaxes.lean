import UsGlobal.Pit

/-!
# WA, FL, US-TR: rules added (30 Nov 2026)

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
def input (g : CanonGlobal) (k : String) : Option Json :=
  if has g.household.raw k then some (g.household.raw.getObjValD k)
  else if has g.raw k then some (g.raw.getObjValD k)
  else
    let c := g.raw.getObjValD "company"
    if has c k then some (c.getObjValD k) else none

/-- `x` times a rate in basis points (100 = 1 %), rounded half up; negative bases count as 0. -/
def bpOf (x r : Int) : Int := divR .halfUp (pos x * r) 10000

/-! ## Rules: assembled by uscov/assemble.py; snippets in rowtasks/usb7g/ -/

-- snippet 01ad5350
-- USC-FL-01ad5350 | Fla. Stat. §§ 201.02(1)(a), 201.031(1)
def r_01ad5350 (g : CanonGlobal) : List Charge :=
  match input g "flMiamiDadeDeed" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let rateCents : Int := if boolField o "singleFamily" then 60 else 105
    [charge .transactions s!"Florida Miami-Dade deed tax and surtax" (pos (intField o "consideration")) id
       (fun (x : Int) => ((x + 99) / 100) * rateCents / 100)
       (level := .state) (statute := s!"Fla. Stat. §§ 201.02(1)(a), 201.031(1); {g.year}")]

-- snippet 25ea16c8
-- USC-US-TR-25ea16c8 | ORS 267.385; TriMet Code Ch. 13
def r_25ea16c8 (g : CanonGlobal) : List Charge :=
  match input g "orTriMetEmployerPayroll" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .sscEmployer s!"Oregon TriMet employer payroll tax" (pos (intField o "employerPayroll")) id
       (fun (x : Int) => x * 8237 / 1000000)
       (level := .local) (statute := s!"ORS 267.385; TriMet Code Ch. 13; {g.year}")]

-- snippet 2eac79ca
-- USC-US-TR-2eac79ca | N.Y. Tax Law § 801(a)(1)
def r_2eac79ca (g : CanonGlobal) : List Charge :=
  match input g "nyMctmtCombinedThreshold" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let z1 := pos (intField o "z1Payroll")
    let z2 := pos (intField o "z2Payroll")
    let combined := z1 + z2
    if combined <= 312500 then [] else
    let preJuly2025 := g.year == 2025 && pos (intField o "quarter") <= 2
    let z1Rate : Int :=
      if preJuly2025 then (if z1 <= 375000 then 110 else if z1 <= 437500 then 230 else 600)
      else (if z1 <= 375000 then 55 else if z1 <= 437500 then 115 else if z1 <= 2500000 then 600 else 895)
    let z2Rate : Int :=
      if preJuly2025 then (if z2 <= 375000 then 110 else if z2 <= 437500 then 230 else 340)
      else (if z2 <= 375000 then 55 else if z2 <= 437500 then 115 else if z2 <= 2500000 then 340 else 635)
    [charge .sscEmployer s!"New York MCTMT employer payroll tax" combined id
       (fun _ => z1 * z1Rate / 100000 + z2 * z2Rate / 100000)
       (level := .local) (statute := s!"N.Y. Tax Law § 801(a)(1); {g.year}")]

-- snippet 31868a85
-- USC-FL-31868a85 | Fla. Stat. § 201.02(2),(4)
def r_31868a85 (g : CanonGlobal) : List Charge :=
  match input g "flCoopLandTrustTransfer" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .transactions s!"Florida cooperative and land trust transfer tax" (pos (intField o "consideration")) id
       (fun (x : Int) => ((x + 99) / 100) * 70 / 100)
       (level := .state) (statute := s!"Fla. Stat. § 201.02(2),(4); {g.year}")]

-- snippet 3dce95cd
-- USC-US-TR-3dce95cd | ORS 320.550
def r_3dce95cd (g : CanonGlobal) : List Charge :=
  match input g "orTransitWithholdingPenalty" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    if !boolField o "knowingFailureToWithhold" then [] else
    [charge .other s!"Oregon transit withholding penalty" (pos (intField o "employees")) id
       (fun (x : Int) => min (x * 250) 25000)
       (level := .state) (statute := s!"ORS 320.550; {g.year}")]

-- snippet 48c9fd98
-- USC-FL-48c9fd98 | Fla. Stat. § 201.02(8),(9),(11)
def r_48c9fd98 (g : CanonGlobal) : List Charge :=
  match input g "flSpecialDeedBase" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    if boolField o "employeeRelocationExempt" then [] else
    let bid := pos (intField o "foreclosureBid")
    let base := if bid > 0 then bid else pos (intField o "consideration")
    let gross := base + pos (intField o "forgivenMortgageDebt")
    [charge .transactions s!"Florida short sale and foreclosure deed tax" gross (fun _ => base)
       (fun (x : Int) => ((x + 99) / 100) * 70 / 100)
       (level := .state) (statute := s!"Fla. Stat. § 201.02(8),(9),(11); {g.year}")]

-- snippet c2b7469f
-- USC-FL-c2b7469f | Fla. Stat. § 201.02(1)(a)
def r_c2b7469f (g : CanonGlobal) : List Charge :=
  match input g "flDeedConsideration" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let base := pos (intField o "consideration") + pos (intField o "unassumedMortgage") + pos (intField o "exchangeFmv")
    [charge .transactions s!"Florida deed documentary stamp tax" base id
       (fun (x : Int) => ((x + 99) / 100) * 70 / 100)
       (level := .state) (statute := s!"Fla. Stat. § 201.02(1)(a); {g.year}")]

-- snippet d125f390
-- USC-FL-d125f390 | Fla. Stat. § 201.08(1)
def r_d125f390 (g : CanonGlobal) : List Charge :=
  match input g "flPromissoryNoteStamp" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Florida promissory note documentary stamp tax" (pos (intField o "promissoryNoteAmount")) id
       (fun (x : Int) => min (((x + 99) / 100) * 35 / 100) 2450)
       (level := .state) (statute := s!"Fla. Stat. § 201.08(1); {g.year}")]

-- snippet d797d414
-- USC-FL-d797d414 | Fla. Stat. § 201.02(7)(a)-(b)
def r_d797d414 (g : CanonGlobal) : List Charge :=
  match input g "flMaritalHomesteadDeed" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let gross := pos (intField o "dissolutionMaritalHome") + pos (intField o "interspousalHomesteadMortgage") + pos (intField o "nonExemptConsideration")
    let taxable := pos (intField o "nonExemptConsideration")
    if taxable == 0 then [] else
    [charge .transactions s!"Florida marital and homestead deed tax" gross (fun _ => taxable)
       (fun (x : Int) => ((x + 99) / 100) * 70 / 100)
       (level := .state) (statute := s!"Fla. Stat. § 201.02(7)(a)-(b); {g.year}")]

-- snippet ddb7da6b
-- USC-FL-ddb7da6b | Fla. Stat. § 201.02(1)(c)
def r_ddb7da6b (g : CanonGlobal) : List Charge :=
  match input g "flTrustEntityConversion" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .transactions s!"Florida trust conversion documentary stamp tax" (pos (intField o "propertyFmv")) id
       (fun (x : Int) => ((x + 99) / 100) * 70 / 100)
       (level := .state) (statute := s!"Fla. Stat. § 201.02(1)(c); {g.year}")]

-- snippet e5b90b19
-- USC-US-TR-e5b90b19 | N.Y. Tax Law § 800(a)
def r_e5b90b19 (g : CanonGlobal) : List Charge :=
  match input g "nyMctmtZones" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let z1 := pos (intField o "z1Payroll")
    let z2 := pos (intField o "z2Payroll")
    let combined := z1 + z2
    if combined <= 312500 then [] else
    let preJuly2025 := g.year == 2025 && pos (intField o "quarter") <= 2
    let z1Rate : Int :=
      if preJuly2025 then (if z1 <= 375000 then 110 else if z1 <= 437500 then 230 else 600)
      else (if z1 <= 375000 then 55 else if z1 <= 437500 then 115 else if z1 <= 2500000 then 600 else 895)
    let z2Rate : Int :=
      if preJuly2025 then (if z2 <= 375000 then 110 else if z2 <= 437500 then 230 else 340)
      else (if z2 <= 375000 then 55 else if z2 <= 437500 then 115 else if z2 <= 2500000 then 340 else 635)
    [charge .sscEmployer s!"New York MCTMT zone payroll tax" combined id
       (fun _ => z1 * z1Rate / 100000 + z2 * z2Rate / 100000)
       (level := .local) (statute := s!"N.Y. Tax Law § 800(a); {g.year}")]

-- snippet e82128da
-- USC-FL-e82128da | Fla. Stat. § 201.08(1)
def r_e82128da (g : CanonGlobal) : List Charge :=
  match input g "flMortgageStamp" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Florida mortgage documentary stamp tax" (pos (intField o "mortgageAmount")) id
       (fun (x : Int) => ((x + 99) / 100) * 35 / 100)
       (level := .state) (statute := s!"Fla. Stat. § 201.08(1); {g.year}")]

-- snippet e99260fe
-- USC-FL-e99260fe | Fla. Stat. § 201.02(5)
def r_e99260fe (g : CanonGlobal) : List Charge :=
  match input g "flPartnershipRealtyDist" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let base := if boolField o "nonContributingPartner" then pos (intField o "consideration") else pos (intField o "nonRecourseMortgage")
    if base == 0 then [] else
    [charge .transactions s!"Florida partnership realty conveyance tax" base id
       (fun (x : Int) => ((x + 99) / 100) * 70 / 100)
       (level := .state) (statute := s!"Fla. Stat. § 201.02(5); {g.year}")]

-- snippet ebc0dce1
-- USC-US-TR-ebc0dce1 | ORS 267.385; TriMet Code Ch. 14
def r_ebc0dce1 (g : CanonGlobal) : List Charge :=
  match input g "orTriMetSelfEmployment" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .sscEmployee s!"Oregon TriMet self-employment tax" (pos (intField o "netSelfEmploymentEarnings")) id
       (fun (x : Int) => x * 8237 / 1000000)
       (level := .local) (statute := s!"ORS 267.385; TriMet Code Ch. 14; {g.year}")]

-- snippet 00ede426
-- USC-FL-00ede426 | Fla. Stat. § 212.05(1)(a)
def r_00ede426 (g : CanonGlobal) : List Charge :=
  match input g "flRetailSales" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Florida retail sales and use tax" (pos (intField o "taxableSales")) id (fun x => x * 600 / 10000)
       (level := .state) (statute := s!"Fla. Stat. § 212.05(1)(a); {g.year}")]

-- snippet 042649b1
-- USC-US-TR-042649b1 | N.Y. Tax Law § 801(a)(1)
def r_042649b1 (g : CanonGlobal) : List Charge :=
  match input g "nyMctmtZ1Tier3PreJuly2025" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    if g.year != 2025 || pos (intField o "quarter") > 2 then [] else
    let pay := pos (intField o "quarterlyPayroll")
    if pay <= 437500 then [] else
    [charge .sscEmployer s!"New York MCTMT Zone 1 tier 3 tax" pay id (fun x => x * 60 / 10000)
       (level := .local) (statute := s!"N.Y. Tax Law § 801(a)(1); {g.year}")]

-- snippet 12c93a19
-- USC-FL-12c93a19 | Fla. Stat. § 212.055(1),(12)
def r_12c93a19 (g : CanonGlobal) : List Charge :=
  match input g "flCountySalesSurtax" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    if boolField o "repealed" then [] else
    let rawBp := pos (intField o "rateBp")
    let rateBp := if rawBp == 0 then 100 else min rawBp 100
    [charge .salesTax s!"Florida county discretionary sales surtax" (pos (intField o "taxableSales")) id (fun x => x * rateBp / 10000)
       (level := .local) (statute := s!"Fla. Stat. § 212.055(1),(12); {g.year}")]

-- snippet 2f627631
-- USC-FL-2f627631 | Fla. Stat. § 212.05(1)(a)1.b.
def r_2f627631 (g : CanonGlobal) : List Charge :=
  match input g "flMobileHomeSales" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Florida new mobile home sales tax" (pos (intField o "newMobileHomePurchase")) id (fun x => x * 300 / 10000)
       (level := .state) (statute := s!"Fla. Stat. § 212.05(1)(a)1.b.; {g.year}")]

-- snippet 40c7cce5
-- USC-US-TR-40c7cce5 | ORS 320.550(1)
def r_40c7cce5 (g : CanonGlobal) : List Charge :=
  match input g "orStateTransit2025" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .sscEmployee s!"Oregon statewide transit tax" (pos (intField o "wages")) id (fun x => x * 10 / 10000)
       (level := .state) (statute := s!"ORS 320.550(1); {g.year}")]

-- snippet 4382becc
-- USC-US-TR-4382becc | N.Y. Tax Law § 801(a)(1)
def r_4382becc (g : CanonGlobal) : List Charge :=
  match input g "nyMctmtZ2Tier1PreJuly2025" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    if g.year != 2025 || pos (intField o "quarter") > 2 then [] else
    let pay := pos (intField o "quarterlyPayroll")
    if pay <= 312500 || pay > 375000 then [] else
    [charge .sscEmployer s!"New York MCTMT Zone 2 tier 1 tax" pay id (fun x => x * 11 / 10000)
       (level := .local) (statute := s!"N.Y. Tax Law § 801(a)(1); {g.year}")]

-- snippet 63594f76
-- USC-US-TR-63594f76 | N.Y. Tax Law § 801(a)(1)
def r_63594f76 (g : CanonGlobal) : List Charge :=
  match input g "nyMctmtZ2Tier3PreJuly2025" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    if g.year != 2025 || pos (intField o "quarter") > 2 then [] else
    let pay := pos (intField o "quarterlyPayroll")
    if pay <= 437500 then [] else
    [charge .sscEmployer s!"New York MCTMT Zone 2 tier 3 tax" pay id (fun x => x * 34 / 10000)
       (level := .local) (statute := s!"N.Y. Tax Law § 801(a)(1); {g.year}")]

-- snippet 6a3600ab
-- USC-FL-6a3600ab | Fla. Stat. § 196.031(7)
def r_6a3600ab (g : CanonGlobal) : List Charge :=
  match input g "flDamagedHomestead" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let assessed := pos (intField o "assessedValue")
    let keepsExemption := !boolField o "homesteadDamagedUninhabitable" || (boolField o "intendsToRebuild" && pos (intField o "yearsSinceDamage") <= 5)
    let ex := if keepsExemption then pos (intField o "homesteadExemption") else 0
    let rateBp := pos (intField o "millageBp")
    [charge .propertyRecurrent s!"Florida damaged homestead property tax" assessed (fun x => max (x - ex) 0) (fun x => x * rateBp / 10000)
       (level := .local) (statute := s!"Fla. Stat. § 196.031(7); {g.year}")]

-- snippet 6a5f839e
-- USC-US-TR-6a5f839e | N.Y. Tax Law § 801(a)(1)
def r_6a5f839e (g : CanonGlobal) : List Charge :=
  match input g "nyMctmtZ2Tier4PostJuly2025" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let q := pos (intField o "quarter")
    if g.year == 2025 && q > 0 && q < 3 then [] else
    let pay := pos (intField o "quarterlyPayroll")
    if pay <= 2500000 then [] else
    [charge .sscEmployer s!"New York MCTMT Zone 2 top tier tax" pay id (fun x => x * 635 / 100000)
       (level := .local) (statute := s!"N.Y. Tax Law § 801(a)(1); {g.year}")]

-- snippet 702fa8a5
-- USC-US-TR-702fa8a5 | N.Y. Tax Law § 801(a)(1)
def r_702fa8a5 (g : CanonGlobal) : List Charge :=
  match input g "nyMctmtZ1Tier3PostJuly2025" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let q := pos (intField o "quarter")
    if g.year == 2025 && q > 0 && q < 3 then [] else
    let pay := pos (intField o "quarterlyPayroll")
    if pay <= 437500 || pay > 2500000 then [] else
    [charge .sscEmployer s!"New York MCTMT Zone 1 tier 3 standard tax" pay id (fun x => x * 60 / 10000)
       (level := .local) (statute := s!"N.Y. Tax Law § 801(a)(1); {g.year}")]

-- snippet 75617927
-- USC-US-TR-75617927 | N.Y. Tax Law § 801(a)(1)
def r_75617927 (g : CanonGlobal) : List Charge :=
  match input g "nyMctmtZ2Tier1PostJuly2025" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let q := pos (intField o "quarter")
    if g.year == 2025 && q > 0 && q < 3 then [] else
    let pay := pos (intField o "quarterlyPayroll")
    if pay <= 312500 || pay > 375000 then [] else
    [charge .sscEmployer s!"New York MCTMT Zone 2 reduced tier 1 tax" pay id (fun x => x * 55 / 100000)
       (level := .local) (statute := s!"N.Y. Tax Law § 801(a)(1); {g.year}")]

-- snippet 7ab2ed43
-- USC-US-TR-7ab2ed43 | N.Y. Tax Law § 801(a)(1)
def r_7ab2ed43 (g : CanonGlobal) : List Charge :=
  match input g "nyMctmtZ1Tier2PreJuly2025" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let pay := pos (intField o "quarterlyPayroll")
    if pay <= 375000 || pay > 437500 then [] else
    [charge .sscEmployer s!"New York MCTMT Zone 1 tier 2 tax" pay id (fun x => x * 23 / 10000)
       (level := .local) (statute := s!"N.Y. Tax Law § 801(a)(1); {g.year}")]

-- snippet 7b9c38a0
-- USC-FL-7b9c38a0 | Fla. Stat. § 201.02(1)(b)
def r_7b9c38a0 (g : CanonGlobal) : List Charge :=
  match input g "flConduitEntityTransfer" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    if pos (intField o "yearsHeld") > 3 then [] else
    let rawShare := pos (intField o "realtyShareBp")
    let shareBp := if rawShare == 0 then 10000 else min rawShare 10000
    let base := (pos (intField o "consideration")) * shareBp / 10000
    [charge .transactions s!"Florida conduit entity transfer tax" base id
       (fun (x : Int) => ((x + 99) / 100) * 70 / 100)
       (level := .state) (statute := s!"Fla. Stat. § 201.02(1)(b); {g.year}")]

-- snippet 91a0b9aa
-- USC-FL-91a0b9aa | Fla. Stat. § 196.031(8)
def r_91a0b9aa (g : CanonGlobal) : List Charge :=
  match input g "flHomesteadExemptionOrder" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let assessed := pos (intField o "assessedValue")
    let hsEx := pos (intField o "homesteadExemption")
    let otherEx := pos (intField o "otherExemption")
    let rateBp := pos (intField o "millageBp")
    [charge .propertyRecurrent s!"Florida ordered-exemption property tax" assessed (fun x => max (max (x - hsEx) 0 - otherEx) 0) (fun x => x * rateBp / 10000)
       (level := .local) (statute := s!"Fla. Stat. § 196.031(8); {g.year}")]

-- snippet 992e5972
-- USC-US-TR-992e5972 | N.Y. Tax Law § 801(a)(1)
def r_992e5972 (g : CanonGlobal) : List Charge :=
  match input g "nyMctmtZ1Tier4PostJuly2025" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let q := pos (intField o "quarter")
    if g.year == 2025 && q > 0 && q < 3 then [] else
    if boolField o "localGovEmployer" then [] else
    let pay := pos (intField o "quarterlyPayroll")
    if pay <= 2500000 then [] else
    [charge .sscEmployer s!"New York MCTMT Zone 1 top tier tax" pay id (fun x => x * 895 / 100000)
       (level := .local) (statute := s!"N.Y. Tax Law § 801(a)(1); {g.year}")]

-- snippet 9fd25119
-- USC-FL-9fd25119 | Fla. Stat. § 193.155
def r_9fd25119 (g : CanonGlobal) : List Charge :=
  match input g "flSaveOurHomes" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let prior := pos (intField o "priorAssessedValue")
    let justVal := pos (intField o "justValue")
    let capBp := min 300 (pos (intField o "cpiBp"))
    let cappedAssessed := min justVal (prior + prior * capBp / 10000)
    let rateBp := pos (intField o "millageBp")
    [charge .propertyRecurrent s!"Florida Save Our Homes property tax" justVal (fun _ => cappedAssessed) (fun x => x * rateBp / 10000)
       (level := .local) (statute := s!"Fla. Stat. § 193.155; {g.year}")]

-- snippet a2c4126f
-- USC-US-TR-a2c4126f | N.Y. Tax Law § 800(b)
def r_a2c4126f (g : CanonGlobal) : List Charge :=
  match input g "nyMctmtZ2LocalGovExemption" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let q := pos (intField o "quarter")
    let postJuly2025 := !(g.year == 2025 && q > 0 && q < 3)
    let isLocalGov := boolField o "localGovEmployer"
    let localGovPay := pos (intField o "localGovQuarterlyPayroll") + (if isLocalGov then pos (intField o "quarterlyPayroll") else 0)
    let otherPay := pos (intField o "otherZone2Payroll") + (if !isLocalGov then pos (intField o "quarterlyPayroll") else 0)
    let gross := localGovPay + otherPay
    let taxable := (if postJuly2025 then 0 else localGovPay) + otherPay
    if taxable <= 312500 then [] else
    let rBp :=
      if taxable <= 375000 then 11
      else if taxable <= 437500 then 23
      else 34
    [charge .sscEmployer s!"New York MCTMT Zone 2 local government exemption tax" gross (fun _ => taxable)
       (fun x => x * rBp / 10000)
       (level := .local) (statute := s!"N.Y. Tax Law § 800(b); {g.year}")]

-- snippet a6115375
-- USC-US-TR-a6115375 | ORS 320.550; ORS 316.162
def r_a6115375 (g : CanonGlobal) : List Charge :=
  match input g "orTransitWageScope" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let wages := pos (intField o "wages")
    let gross := wages + pos (intField o "selfEmploymentIncome")
    [charge .sscEmployee s!"Oregon transit employee wage tax" gross (fun _ => wages) (fun x => x * 10 / 10000)
       (level := .state) (statute := s!"ORS 320.550; ORS 316.162; {g.year}")]

-- snippet a9922bc1
-- USC-US-TR-a9922bc1 | ORS 320.550(3)-(5)
def r_a9922bc1 (g : CanonGlobal) : List Charge :=
  match input g "orTransitDirectPay" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    if !boolField o "resident" || boolField o "employerWithheld" then [] else
    [charge .sscEmployee s!"Oregon resident direct-pay transit tax" (pos (intField o "wages")) id (fun x => x * 10 / 10000)
       (level := .state) (statute := s!"ORS 320.550(3)-(5); {g.year}")]

-- snippet ade92848
-- USC-FL-ade92848 | Fla. Stat. § 212.05
def r_ade92848 (g : CanonGlobal) : List Charge :=
  match input g "flBoatSalesRepair" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let purchase := pos (intField o "boatPurchase")
    let repair := pos (intField o "boatRepair")
    [charge .salesTax s!"Florida boat sales and repair tax" (purchase + repair) id
       (fun _ => min (purchase * 600 / 10000) 18000 + min (repair * 600 / 10000) 60000)
       (level := .state) (statute := s!"Fla. Stat. § 212.05; {g.year}")]

-- snippet c1a37883
-- USC-US-TR-c1a37883 | N.Y. Tax Law § 801(a)(1)
def r_c1a37883 (g : CanonGlobal) : List Charge :=
  match input g "nyMctmtZ2Tier2PostJuly2025" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let q := pos (intField o "quarter")
    if g.year == 2025 && q > 0 && q < 3 then [] else
    let pay := pos (intField o "quarterlyPayroll")
    if pay <= 375000 || pay > 437500 then [] else
    [charge .sscEmployer s!"New York MCTMT Zone 2 reduced tier 2 tax" pay id (fun x => x * 115 / 100000)
       (level := .local) (statute := s!"N.Y. Tax Law § 801(a)(1); {g.year}")]

-- snippet d99934ce
-- USC-US-TR-d99934ce | N.Y. Tax Law § 801(a)(1)
def r_d99934ce (g : CanonGlobal) : List Charge :=
  match input g "nyMctmtZ2Tier3PostJuly2025" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let q := pos (intField o "quarter")
    if g.year == 2025 && q > 0 && q < 3 then [] else
    let pay := pos (intField o "quarterlyPayroll")
    if pay <= 437500 || pay > 2500000 then [] else
    [charge .sscEmployer s!"New York MCTMT Zone 2 tier 3 standard tax" pay id (fun x => x * 34 / 10000)
       (level := .local) (statute := s!"N.Y. Tax Law § 801(a)(1); {g.year}")]

-- snippet e0f720c7
-- USC-US-TR-e0f720c7 | N.Y. Tax Law § 801(a)(1)
def r_e0f720c7 (g : CanonGlobal) : List Charge :=
  match input g "nyMctmtZ1LocalGovCap" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let q := pos (intField o "quarter")
    if g.year == 2025 && q > 0 && q < 3 then [] else
    let pay := pos (intField o "quarterlyPayroll")
    if pay <= 2500000 then [] else
    let ratePer100k := if boolField o "localGovEmployer" then 600 else 895
    [charge .sscEmployer s!"New York MCTMT Zone 1 local government capped tax" pay id (fun x => x * ratePer100k / 100000)
       (level := .local) (statute := s!"N.Y. Tax Law § 801(a)(1); {g.year}")]

-- snippet e740bfc0
-- USC-US-TR-e740bfc0 | N.Y. Tax Law § 801(a)(1)
def r_e740bfc0 (g : CanonGlobal) : List Charge :=
  match input g "nyMctmtZ1Tier1PreJuly2025" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let pay := pos (intField o "quarterlyPayroll")
    if pay <= 312500 || pay > 375000 then [] else
    [charge .sscEmployer s!"New York MCTMT Zone 1 tier 1 tax" pay id (fun x => x * 11 / 10000)
       (level := .local) (statute := s!"N.Y. Tax Law § 801(a)(1); {g.year}")]

-- snippet eba773f1
-- USC-US-TR-eba773f1 | N.Y. Tax Law § 801(a)(1)
def r_eba773f1 (g : CanonGlobal) : List Charge :=
  match input g "nyMctmtZ2Tier2PreJuly2025" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    if g.year != 2025 || pos (intField o "quarter") > 2 then [] else
    let pay := pos (intField o "quarterlyPayroll")
    if pay <= 375000 || pay > 437500 then [] else
    [charge .sscEmployer s!"New York MCTMT Zone 2 tier 2 tax" pay id (fun x => x * 23 / 10000)
       (level := .local) (statute := s!"N.Y. Tax Law § 801(a)(1); {g.year}")]

-- snippet ec96723f
-- USC-US-TR-ec96723f | ORS 320.550(1)-(2)
def r_ec96723f (g : CanonGlobal) : List Charge :=
  match input g "orTransitSourcing" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let base := if boolField o "resident" then pos (intField o "wages") else pos (intField o "oregonWages")
    [charge .sscEmployee s!"Oregon transit wage sourcing tax" base id (fun x => x * 10 / 10000)
       (level := .state) (statute := s!"ORS 320.550(1)-(2); {g.year}")]

-- snippet f63d5c17
-- USC-US-TR-f63d5c17 | ORS 320.550(1)
def r_f63d5c17 (g : CanonGlobal) : List Charge :=
  match input g "orStateTransit2026" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .sscEmployee s!"Oregon statewide transit tax" (pos (intField o "wages")) id (fun x => x * 10 / 10000)
       (level := .state) (statute := s!"ORS 320.550(1); {g.year}")]

-- snippet f75142ee
-- USC-FL-f75142ee | Fla. Stat. § 196.031(6)
def r_f75142ee (g : CanonGlobal) : List Charge :=
  match input g "flHomesteadDualResidency" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let assessed := pos (intField o "assessedValue")
    let ex := if boolField o "otherStateHomesteadExemption" then 0 else pos (intField o "homesteadExemption")
    let rateBp := pos (intField o "millageBp")
    [charge .propertyRecurrent s!"Florida homestead property tax" assessed (fun x => max (x - ex) 0) (fun x => x * rateBp / 10000)
       (level := .local) (statute := s!"Fla. Stat. § 196.031(6); {g.year}")]

-- snippet fcc4e46a
-- USC-US-TR-fcc4e46a | N.Y. Tax Law § 801(a)(1)
def r_fcc4e46a (g : CanonGlobal) : List Charge :=
  match input g "nyMctmtZ1Tier1PostJuly2025" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let q := pos (intField o "quarter")
    if g.year == 2025 && q > 0 && q < 3 then [] else
    let pay := pos (intField o "quarterlyPayroll")
    if pay <= 312500 || pay > 375000 then [] else
    [charge .sscEmployer s!"New York MCTMT Zone 1 reduced tier 1 tax" pay id (fun x => x * 55 / 100000)
       (level := .local) (statute := s!"N.Y. Tax Law § 801(a)(1); {g.year}")]

-- snippet fd60e6fb
-- USC-US-TR-fd60e6fb | N.Y. Tax Law § 801(a)(1)
def r_fd60e6fb (g : CanonGlobal) : List Charge :=
  match input g "nyMctmtZ1Tier2PostJuly2025" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let q := pos (intField o "quarter")
    if g.year == 2025 && q > 0 && q < 3 then [] else
    let pay := pos (intField o "quarterlyPayroll")
    if pay <= 375000 || pay > 437500 then [] else
    [charge .sscEmployer s!"New York MCTMT Zone 1 reduced tier 2 tax" pay id (fun x => x * 115 / 100000)
       (level := .local) (statute := s!"N.Y. Tax Law § 801(a)(1); {g.year}")]

def family : Family :=
  { name := "1200 usb7g rules (stated amounts)",
    covers := [],
    run := fun _ g _ => r_01ad5350 g ++ r_25ea16c8 g ++ r_2eac79ca g ++ r_31868a85 g ++ r_3dce95cd g ++ r_48c9fd98 g ++ r_c2b7469f g ++ r_d125f390 g ++ r_d797d414 g ++ r_ddb7da6b g ++ r_e5b90b19 g ++ r_e82128da g ++ r_e99260fe g ++ r_ebc0dce1 g ++ r_00ede426 g ++ r_042649b1 g ++ r_12c93a19 g ++ r_2f627631 g ++ r_40c7cce5 g ++ r_4382becc g ++ r_63594f76 g ++ r_6a3600ab g ++ r_6a5f839e g ++ r_702fa8a5 g ++ r_75617927 g ++ r_7ab2ed43 g ++ r_7b9c38a0 g ++ r_91a0b9aa g ++ r_992e5972 g ++ r_9fd25119 g ++ r_a2c4126f g ++ r_a6115375 g ++ r_a9922bc1 g ++ r_ade92848 g ++ r_c1a37883 g ++ r_d99934ce g ++ r_e0f720c7 g ++ r_e740bfc0 g ++ r_eba773f1 g ++ r_ec96723f g ++ r_f63d5c17 g ++ r_f75142ee g ++ r_fcc4e46a g ++ r_fd60e6fb g }

def families : List Family := [family]

end UsGlobal.Usb7gTaxes
