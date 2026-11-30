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

def family : Family :=
  { name := "1200 usb7g rules (stated amounts)",
    covers := [],
    run := fun _ g _ => r_01ad5350 g ++ r_25ea16c8 g ++ r_2eac79ca g ++ r_31868a85 g ++ r_3dce95cd g ++ r_48c9fd98 g ++ r_c2b7469f g ++ r_d125f390 g ++ r_d797d414 g ++ r_ddb7da6b g ++ r_e5b90b19 g ++ r_e82128da g ++ r_e99260fe g ++ r_ebc0dce1 g }

def families : List Family := [family]

end UsGlobal.Usb7gTaxes
