import CnGlobal.QualificationFacts
import TaxKernel.Global
import TaxKernel.Keys

/-!
Explicit company qualification evidence. EIT Law art.28; Implementing Regulations
art.93; Guo Ke Fa Huo [2016]32 arts.2,9-13,16-19; Notice2023 No12 III,V.
Absent/null records preserve the released API. This country-local reader uses only
current kernel structures. Income components remain unchanged. Unknown/invalid
records do not establish preferential entitlement and are reported as grade C.
-/
namespace CnGlobal.Qualification
open Lean TaxKernel TaxKernel.Global CnQualification

structure Evidence where
  decision : Decision := .unknown
  invalid : Bool := false
  reason : String := "incomplete evidence"

def present (j : Json) (k : String) : Bool :=
  match j.getObjVal? k with | .ok .null => false | .ok _ => true | _ => false

def object (j : Json) : Except String Unit :=
  match j with | .obj _ => pure () | _ => throw "invalid: expected object"

def number (j : Json) (k : String) : Except String Int := do
  if !present j k then throw s!"unknown: missing {k}"
  let n ← (j.getObjValD k).getInt?.mapError (fun _ => s!"invalid: {k} must be an integer")
  if n < 0 then throw s!"invalid: negative {k}"
  pure n

def textField (j : Json) (k : String) : Except String String := do
  if !present j k then throw s!"unknown: missing {k}"
  (j.getObjValD k).getStr?.mapError (fun _ => s!"invalid: {k} must be text")

def enumDecision (j : Json) (k : String) (yes no : String) : Except String Decision := do
  if !present j k then return .unknown
  let s ← textField j k
  if s == yes then return .accepted
  if s == no then return .rejected
  if s == "unknown" || (s == "pending" && k == "status") then return .unknown
  throw s!"invalid: unrecognized {k}"

def boolDecision (j : Json) (k : String) : Except String Decision := do
  if !present j k then return .unknown
  match j.getObjValD k with
  | .bool b => pure (if b then .accepted else .rejected)
  | _ => throw s!"invalid: {k} must be Boolean"

def dateParts (s : String) : Option (Nat × Nat × Nat) := do
  let ps := s.splitOn "-"
  if ps.length != 3 || s.length != 10 || (ps[0]?.getD "").length != 4 || (ps[1]?.getD "").length != 2 || (ps[2]?.getD "").length != 2 then none else do
  let y ← ps[0]?.bind String.toNat?
  let m ← ps[1]?.bind String.toNat?
  let d ← ps[2]?.bind String.toNat?
  let leap := y % 400 == 0 || (y % 4 == 0 && y % 100 != 0)
  let days := if m == 2 then (if leap then 29 else 28) else if [4,6,9,11].contains m then 30 else 31
  if y < 1900 || m < 1 || m > 12 || d < 1 || d > days then none else some (y,m,d)

def dateField (j : Json) (k : String) : Except String (Nat × Nat × Nat) := do
  let s ← textField j k
  match dateParts s with | some d => pure d | none => throw s!"invalid: {k} must be an ISO date"

def dateKey (d : Nat × Nat × Nat) : Nat := d.1 * 10000 + d.2.1 * 100 + d.2.2

def parsePeriod (j : Json) : Except String Period := do
  object j
  let y ← number j "year"
  let sales ← number j "salesRevenue"
  let total ← number j "totalIncome"
  let qualifying ← number j "qualifyingIncome"
  let research ← number j "researchExpense"
  let domestic ← number j "domesticResearchExpense"
  let staff ← number j "staffCount"
  let scientific ← number j "researchStaffCount"
  let p : Period := { year := y.toNat, salesRevenue := sales, totalIncome := total, qualifyingIncome := qualifying, researchExpense := research, domesticResearchExpense := domestic, staffCount := staff, researchStaffCount := scientific }
  if !validPeriod p then throw "invalid: component exceeds its total"
  pure p

def periodDecision (j : Json) : Except String Decision := do
  let application ← dateField j "applicationDate"
  let registered ← dateField j "registrationDate"
  let operating ← dateField j "operatingStartDate"
  if dateKey operating < dateKey registered || dateKey operating > dateKey application then
    throw "invalid: operating date outside registration/application interval"
  let anniversary := (registered.1+1,registered.2.1,registered.2.2)
  if dateKey application < dateKey anniversary then return .rejected
  if operating.1 ≥ application.1 then return .unknown
  if !present j "periods" then return .unknown
  let js ← (j.getObjValD TaxKernel.K.«periods».name).getArr?.mapError (fun _ => "invalid: periods must be an array")
  let periods ← js.toList.mapM parsePeriod
  let n := min 3 (application.1 - operating.1)
  let result := assessNumeric (application.1-1) n periods
  if !result.valid then throw "invalid: accounting years must be unique, chronological and inside the required window"
  pure result.decision

/-- An administrative certificate is independent evidence; expiry-year annual
settlement and cross-year application/issue timing remain explicitly unknown. -/
def certificateDecision (year : Nat) (j : Json) : Except String Decision := do
  if !present j "recognition" then return .unknown
  let r := j.getObjValD TaxKernel.K.«recognition».name
  object r
  let status ← enumDecision r "status" "granted" "refused"
  if status != .accepted then return status
  let evidence ← textField r "evidenceReference"
  if evidence.isEmpty then return .unknown
  let start ← dateField r "validFrom"
  let finish ← dateField r "validUntil"
  let application ← dateField j "applicationDate"
  if dateKey finish < dateKey start || dateKey application > dateKey start then throw "invalid: certificate date order"
  if dateKey finish ≥ dateKey (start.1+3,start.2.1,start.2.2) then throw "invalid: certificate exceeds three-year validity"
  if start.1 > year || finish.1 < year then return .rejected
  if finish.1 == year || application.1 != start.1 then return .unknown
  pure .accepted

def validateHigh (j : Json) : Except String Unit := do
  object j
  for k in ["registrationDate", "operatingStartDate", "applicationDate"] do
    if present j k then let _ ← dateField j k; pure ()
  for k in ["mainlandResidentEnterprise", "noMajorIncidentPriorYear", "materialChangesReported", "annualReportsCurrent"] do
    let _ ← boolDecision j k
  if present j "recognition" then
    let r := j.getObjValD TaxKernel.K.«recognition».name
    object r
    let _ ← enumDecision r "status" "granted" "refused"
    for k in ["validFrom", "validUntil"] do
      if present r k then let _ ← dateField r k; pure ()
    if present r "evidenceReference" then let _ ← textField r "evidenceReference"; pure ()
  if present j "assessment" then
    let a := j.getObjValD TaxKernel.K.«assessment».name
    object a
    for k in ["intellectualProperty", "eligibleField", "innovation", "continuingConditions"] do
      let _ ← enumDecision a k "established" "refused"
  if present j "periods" then
    let ps ← (j.getObjValD TaxKernel.K.«periods».name).getArr?.mapError (fun _ => "invalid: periods must be an array")
    let mut years : List Int := []
    for p in ps do
      object p
      for k in ["year", "salesRevenue", "totalIncome", "qualifyingIncome", "researchExpense", "domesticResearchExpense", "staffCount", "researchStaffCount"] do
        if present p k then let _ ← number p k; pure ()
      if present p "year" then
        let y ← number p "year"
        if years.contains y then throw "invalid: duplicate accounting year"
        years := y :: years
      for (part, total) in [("qualifyingIncome", "totalIncome"), ("domesticResearchExpense", "researchExpense"), ("researchStaffCount", "staffCount")] do
        if present p part && present p total then
          if (← number p part) > (← number p total) then throw "invalid: component exceeds its total"

def highCheck (year : Nat) (j : Json) : Except String Decision := do
  validateHigh j
  let certificate ← match certificateDecision year j with
    | .ok d => pure d
    | .error e => if e.startsWith "invalid:" then throw e else pure Decision.unknown
  let a := j.getObjValD TaxKernel.K.«assessment».name
  if present j "assessment" then object a
  let ip ← enumDecision a "intellectualProperty" "established" "refused"
  let field ← enumDecision a "eligibleField" "established" "refused"
  let innovation ← enumDecision a "innovation" "established" "refused"
  let current ← enumDecision a "continuingConditions" "established" "refused"
  let resident ← boolDecision j "mainlandResidentEnterprise"
  let incidents ← boolDecision j "noMajorIncidentPriorYear"
  let changes ← boolDecision j "materialChangesReported"
  let reports ← boolDecision j "annualReportsCurrent"
  let numeric := periodDecision j
  match numeric with
  | .error e =>
    if e.startsWith "invalid:" then throw e
    else pure (conjunction [certificate,ip,field,innovation,current,resident,incidents,changes,reports,.unknown])
  | .ok n => pure (conjunction [certificate,ip,field,innovation,current,resident,incidents,changes,reports,n])

def evidenceOf (r : Except String Decision) : Evidence :=
  match r with
  | .ok d => { decision := d, reason := if d == .accepted then "accepted" else if d == .rejected then "rejected" else "unknown" }
  | .error e => { invalid := e.startsWith "invalid:", reason := e }

def high (g : CanonGlobal) : Evidence := evidenceOf (highCheck g.year ((g.raw.getObjValD TaxKernel.K.«company».name).getObjValD TaxKernel.K.«highTechnologyQualification».name))

/-- Notice2023 No12 V: all four quarterly opening/closing values; employees
include dispatched labour. Partial operating years remain unknown in this path. -/
def smallCheck (g : CanonGlobal) (taxable : Int) : Except String Decision := do
  let j := (g.raw.getObjValD TaxKernel.K.«company».name).getObjValD TaxKernel.K.«businessQualification».name
  object j
  let industry ← enumDecision j "industry" "unrestricted" "restricted"
  let start ← dateField j "periodStart"
  let finish ← dateField j "periodEnd"
  if dateKey finish < dateKey start then throw "invalid: business period date order"
  if dateKey start != g.year*10000+101 || dateKey finish != g.year*10000+1231 then return .unknown
  if !present j "quarters" then return .unknown
  let qs ← (j.getObjValD TaxKernel.K.«quarters».name).getArr?.mapError (fun _ => "invalid: quarters must be an array")
  let mut nums : List Int := []
  let mut staff : Int := 0
  let mut assets : Int := 0
  for q in qs do
    object q
    let n ← number q "quarter"
    if n < 1 || n > 4 || nums.contains n then throw "invalid: duplicate or out-of-range quarter"
    nums := nums ++ [n]
    staff := staff + (← number q "startEmployees") + (← number q "endEmployees")
    assets := assets + (← number q "startAssets") + (← number q "endAssets")
  if nums.length != 4 then return .unknown
  pure (conjunction [industry, if taxable ≤ 3000000 && staff ≤ 2400 && assets ≤ 400000000 then .accepted else .rejected])

def small (g : CanonGlobal) (taxable : Int) : Evidence := evidenceOf (smallCheck g taxable)

def hasHigh (g : CanonGlobal) : Bool := g.entity == .company && present (g.raw.getObjValD TaxKernel.K.«company».name) "highTechnologyQualification"
def hasSmall (g : CanonGlobal) : Bool := g.entity == .company && present (g.raw.getObjValD TaxKernel.K.«company».name) "businessQualification"

def diagnostic (name : String) (e : Evidence) : List String :=
  if e.invalid || e.decision == .unknown then [s!"1200 grade C: {name} {e.reason}; no entitlement established by this record"] else []

end CnGlobal.Qualification
