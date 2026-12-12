import TaxKernel.Global2
import TaxKernel.WellFormed

/-!
# Kiribati resident-company rates, tax years 2025 and 2026

Generated from owners/KI/company_rates.json by owners/KI/generate_company_rates.py,
using y2026/build/bF3/famgen.py for tariff declarations. The family identifier below is
retained for compatibility with the dated-model dispatcher; it is a historical identifier.

Income Tax Act 2023 Schedule 1 Part II, quoted by Kiribati Tax Division:
January 2026 Tax Obligation pamphlet, page 2,
https://tax.gov.ki/wp-content/uploads/2026/01/JAN-2026-Tax-Obligation-pamphlet.pdf
SHA256 3a6e3b86782839eb99c0ae565b192613a7fd97cf6275b2784956f88407b5ece3.
"Resident Company tax rate commencing 1/01/2001 to date":
"$0 - $25,000 20% on the excess over $0.00 @$5,000";
"$25,001 - $50,000 30% on the excess over $25,000, @7,500";
"$50,001 above 35% on the excess over $50,000".
The current authority publication explicitly covers both model years; these are national rules.

Conditions: company entity and residence are modelled by entity/company.flags.nonResident;
chargeable income is supplied as profit + addBacks - exemptIncome; losses carried forward
and associated-company average-rate allocation are not modelled and are listed in notes.
The associated-company condition and state-controlled-company exception are described in
Tax Division Company Tax Return and Instructions 2023, pages 20-21 (May 2025 publication).
Non-resident rates and branch-profit treatment are unchanged in this correction.

The inherited guards are consistency checks, not independent legal validation.
Independent published table examples and boundaries are checked in owners/KI/check_company.py.
-/

namespace KiGlobal.F3Company2
open TaxKernel TaxKernel.Global

def name : String := "1200 Income tax on companies (Income Tax Act 1990) (reviewer F3)"

def gl (s : String) : CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => match parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default
def dues (f : Family) (g : CanonGlobal) : List Int := (f.run [] g []).map (·.due)

structure CLevy where
  name : String
  oecd : Oecd
  base : Nat
  rate : PropRate
  flags : List String := []
  notFlags : List String := []
  minTurnover : Int := -1
  sectors : List String := []
  statute : String := ""

def baseOf (l : CLevy) (co : Company) : Int :=
  if l.base == 0 then pos (co.profit + co.addBacks - co.exemptIncome) else if l.base == 1 then co.turnover else co.payroll

/-- `some true`: the levy applies; `some false`: not; `none`: the sector decides and `company.sector` is not given. -/
def holds (l : CLevy) (g : CanonGlobal) : Option Bool :=
  if !(l.flags.all g.company.flags.contains) || l.notFlags.any g.company.flags.contains || (0 ≤ l.minTurnover && g.company.turnover < l.minTurnover) then some false
  else if l.sectors.isEmpty then some true
  else match companySectors g with
    | none => none
    | some ss => some (ss.any l.sectors.contains)

def levies25 : List CLevy :=
  [{ name := "Income tax: resident company (Schedule 1 Part II)", oecd := .cit, base := 0, rate := { bands := [{ upTo := 25000, rateNum := 4 }, { upTo := 50000, rateNum := 6 }, { rateNum := 7 }], rateDen := 20 }, notFlags := ["nonResident"], statute := "Income Tax Act 2023, Schedule 1 Part II: 20% of the first AUD 25,000, 30% of the next AUD 25,000, 35% of the excess over AUD 50,000; Tax Division January 2026 pamphlet, effective 2001 to date" },
   { name := "Income tax: non-resident company (standard rate)", oecd := .cit, base := 0, rate := { bands := [{ rateNum := 3 }], rateDen := 10 }, flags := ["nonResident"], statute := "Income Tax Act 1990 ss. 7 (2)-(3), 9: standard rate 30 %" }]

def levies26 : List CLevy :=
  [{ name := "Income tax: resident company (Schedule 1 Part II)", oecd := .cit, base := 0, rate := { bands := [{ upTo := 25000, rateNum := 4 }, { upTo := 50000, rateNum := 6 }, { rateNum := 7 }], rateDen := 20 }, notFlags := ["nonResident"], statute := "Income Tax Act 2023, Schedule 1 Part II: 20% of the first AUD 25,000, 30% of the next AUD 25,000, 35% of the excess over AUD 50,000; Tax Division January 2026 pamphlet, effective 2001 to date" },
   { name := "Income tax: non-resident company (standard rate)", oecd := .cit, base := 0, rate := { bands := [{ rateNum := 3 }], rateDen := 10 }, flags := ["nonResident"], statute := "Income Tax Act 1990 ss. 7 (2)-(3), 9: standard rate 30 %" }]

def wht25 : Wht := { name := "", rules := [] }

-- provenance: property (well-formedness of the parameter record)
theorem wht25_valid : TaxKernel.Global.Wht.wf wht25 = true := by decide
def wht26 : Wht := { name := "", rules := [] }

-- provenance: property (well-formedness of the parameter record)
theorem wht26_valid : TaxKernel.Global.Wht.wf wht26 = true := by decide

def leviesOf (ls : List CLevy) (g : CanonGlobal) : List Charge :=
  if g.entity != .company then [] else
  ls.filterMap fun l =>
    if holds l g == some true && 0 < baseOf l g.company then
      some (charge l.oecd l.name (baseOf l g.company) (fun _ => baseOf l g.company) (fun v => l.rate.due v) (event := "year") (statute := l.statute))
    else none

/-- Withholding only for the payments a rule takes; the others are left to the kernel's unread-payment listing (grade C). -/
def whtOf (w : Wht) (g : CanonGlobal) : List Charge :=
  if g.entity != .company then [] else
  (g.company.paymentsAbroad.zipIdx.filter fun (p, _) => (w.ruleFor p).isSome).map fun (p, i) => w.chargeOf p i

def charges (ls : List CLevy) (w : Wht) (g : CanonGlobal) : List Charge := leviesOf ls g ++ whtOf w g

/-- A sector test that cannot be decided, and a turnover test without turnover, are listed, never charged 0. -/
def notesOf (ls : List CLevy) (g : CanonGlobal) : List String :=
  if g.entity != .company then [] else
  (if !g.company.flags.contains "nonResident" then ["1200 resident company: standalone-company scale computed; associated-company average-rate allocation under Income Tax Act 2023 Schedule 1 Part II is not modelled (grade C)"] else []) ++
  ls.flatMap fun l =>
    (if holds l g == none then [l.oecd.code ++ " " ++ l.name ++ ": the sector decides the levy and \"company.sector\" is not given (not computed, grade C)"] else [])
    ++ (if 0 ≤ l.minTurnover && g.company.turnover == 0 && 0 < baseOf l g.company then [l.oecd.code ++ " " ++ l.name ++ ": a turnover test applies and turnover is not given (not charged, grade C)"] else [])
    ++ (if l.base == 0 && 0 < g.company.lossesForward && holds l g == some true then [l.oecd.code ++ " " ++ l.name ++ ": losses brought forward are not applied to the base (not modelled; grade C)"] else [])

def family25 : Family := { name := name, covers := [.cit], run := fun _ g _ => charges levies25 wht25 g }
def family26 : Family := { name := name, covers := [.cit], run := fun _ g _ => charges levies26 wht26 g }
def notes25 (g : CanonGlobal) : List String := notesOf levies25 g
def notes26 (g : CanonGlobal) : List String := notesOf levies26 g

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard dues family25 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"entity\":\"company\",\"company\":{\"profit\":1000000,\"turnover\":5000000,\"payroll\":400000}}") == [345000]
#guard dues family25 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"entity\":\"company\",\"company\":{\"profit\":1000000,\"turnover\":5000000,\"payroll\":400000,\"flags\":[\"nonResident\"]}}") == [300000]
#guard dues family25 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"entity\":\"company\",\"company\":{}}") == []
#guard dues family26 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2026,\"entity\":\"company\",\"company\":{\"profit\":1000000,\"turnover\":5000000,\"payroll\":400000}}") == [345000]
#guard dues family26 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2026,\"entity\":\"company\",\"company\":{\"profit\":1000000,\"turnover\":5000000,\"payroll\":400000,\"flags\":[\"nonResident\"]}}") == [300000]
#guard dues family26 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2026,\"entity\":\"company\",\"company\":{}}") == []
#guard dues family25 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":100000}]}}") == []

end KiGlobal.F3Company2
