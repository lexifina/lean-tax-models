import TaxKernel.Global2

/-!
# NI 4: Municipal sales and services tax (IMI) (5112), generated (2026-11-23)

Kind `flat_on_base`, input `company`.
2025: PwC WWTS Nicaragua (all pages last reviewed 4.8.2026; significant developments: none during the past year; the other-taxes page reports the April 2026 ISC reform). No national sales tax beside VAT 15 %, but the municipal sales and services tax (IMI) of 1 % a month on all sales of goods and services in each municipality exists in both years: the 2025 not-levied status is a 2025-model error (errata); build the 1 % turnover tax for both years (company turnover; household N/A).
2026: PwC WWTS Nicaragua (all pages last reviewed 4.8.2026; significant developments: none during the past year; the other-taxes page reports the April 2026 ISC reform). No national sales tax beside VAT 15 %, but the municipal sales and services tax (IMI) of 1 % a month on all sales of goods and services in each municipality exists in both years: the 2025 not-levied status is a 2025-model error (errata); build the 1 % turnover tax for both years (company turnover; household N/A).
Parameters:
* municipal sales and services tax (IMI) on turnover: 1 (2025) -> 1 (2026); Plan de Arbitrios Municipal (Decreto 455/1989) art. 11

An input a rule needs that the line does not give is never charged 0: the family lists it as not computed.
The guards below were computed by famgen.py's own Python evaluation of the same rules (an independent check).
-/

namespace NiGlobal.X3Company4
open TaxKernel TaxKernel.Global

def name : String := "5112 Municipal sales and services tax (IMI) (X3)"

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
  notSectors : List String := []
  statute : String := ""

def baseOf (l : CLevy) (co : Company) : Int :=
  if l.base == 0 then pos (co.profit + co.addBacks - co.exemptIncome) else if l.base == 1 then co.turnover else if l.base == 2 then co.payroll else co.equity

/-- `some true`: the levy applies; `some false`: not; `none`: the sector decides and `company.sector` is not given. -/
def holds (l : CLevy) (g : CanonGlobal) : Option Bool :=
  if !(l.flags.all g.company.flags.contains) || l.notFlags.any g.company.flags.contains || (0 ≤ l.minTurnover && g.company.turnover < l.minTurnover) then some false
  else if !l.notSectors.isEmpty then (match companySectors g with | none => some true | some ss => some (!ss.any l.notSectors.contains))
  else if l.sectors.isEmpty then some true
  else match companySectors g with
    | none => none
    | some ss => some (ss.any l.sectors.contains)

def levies25 : List CLevy :=
  [{ name := "Impuesto municipal sobre ingresos (IMI, 1 % of sales)", oecd := .salesTax, base := 1, rate := { bands := [{ rateNum := 1 }], rateDen := 100 }, statute := "Municipal IMI on estimated local receipts. Ley 822 art. 296(6)-(7): local turnover taxes on export and financial-service receipts are distinct from the municipal registration tax. Existing municipal rate not independently verified for this year." }]

def levies26 : List CLevy :=
  [{ name := "Impuesto municipal sobre ingresos (IMI, 1 % of sales)", oecd := .salesTax, base := 1, rate := { bands := [{ rateNum := 1 }], rateDen := 100 }, statute := "Municipal IMI on estimated local receipts. Ley 822 art. 296(6)-(7): local turnover taxes on export and financial-service receipts are distinct from the municipal registration tax. Existing municipal rate not independently verified for this year." }]

def wht25 : Wht := { name := "", rules := [] }
def wht26 : Wht := { name := "", rules := [] }

def leviesOf (ls : List CLevy) (g : CanonGlobal) : List Charge :=
  if g.entity != .company then [] else
  ls.filterMap fun l =>
    if holds l g == some true && 0 < baseOf l g.company then
      some (charge l.oecd l.name (baseOf l g.company) (fun _ => baseOf l g.company) (fun v => l.rate.due v) (event := "year") (statute := l.statute))
    else none

/-- Withholding only for the payments a rule takes; the others are left to the kernel's unread-payment listing (incomplete). -/
def whtOf (w : Wht) (g : CanonGlobal) : List Charge :=
  if g.entity != .company then [] else
  (g.company.paymentsAbroad.zipIdx.filter fun (p, _) => (w.ruleFor p).isSome).map fun (p, i) => w.chargeOf p i

def charges (ls : List CLevy) (w : Wht) (g : CanonGlobal) : List Charge := leviesOf ls g ++ whtOf w g

/-- A sector test that cannot be decided, and a turnover test without turnover, are listed, never charged 0. -/
def notesOf (ls : List CLevy) (g : CanonGlobal) : List String :=
  if g.entity != .company then [] else
  ls.flatMap fun l =>
    (if holds l g == none then [l.oecd.code ++ " " ++ l.name ++ ": the sector decides the levy and \"company.sector\" is not given (not computed, incomplete)"] else [])
    ++ (if 0 ≤ l.minTurnover && g.company.turnover == 0 && 0 < baseOf l g.company then [l.oecd.code ++ " " ++ l.name ++ ": a turnover test applies and turnover is not given (not charged, incomplete)"] else [])
    ++ (if !l.notSectors.isEmpty && (companySectors g).isNone then [l.oecd.code ++ " " ++ l.name ++ ": \"company.sector\" not given: the standard rate is applied (the sectors with another rate are not known)"] else [])
    ++ (if l.base == 0 && 0 < g.company.lossesForward then [l.oecd.code ++ " " ++ l.name ++ ": losses brought forward are not applied to the base (not modelled)"] else [])

def family25 : Family := { name := name, covers := [.salesTax], run := fun _ g _ => charges levies25 wht25 g }
def family26 : Family := { name := name, covers := [.salesTax], run := fun _ g _ => charges levies26 wht26 g }
def notes25 (g : CanonGlobal) : List String := notesOf levies25 g
def notes26 (g : CanonGlobal) : List String := notesOf levies26 g

#guard dues family25 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"entity\":\"company\",\"company\":{\"profit\":1000000,\"turnover\":5000000,\"payroll\":400000,\"equity\":1000000}}") == [50000]
#guard dues family25 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"entity\":\"company\",\"company\":{}}") == []
#guard dues family26 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2026,\"entity\":\"company\",\"company\":{\"profit\":1000000,\"turnover\":5000000,\"payroll\":400000,\"equity\":1000000}}") == [50000]
#guard dues family26 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2026,\"entity\":\"company\",\"company\":{}}") == []
#guard dues family25 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":100000}]}}") == []

end NiGlobal.X3Company4
