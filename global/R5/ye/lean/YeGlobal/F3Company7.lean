import TaxKernel.Global2

/-!
# YE 7: Zakat (Law 2/1999) (6000), generated (2026-11-23)

Kind `flat_on_base`, input `company`.
2025: Zakat (Law 2/1999): Deloitte Yemen Highlights 2025 and 2026 (both updated January): Zakat is imposed on net wealth as adjusted for Zakat purposes at 2.5775 % (2025: "Muslims are subject to Zakat"; 2026: "Individuals and companies are subject to Zakat"); late return penalty 20 % of the Zakat payable.
2026: Zakat (Law 2/1999): Deloitte Yemen Highlights 2025 and 2026 (both updated January): Zakat is imposed on net wealth as adjusted for Zakat purposes at 2.5775 % (2025: "Muslims are subject to Zakat"; 2026: "Individuals and companies are subject to Zakat"); late return penalty 20 % of the Zakat payable.
Parameters:
* Zakat on net zakatable wealth: 2.5775 (2025) -> 2.5775 (2026); Zakat Law 2/1999

An input a rule needs that the line does not give is never charged 0: the family lists it as not computed.
The guards below were computed by famgen.py's own Python evaluation of the same rules (an independent check).
-/

namespace YeGlobal.F3Company7
open TaxKernel TaxKernel.Global

def name : String := "6000 Zakat (Law 2/1999) (F3)"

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
  [{ name := "Zakat (2.5775 % of net zakatable wealth)", oecd := .other, base := 3, rate := { bands := [{ rateNum := 1031 }], rateDen := 40000 }, statute := "Zakat Law 2/1999: 2.5775 % of the net wealth as adjusted for Zakat purposes" }]

def levies26 : List CLevy :=
  [{ name := "Zakat (2.5775 % of net zakatable wealth)", oecd := .other, base := 3, rate := { bands := [{ rateNum := 1031 }], rateDen := 40000 }, statute := "Zakat Law 2/1999: 2.5775 % of the net wealth as adjusted for Zakat purposes" }]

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

def family25 : Family := { name := name, covers := [.other], run := fun _ g _ => charges levies25 wht25 g }
def family26 : Family := { name := name, covers := [.other], run := fun _ g _ => charges levies26 wht26 g }
def notes25 (g : CanonGlobal) : List String := notesOf levies25 g
def notes26 (g : CanonGlobal) : List String := notesOf levies26 g

#guard dues family25 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"entity\":\"company\",\"company\":{\"profit\":1000000,\"turnover\":5000000,\"payroll\":400000,\"equity\":1000000}}") == [25775]
#guard dues family25 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"entity\":\"company\",\"company\":{}}") == []
#guard dues family26 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2026,\"entity\":\"company\",\"company\":{\"profit\":1000000,\"turnover\":5000000,\"payroll\":400000,\"equity\":1000000}}") == [25775]
#guard dues family26 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2026,\"entity\":\"company\",\"company\":{}}") == []
#guard dues family25 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":100000}]}}") == []

end YeGlobal.F3Company7
