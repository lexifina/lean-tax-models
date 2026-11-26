import TaxKernel.Global2

/-!
# YE 1: ضريبة الأرباح التجارية والصناعية (legal persons) (1200), generated (2026-11-23)

Kind `flat_on_base`, input `company`.
2025: Deloitte Yemen Highlights 2025 and 2026 (both updated January), corporate taxation, same wording: standard corporate income tax 20 % of taxable income; 50 % for mobile phone service providers; 35 % for international telecommunications providers, oil, gas and minerals entities and cigarette manufacturers; withholding on payments to nonresidents 10 % on dividends, interest and royalties (no withholding on dividends to residents).
2026: Deloitte Yemen Highlights 2025 and 2026 (both updated January), corporate taxation, same wording: standard corporate income tax 20 % of taxable income; 50 % for mobile phone service providers; 35 % for international telecommunications providers, oil, gas and minerals entities and cigarette manufacturers; withholding on payments to nonresidents 10 % on dividends, interest and royalties (no withholding on dividends to residents).
Parameters:
* corporate income tax, standard rate: 20 (2025) -> 20 (2026); Income Tax Law 17/2010
* corporate income tax, mobile phone service providers / international telecom, oil, gas, minerals, cigarette manufacturers (50 %): 50 (2025) -> 50 (2026); Income Tax Law 17/2010
* corporate income tax, mobile phone service providers / international telecom, oil, gas, minerals, cigarette manufacturers (35 %): 35 (2025) -> 35 (2026); Income Tax Law 17/2010
* withholding on dividends, interest and royalties paid to nonresidents (dividend): 10 (2025) -> 10 (2026); Income Tax Law 17/2010
* withholding on dividends, interest and royalties paid to nonresidents (interest): 10 (2025) -> 10 (2026); Income Tax Law 17/2010
* withholding on dividends, interest and royalties paid to nonresidents (royalty): 10 (2025) -> 10 (2026); Income Tax Law 17/2010

An input a rule needs that the line does not give is never charged 0: the family lists it as not computed.
The guards below were computed by famgen.py's own Python evaluation of the same rules (an independent check).
-/

namespace YeGlobal.F3Company1
open TaxKernel TaxKernel.Global

def name : String := "1200 ضريبة الأرباح التجارية والصناعية (legal persons) (F3)"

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
  [{ name := "ضريبة الأرباح التجارية والصناعية: standard rate 20 %", oecd := .cit, base := 0, rate := { bands := [{ rateNum := 1 }], rateDen := 5 }, notSectors := ["mobileTelecom", "internationalTelecom", "petroleum", "mining", "tobacco"], statute := "Income Tax Law 17/2010: standard corporate income tax rate 20 %" },
   { name := "ضريبة الأرباح التجارية والصناعية: mobile phone service providers 50 %", oecd := .cit, base := 0, rate := { bands := [{ rateNum := 1 }], rateDen := 2 }, sectors := ["mobileTelecom"], statute := "Income Tax Law 17/2010: 50 % for mobile phone services providers" },
   { name := "ضريبة الأرباح التجارية والصناعية: international telecom, oil, gas, minerals, cigarettes 35 %", oecd := .cit, base := 0, rate := { bands := [{ rateNum := 7 }], rateDen := 20 }, sectors := ["internationalTelecom", "petroleum", "mining", "tobacco"], statute := "Income Tax Law 17/2010: 35 % for international telecommunications providers, oil, gas and minerals entities and cigarette manufacturers" }]

def levies26 : List CLevy :=
  [{ name := "ضريبة الأرباح التجارية والصناعية: standard rate 20 %", oecd := .cit, base := 0, rate := { bands := [{ rateNum := 1 }], rateDen := 5 }, notSectors := ["mobileTelecom", "internationalTelecom", "petroleum", "mining", "tobacco"], statute := "Income Tax Law 17/2010: standard corporate income tax rate 20 %" },
   { name := "ضريبة الأرباح التجارية والصناعية: mobile phone service providers 50 %", oecd := .cit, base := 0, rate := { bands := [{ rateNum := 1 }], rateDen := 2 }, sectors := ["mobileTelecom"], statute := "Income Tax Law 17/2010: 50 % for mobile phone services providers" },
   { name := "ضريبة الأرباح التجارية والصناعية: international telecom, oil, gas, minerals, cigarettes 35 %", oecd := .cit, base := 0, rate := { bands := [{ rateNum := 7 }], rateDen := 20 }, sectors := ["internationalTelecom", "petroleum", "mining", "tobacco"], statute := "Income Tax Law 17/2010: 35 % for international telecommunications providers, oil, gas and minerals entities and cigarette manufacturers" }]

def wht25 : Wht := { name := "Withholding tax (non-residents)", rules := [{ kind := .dividend, rateBp := 1000, statute := "Income Tax Law 17/2010: 10 % withholding on dividend paid to a non-resident" },
   { kind := .interest, rateBp := 1000, statute := "Income Tax Law 17/2010: 10 % withholding on interest paid to a non-resident" },
   { kind := .royalty, rateBp := 1000, statute := "Income Tax Law 17/2010: 10 % withholding on royalty paid to a non-resident" }] }
def wht26 : Wht := { name := "Withholding tax (non-residents)", rules := [{ kind := .dividend, rateBp := 1000, statute := "Income Tax Law 17/2010: 10 % withholding on dividend paid to a non-resident" },
   { kind := .interest, rateBp := 1000, statute := "Income Tax Law 17/2010: 10 % withholding on interest paid to a non-resident" },
   { kind := .royalty, rateBp := 1000, statute := "Income Tax Law 17/2010: 10 % withholding on royalty paid to a non-resident" }] }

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

def family25 : Family := { name := name, covers := [.cit], run := fun _ g _ => charges levies25 wht25 g }
def family26 : Family := { name := name, covers := [.cit], run := fun _ g _ => charges levies26 wht26 g }
def notes25 (g : CanonGlobal) : List String := notesOf levies25 g
def notes26 (g : CanonGlobal) : List String := notesOf levies26 g

#guard dues family25 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"entity\":\"company\",\"company\":{\"profit\":1000000,\"turnover\":5000000,\"payroll\":400000}}") == [200000]
#guard dues family25 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"entity\":\"company\",\"company\":{\"profit\":1000000,\"turnover\":5000000,\"payroll\":400000,\"sector\":\"mobileTelecom\"}}") == [500000]
#guard (notes25 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"entity\":\"company\",\"company\":{\"profit\":1000000,\"turnover\":5000000,\"flags\":[]}}")).length ≥ 1
#guard dues family25 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"entity\":\"company\",\"company\":{\"profit\":1000000,\"turnover\":5000000,\"payroll\":400000,\"sector\":\"internationalTelecom\"}}") == [350000]
#guard (notes25 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"entity\":\"company\",\"company\":{\"profit\":1000000,\"turnover\":5000000,\"flags\":[]}}")).length ≥ 1
#guard dues family25 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"entity\":\"company\",\"company\":{\"paymentsAbroad\":[{\"kind\":\"dividend\",\"amount\":100000}]}}") == [10000]
#guard dues family25 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"entity\":\"company\",\"company\":{\"paymentsAbroad\":[{\"kind\":\"interest\",\"amount\":100000}]}}") == [10000]
#guard dues family25 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"entity\":\"company\",\"company\":{\"paymentsAbroad\":[{\"kind\":\"royalty\",\"amount\":100000}]}}") == [10000]
#guard dues family25 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"entity\":\"company\",\"company\":{}}") == []
#guard dues family26 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2026,\"entity\":\"company\",\"company\":{\"profit\":1000000,\"turnover\":5000000,\"payroll\":400000}}") == [200000]
#guard dues family26 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2026,\"entity\":\"company\",\"company\":{\"profit\":1000000,\"turnover\":5000000,\"payroll\":400000,\"sector\":\"mobileTelecom\"}}") == [500000]
#guard (notes26 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2026,\"entity\":\"company\",\"company\":{\"profit\":1000000,\"turnover\":5000000,\"flags\":[]}}")).length ≥ 1
#guard dues family26 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2026,\"entity\":\"company\",\"company\":{\"profit\":1000000,\"turnover\":5000000,\"payroll\":400000,\"sector\":\"internationalTelecom\"}}") == [350000]
#guard (notes26 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2026,\"entity\":\"company\",\"company\":{\"profit\":1000000,\"turnover\":5000000,\"flags\":[]}}")).length ≥ 1
#guard dues family26 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2026,\"entity\":\"company\",\"company\":{\"paymentsAbroad\":[{\"kind\":\"dividend\",\"amount\":100000}]}}") == [10000]
#guard dues family26 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2026,\"entity\":\"company\",\"company\":{\"paymentsAbroad\":[{\"kind\":\"interest\",\"amount\":100000}]}}") == [10000]
#guard dues family26 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2026,\"entity\":\"company\",\"company\":{\"paymentsAbroad\":[{\"kind\":\"royalty\",\"amount\":100000}]}}") == [10000]
#guard dues family26 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2026,\"entity\":\"company\",\"company\":{}}") == []
#guard dues family25 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":100000}]}}") == []

end YeGlobal.F3Company1
