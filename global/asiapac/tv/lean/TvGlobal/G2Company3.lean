import TaxKernel.Global2

/-!
# TV 3: Non-resident withholding (Schedule 4) (1200), generated (2026-11-23)

Kind `table_by_class`, input `company`. (2026-11-23 RW2).
2025: Income Tax Act 1992 Schedule 4 Part A item (2): non-resident withholding income: dividend and service fees 15 %, specified alimony 15 %, other gross income 30 %, reduced to a treaty maximum where a treaty is in effect; item (4) 40 % of amounts paid to a non-resident for work performed in Tuvalu; Part B 10 % of throughput for petroleum supply, carriage by air or sea and general risk insurance premiums supplied by non-residents. R14 screen: no amendment in 2025-26. text, B for no change. Note: the printed schedule lays out the dividend 15 % beside "service fees"; read with item (2) proviso.
2026: Income Tax Act 1992 Schedule 4 Part A item (2): non-resident withholding income: dividend and service fees 15 %, specified alimony 15 %, other gross income 30 %, reduced to a treaty maximum where a treaty is in effect; item (4) 40 % of amounts paid to a non-resident for work performed in Tuvalu; Part B 10 % of throughput for petroleum supply, carriage by air or sea and general risk insurance premiums supplied by non-residents. R14 screen: no amendment in 2025-26. text, B for no change. Note: the printed schedule lays out the dividend 15 % beside "service fees"; read with item (2) proviso.
Parameters:
* non-resident withholding: dividends (dividend): 15 (2025) -> 15 (2026); Income Tax Act 1992 Sch. 4 Part A (2)(a)
* non-resident withholding: service fees (services): 15 (2025) -> 15 (2026); Sch. 4 Part A (2)(b)
* non-resident withholding: other gross income (interest, royalties, rents) (interest): 30 (2025) -> 30 (2026); Sch. 4 Part A (2)(d)
* non-resident withholding: other gross income (interest, royalties, rents) (royalty): 30 (2025) -> 30 (2026); Sch. 4 Part A (2)(d)
* non-resident withholding: other gross income (interest, royalties, rents) (rent): 30 (2025) -> 30 (2026); Sch. 4 Part A (2)(d)

An input a rule needs that the line does not give is never charged 0: the family lists it as not computed.
The guards below were computed by famgen.py's own Python evaluation of the same rules (an independent check).
-/

namespace TvGlobal.G2Company3
open TaxKernel TaxKernel.Global

def name : String := "1200 Non-resident withholding (Schedule 4) (G2)"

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

def baseVal (i : Nat) (co : Company) : Int :=
  if i == 0 then pos (co.profit + co.addBacks - co.exemptIncome) else if i == 1 then co.turnover else if i == 2 then co.payroll else co.equity

/-- A base of 10 or more is the higher of two bases (10 + 4 a + b). -/
def baseOf (l : CLevy) (co : Company) : Int :=
  if 10 ≤ l.base then max (baseVal ((l.base - 10) / 4) co) (baseVal ((l.base - 10) % 4) co) else baseVal l.base co

/-- `some true`: the levy applies; `some false`: not; `none`: the sector decides and `company.sector` is not given. -/
def holds (l : CLevy) (g : CanonGlobal) : Option Bool :=
  if !(l.flags.all g.company.flags.contains) || l.notFlags.any g.company.flags.contains || (0 ≤ l.minTurnover && g.company.turnover < l.minTurnover) then some false
  else if !l.notSectors.isEmpty then (match companySectors g with | none => some true | some ss => some (!ss.any l.notSectors.contains))
  else if l.sectors.isEmpty then some true
  else match companySectors g with
    | none => none
    | some ss => some (ss.any l.sectors.contains)

def levies25 : List CLevy :=
  []

def wht25 : Wht := { name := "Non-resident withholding (Income Tax Act 1992 Schedule 4)", rules := [{ kind := .dividend, rateBp := 1500, statute := "Income Tax Act 1992 Schedule 4 Part A item (2): non-resident withholding income, reduced to a treaty maximum where a treaty is in effect (not modelled): dividend 15 %" },
   { kind := .services, rateBp := 1500, statute := "Income Tax Act 1992 Schedule 4 Part A item (2): non-resident withholding income, reduced to a treaty maximum where a treaty is in effect (not modelled): services 15 %" },
   { kind := .interest, rateBp := 3000, statute := "Income Tax Act 1992 Schedule 4 Part A item (2): non-resident withholding income, reduced to a treaty maximum where a treaty is in effect (not modelled): interest 30 %" },
   { kind := .royalty, rateBp := 3000, statute := "Income Tax Act 1992 Schedule 4 Part A item (2): non-resident withholding income, reduced to a treaty maximum where a treaty is in effect (not modelled): royalty 30 %" },
   { kind := .rent, rateBp := 3000, statute := "Income Tax Act 1992 Schedule 4 Part A item (2): non-resident withholding income, reduced to a treaty maximum where a treaty is in effect (not modelled): rent 30 %" }] }

def levies26 : List CLevy :=
  []

def wht26 : Wht := { name := "Non-resident withholding (Income Tax Act 1992 Schedule 4)", rules := [{ kind := .dividend, rateBp := 1500, statute := "Income Tax Act 1992 Schedule 4 Part A item (2): non-resident withholding income, reduced to a treaty maximum where a treaty is in effect (not modelled): dividend 15 %" },
   { kind := .services, rateBp := 1500, statute := "Income Tax Act 1992 Schedule 4 Part A item (2): non-resident withholding income, reduced to a treaty maximum where a treaty is in effect (not modelled): services 15 %" },
   { kind := .interest, rateBp := 3000, statute := "Income Tax Act 1992 Schedule 4 Part A item (2): non-resident withholding income, reduced to a treaty maximum where a treaty is in effect (not modelled): interest 30 %" },
   { kind := .royalty, rateBp := 3000, statute := "Income Tax Act 1992 Schedule 4 Part A item (2): non-resident withholding income, reduced to a treaty maximum where a treaty is in effect (not modelled): royalty 30 %" },
   { kind := .rent, rateBp := 3000, statute := "Income Tax Act 1992 Schedule 4 Part A item (2): non-resident withholding income, reduced to a treaty maximum where a treaty is in effect (not modelled): rent 30 %" }] }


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

#guard dues family25 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2025,\"entity\":\"company\",\"company\":{\"paymentsAbroad\":[{\"kind\":\"dividend\",\"amount\":100000}]}}") == [15000]
#guard dues family25 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2025,\"entity\":\"company\",\"company\":{\"paymentsAbroad\":[{\"kind\":\"services\",\"amount\":100000}]}}") == [15000]
#guard dues family25 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2025,\"entity\":\"company\",\"company\":{\"paymentsAbroad\":[{\"kind\":\"interest\",\"amount\":100000}]}}") == [30000]
#guard dues family25 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2025,\"entity\":\"company\",\"company\":{\"paymentsAbroad\":[{\"kind\":\"royalty\",\"amount\":100000}]}}") == [30000]
#guard dues family25 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2025,\"entity\":\"company\",\"company\":{\"paymentsAbroad\":[{\"kind\":\"rent\",\"amount\":100000}]}}") == [30000]
#guard dues family25 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2025,\"entity\":\"company\",\"company\":{}}") == []
#guard dues family26 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2026,\"entity\":\"company\",\"company\":{\"paymentsAbroad\":[{\"kind\":\"dividend\",\"amount\":100000}]}}") == [15000]
#guard dues family26 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2026,\"entity\":\"company\",\"company\":{\"paymentsAbroad\":[{\"kind\":\"services\",\"amount\":100000}]}}") == [15000]
#guard dues family26 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2026,\"entity\":\"company\",\"company\":{\"paymentsAbroad\":[{\"kind\":\"interest\",\"amount\":100000}]}}") == [30000]
#guard dues family26 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2026,\"entity\":\"company\",\"company\":{\"paymentsAbroad\":[{\"kind\":\"royalty\",\"amount\":100000}]}}") == [30000]
#guard dues family26 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2026,\"entity\":\"company\",\"company\":{\"paymentsAbroad\":[{\"kind\":\"rent\",\"amount\":100000}]}}") == [30000]
#guard dues family26 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2026,\"entity\":\"company\",\"company\":{}}") == []
#guard dues family25 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"wages\":100000}]}}") == []

end TvGlobal.G2Company3
