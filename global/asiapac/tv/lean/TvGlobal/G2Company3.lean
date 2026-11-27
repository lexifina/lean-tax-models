import TaxKernel.Global2

/-!
# TV 3: Non-resident withholding (Schedule 5) (1200), generated (2026-11-23)

Kind `table_by_class`, input `company`. Spec: https://tuvalu-legislation.tv/cms/images/LEGISLATION/PRINCIPAL/1992/1992-0005/1992-0005_2.pdf.
2025: 2022 Revised Edition, current file in the government index. The official 2025 and 2026 Acts and subsidiary lists contain no Income Tax amendment. Ordinary domestic withholding on non-exempt Tuvalu-source gross income paid or credited to non-residents; a lower applicable treaty maximum takes precedence.
2026: 2022 Revised Edition, current file in the government index. The official 2025 and 2026 Acts and subsidiary lists contain no Income Tax amendment. Ordinary domestic withholding on non-exempt Tuvalu-source gross income paid or credited to non-residents; a lower applicable treaty maximum takes precedence.
Parameters:
* dividend: dividend 15%: 15 (2025) -> 15 (2026); Income Tax Act (Cap. 26.16), s. 37(2), Schedule 5 Part A (2)(a)
* services: service fees 15%: 15 (2025) -> 15 (2026); Income Tax Act (Cap. 26.16), s. 37(2), Schedule 5 Part A (2)(b)
* interest: gross income other than dividends, service fees or specified alimony payments; 15%: 15 (2025) -> 15 (2026); Income Tax Act (Cap. 26.16), s. 37(2), Schedule 5 Part A (2)(d)
* royalty: gross income other than dividends, service fees or specified alimony payments; 15%: 15 (2025) -> 15 (2026); Income Tax Act (Cap. 26.16), s. 37(2), Schedule 5 Part A (2)(d)
* rent: gross income other than dividends, service fees or specified alimony payments; 15%: 15 (2025) -> 15 (2026); Income Tax Act (Cap. 26.16), s. 37(2), Schedule 5 Part A (2)(d)

An input a rule needs that the line does not give is never charged 0: the family lists it as not computed.
The guards below were computed by famgen.py's own Python evaluation of the same rules (an independent check).
-/

namespace TvGlobal.G2Company3
open TaxKernel TaxKernel.Global

def name : String := "1200 Non-resident withholding (Schedule 5) (G2)"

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

def wht25 : Wht := { name := "Non-resident withholding (Income Tax Act Schedule 5)", rules := [{ kind := .dividend, rateBp := 1500, statute := "Income Tax Act (Cap. 26.16), s. 37(2), Schedule 5 Part A (2)(a): dividend 15% (domestic rate before any applicable treaty maximum)" },
   { kind := .services, rateBp := 1500, statute := "Income Tax Act (Cap. 26.16), s. 37(2), Schedule 5 Part A (2)(b): service fees 15% (domestic rate before any applicable treaty maximum)" },
   { kind := .interest, rateBp := 1500, statute := "Income Tax Act (Cap. 26.16), s. 37(2), Schedule 5 Part A (2)(d): gross income other than dividends, service fees or specified alimony payments; 15% (domestic rate before any applicable treaty maximum)" },
   { kind := .royalty, rateBp := 1500, statute := "Income Tax Act (Cap. 26.16), s. 37(2), Schedule 5 Part A (2)(d): gross income other than dividends, service fees or specified alimony payments; 15% (domestic rate before any applicable treaty maximum)" },
   { kind := .rent, rateBp := 1500, statute := "Income Tax Act (Cap. 26.16), s. 37(2), Schedule 5 Part A (2)(d): gross income other than dividends, service fees or specified alimony payments; 15% (domestic rate before any applicable treaty maximum)" }] }

def levies26 : List CLevy :=
  []

def wht26 : Wht := { name := "Non-resident withholding (Income Tax Act Schedule 5)", rules := [{ kind := .dividend, rateBp := 1500, statute := "Income Tax Act (Cap. 26.16), s. 37(2), Schedule 5 Part A (2)(a): dividend 15% (domestic rate before any applicable treaty maximum)" },
   { kind := .services, rateBp := 1500, statute := "Income Tax Act (Cap. 26.16), s. 37(2), Schedule 5 Part A (2)(b): service fees 15% (domestic rate before any applicable treaty maximum)" },
   { kind := .interest, rateBp := 1500, statute := "Income Tax Act (Cap. 26.16), s. 37(2), Schedule 5 Part A (2)(d): gross income other than dividends, service fees or specified alimony payments; 15% (domestic rate before any applicable treaty maximum)" },
   { kind := .royalty, rateBp := 1500, statute := "Income Tax Act (Cap. 26.16), s. 37(2), Schedule 5 Part A (2)(d): gross income other than dividends, service fees or specified alimony payments; 15% (domestic rate before any applicable treaty maximum)" },
   { kind := .rent, rateBp := 1500, statute := "Income Tax Act (Cap. 26.16), s. 37(2), Schedule 5 Part A (2)(d): gross income other than dividends, service fees or specified alimony payments; 15% (domestic rate before any applicable treaty maximum)" }] }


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
#guard dues family25 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2025,\"entity\":\"company\",\"company\":{\"paymentsAbroad\":[{\"kind\":\"interest\",\"amount\":100000}]}}") == [15000]
#guard dues family25 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2025,\"entity\":\"company\",\"company\":{\"paymentsAbroad\":[{\"kind\":\"royalty\",\"amount\":100000}]}}") == [15000]
#guard dues family25 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2025,\"entity\":\"company\",\"company\":{\"paymentsAbroad\":[{\"kind\":\"rent\",\"amount\":100000}]}}") == [15000]
#guard dues family25 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2025,\"entity\":\"company\",\"company\":{}}") == []
#guard dues family26 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2026,\"entity\":\"company\",\"company\":{\"paymentsAbroad\":[{\"kind\":\"dividend\",\"amount\":100000}]}}") == [15000]
#guard dues family26 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2026,\"entity\":\"company\",\"company\":{\"paymentsAbroad\":[{\"kind\":\"services\",\"amount\":100000}]}}") == [15000]
#guard dues family26 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2026,\"entity\":\"company\",\"company\":{\"paymentsAbroad\":[{\"kind\":\"interest\",\"amount\":100000}]}}") == [15000]
#guard dues family26 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2026,\"entity\":\"company\",\"company\":{\"paymentsAbroad\":[{\"kind\":\"royalty\",\"amount\":100000}]}}") == [15000]
#guard dues family26 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2026,\"entity\":\"company\",\"company\":{\"paymentsAbroad\":[{\"kind\":\"rent\",\"amount\":100000}]}}") == [15000]
#guard dues family26 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2026,\"entity\":\"company\",\"company\":{}}") == []
#guard dues family25 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"wages\":100000}]}}") == []

end TvGlobal.G2Company3
