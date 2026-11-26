import TaxKernel.Global2

/-!
# MH 5: Net profit tax (Net Profit Tax Act 2025) (1200), generated (2026-11-23)

Kind `flat_on_base`, input `company`.
2025: Complete list screen: Nitijela Public Laws by year, P.L. 2024-1..18, 2025-19..55, 2026-56..81 (contiguous; last P.L. 2026-81 Appropriations FY2027). Tax Acts in it: P.L. 2024-14 and 2025-34 (wage tax), 2025-31 (Import Duties s. 227), 2025-38 Net Profit Tax, 2025-39 (sports import-duty exemption), 2025-46 Excise Tax, 2025-47 Consumption Tax, 2025-48 Tax Administration, 2026-68 Income Tax (Amendment), 2026-69 Betelnut (import duty); no Act on social security, property, wealth, inheritance or transfer taxes. Net Profit Tax Act 2025 (P.L. 2025-38, OCR of the official scan) s. 49 (2): "This Chapter shall apply to tax years commencing on or after October 1, 2026"; tax year = 12 months ending 30 September (s. 2 mmm); s. 48 repeals ITA 1989 Parts III (gross revenue), IV, VI (non-resident), VII (incentives) from that date. s. 5: net profit tax 16 % of taxable income (gross revenue less deductions, s. 9); a person subject to gross revenue tax is not subject to it (s. 5 (3)).
2026: Complete list screen: Nitijela Public Laws by year, P.L. 2024-1..18, 2025-19..55, 2026-56..81 (contiguous; last P.L. 2026-81 Appropriations FY2027). Tax Acts in it: P.L. 2024-14 and 2025-34 (wage tax), 2025-31 (Import Duties s. 227), 2025-38 Net Profit Tax, 2025-39 (sports import-duty exemption), 2025-46 Excise Tax, 2025-47 Consumption Tax, 2025-48 Tax Administration, 2026-68 Income Tax (Amendment), 2026-69 Betelnut (import duty); no Act on social security, property, wealth, inheritance or transfer taxes. Net Profit Tax Act 2025 (P.L. 2025-38, OCR of the official scan) s. 49 (2): "This Chapter shall apply to tax years commencing on or after October 1, 2026"; tax year = 12 months ending 30 September (s. 2 mmm); s. 48 repeals ITA 1989 Parts III (gross revenue), IV, VI (non-resident), VII (incentives) from that date. s. 5: net profit tax 16 % of taxable income (gross revenue less deductions, s. 9); a person subject to gross revenue tax is not subject to it (s. 5 (3)).
Parameters:
* tax on business profits: None (2025) -> 16 (2026, from 2026-10-01); Net Profit Tax Act 2025 ss. 5, 49 (2)

An input a rule needs that the line does not give is never charged 0: the family lists it as not computed.
The guards below were computed by famgen.py's own Python evaluation of the same rules (an independent check).
-/

namespace MhGlobal.G2Company5
open TaxKernel TaxKernel.Global

def name : String := "1200 Net profit tax (Net Profit Tax Act 2025) (G2)"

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

def wht25 : Wht := { name := "", rules := [] }

def levies26_0 : List CLevy :=
  []

def wht26_0 : Wht := { name := "", rules := [] }

def levies26_1 : List CLevy :=
  [{ name := "Net profit tax (Net Profit Tax Act 2025 s. 5, 16 %)", oecd := .cit, base := 0, rate := { bands := [{ rateNum := 4 }], rateDen := 25 }, minTurnover := 300000, statute := "Net Profit Tax Act 2025 s. 5: 16 % of taxable income for tax years commencing on or after 1.10.2026 (profit + add-backs - exempt income; s. 9 deductions not modelled), a business with gross revenue of $300,000 or more (below it the gross revenue tax of s. 6)" }]

def wht26_1 : Wht := { name := "", rules := [] }

/-- The levies and withholding rules in force on date `d` (a tax that starts inside the year, rates that change inside it). -/
def levies26At (d : String) : List CLevy := (if d < "2026-10-01" then levies26_0 else levies26_1)
def wht26At (d : String) : Wht := (if d < "2026-10-01" then wht26_0 else wht26_1)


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

def family25 : Family := { name := name, covers := [], run := fun _ g _ => charges levies25 wht25 g }
def family26 : Family := { name := name, covers := [.cit], run := fun _ g _ => charges (levies26At (eventDate g)) (wht26At (eventDate g)) g }
def notes25 (g : CanonGlobal) : List String := notesOf levies25 g
def notes26 (g : CanonGlobal) : List String := notesOf (levies26At (eventDate g)) g

#guard dues family25 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2025,\"entity\":\"company\",\"company\":{}}") == []
#guard dues family26 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2026,\"entity\":\"company\",\"company\":{\"profit\":1000000,\"turnover\":5000000,\"payroll\":400000,\"equity\":1000000},\"date\":\"2026-01-15\"}") == []
#guard dues family26 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2026,\"entity\":\"company\",\"company\":{},\"date\":\"2026-01-15\"}") == []
#guard dues family26 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2026,\"entity\":\"company\",\"company\":{\"profit\":1000000,\"turnover\":5000000,\"payroll\":400000,\"equity\":1000000},\"date\":\"2026-10-01\"}") == [160000]
#guard dues family26 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2026,\"entity\":\"company\",\"company\":{\"profit\":1000000,\"turnover\":299999,\"payroll\":400000,\"equity\":1000000},\"date\":\"2026-10-01\"}") == []
#guard dues family26 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2026,\"entity\":\"company\",\"company\":{},\"date\":\"2026-10-01\"}") == []
#guard dues family25 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"wages\":100000}]}}") == []

end MhGlobal.G2Company5
