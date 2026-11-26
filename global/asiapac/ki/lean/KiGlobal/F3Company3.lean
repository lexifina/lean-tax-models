import TaxKernel.Global2

/-!
# KI 3: Withholding tax on payments to non-residents (Income Tax Act 1990) (1200), generated (2026-11-23)

Kind `flat_on_base`, input `company`.
2025: MFED Kiribati fact sheet (June 2025) on ss. 90, 117 and 121 of the Income Tax Act: the payer withholds tax on dividend, interest, royalty, natural resource payment and management charge paid to a non-resident at the standard rate of 30 % (s. 9). For 2026: the 2026 Budget Speech names one tax measure (VAT (Amendment) Act) and no income tax measure (complete list of the speech's measures), so the 2025 rule continues.
2026: MFED Kiribati fact sheet (June 2025) on ss. 90, 117 and 121 of the Income Tax Act: the payer withholds tax on dividend, interest, royalty, natural resource payment and management charge paid to a non-resident at the standard rate of 30 % (s. 9). For 2026: the 2026 Budget Speech names one tax measure (VAT (Amendment) Act) and no income tax measure (complete list of the speech's measures), so the 2025 rule continues.
Parameters:
* withholding on dividends, interest, royalties, natural resource payments and management charges paid to non-residents (dividend): 30 (2025) -> 30 (2026); Income Tax Act 1990 ss. 9, 90, 117, 121
* withholding on dividends, interest, royalties, natural resource payments and management charges paid to non-residents (interest): 30 (2025) -> 30 (2026); Income Tax Act 1990 ss. 9, 90, 117, 121
* withholding on dividends, interest, royalties, natural resource payments and management charges paid to non-residents (royalty): 30 (2025) -> 30 (2026); Income Tax Act 1990 ss. 9, 90, 117, 121
* withholding on dividends, interest, royalties, natural resource payments and management charges paid to non-residents (services): 30 (2025) -> 30 (2026); Income Tax Act 1990 ss. 9, 90, 117, 121

An input a rule needs that the line does not give is never charged 0: the family lists it as not computed.
The guards below were computed by famgen.py's own Python evaluation of the same rules (an independent check).
-/

namespace KiGlobal.F3Company3
open TaxKernel TaxKernel.Global

def name : String := "1200 Withholding tax on payments to non-residents (Income Tax Act 1990) (F3)"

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
  []

def levies26 : List CLevy :=
  []

def wht25 : Wht := { name := "Withholding tax on payments to non-residents (standard rate 30 %)", rules := [{ kind := .dividend, rateBp := 3000, statute := "Income Tax Act 1990 ss. 9, 90, 117, 121: 30 % standard rate on dividend paid to a non-resident" },
   { kind := .interest, rateBp := 3000, statute := "Income Tax Act 1990 ss. 9, 90, 117, 121: 30 % standard rate on interest paid to a non-resident" },
   { kind := .royalty, rateBp := 3000, statute := "Income Tax Act 1990 ss. 9, 90, 117, 121: 30 % standard rate on royalty paid to a non-resident" },
   { kind := .services, rateBp := 3000, statute := "Income Tax Act 1990 ss. 9, 90, 117, 121: 30 % standard rate on services paid to a non-resident" }] }
def wht26 : Wht := { name := "Withholding tax on payments to non-residents (standard rate 30 %)", rules := [{ kind := .dividend, rateBp := 3000, statute := "Income Tax Act 1990 ss. 9, 90, 117, 121: 30 % standard rate on dividend paid to a non-resident" },
   { kind := .interest, rateBp := 3000, statute := "Income Tax Act 1990 ss. 9, 90, 117, 121: 30 % standard rate on interest paid to a non-resident" },
   { kind := .royalty, rateBp := 3000, statute := "Income Tax Act 1990 ss. 9, 90, 117, 121: 30 % standard rate on royalty paid to a non-resident" },
   { kind := .services, rateBp := 3000, statute := "Income Tax Act 1990 ss. 9, 90, 117, 121: 30 % standard rate on services paid to a non-resident" }] }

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
    ++ (if l.base == 0 && 0 < g.company.lossesForward then [l.oecd.code ++ " " ++ l.name ++ ": losses brought forward are not applied to the base (not modelled)"] else [])

def family25 : Family := { name := name, covers := [.cit], run := fun _ g _ => charges levies25 wht25 g }
def family26 : Family := { name := name, covers := [.cit], run := fun _ g _ => charges levies26 wht26 g }
def notes25 (g : CanonGlobal) : List String := notesOf levies25 g
def notes26 (g : CanonGlobal) : List String := notesOf levies26 g

#guard dues family25 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"entity\":\"company\",\"company\":{\"paymentsAbroad\":[{\"kind\":\"dividend\",\"amount\":100000}]}}") == [30000]
#guard dues family25 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"entity\":\"company\",\"company\":{\"paymentsAbroad\":[{\"kind\":\"interest\",\"amount\":100000}]}}") == [30000]
#guard dues family25 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"entity\":\"company\",\"company\":{\"paymentsAbroad\":[{\"kind\":\"royalty\",\"amount\":100000}]}}") == [30000]
#guard dues family25 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"entity\":\"company\",\"company\":{\"paymentsAbroad\":[{\"kind\":\"services\",\"amount\":100000}]}}") == [30000]
#guard dues family25 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"entity\":\"company\",\"company\":{}}") == []
#guard dues family26 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2026,\"entity\":\"company\",\"company\":{\"paymentsAbroad\":[{\"kind\":\"dividend\",\"amount\":100000}]}}") == [30000]
#guard dues family26 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2026,\"entity\":\"company\",\"company\":{\"paymentsAbroad\":[{\"kind\":\"interest\",\"amount\":100000}]}}") == [30000]
#guard dues family26 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2026,\"entity\":\"company\",\"company\":{\"paymentsAbroad\":[{\"kind\":\"royalty\",\"amount\":100000}]}}") == [30000]
#guard dues family26 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2026,\"entity\":\"company\",\"company\":{\"paymentsAbroad\":[{\"kind\":\"services\",\"amount\":100000}]}}") == [30000]
#guard dues family26 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2026,\"entity\":\"company\",\"company\":{}}") == []
#guard dues family25 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":100000}]}}") == []

end KiGlobal.F3Company3
