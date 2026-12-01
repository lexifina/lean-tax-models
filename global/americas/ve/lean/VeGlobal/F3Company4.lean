import TaxKernel.Global2

/-!
# VE 4: Withholding on payments to non-residents (1200), generated (2026-11-23)

Kind `table_by_class`, input `company`.
2025: Deloitte Venezuela Highlights 2026 (updated January 2026) and PwC WWTS corporate withholding taxes (reviewed 30.9.2026) give the non-resident rates of the ISLR (2015) and the withholding regulation Decreto 1.808 (1997); no 2025 act amends either (CIAT Observatorio 2025, the complete list of 2025 Venezuelan tax measures) and no 2026 act does (R5 screen of the 273 gaceta sumarios of 2026), so the 2025 and 2026 values are the same.
2026: Deloitte Venezuela Highlights 2026 (updated January 2026) and PwC WWTS corporate withholding taxes (reviewed 30.9.2026) give the non-resident rates of the ISLR (2015) and the withholding regulation Decreto 1.808 (1997); no 2025 act amends either (CIAT Observatorio 2025, the complete list of 2025 Venezuelan tax measures) and no 2026 act does (R5 screen of the 273 gaceta sumarios of 2026), so the 2025 and 2026 values are the same.
Parameters:
* non-resident WHT: royalties (34 % on 90 % of gross = 30.6 %): 30.6 (2025) -> 30.6 (2026); Ley ISLR (2015) arts. 48, 52; Decreto 1.808
* non-resident WHT: technical assistance fees (34 % on 30 % of gross = 10.2 %): 10.2 (2025) -> 10.2 (2026); Ley ISLR (2015) art. 42; Decreto 1.808
* non-resident WHT: interest to non-resident individuals: 34 (2025) -> 34 (2026); Ley ISLR (2015) art. 53; Decreto 1.808

An input a rule needs that the line does not give is never charged 0: the family lists it as not computed.
The guards below were computed by famgen.py's own Python evaluation of the same rules (an independent check).
-/

namespace VeGlobal.F3Company4
open TaxKernel TaxKernel.Global

def name : String := "1200 Withholding on payments to non-residents (F3)"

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

def wht25 : Wht := { name := "Withholding tax (non-residents)", rules := [{ kind := .royalty, rateBp := 3060, statute := "Ley ISLR (2015) arts. 48, 52; Decreto 1.808: royalties 34 % on 90 % of the gross (30.6 %)" },
   { kind := .services, rateBp := 1020, statute := "Ley ISLR (2015) art. 42; Decreto 1.808: technical assistance fees 34 % on 30 % of the gross (10.2 %)" },
   { kind := .interest, toCompany := some false, rateBp := 3400, statute := "Ley ISLR (2015) art. 53; Decreto 1.808: interest to a non-resident individual 34 %" }] }
def wht26 : Wht := { name := "Withholding tax (non-residents)", rules := [{ kind := .royalty, rateBp := 3060, statute := "Ley ISLR (2015) arts. 48, 52; Decreto 1.808: royalties 34 % on 90 % of the gross (30.6 %)" },
   { kind := .services, rateBp := 1020, statute := "Ley ISLR (2015) art. 42; Decreto 1.808: technical assistance fees 34 % on 30 % of the gross (10.2 %)" },
   { kind := .interest, toCompany := some false, rateBp := 3230, statute := "Ley ISLR (2015) art. 53; Decreto 1.808 (retenciones): interest to a non-resident individual, 34 % on 95 % of the gross (32.3 %)" }] }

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

#guard dues family25 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"entity\":\"company\",\"company\":{\"paymentsAbroad\":[{\"kind\":\"royalty\",\"amount\":100000}]}}") == [30600]
#guard dues family25 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"entity\":\"company\",\"company\":{\"paymentsAbroad\":[{\"kind\":\"services\",\"amount\":100000}]}}") == [10200]
#guard dues family25 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"entity\":\"company\",\"company\":{\"paymentsAbroad\":[{\"kind\":\"interest\",\"amount\":100000,\"toCompany\":false}]}}") == [34000]
#guard dues family25 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"entity\":\"company\",\"company\":{}}") == []
#guard dues family26 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2026,\"entity\":\"company\",\"company\":{\"paymentsAbroad\":[{\"kind\":\"royalty\",\"amount\":100000}]}}") == [30600]
#guard dues family26 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2026,\"entity\":\"company\",\"company\":{\"paymentsAbroad\":[{\"kind\":\"services\",\"amount\":100000}]}}") == [10200]
#guard dues family26 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2026,\"entity\":\"company\",\"company\":{\"paymentsAbroad\":[{\"kind\":\"interest\",\"amount\":100000,\"toCompany\":false}]}}") == [32300]
#guard dues family26 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2026,\"entity\":\"company\",\"company\":{}}") == []
#guard dues family25 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":100000}]}}") == []

end VeGlobal.F3Company4
