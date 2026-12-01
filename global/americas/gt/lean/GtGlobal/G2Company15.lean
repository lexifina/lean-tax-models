import TaxKernel.Global2

/-!
# GT 15: Impuesto de Solidaridad (ISO, Decreto 73-2008) (6000), generated (2026-11-23)

Kind `flat_on_base`, input `company`.
2025: PwC WWTS Guatemala (all pages last reviewed 9.6.2026; corporate and individual significant developments: none during the past year). ISO (Decreto 73-2008) 1 % on the higher of net assets or gross income, paid quarterly, creditable against income tax, no refund. 2025 incomplete; parameters for both years: 1 % x max(net assets, gross income) a year (statute: a quarter of each, quarterly). Buildable only if the company line carries net assets (turnover exists).
2026: PwC WWTS Guatemala (all pages last reviewed 9.6.2026; corporate and individual significant developments: none during the past year). ISO (Decreto 73-2008) 1 % on the higher of net assets or gross income, paid quarterly, creditable against income tax, no refund. 2025 incomplete; parameters for both years: 1 % x max(net assets, gross income) a year (statute: a quarter of each, quarterly). Buildable only if the company line carries net assets (turnover exists).
Parameters:
* ISO rate and base: 1 (2025) -> 1 (2026); Decreto 73-2008 arts. 7, 8

An input a rule needs that the line does not give is never charged 0: the family lists it as not computed.
The guards below were computed by famgen.py's own Python evaluation of the same rules (an independent check).
-/

namespace GtGlobal.G2Company15
open TaxKernel TaxKernel.Global

def name : String := "6000 Impuesto de Solidaridad (ISO, Decreto 73-2008) (G2)"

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

/- Decreto 73-2008 art. 4 literal f) (SAT consolidated text 2025-01-18,
SHA-256 `d683435d801bc14f16aae1b04864333b8143a4a39bfcd89a98354dfa13356ae4`, reformed by Decreto 10-2012 art. 178):
"Están exentos del Impuesto de Solidaridad: ... f) Las personas individuales o jurídicas y los demás entes o patrimonios
afectos al Impuesto de Solidaridad, que paguen el Impuesto Sobre la Renta de conformidad con el Régimen Opcional
Simplificado Sobre Ingresos de Actividades Lucrativas de este Impuesto." -/
def isoRegime (g : CanonGlobal) : String :=
  let r := strField g.raw "regime"
  if r != "" then r else strField (g.raw.getObjValD "company") "regime"

def holds (l : CLevy) (g : CanonGlobal) : Option Bool :=
  let r := isoRegime g
  if r == "opcionalSimplificado" then some false
  else if r != "" && r != "utilidades" && r != "sobreUtilidades" then none
  else if !(l.flags.all g.company.flags.contains) || l.notFlags.any g.company.flags.contains || (0 ≤ l.minTurnover && g.company.turnover < l.minTurnover) then some false
  else if !l.notSectors.isEmpty then (match companySectors g with | none => some true | some ss => some (!ss.any l.notSectors.contains))
  else if l.sectors.isEmpty then some true
  else match companySectors g with
    | none => none
    | some ss => some (ss.any l.sectors.contains)

def levies25 : List CLevy :=
  [{ name := "Impuesto de Solidaridad (ISO, 1 % of the higher of net assets and gross income)", oecd := .other, base := 17, rate := { bands := [{ rateNum := 1 }], rateDen := 100 }, statute := "Decreto 73-2008 arts. 7, 8: 1 % of the higher of net assets and gross income (annual total of the four quarterly payments; creditable against income tax, art. 11)" }]

def wht25 : Wht := { name := "", rules := [] }

def levies26 : List CLevy :=
  [{ name := "Impuesto de Solidaridad (ISO, 1 % of the higher of net assets and gross income)", oecd := .other, base := 17, rate := { bands := [{ rateNum := 1 }], rateDen := 100 }, statute := "Decreto 73-2008 arts. 7, 8: 1 % of the higher of net assets and gross income (annual total of the four quarterly payments; creditable against income tax, art. 11)" }]

def wht26 : Wht := { name := "", rules := [] }


/-- Decreto 73-2008 art. 11 (tab corprate, 1 Dec 2026): the ISO and the income tax may be credited against each other
(the ISO paid against the income tax of the three following years, or the quarterly income tax against the ISO); in a
steady year the ISO is absorbed by the income tax up to its amount. The year's income tax is the régimen sobre las
utilidades charge already in `prev`. -/
def isrOf (prev : List Charge) : Int :=
  isum ((prev.filter fun c => c.oecd == .cit && c.event == "year" && c.tax.startsWith "Impuesto sobre la renta").map (·.due))

def leviesOf (ls : List CLevy) (g : CanonGlobal) (isr : Int := 0) : List Charge :=
  if g.entity != .company then [] else
  ls.filterMap fun l =>
    if holds l g == some true && 0 < baseOf l g.company then
      some (charge l.oecd l.name (baseOf l g.company) (fun _ => baseOf l g.company) (fun v => l.rate.due v) (credit := max 0 isr) (event := "year")
        (statute := l.statute ++ (if isr > 0 then "; art. 11: credited against the year's income tax" else "")))
    else none

/-- Withholding only for the payments a rule takes; the others are left to the kernel's unread-payment listing (incomplete). -/
def whtOf (w : Wht) (g : CanonGlobal) : List Charge :=
  if g.entity != .company then [] else
  (g.company.paymentsAbroad.zipIdx.filter fun (p, _) => (w.ruleFor p).isSome).map fun (p, i) => w.chargeOf p i

def charges (ls : List CLevy) (w : Wht) (g : CanonGlobal) (isr : Int := 0) : List Charge := leviesOf ls g isr ++ whtOf w g

/-- A sector test that cannot be decided, and a turnover test without turnover, are listed, never charged 0. -/
def notesOf (ls : List CLevy) (g : CanonGlobal) : List String :=
  if g.entity != .company then [] else
  ls.flatMap fun l =>
    (if holds l g == none then [l.oecd.code ++ " " ++ l.name ++ ": the sector decides the levy and \"company.sector\" is not given (not computed, incomplete)"] else [])
    ++ (if 0 ≤ l.minTurnover && g.company.turnover == 0 && 0 < baseOf l g.company then [l.oecd.code ++ " " ++ l.name ++ ": a turnover test applies and turnover is not given (not charged, incomplete)"] else [])
    ++ (if !l.notSectors.isEmpty && (companySectors g).isNone then [l.oecd.code ++ " " ++ l.name ++ ": \"company.sector\" not given: the standard rate is applied (the sectors with another rate are not known)"] else [])
    ++ (if l.base == 0 && 0 < g.company.lossesForward then [l.oecd.code ++ " " ++ l.name ++ ": losses brought forward are not applied to the base (not modelled)"] else [])

def family25 : Family := { name := name, covers := [.other], run := fun _ g prev => charges levies25 wht25 g (isrOf prev) }
def family26 : Family := { name := name, covers := [.other], run := fun _ g prev => charges levies26 wht26 g (isrOf prev) }
def notes25 (g : CanonGlobal) : List String := notesOf levies25 g
def notes26 (g : CanonGlobal) : List String := notesOf levies26 g

#guard dues family25 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2025,\"entity\":\"company\",\"company\":{\"profit\":1000000,\"turnover\":5000000,\"payroll\":400000,\"equity\":1000000}}") == [50000]
#guard dues family25 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2025,\"entity\":\"company\",\"company\":{\"profit\":1000000,\"turnover\":9000000,\"payroll\":400000,\"equity\":100000}}") == [90000]
#guard dues family25 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2025,\"entity\":\"company\",\"company\":{\"profit\":1000000,\"turnover\":100000,\"payroll\":400000,\"equity\":9000000}}") == [90000]
#guard dues family25 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2025,\"entity\":\"company\",\"company\":{}}") == []
#guard dues family26 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2026,\"entity\":\"company\",\"company\":{\"profit\":1000000,\"turnover\":5000000,\"payroll\":400000,\"equity\":1000000}}") == [50000]
#guard dues family26 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2026,\"entity\":\"company\",\"company\":{\"profit\":1000000,\"turnover\":9000000,\"payroll\":400000,\"equity\":100000}}") == [90000]
#guard dues family26 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2026,\"entity\":\"company\",\"company\":{\"profit\":1000000,\"turnover\":100000,\"payroll\":400000,\"equity\":9000000}}") == [90000]
#guard dues family26 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2026,\"entity\":\"company\",\"company\":{}}") == []
-- tab corprate: an income tax of 192 500 absorbs an ISO of 77 000 (credit); a smaller one leaves the rest due
#guard ((leviesOf levies26 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2026,\"entity\":\"company\",\"company\":{\"profit\":770000,\"turnover\":7700000,\"equity\":2310000}}") 192500).map (·.due)) == [0]
#guard ((leviesOf levies26 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2026,\"entity\":\"company\",\"company\":{\"profit\":77000,\"turnover\":7700000,\"equity\":2310000}}") 19250).map (·.due)) == [57750]
#guard dues family25 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"wages\":100000}]}}") == []
#guard dues family25 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2025,\"entity\":\"company\",\"regime\":\"opcionalSimplificado\",\"company\":{\"profit\":1000000,\"turnover\":5000000,\"equity\":1000000}}") == []
#guard dues family26 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2026,\"entity\":\"company\",\"regime\":\"opcionalSimplificado\",\"company\":{\"profit\":1000000,\"turnover\":5000000,\"equity\":1000000}}") == []

end GtGlobal.G2Company15
