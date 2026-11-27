import TaxKernel.Global2

/-!
# JM 6: Withholding on dividends to non-residents (1200), generated (2026-11-23)

Kind `flat_on_base`, input `company`.
2025: Complete list of measures: Ministry Paper 17/2026 (FY2026/27, 12.2.2026) and its amendment (28.4.2026) list every revenue measure: GCT on imported digital services (Q4 FY2026/27, i.e. 2027), SCT on sweetened beverages $0.22 per gram of added sweetener (1.5.2026), SCT alcohol $1,230 -> $1,400 per LPA (15.5.2026), SCT cigarettes $17 -> $20 per stick (1.5.2026), GCT payable under the 20 % motor-vehicle duty concession (1.5.2026), EPL 0.5 % -> 0.85 % (1.5.2026), GCT on tourism activities 10 % -> 15 % from 1.4.2027, NHT transfer continued; Ministry Paper 09/25 adds the PIT threshold step of 1.4.2026 and accelerated capital allowances for YA 2025-2026. No measure on corporate income tax rates, withholding, property, transfer or stamp taxes, education tax or HEART. NIS rates are set by regulations outside these papers (not screened). Ordinary dividends to non-residents: 33 1/3 % (companies) and 25 % (individuals) reduced to 15 % from 1.4.2025 (Ministry Paper 09/25 item 5), so 2026 has 15 % all year; treaty and incentive rates unaffected. The 2025 entry is C (see errata).
2026: Complete list of measures: Ministry Paper 17/2026 (FY2026/27, 12.2.2026) and its amendment (28.4.2026) list every revenue measure: GCT on imported digital services (Q4 FY2026/27, i.e. 2027), SCT on sweetened beverages $0.22 per gram of added sweetener (1.5.2026), SCT alcohol $1,230 -> $1,400 per LPA (15.5.2026), SCT cigarettes $17 -> $20 per stick (1.5.2026), GCT payable under the 20 % motor-vehicle duty concession (1.5.2026), EPL 0.5 % -> 0.85 % (1.5.2026), GCT on tourism activities 10 % -> 15 % from 1.4.2027, NHT transfer continued; Ministry Paper 09/25 adds the PIT threshold step of 1.4.2026 and accelerated capital allowances for YA 2025-2026. No measure on corporate income tax rates, withholding, property, transfer or stamp taxes, education tax or HEART. NIS rates are set by regulations outside these papers (not screened). Ordinary dividends to non-residents: 33 1/3 % (companies) and 25 % (individuals) reduced to 15 % from 1.4.2025 (Ministry Paper 09/25 item 5), so 2026 has 15 % all year; treaty and incentive rates unaffected. The 2025 entry is C (see errata).
Parameters:
* withholding on ordinary dividends to non-residents: 15 (2025) -> 15 (2026); Income Tax Act (dividend withholding, non-residents)
* withholding on ordinary dividends to non-residents: 15 (2025) -> 15 (2026); Income Tax Act (dividend withholding, non-residents)

An input a rule needs that the line does not give is never charged 0: the family lists it as not computed.
The guards below were computed by famgen.py's own Python evaluation of the same rules (an independent check).
-/

namespace JmGlobal.G2Company6
open TaxKernel TaxKernel.Global

def name : String := "1200 Withholding on dividends to non-residents (G2)"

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

def levies25_0 : List CLevy :=
  []

def wht25_0 : Wht := { name := "Withholding on dividends to non-residents (ITA, Ministry Paper 09/25)", rules := [{ kind := .dividend, toCompany := some true, rateBp := 3333, statute := "Income Tax Act s. 40 / dividend withholding for non-residents; Ministry Paper 09/25 item 5 (11.3.2025; the enacting Act is not read): dividend to a company, 33.33 % before 1.4.2025 (33 1/3 % taken as 33.33 %: whole basis points), 15 % from it (the rate of the date given on the line; an undated line is read at 1 July of its year) (to 2025-04-01)" },
   { kind := .dividend, toCompany := some false, rateBp := 2500, statute := "Income Tax Act s. 40 / dividend withholding for non-residents; Ministry Paper 09/25 item 5 (11.3.2025; the enacting Act is not read): dividend to an individual, 25 % before 1.4.2025 (33 1/3 % taken as 33.33 %: whole basis points), 15 % from it (the rate of the date given on the line; an undated line is read at 1 July of its year) (to 2025-04-01)" }] }

def levies25_1 : List CLevy :=
  []

def wht25_1 : Wht := { name := "Withholding on dividends to non-residents (ITA, Ministry Paper 09/25)", rules := [{ kind := .dividend, toCompany := some true, rateBp := 1500, statute := "Income Tax Act s. 40 / dividend withholding for non-residents; Ministry Paper 09/25 item 5 (11.3.2025; the enacting Act is not read): dividend to a company, 33.33 % before 1.4.2025 (33 1/3 % taken as 33.33 %: whole basis points), 15 % from it (the rate of the date given on the line; an undated line is read at 1 July of its year) (from 2025-04-01)" },
   { kind := .dividend, toCompany := some false, rateBp := 1500, statute := "Income Tax Act s. 40 / dividend withholding for non-residents; Ministry Paper 09/25 item 5 (11.3.2025; the enacting Act is not read): dividend to an individual, 25 % before 1.4.2025 (33 1/3 % taken as 33.33 %: whole basis points), 15 % from it (the rate of the date given on the line; an undated line is read at 1 July of its year) (from 2025-04-01)" }] }

/-- The levies and withholding rules in force on date `d` (a tax that starts inside the year, rates that change inside it). -/
def levies25At (d : String) : List CLevy := (if d < "2025-04-01" then levies25_0 else levies25_1)
def wht25At (d : String) : Wht := (if d < "2025-04-01" then wht25_0 else wht25_1)

def levies26 : List CLevy :=
  []

def wht26 : Wht := { name := "Withholding on dividends to non-residents (ITA, Ministry Paper 09/25)", rules := [{ kind := .dividend, toCompany := some true, rateBp := 1500, statute := "Income Tax Act s. 40 / dividend withholding for non-residents; Ministry Paper 09/25 item 5 (11.3.2025; the enacting Act is not read): dividend to a company, 33.33 % before 1.4.2025 (33 1/3 % taken as 33.33 %: whole basis points), 15 % from it (the rate of the date given on the line; an undated line is read at 1 July of its year)" },
   { kind := .dividend, toCompany := some false, rateBp := 1500, statute := "Income Tax Act s. 40 / dividend withholding for non-residents; Ministry Paper 09/25 item 5 (11.3.2025; the enacting Act is not read): dividend to an individual, 25 % before 1.4.2025 (33 1/3 % taken as 33.33 %: whole basis points), 15 % from it (the rate of the date given on the line; an undated line is read at 1 July of its year)" }] }


def leviesOf (ls : List CLevy) (g : CanonGlobal) : List Charge :=
  if g.entity != .company then [] else
  ls.filterMap fun l =>
    if holds l g == some true && 0 < baseOf l g.company then
      some (charge l.oecd l.name (baseOf l g.company) (fun _ => baseOf l g.company) (fun v => l.rate.due v) (event := "year") (statute := l.statute))
    else none

/-- Withholding only for the payments a rule takes; the others are left to the kernel's unread-payment listing (incomplete). -/
def whtOf (w : Wht) (g : CanonGlobal) : List Charge :=
  if g.entity != .company then [] else
  (g.company.paymentsAbroad.zipIdx.filter fun (p, _) => (w.ruleFor p).isSome).map fun (p, i) =>
    let c := w.chargeOf p i
    let x := paymentXOf g i
    -- CARICOM Income Tax Treaty arts. 1, 11(1)-(2), effective for Jamaica and Belize by 1996:
    -- "Dividends paid by a company which is a resident of a Member State to a resident of
    -- another Member State shall be taxed only in the first-mentioned State."
    -- "The rate of tax on the gross dividends shall be 0%." Ordinary dividends only;
    -- recipient residence and treaty eligibility are input facts. TAJ official copy:
    -- https://www.jamaicatax.gov.jm/documents/10181/2600881/caricom.pdf/dd0c7b15-b78a-426b-9737-2cb5b1248c9c
    -- SHA256 8df2cd2d9f14cd92df96cb2e20c8325b0353879e194e5876d8bba6cd74ed5880
    if p.kind == .dividend && x.recipientState == "BZ" && x.treaty == some true then
      { c with gross := 0, due := 0, statute := "CARICOM Income Tax Treaty arts. 1, 11(1)-(2): ordinary dividends to a Belize resident, 0%" }
    else c

def charges (ls : List CLevy) (w : Wht) (g : CanonGlobal) : List Charge := leviesOf ls g ++ whtOf w g

/-- A sector test that cannot be decided, and a turnover test without turnover, are listed, never charged 0. -/
def notesOf (ls : List CLevy) (g : CanonGlobal) : List String :=
  if g.entity != .company then [] else
  ls.flatMap fun l =>
    (if holds l g == none then [l.oecd.code ++ " " ++ l.name ++ ": the sector decides the levy and \"company.sector\" is not given (not computed, incomplete)"] else [])
    ++ (if 0 ≤ l.minTurnover && g.company.turnover == 0 && 0 < baseOf l g.company then [l.oecd.code ++ " " ++ l.name ++ ": a turnover test applies and turnover is not given (not charged, incomplete)"] else [])
    ++ (if !l.notSectors.isEmpty && (companySectors g).isNone then [l.oecd.code ++ " " ++ l.name ++ ": \"company.sector\" not given: the standard rate is applied (the sectors with another rate are not known)"] else [])
    ++ (if l.base == 0 && 0 < g.company.lossesForward then [l.oecd.code ++ " " ++ l.name ++ ": losses brought forward are not applied to the base (not modelled)"] else [])

def family25 : Family := { name := name, covers := [.cit], run := fun _ g _ => charges (levies25At (eventDate g)) (wht25At (eventDate g)) g }
def family26 : Family := { name := name, covers := [.cit], run := fun _ g _ => charges levies26 wht26 g }
def notes25 (g : CanonGlobal) : List String := notesOf (levies25At (eventDate g)) g
def notes26 (g : CanonGlobal) : List String := notesOf levies26 g

#guard dues family25 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2025,\"entity\":\"company\",\"company\":{\"paymentsAbroad\":[{\"kind\":\"dividend\",\"amount\":100000,\"toCompany\":true}]},\"date\":\"2025-01-15\"}") == [33330]
#guard dues family25 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2025,\"entity\":\"company\",\"company\":{\"paymentsAbroad\":[{\"kind\":\"dividend\",\"amount\":100000,\"toCompany\":false}]},\"date\":\"2025-01-15\"}") == [25000]
#guard dues family25 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2025,\"entity\":\"company\",\"company\":{},\"date\":\"2025-01-15\"}") == []
#guard dues family25 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2025,\"entity\":\"company\",\"company\":{\"paymentsAbroad\":[{\"kind\":\"dividend\",\"amount\":100000,\"toCompany\":true}]},\"date\":\"2025-04-01\"}") == [15000]
#guard dues family25 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2025,\"entity\":\"company\",\"company\":{\"paymentsAbroad\":[{\"kind\":\"dividend\",\"amount\":100000,\"toCompany\":false}]},\"date\":\"2025-04-01\"}") == [15000]
#guard dues family25 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2025,\"entity\":\"company\",\"company\":{},\"date\":\"2025-04-01\"}") == []
#guard dues family26 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2026,\"entity\":\"company\",\"company\":{\"paymentsAbroad\":[{\"kind\":\"dividend\",\"amount\":100000,\"toCompany\":true}]}}") == [15000]
#guard dues family26 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2026,\"entity\":\"company\",\"company\":{\"paymentsAbroad\":[{\"kind\":\"dividend\",\"amount\":100000,\"toCompany\":false}]}}") == [15000]
#guard dues family26 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2026,\"entity\":\"company\",\"company\":{}}") == []
#guard dues family25 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"wages\":100000}]}}") == []

end JmGlobal.G2Company6
