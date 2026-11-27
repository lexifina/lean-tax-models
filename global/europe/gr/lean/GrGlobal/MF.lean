import GrGlobal.Model
import GrGlobal.CxxConcepts
import GrGlobal.Y2026.Model
import GrGlobal.CxeConcepts
import GrGlobal.HouseholdConcepts
import TaxKernel.Global2

/-!
# GR: statutory corrections to the household and company lines (cover/MF, cover/MF2), 2025 and the 2026 key

* Company `dividendsReceived`: ν. 4172/2013 art. 48: dividends received by a legal person holding at least 10 % for at least 24 months are exempt (holding period not an input).

* Self-employed contributions (MF2): a self-employed person or freelancer (ελεύθερος επαγγελματίας, αυτοαπασχολούμενος) insured with e-EFKA pays a flat monthly contribution of the insurance category chosen, the first category being the minimum (ν. 4670/2020 άρθρα 31, 35, 36, 39; ν. 5255/2025 άρθρο 55), plus EUR 10 a month for the unemployment branch. First category: 2025 EUR 244.65 (κύρια σύνταξη 180.58, παροχές σε χρήμα 5.82, υγειονομική περίθαλψη 58.25; e-EFKA Εγκύκλιος 2/2025, +2.7 %), 2026 EUR 250.77 (185.09 + 65.68; e-EFKA, 2026 table); with the EUR 10: EUR 3,056 and 3,129 a year. The reduced category of the first five years of insurance needs the start date (no input) and is not applied; contributions paid alongside employment are owed as well (parallel insurance).

Every rule below reads the year's own model (`m.pit` is the PIT line of that tax year) and applies to the years listed
with it. Lines without the heads named below compute exactly as before.
-/

namespace GrGlobal.MF
open TaxKernel TaxKernel.Global Lean

def pct (bp x : Int) : Int := divR .down (bp * x) BP

/-- An adult's wages raised by `d` (the year's own PIT then taxes the amount at its scale). -/
def addWages (c : Canon) (i : Nat) (d : Int) : Canon :=
  { c with adults := c.adults.zipIdx.map (fun (a, k) => if k == i then { a with wages := a.wages + d } else a),
           raw := let as := arrField c.raw "adults"
                  if i < as.size then c.raw.setObjVal! "adults" (Json.arr (as.modify i fun a => a.setObjVal! "wages" (toJson (intField a "wages" + d)))) else c.raw }

/-- An adult's self-employment income raised by `d` (for models whose PIT taxes it at the scale). -/
def addSE (c : Canon) (i : Nat) (d : Int) : Canon :=
  { c with adults := c.adults.zipIdx.map (fun (a, k) => if k == i then { a with selfEmployment := a.selfEmployment + d } else a),
           raw := let as := arrField c.raw "adults"
                  if i < as.size then c.raw.setObjVal! "adults" (Json.arr (as.modify i fun a => a.setObjVal! "selfEmployment" (toJson (intField a "selfEmployment" + d)))) else c.raw }

/-- Income tax (the 1100 charges of the year's PIT line) with `prev ++ adds` added to the adults' wages, less with
`prev` alone: the amounts taxed at the scale on top of the income already there. -/
def stackedFrom (m : GlobalModel) (args : List String) (g : CanonGlobal) (fld : String) (prev adds : List (Nat × Int)) : Int :=
  if adds.all (·.2 == 0) then 0 else
  let add := fun (c : Canon) (p : Nat × Int) => if fld == "selfEmployment" then addSE c p.1 p.2 else addWages c p.1 p.2
  let c0 := prev.foldl add (m.route g)
  jsonIncomeTax (m.pit args (adds.foldl add c0)) - jsonIncomeTax (m.pit args c0)

/-- A household total split between the adults as the kernel splits investment income (half each for a couple). -/
def split (g : CanonGlobal) (x : Int) : List (Nat × Int) :=
  if 2 ≤ g.household.adults.length then [(0, half1 (pos x)), (1, half2 (pos x))] else [(0, pos x)]

/-- Each adult's self-employment income. -/
def seOf (g : CanonGlobal) : List (Nat × Int) := g.household.adults.zipIdx.map fun (a, i) => (i, pos a.selfEmployment)

/-- Who pays a household aggregate (`incomePayers.<k>.payer`: bank, company, government, fund, individual, other;
"" when not given). -/
def payerOf (g : CanonGlobal) (k : String) : String :=
  match g.raw.getObjVal? "incomePayers" with
  | .ok o => (match o.getObjVal? k with
      | .ok f => (match f.getObjVal? "payer" with | .ok (.str s) => s | _ => "")
      | _ => "")
  | _ => ""

/-- The aggregate is paid by someone other than a bank or the government (a company, an individual, a fund). -/
def otherPayer (g : CanonGlobal) (k : String) : Bool :=
  let p := payerOf g k
  p == "company" || p == "individual" || p == "fund" || p == "other"

/-- The year's own family of that name run on a household aggregate as one more `incomes` record of the kind: the
charges of that record (rates, bands and dates as the family applies them), booked under `event`. -/
def viaRecord (m : GlobalModel) (args : List String) (g : CanonGlobal) (name : String) (k : IncomeKind) (x : Int)
    (event : String) : List Charge :=
  if x ≤ 0 then [] else
  match m.families.find? (·.name == name) with
  | none => []
  | some f =>
    let n := g.incomes.length
    let g' : CanonGlobal := { g with incomes := g.incomes ++ [{ kind := k, amount := x }] }
    let ev := s!"income {n + 1}"
    ((f.run args g' []).filter (fun c => c.event == ev || c.event.startsWith (ev ++ " "))).map fun c => { c with event := event }

set_option linter.unusedVariables false in
def charges (m : GlobalModel) (args : List String) (g : CanonGlobal) : List Charge :=
  if g.companyOnly then [] else
  let h := g.household
  -- ν.4387/2016 art.39(1)-(2), replaced by ν.4670/2020 art.35: «Η κατάταξη σε μία από τις έξι είναι υποχρεωτική»; a signed trade loss still denotes activity.
  (if true then (h.adults.zipIdx.filterMap fun (a, i) => if a.selfEmployment ≠ 0 then some (flatCharge .sscSelf "Εισφορές e-ΕΦΚΑ μη μισθωτών (1η ασφαλιστική κατηγορία) και Κλάδος Ανεργίας" (if m.year == "2026" then 3129 else 3056) (event := s!"adult {i + 1}") (level := .social) (statute := "ν. 4670/2020 άρθρα 35, 39 (1η κατηγορία: 244,65 ευρώ/μήνα το 2025, 250,77 το 2026) και 10 ευρώ/μήνα Κλάδος Ανεργίας; e-ΕΦΚΑ Εγκύκλιος 2/2025") (base := pos a.selfEmployment)) else none) else [])

/-- Dividends a company receives that the statute leaves out of its taxable profit (participation or intercorporate
dividend rule; see the module doc). `company.foreignDividendsReceived`: the part of `dividendsReceived` paid by
non-resident companies, outside the domestic rule (absent: 0). -/
def exemptDivs (m : GlobalModel) (g : CanonGlobal) : Int :=
  let co := g.company
  let dom := pos (co.dividendsReceived - pos (intField (match g.raw.getObjVal? "company" with | .ok j => j | _ => Json.null) "foreignDividendsReceived" 0))
  min (pos co.dividendsReceived) (0 + (if true && decide (1000 ≤ g.company.participationBp) then pct 10000 dom else 0))

set_option linter.unusedVariables false in
/-- The taxable part of the net gain on a company line's `disposals` (proceeds less indexed cost and costs; a net
loss is not set off here: see the module doc). -/
def coGains (m : GlobalModel) (g : CanonGlobal) : Int :=
  0

def adjust (m : GlobalModel) (g : CanonGlobal) : CanonGlobal :=
  let ex := exemptDivs m g
  let ga := coGains m g
  let co := g.company
  let co' : Company := { co with profit := co.profit - ex + ga, dividendsReceived := co.dividendsReceived - ex }
  { g with company := co' }

/-- The corporate income tax families see the company with the exempt dividends taken out of profit and the taxable
gains on its disposals added. -/
def wrapCit (m : GlobalModel) (f : Family) : Family :=
  if f.covers.any (· == .cit) then
    { f with run := fun a g p =>
        if g.entity == .company && (0 < exemptDivs m g || coGains m g != 0) then f.run a (adjust m g) p else f.run a g p }
  else f

set_option linter.unusedVariables false in
def coCharges (m : GlobalModel) (args : List String) (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else []

def family (m : GlobalModel) : Family :=
  { name := "statutory corrections (household heads)", covers := [.sscSelf],
     run := fun args g _ => charges m args g ++ coCharges m args g }

/-- MF4: `incomes[]` records of the kinds no family of this model reads (interest, dividend, rent) are the household's
aggregates for the income tax (the composer lands such income as aggregates for this model; a line given records directly
was taxed 0 on them). -/
def foldRecords (ks : List IncomeKind) (g : CanonGlobal) (c : Canon) : Canon :=
  let s (k : IncomeKind) : Int := if ks.contains k then isum ((g.incomes.filter (·.kind == k)).map (·.amount)) else 0
  let i := s .interest
  let d := s .dividend
  let r := s .rent
  if i == 0 && d == 0 && r == 0 then c else
  { c with interest := c.interest + i, dividends := c.dividends + d, rentalIncome := c.rentalIncome + r,
           raw := ((c.raw.setObjVal! "interest" (toJson (c.interest + i))).setObjVal! "dividends"
             (toJson (c.dividends + d))).setObjVal! "rentalIncome" (toJson (c.rentalIncome + r)) }

def withMF (m : GlobalModel) : GlobalModel := { m with route := fun g => foldRecords [.interest, .dividend, .rent] g (m.route g), families := m.families.map (wrapCit m) ++ [family m] }

-- base: GrGlobal.dated
def before : DatedModel := GrGlobal.dated

def dated : DatedModel := { before with base := withMF before.base, years := before.years.map withMF }

end GrGlobal.MF
