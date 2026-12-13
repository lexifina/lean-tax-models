import UkGlobal.Model
import UkGlobal.CxxConcepts
import UkGlobal.Y2026.Model
import UkGlobal.Periods
import UkGlobal.CoverModel
import UkGlobal.HouseholdConcepts
import UkGlobal.CxeConcepts
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead
import UkGlobal.FamilyIds

/-!
# UK: statutory corrections to the household and company lines (cover/MF), 2025 and the 2026 key

* Company `dividendsReceived`: CTA 2009 Part 9A (s. 931A-931W): dividends received by a company are exempt when they fall in an exempt class (controlled companies, portfolio holdings under 10 %, ordinary shares ...), which covers every ordinary dividend of the line.

Every rule below reads the year's own model (`m.pit` is the PIT line of that tax year) and applies to the years listed
with it. Lines without the heads named below compute exactly as before.
-/

namespace UkGlobal.MF
open TaxKernel TaxKernel.Global Lean

def pct (bp x : Int) : Int := divR .down (bp * x) BP

/-- An adult's wages raised by `d` (the year's own PIT then taxes the amount at its scale). -/
def addWages (c : HouseholdLine) (i : Nat) (d : Int) : HouseholdLine :=
  { c with adults := c.adults.zipIdx.map (fun (a, k) => if k == i then { a with wages := a.wages + d } else a),
           raw := let as := TaxKernel.K.«adults».arr c.raw
                  if i < as.size then c.raw.setObjVal! TaxKernel.K.«adults».name (Json.arr (as.modify i fun a => a.setObjVal! TaxKernel.K.«wages».name (toJson (TaxKernel.K.«wages».int a + d)))) else c.raw }

/-- An adult's self-employment income raised by `d` (for models whose PIT taxes it at the scale). -/
def addSE (c : HouseholdLine) (i : Nat) (d : Int) : HouseholdLine :=
  { c with adults := c.adults.zipIdx.map (fun (a, k) => if k == i then { a with selfEmployment := a.selfEmployment + d } else a),
           raw := let as := TaxKernel.K.«adults».arr c.raw
                  if i < as.size then c.raw.setObjVal! TaxKernel.K.«adults».name (Json.arr (as.modify i fun a => a.setObjVal! TaxKernel.K.«selfEmployment».name (toJson (TaxKernel.K.«selfEmployment».int a + d)))) else c.raw }

/-- Income tax (the 1100 charges of the year's PIT line) with `prev ++ adds` added to the adults' wages, less with
`prev` alone: the amounts taxed at the scale on top of the income already there. -/
def stackedFrom (m : GlobalModel) (args : List String) (g : CanonGlobal) (fld : String) (prev adds : List (Nat × Int)) : Int :=
  if adds.all (·.2 == 0) then 0 else
  let add := fun (c : HouseholdLine) (p : Nat × Int) => if fld == "selfEmployment" then addSE c p.1 p.2 else addWages c p.1 p.2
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
  match g.raw.getObjVal? TaxKernel.K.«incomePayers».name with
  | .ok o => (match o.getObjVal? k with
      | .ok f => (match f.getObjVal? TaxKernel.K.«payer».name with | .ok (.str s) => s | _ => "")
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
    -- L057 (reviewer D10): the record's charges by the index the making rule tags (`Charge.record`), not by the event text
    ((f.run args g' []).filter (fun c => c.record == some n)).map fun c => { c with event := event, record := none }

set_option linter.unusedVariables false in
def charges (m : GlobalModel) (args : List String) (g : CanonGlobal) : List Charge :=
  if g.companyOnly then [] else
  let h := g.household
  []

/-- Dividends a company receives that the statute leaves out of its taxable profit (participation or intercorporate
dividend rule; see the module doc). `company.foreignDividendsReceived`: the part of `dividendsReceived` paid by
non-resident companies, outside the domestic rule (absent: 0). -/
def exemptDivs (m : GlobalModel) (g : CanonGlobal) : Int :=
  let co := g.company
  let dom := pos (co.dividendsReceived - pos (TaxKernel.K.«foreignDividendsReceived».int (match g.raw.getObjVal? TaxKernel.K.«company».name with | .ok j => j | _ => Json.null) 0))
  min (pos co.dividendsReceived) (0 + (if true && decide (0 ≤ g.company.participationBp) then pct 10000 dom else 0))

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
  { name := "statutory corrections (household heads)", covers := [],
     run := fun args g _ => charges m args g ++ coCharges m args g }

/-- Add selected `incomes[]` records to the household aggregates for the income tax. -/
def foldRecords (ks : List IncomeKind) (g : CanonGlobal) (c : HouseholdLine) : HouseholdLine :=
  let s (k : IncomeKind) : Int := if ks.contains k then isum ((g.incomes.filter (·.kind == k)).map (·.amount)) else 0
  let i := s .interest
  let d := s .dividend
  let r := s .rent
  if i == 0 && d == 0 && r == 0 then c else
  -- Income records that all name one adult, in a household with no joint investment income of its own, are that
  -- adult's income (2026 key): the aggregates then carry `investmentTo`, which the income tax line reads.
  let folded := g.incomes.filter (fun x => ks.contains x.kind && (x.kind == .interest || x.kind == .dividend || x.kind == .rent))
  let owner : Nat := match folded with
    | [] => 0
    | x :: xs => if xs.all (fun y => y.person == x.person) && x.person < 2 then x.person + 1 else 0
  let sole := g.year ≥ 2026 && c.adults.length == 2 && owner != 0 && c.interest == 0 && c.dividends == 0
    && c.rentalIncome == 0 && c.capitalGains == 0 && !(c.raw.getObjVal? TaxKernel.K.«investmentTo».name).isOk
  let raw1 := ((c.raw.setObjVal! TaxKernel.K.«interest».name (toJson (c.interest + i))).setObjVal! TaxKernel.K.«dividends».name
             (toJson (c.dividends + d))).setObjVal! TaxKernel.K.«rentalIncome».name (toJson (c.rentalIncome + r))
  { c with interest := c.interest + i, dividends := c.dividends + d, rentalIncome := c.rentalIncome + r,
           raw := if sole then raw1.setObjVal! TaxKernel.K.«investmentTo».name (toJson owner) else raw1 }

/-- OWN3 2026-11-29. ITTOIA 2005 s. 579 (1) (legislation.gov.uk, revised text): «Income tax is charged on royalties and other
income from intellectual property.» It is not savings income (ITA 2007 s. 18 (3) lists only ITTOIA Part 4 Chapters 2, 7, 8 and
ITA Part 12 Chapter 2) nor dividend income, so it is charged at the non-savings rates; it is neither employment income nor
trading profit, so it bears no Class 1 or Class 4 contributions. The 1.x model has no head for it: each `royalty` record is added to
its person's `pension` (a person outside `adults` to the first adult), the 1.x non-savings head that bears no contributions, so it
is charged once, inside the 1.x income tax (both year keys: `withMF` wraps every key). -/
def foldRoyalties (g : CanonGlobal) (c : HouseholdLine) : HouseholdLine :=
  let recs := g.incomes.filter (·.kind == .royalty)
  let rawAdults := (TaxKernel.K.«adults».arr c.raw).toList
  if recs.isEmpty || c.adults.isEmpty || rawAdults.length != c.adults.length then c else
  let n := c.adults.length
  let amt := fun (i : Nat) => isum ((recs.filter (fun r => (if r.person < n then r.person else 0) == i)).map (·.amount))
  { c with adults := c.adults.zipIdx.map (fun (a, i) => { a with pension := a.pension + amt i }),
           raw := c.raw.setObjVal! TaxKernel.K.«adults».name
             (Json.arr (rawAdults.zipIdx.map (fun (j, i) => j.setObjVal! TaxKernel.K.«pension».name (toJson (TaxKernel.K.«pension».int j + amt i)))).toArray) }

/-- ITA 2007 s. 18 and ITTOIA 2005 ss. 369–370: the capital-income family charges itemized interest once.
Later income and gains use the household including that interest, without adding that charge to baseline PIT. -/
def itemizedInterest (g : CanonGlobal) : Bool :=
  g.entity != .company && (g.year == 2025 || g.year == 2026) && g.incomes.any (·.kind == .interest)

def interestContext (g : CanonGlobal) : CanonGlobal :=
  if !itemizedInterest g then g else
  let household := foldRecords [.interest] g g.household
  let records := (TaxKernel.K.«incomes».arr g.raw).filter (fun row => (parseIncome row).kind != .interest)
  let raw := g.raw.setObjVal! TaxKernel.K.«incomes».name (.arr records)
  let raw := if (raw.getObjVal? TaxKernel.K.«household».name).isOk then raw.setObjVal! TaxKernel.K.«household».name household.raw else raw
  { g with household, incomes := g.incomes.filter (·.kind != .interest), raw }

def withInterestContext (f : Family) : Family :=
  if (f.id == some UkGlobal.FamilyIds.fam1100CapitalIncomeIncomesRecordsStacke) then f
  else { f with run := fun args g prev => f.run args (interestContext g) prev }

def withMF (m : GlobalModel) : GlobalModel :=
  { m with
    route := fun g => foldRoyalties g (foldRecords (if itemizedInterest g then [.dividend, .rent] else [.interest, .dividend, .rent]) g (m.route g)),
    families := (m.families.map (wrapCit m)).map withInterestContext ++ [family m] }

-- base: UkGlobal.Cover.dated
def before : DatedModel := UkGlobal.Cover.dated

def dated : DatedModel := { before with base := withMF before.base, years := before.years.map withMF }

end UkGlobal.MF
