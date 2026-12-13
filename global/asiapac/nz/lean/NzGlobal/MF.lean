import NzGlobal.Model
import NzGlobal.CxxConcepts
import NzGlobal.Y2026.Model
import NzGlobal.Periods
import NzGlobal.Cover
import NzGlobal.CxeConcepts
import NzGlobal.HouseholdConcepts
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# NZ: statutory corrections to the household and company lines (cover/MF), 2025 and the 2026 key

* Company `dividendsReceived`: New Zealand: dividends between companies of a wholly-owned group are exempt income (ITA 2007 s CW 10); other dividends from New Zealand companies carry imputation credits that offset the tax (subpart LE), taken here as fully imputed at the 28 % rate.

Every rule below reads the year's own model (`m.pit` is the PIT line of that tax year) and applies to the years listed
with it. Lines without the heads named below compute exactly as before.
-/

namespace NzGlobal.MF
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
  min (pos co.dividendsReceived) ((if true && decide (0 ≤ g.company.participationBp) then pct 10000 dom else 0))

def dropDivs (g : CanonGlobal) (ex : Int) : CanonGlobal :=
  let co := g.company
  let co' : Company := { co with profit := co.profit - ex, dividendsReceived := co.dividendsReceived - ex }
  { g with company := co' }

/-- The corporate income tax families see the company with the exempt dividends taken out of profit. -/
def wrapCit (m : GlobalModel) (f : Family) : Family :=
  -- The 2024 branch has only the ordinary rate read; its dividend credits remain unread.
  if m.year == 2024 then f else if f.covers.any (· == .cit) then
    { f with run := fun a g p =>
        let ex := if g.entity == .company then exemptDivs m g else 0
        if ex ≤ 0 then f.run a g p else f.run a (dropDivs g ex) p }
  else f

set_option linter.unusedVariables false in
def coCharges (m : GlobalModel) (args : List String) (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else []

def family (m : GlobalModel) : Family :=
  { name := "statutory corrections (household heads)", covers := [],
     run := fun args g _ => charges m args g ++ coCharges m args g }

/-- MF4: `incomes[]` records of the kinds no family of this model reads (interest, rent) are the household's
aggregates for the income tax (the composer lands such income as aggregates for this model; a line given records directly
was taxed 0 on them). -/
def foldRecords (ks : List IncomeKind) (g : CanonGlobal) (c : HouseholdLine) : HouseholdLine :=
  let s (k : IncomeKind) : Int := if ks.contains k then isum ((g.incomes.filter (·.kind == k)).map (·.amount)) else 0
  let i := s .interest
  let d := s .dividend
  let r := s .rent
  if i == 0 && d == 0 && r == 0 then c else
  { c with interest := c.interest + i, dividends := c.dividends + d, rentalIncome := c.rentalIncome + r,
           raw := ((c.raw.setObjVal! TaxKernel.K.«interest».name (toJson (c.interest + i))).setObjVal! TaxKernel.K.«dividends».name
             (toJson (c.dividends + d))).setObjVal! TaxKernel.K.«rentalIncome».name (toJson (c.rentalIncome + r)) }

def directDividendYear (g : CanonGlobal) : Bool :=
  g.entity == .household && (g.year == 2025 || g.year == 2026)

def ordinaryCashDividend (g : CanonGlobal) (item : Income) (index : Nat) : Bool :=
  let record := (TaxKernel.K.«incomes».arr g.raw).getD index Json.null
  let noCredit := fun key => match record.getObjVal? key with
    | .error _ | .ok .null => true
    | .ok value => value.getInt?.toOption == some 0
  let validOwner := match record.getObjVal? TaxKernel.K.«person».name with
    | .error _ => true
    | .ok value => value.getNat?.toOption == some item.person
  item.kind == .dividend && !item.foreign && item.withheld == 0 && item.amount ≥ 0 &&
    validOwner && item.person < g.household.adults.length && !TaxKernel.K.«fullyImputed».bool record &&
    noCredit "imputationCredit" && noCredit "imputationCreditCents"

def routeDividendCash (g : CanonGlobal) (c : HouseholdLine) : HouseholdLine :=
  if !directDividendYear g then c else
  let records := g.incomes.zipIdx.filter fun (item, index) => ordinaryCashDividend g item index
  if records.isEmpty then c else
  -- ITA 2007 CD 1(1), CD 15(1)(a): the recipient derives the cash; only an attached credit increases it.
  let amountFor (owner : Nat) : Int := records.foldl (fun total (entry : Income × Nat) =>
    if entry.1.person == owner then total + entry.1.amount else total) 0
  let amounts := c.adults.zipIdx.map fun (_, owner) => amountFor owner
  { c with raw := c.raw.setObjVal! TaxKernel.K.«_nzRecordDividendCash».name (toJson amounts) }

def withMF (m : GlobalModel) : GlobalModel := { m with
  route := fun g => routeDividendCash g (foldRecords [.interest, .rent] g (m.route g))
  families := m.families.map (wrapCit m) ++ [family m]
  unsupported := fun args g => m.unsupported args g ++
    (if directDividendYear g && g.incomes.zipIdx.any (fun (item, index) =>
      item.kind == .dividend && !item.foreign && !ordinaryCashDividend g item index) then
      ["Domestic dividend records require a valid individual owner, nonnegative cash before withholding and no attached credit or withholding; use the household dividend inputs for fully imputed amounts."] else []) }

-- base: NzGlobal.Cover.dated
def before : DatedModel := NzGlobal.Cover.dated

def dated : DatedModel := { before with base := withMF before.base, years := before.years.map withMF }

end NzGlobal.MF
