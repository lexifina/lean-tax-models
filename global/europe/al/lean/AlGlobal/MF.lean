import AlGlobal.Model
import AlGlobal.Y2026.Model
import AlGlobal.HouseholdConcepts
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# AL: statutory corrections to the household and company lines (cover/MF, cover/MF6), 2025 and the 2026 key

* Company `dividendsReceived`: Ligji 29/2023 art. 29: dividends from a company in which at least 10 % is held for at least 24 months are exempt. The holding-period condition needs the `participationHeldDays` concept key; without it, the exemption applies when `participationBp >= 1000` (stake only).
* `incomes[]` records of the kinds no family of this model reads (interest, dividend, rent) are added to the household's aggregates the income tax sees (MF6; BS9 item 9, MF4's records scan): the composer lands such income as aggregates for this model, and the same amount given as a record was taxed 0.

Every rule below reads the year's own model (`m.pit` is the PIT line of that tax year) and applies to the years listed
with it. Lines without the heads named below compute exactly as before.
-/

namespace AlGlobal.MF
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


/-- Ligji 29/2023 neni 29(1)(a): "pjesëmarrje prej të paktën 10%" (bp). -/
def participationMinBp : Int := 1000

/-- Company `dividendsReceived`: Ligji 29/2023 art. 29: dividends from a company in which at least 10 % is held are
exempt (holding period requires the concept key; without it, the exemption applies when participationBp >= 1000). -/
def exemptDivs (m : GlobalModel) (g : CanonGlobal) : Int :=
  if g.entity != .company then 0 else
  let co := g.company
  let dom := pos (co.dividendsReceived - pos (TaxKernel.K.«foreignDividendsReceived».int (match g.raw.getObjVal? TaxKernel.K.«company».name with | .ok j => j | _ => Json.null) 0))
  min (pos co.dividendsReceived) (if decide (participationMinBp ≤ g.company.participationBp) then pct 10000 dom else 0)

/-- A company line with the exempt dividends taken out of profit. -/
def adjustCo (m : GlobalModel) (g : CanonGlobal) : CanonGlobal :=
  let ex := exemptDivs m g
  if ex == 0 then g else
  let co := g.company
  let co' : Company := { co with profit := co.profit - ex, dividendsReceived := co.dividendsReceived - ex }
  { g with company := co', raw := let cj := match g.raw.getObjVal? TaxKernel.K.«company».name with | .ok j => j | _ => Json.null
           g.raw.setObjVal! TaxKernel.K.«company».name ((cj.setObjVal! TaxKernel.K.«profit».name (toJson co'.profit)).setObjVal! TaxKernel.K.«dividendsReceived».name (toJson co'.dividendsReceived)) }

/-- The corporate income tax families see the company with the exempt dividends taken out. -/
def wrapCit (m : GlobalModel) (f : Family) : Family :=
  if !f.covers.contains .cit then f else
  { f with run := fun a g p =>
        if g.entity == .company && 0 < exemptDivs m g then f.run a (adjustCo m g) p else f.run a g p }


set_option linter.unusedVariables false in
def charges (m : GlobalModel) (args : List String) (g : CanonGlobal) : List Charge :=
  if g.companyOnly then [] else
  let h := g.household
  []

set_option linter.unusedVariables false in
def coCharges (m : GlobalModel) (args : List String) (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else []

def family (m : GlobalModel) : Family :=
  { name := "statutory corrections (household heads)", covers := [],
     run := fun args g _ => charges m args g ++ coCharges m args g }

/-- MF4: `incomes[]` records of the kinds no family of this model reads (interest, dividend, rent) are the household's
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

def withMF (m : GlobalModel) : GlobalModel :=
  { m with families := m.families.map (wrapCit m) ++ [family m], route := fun g => foldRecords [.interest, .dividend, .rent] g (m.route g) }

-- base: AlGlobal.dated
def before : DatedModel := AlGlobal.dated

def dated : DatedModel := { before with base := withMF before.base, years := before.years.map withMF }

end AlGlobal.MF

-- O3b literal pins: begin
-- provenance: statute (law/AL_income_29_2023.txt sha256 73ae478714cc8e5f, neni 29(1)(a): "aksione apo pjesëmarrje prej të paktën 10%"): the stake floor is 10 % = 1,000 bp
theorem anchor_AlGlobal_MF_participationMinBp_o3b : AlGlobal.MF.participationMinBp = 1000 := by decide
-- provenance: statute (same text, neni 29(1)): dividend 18,345,679 with a 1,000 bp stake -> exempt in full 18,345,679 (100 %); 999 bp -> 0
#guard (match Lean.Json.parse "{\"id\":\"t\",\"year\":2026,\"entity\":\"company\",\"company\":{\"turnover\":450000000,\"profit\":90000000,\"employees\":50,\"payroll\":90000000,\"dividendsReceived\":18345679,\"participationBp\":1000,\"participationHeldDays\":800}}" with | .ok j => (match TaxKernel.Global.parseGlobal j with | .ok g => AlGlobal.MF.exemptDivs AlGlobal.model g == 18345679 | .error _ => false) | .error _ => false)
#guard (match Lean.Json.parse "{\"id\":\"t\",\"year\":2026,\"entity\":\"company\",\"company\":{\"turnover\":450000000,\"profit\":90000000,\"employees\":50,\"payroll\":90000000,\"dividendsReceived\":18345679,\"participationBp\":999,\"participationHeldDays\":800}}" with | .ok j => (match TaxKernel.Global.parseGlobal j with | .ok g => AlGlobal.MF.exemptDivs AlGlobal.model g == 0 | .error _ => false) | .error _ => false)
-- O3b literal pins: end
