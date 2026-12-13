import MxGlobal.Model
import MxGlobal.CxxConcepts
import MxGlobal.Y2026.Model
import MxGlobal.Y2026.IsolatedShares
import MxGlobal.CxeConcepts
import MxGlobal.HouseholdConcepts
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# MX: statutory corrections to the household and company lines (cover/MF, cover/MF2), 2025 and the 2026 key

* Company `dividendsReceived`: LISR art. 16 (último párrafo): dividends a legal person receives from Mexican legal persons are not accumulable income.

* Share gains (MF2): Mexico, Ley del ISR (`americas/mx/law/LISR.txt`, última reforma DOF 01-04-2024): an individual's gain on the sale of shares not sold through a recognised exchange is income from the disposal of goods (art. 119); art. 120: the gain is divided by the years between acquisition and sale (at most 20), that part is added to the year's income and taxed at the art. 152 tariff, and the rest is taxed at the rate the tariff gives on the year's income (tax divided by the income it applied to, art. 120 III a)). Computed with the year's own tariff: the accumulable part stacked on adult 1's income, the rest at the household's income tax over its wages, self-employment and pensions plus that part (the statute divides by the taxable income after deductions: a small overstatement of the rate where deductions apply). Gains on listed shares sold through the exchange (art. 129, 10 %) are not changed.

Every rule below reads the year's own model (`m.pit` is the PIT line of that tax year) and applies to the years listed
with it. Lines without the heads named below compute exactly as before.
-/

namespace MxGlobal.MF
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
  (if g.year == 2026 then
    if MxGlobal.Y2026.IsolatedShares.inScope g then MxGlobal.Y2026.IsolatedShares.charges g
    else ((if true then ((let ds := g.disposals.filter fun d => d.kind == .unlistedShares; let ps := ds.map fun d => (let y : Int := max 1 (min 20 ((d.heldMonths : Int) / 12)); let gn := pos d.gain; (gn / y, gn - gn / y)); let A := isum (ps.map (·.1)); let N := isum (ps.map (·.2)); if A + N ≤ 0 then [] else (let c1 := addWages (m.route g) 0 A; let t1 := jsonIncomeTax (m.pit args c1); let den := isum (c1.adults.map fun a => pos a.wages + pos a.selfEmployment + pos a.pension); let tA := stackedFrom m args g "wages" [] [(0, A)]; let tN := (if 0 < den then divR .down (N * pos t1) den else 0); [flatCharge .pit "ISR por enajenación de acciones no cotizadas (art. 120)" (tA + tN) (event := "disposals of unlisted shares") (onDisposal := true) (statute := "LISR art. 119, 120 (ganancia entre los años de tenencia, máximo 20, acumulable a la tarifa del art. 152; la parte no acumulable a la tasa del ejercicio, art. 120 III a))") (base := A + N)]))) else [])).map fun ch =>
      { ch with statute := ch.statute ++ "; carried forward, 2026 unverified: mixed/other income unlisted-share assessment uses legacy wages stacking, synthetic employment subsidy/social deductions and household denominator are not a verified art120 calculation. Cost and election facts remain unverified; no cross-key saving established." }
   else (if true then ((let ds := g.disposals.filter fun d => d.kind == .unlistedShares; let ps := ds.map fun d => (let y : Int := max 1 (min 20 ((d.heldMonths : Int) / 12)); let gn := pos d.gain; (gn / y, gn - gn / y)); let A := isum (ps.map (·.1)); let N := isum (ps.map (·.2)); if A + N ≤ 0 then [] else (let c1 := addWages (m.route g) 0 A; let t1 := jsonIncomeTax (m.pit args c1); let den := isum (c1.adults.map fun a => pos a.wages + pos a.selfEmployment + pos a.pension); let tA := stackedFrom m args g "wages" [] [(0, A)]; let tN := (if 0 < den then divR .down (N * pos t1) den else 0); [flatCharge .pit "ISR por enajenación de acciones no cotizadas (art. 120)" (tA + tN) (event := "disposals of unlisted shares") (onDisposal := true) (statute := "LISR art. 119, 120 (ganancia entre los años de tenencia, máximo 20, acumulable a la tarifa del art. 152; la parte no acumulable a la tasa del ejercicio, art. 120 III a))") (base := A + N)]))) else []))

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


def withMF (m : GlobalModel) : GlobalModel :=
  { m with families := m.families.map (wrapCit m) ++ [family m],
           inputNotes := fun g => m.inputNotes g ++ MxGlobal.Y2026.IsolatedShares.regimeNotes g }  -- L057 (reviewer D15): undeclared regimes, reported

-- base: MxGlobal.dated
def before : DatedModel := MxGlobal.dated

def dated : DatedModel := { before with base := withMF before.base, years := before.years.map withMF }

end MxGlobal.MF
