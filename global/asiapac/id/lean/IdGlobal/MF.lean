import IdGlobal.Model
import IdGlobal.CxxConcepts
import IdGlobal.Y2026.Model
import IdGlobal.Cover
import IdGlobal.CxeConcepts
import IdGlobal.HouseholdConcepts
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# ID: statutory corrections to the household and company lines (cover/MF), 2025 and the 2026 key

Indonesia, UU PPh (UU 7/1983 as amended by UU 36/2008, UU 11/2020 and UU 7/2021 HPP).

* Household `interest`: deposit and savings interest bears final PPh of 20 % (Pasal 4 (2) a; PP 131/2000): the model's own `incomes` family, run on the aggregate. Interest from a company, an individual or a fund (`incomePayers.interest.payer`) is ordinary income (Pasal 4 (1) f) taxed at the Pasal 17 rates with the other income.
* Household `dividends`: final PPh of 10 % (Pasal 17 (2c); the exemption for dividends reinvested in Indonesia, Pasal 4 (3) f, needs an input not in the line).
* Household `rentalIncome`: rent of land and buildings bears final PPh of 10 % of the gross amount (Pasal 4 (2) d; PP 34/2017 Pasal 2).
* Company `dividendsReceived`: Pasal 4 (3) f 1 a (UU 11/2020): dividends a domestic corporate taxpayer receives from a domestic company are not taxable income (no holding threshold).
* Share gains: Indonesia, UU PPh Pasal 4 (1) d: the gain on the transfer of unlisted shares is ordinary income taxed at the Pasal 17 rates with the other income (the 0.1 % final tax is for listed shares only).

Every rule below reads the year's own model (`m.pit` is the PIT line of that tax year) and applies to the years listed
with it. Lines without the heads named below compute exactly as before.
-/

namespace IdGlobal.MF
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
  (if true && (!(otherPayer g "interest")) then viaRecord m args g "1100 capital income (final/schedular)" .interest (h.interest) "household interest" else [])
  ++ (if true then (let a := (if otherPayer g "interest" then split g h.interest else []); if a.any (0 < ·.2) then [flatCharge .pit "PPh on interest from a company or person (Pasal 17 rates)" (stackedFrom m args g "wages" ([]) a) (event := "household interest (other payer)") (statute := "UU PPh Pasal 4 (1) f, Pasal 17 (1) a") (base := sumInts (a.map (·.2)))] else []) else [])
  ++ (if true && (true) then viaRecord m args g "1100 capital income (final/schedular)" .dividend (h.dividends) "household dividends" else [])
  ++ (if true then (let x := h.rentalIncome + isum ((g.incomes.filter (·.kind == .rent)).map (·.amount)); if 0 < x then [charge .pit "PPh final persewaan tanah dan/atau bangunan (10 %)" x (fun y => pct 10000 (pos y)) (fun y => pct 1000 y) (eventTag := some .householdRent) (statute := "UU PPh Pasal 4 (2) d; PP 34/2017 Pasal 2 (10 % of the gross rent)")] else []) else [])
  ++ (if true then (let a := split g (isum ((g.disposals.filter fun d => d.kind == .unlistedShares).map (·.gain))); if a.any (0 < ·.2) then [flatCharge .pit "Income tax on gains from unlisted shares (scale)" (stackedFrom m args g "wages" (([]) ++ (if true then (if otherPayer g "interest" then split g h.interest else []) else [])) a) (event := "disposals of unlisted shares") (onDisposal := true) (statute := "UU PPh Pasal 4 (1) d, Pasal 17 (1) a") (base := sumInts (a.map (·.2)))] else []) else [])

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

def withMF (m : GlobalModel) : GlobalModel := { m with families := m.families.map (wrapCit m) ++ [family m] }

-- base: IdGlobal.Cover.dated
def before : DatedModel := IdGlobal.Cover.dated

def dated : DatedModel := { before with base := withMF before.base, years := before.years.map withMF }

end IdGlobal.MF
