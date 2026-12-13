import UgGlobal.Model
import UgGlobal.Y2026.Model
import UgGlobal.Periods
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# UG: statutory corrections to the household and company lines (cover/MF), 2025 and the 2026 key

Uganda, Income Tax Act Cap. 338 (consolidation 2024-12-23, `ita_2024-12-23.txt`).

* Household `interest`, `dividends`: resident withholding tax, 15 % (the model's own `incomes` families, run on the aggregate).
* Household `rentalIncome`: s. 5, 6 (2) and Schedule 4 Part II: rental tax of an individual, nil up to UGX 2,820,000 of gross rental income a year, 12 % above.
* Adults' `selfEmployment`: business income is chargeable income of a resident individual, taxed at the Schedule 4 Part I rates (s. 4, 6 (1)) with employment income.
* Company `dividendsReceived`: s. 73 (2): a dividend paid by a resident company to a resident company controlling 25 % or more of its voting power is exempt (s. 73 (3) exceptions: redeemable shares of financial institutions, s. 75: no input).

Every rule below reads the year's own model (`m.pit` is the PIT line of that tax year) and applies to the years listed
with it. Lines without the heads named below compute exactly as before.
-/

namespace UgGlobal.MF
open TaxKernel TaxKernel.Global Lean

def pct (bp x : Int) : Int := divR .down (bp * x) BP

/-- An adult's wages raised by `d` (the year's own PIT then taxes the amount at its scale). -/
def addWages (c : HouseholdLine) (i : Nat) (d : Int) : HouseholdLine :=
  { c with adults := c.adults.zipIdx.map (fun (a, k) => if k == i then { a with wages := a.wages + d } else a),
           raw := let as := TaxKernel.K.«adults».arr c.raw
                  if i < as.size then c.raw.setObjVal! TaxKernel.K.«adults».name (Json.arr (as.modify i fun a => a.setObjVal! TaxKernel.K.«wages».name (toJson (TaxKernel.K.«wages».int a + d)))) else c.raw }

/-- Income tax (the 1100 charges of the year's PIT line) with `prev ++ adds` added to the adults' wages, less with
`prev` alone: the amounts taxed at the scale on top of the income already there. -/
def stackedFrom (m : GlobalModel) (args : List String) (g : CanonGlobal) (prev adds : List (Nat × Int)) : Int :=
  if adds.all (·.2 == 0) then 0 else
  let c := m.route g
  let c0 := prev.foldl (fun c (i, d) => addWages c i d) c
  jsonIncomeTax (m.pit args (adds.foldl (fun c (i, d) => addWages c i d) c0)) - jsonIncomeTax (m.pit args c0)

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

/-- ITA Cap. 338 s. 5, Schedule 4 Part II: annual threshold of gross rental income of an individual (UGX). -/
def rentalThreshold : Int := 2820000

/-- ITA Cap. 338 Schedule 4 Part II: rental tax rate of an individual above the threshold (basis points). -/
def rentalRateBp : Int := 1200

set_option linter.unusedVariables false in
def charges (m : GlobalModel) (args : List String) (g : CanonGlobal) : List Charge :=
  if g.companyOnly then [] else
  let h := g.household
  interestCharges h.interest (UgTax.interestMeta g.raw) "household interest" -- ITA ss. 127, 139(a), 146(3); assessed by the PIT line.
  ++ (let source := match g.raw.getObjVal? TaxKernel.K.«incomePayers».name with
        | .ok o => match o.getObjVal? TaxKernel.K.«dividend».name with | .ok j => j | _ => Lean.Json.null
        | _ => Lean.Json.null
      if h.dividends == 0 then [] else dividendCharges h.dividends source "household dividends") -- Schedule 4 Part IX para. 2: explicit listed-company exception.
  ++ (if true then (let a := seOf g; if a.any (0 < ·.2) then [flatCharge .pit "Income tax on business income" (stackedFrom m args g ([]) a) (event := "business income") (statute := "ITA s. 4, 6 (1), Schedule 4 Part I (resident individual rates, with employment income)") (base := sumInts (a.map (·.2)))] else []) else [])
  ++ (if true then ((let x := h.rentalIncome + isum ((g.incomes.filter (·.kind == .rent)).map (·.amount)); if rentalThreshold < x then [charge .pit "Rental tax (individual)" x (fun y => pos (y - rentalThreshold)) (fun y => pct rentalRateBp y) (eventTag := some .householdRent) (statute := "ITA s. 5, 6 (2), Schedule 4 Part II: nil to UGX 2,820,000 of gross rental income a year, 12 % above")] else [])) else [])

/-- Dividends a company receives that the statute leaves out of its taxable profit (participation or intercorporate
dividend rule; see the module doc). `company.foreignDividendsReceived`: the part of `dividendsReceived` paid by
non-resident companies, outside the domestic rule (absent: 0). -/
def exemptDivs (m : GlobalModel) (g : CanonGlobal) : Int :=
  let co := g.company
  let dom := pos (co.dividendsReceived - pos (TaxKernel.K.«foreignDividendsReceived».int (match g.raw.getObjVal? TaxKernel.K.«company».name with | .ok j => j | _ => Json.null) 0))
  min (pos co.dividendsReceived) ((if true && decide (2500 ≤ g.company.participationBp) then pct 10000 dom else 0))

def dropDivs (g : CanonGlobal) (ex : Int) : CanonGlobal :=
  let co := g.company
  let co' : Company := { co with profit := co.profit - ex, dividendsReceived := co.dividendsReceived - ex }
  { g with company := co' }

/-- The corporate income tax families see the company with the exempt dividends taken out of profit. -/
def wrapCit (m : GlobalModel) (f : Family) : Family :=
  if f.covers.any (· == .cit) then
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

/-- Preserve ordinary interest as the general rule; payer/instrument data select only
s. 139(a)'s express exception. Income records retain person ownership in UgTax.out. -/
def interestRoute (m : GlobalModel) (g : CanonGlobal) : HouseholdLine :=
  let c := m.route g
  let payers := match g.raw.getObjVal? TaxKernel.K.«incomePayers».name with | .ok j => j | _ => Lean.Json.null
  -- ITA ss. 6(1), 7(1): "chargeable income of an individual" and "of a company" are assessed separately.
  -- Company records belong to accounting profit; only household records enter the individual route (2025/2026).
  let records := if g.entity == .company then [] else g.incomes
  let incomes := Lean.Json.arr ((records.zipIdx.map fun (x, i) =>
    let source := (TaxKernel.K.«incomes».arr g.raw).getD i (Lean.Json.mkObj [])
    let source := match source with | .obj _ => source | _ => Lean.Json.mkObj []
    let source := (source.setObjVal! TaxKernel.K.«kind».name (toJson x.kind.name)).setObjVal! TaxKernel.K.«amount».name (toJson x.amount)
    let source := (source.setObjVal! TaxKernel.K.«person».name (toJson x.person)).setObjVal! TaxKernel.K.«foreign».name (toJson x.foreign)
    source.setObjVal! TaxKernel.K.«withheld».name (toJson x.withheld)).toArray)
  let raw := match c.raw with | .obj _ => c.raw | _ => Lean.Json.mkObj []
  let raw := (raw.setObjVal! TaxKernel.K.«incomePayers».name payers).setObjVal! TaxKernel.K.«incomes».name incomes
  { c with raw := raw }

def withMF (m : GlobalModel) : GlobalModel :=
  let routed := { m with route := interestRoute m }
  let families := routed.families.map (wrapCit routed) ++ [family routed]
  let unsupported := fun args g => routed.unsupported args g ++ interestNotes g
  { routed with families := families, unsupported := unsupported } -- Sch. 4 Part IX: unresolved maturity is disclosed on both year keys.

def dated : DatedModel := { UgGlobal.dated with base := withMF UgGlobal.dated.base, years := UgGlobal.dated.years.map withMF }

/-- ITA ss. 17(1)(c), 20(1)(a), Schedule 4 Part I: ordinary interest UGX 10,000,000
is "Ushs. 300,000 plus 30%" of the amount above 4,920,000 = 1,824,000.
Typed canonical records remain assessable even when no auxiliary raw JSON is supplied. -/
def canonicalInterest : CanonGlobal :=
  { id := "i", household := { id := "i", adults := [{ age := 40, wages := 0 }] },
    incomes := [{ kind := .interest, amount := 10000000 }] }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard jsonIncomeTax ((withMF UgGlobal.model).computeGlobal [] canonicalInterest).pit == 1824000



/-- Rental tax of an individual at non-round gross rent UGX 7,654,325 (2026 path: `charges` is the household family of both
year keys). URA Guide FY2025/26 s. 7.6.1 (law/ug_ura_guide_fy2025-26_ed8_20261127.txt): "the threshold for payment of tax is
Shs. 2,820,000" and "Tax is charged at a flat rate of 12% for individuals". Hand arithmetic: 7,654,325 - 2,820,000 =
4,834,325; 12 % x 4,834,325 = 580,119 exactly (a threshold one shilling higher gives 580,118.88 -> 580,118). -/
def rentT : CanonGlobal :=
  { id := "r", household := { id := "r", adults := [{ age := 40, wages := 0 }] },
    incomes := [{ kind := .rent, amount := 7654325 }] }
-- provenance: statute (URA Guide FY2025/26 s. 7.6.1, ITA Cap. 338 Sch. 4 Part II: threshold 2,820,000, 12 %; arithmetic in docstring)
#guard ((charges UgGlobal.model [] rentT).filter (·.tax == "Rental tax (individual)")).map (·.due) == [580119]
/-- The Guide's own worked example (s. 7.6.2): gross rents 3,500,000 + 900,000 + 600,000 = 5,000,000; "12% X 2,180,000 =
261,600". -/
def rentEx : CanonGlobal :=
  { id := "re", household := { id := "re", adults := [{ age := 40, wages := 0 }] },
    incomes := [{ kind := .rent, amount := 3500000 }, { kind := .rent, amount := 900000 }, { kind := .rent, amount := 600000 }] }
-- provenance: official-example (URA Guide FY2025/26 s. 7.6.2: "Rental tax payable = Shs. 261,600")
#guard ((charges UgGlobal.model [] rentEx).filter (·.tax == "Rental tax (individual)")).map (·.due) == [261600]
/-- At exactly the threshold no rental tax is charged ("Not exceeding Shs. 2,820,000": nil). -/
def rentAt : CanonGlobal :=
  { id := "ra", household := { id := "ra", adults := [{ age := 40, wages := 0 }] },
    incomes := [{ kind := .rent, amount := 2820000 }] }
-- provenance: statute (URA Guide FY2025/26 Sch. 4 Part II table: "Not exceeding Shs. 2,820,000" nil)
#guard ((charges UgGlobal.model [] rentAt).filter (·.tax == "Rental tax (individual)")).length == 0

end UgGlobal.MF
