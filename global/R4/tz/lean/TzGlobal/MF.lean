import TzGlobal.Model
import TzGlobal.Y2026.Model
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead
import TzGlobal.FamilyIds

/-!
# TZ: statutory corrections to the household and company lines (cover/MF), 2025 and the 2026 key

Tanzania, Income Tax Act Cap. 332 (R.E. 2023 as amended; `The_Income_Tax_Act.txt`).

* Household `interest`, `dividends`: final withholding payments of resident individuals, s. 82, 86, First Schedule para 4 (10 %): the model's own `incomes` families, run on the aggregate.
* Household `rentalIncome`: rent paid to a resident individual bears 10 % withholding, a final withholding payment (s. 82, 86, First Schedule para 4).
* Adults' `selfEmployment`: ordinary net business profit is added to resident taxable income under ss.8,61 and First Schedule para.1(1); payroll contributions remain on actual wages.
* Company `dividendsReceived`: s. 54 (2): a dividend from a resident corporation to a resident corporation holding and controlling 25 % or more is taxed at the First Schedule rate of 5 % instead of the corporate rate.

Every rule below reads the year's own model (`m.pit` is the PIT line of that tax year) and applies to the years listed
with it. Lines without the heads named below compute exactly as before.
-/

namespace TzGlobal.MF
open TaxKernel TaxKernel.Global Lean

def pct (bp x : Int) : Int := divR .down (bp * x) BP

/-! Mainland resident ordinary net business income, both 2025 and 2026.
ITA Cap.332 R.E.2023 s.8(1): "gains or profits from conducting the business".
s.61(1)-(2): "retirement contributions made during the year of income";
"the actual contribution or the statutory amount required whichever is lesser".
Adding net profit to employment wages would create a contribution not made.
First Schedule para.1(1): "Tshs. 816,000/= plus 25% of the amount in excess
of 9,120,000/=" up to 12,000,000. The ordinary scale is unchanged by
FA2024 s.46, FA2025 s.60 and FA2026 s.27; turnover assessment is separate.
Official held world/B10-anglophone-africa/tz/law/The_Income_Tax_Act.pdf,
TRA https://www.tra.go.tz/resource-center/8, R.E.2023, SHA256
 a128d3293c3d9c5c019a36d1b3a0d2d1c30d4c79b524eeee6818af5ee3560516.
-/
def businessIncomeTax (m : GlobalModel) (g : CanonGlobal) : Int :=
  let c := m.route g
  let raws := (TaxKernel.K.«adults».arr c.raw).toList
  sumInts (c.adults.zipIdx.map fun (a, i) =>
    let p := TzTax.person { a with pension := TzTax.pensionAmount a (raws.getD i Json.null) } (TaxKernel.K.«tzApprovedFundMember».bool (raws.getD i Json.null) true)
    let gain := TzTax.gainSplit c i (TzTax.taxableCapitalGains c)
    let special := TzTax.gainSplit c i
      (min (TzTax.taxableCapitalGains c) (pos (TaxKernel.K.«tzShareSecurityNetGains».int c.raw)))
    TzTax.taxWithGains (p.total + pos a.selfEmployment) gain special
      - TzTax.taxWithGains p.total gain special)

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

set_option linter.unusedVariables false in
def charges (m : GlobalModel) (args : List String) (g : CanonGlobal) : List Charge :=
  if g.companyOnly then [] else
  let h := g.household
  (if (m.year == 2025 || m.year == 2026) && (true) then viaRecord m args g "1100 Final withholding tax on interest to resident individuals (10 %)" .interest (h.interest) "household interest" else [])
  ++ (if (m.year == 2025 || m.year == 2026) && (true) then viaRecord m args g "1100 Final withholding tax on dividends to resident individuals (10 %)" .dividend (h.dividends) "household dividends" else [])
  ++ (if (m.year == 2025 || m.year == 2026) then (let a := seOf g; if a.any (0 < ·.2) then [flatCharge .pit "Income tax on business income" (businessIncomeTax m g) (event := "business income") (statute := "ITA Cap.332 ss.4,8,61(1)-(2), First Schedule para.1(1): ordinary net business profit; retirement deduction only for contributions actually made") (base := sumInts (a.map (·.2)))] else []) else [])
  ++ (if (m.year == 2025 || m.year == 2026) then (let x := h.rentalIncome + isum ((g.incomes.filter (·.kind == .rent)).map (·.amount)); if 0 < x then [charge .pit "Final withholding tax on rent to resident individuals (10 %)" x (fun y => pct 10000 (pos y)) (fun y => pct 1000 y) (eventTag := some .householdRent) (statute := "ITA Cap. 332 s. 82, 86, First Schedule para 4 (10 %)")] else []) else [])

/-- Dividends a company receives that the statute leaves out of its taxable profit (participation or intercorporate
dividend rule; see the module doc). `company.foreignDividendsReceived`: the part of `dividendsReceived` paid by
non-resident companies, outside the domestic rule (absent: 0). -/
def exemptDivs (m : GlobalModel) (g : CanonGlobal) : Int :=
  let co := g.company
  let dom := pos (co.dividendsReceived - pos (TaxKernel.K.«foreignDividendsReceived».int (match g.raw.getObjVal? TaxKernel.K.«company».name with | .ok j => j | _ => Json.null) 0))
  min (pos co.dividendsReceived) ((if (m.year == 2025 || m.year == 2026) && decide (2500 ≤ g.company.participationBp) then pct 10000 dom else 0))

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
  if g.entity == .company then ((if (m.year == 2025 || m.year == 2026) && g.entity == .company && decide (2500 ≤ g.company.participationBp) then (let x := exemptDivs m g; if 0 < x then [charge .cit "Income tax on dividends from a resident corporation held 25 % or more (5 %)" x id (fun y => pct 500 y) (event := "dividends received") (statute := "ITA Cap. 332 s. 54 (2); First Schedule para 4 (5 %)")] else []) else [])) else []

def family (m : GlobalModel) : Family :=
  { name := "statutory corrections (household heads)", id := some TzGlobal.FamilyIds.statutoryCorrectionsHouseholdHeads, covers := [],
     run := fun args g _ => charges m args g ++ coCharges m args g }

def withMF (m : GlobalModel) : GlobalModel := { m with families := m.families.map (wrapCit m) ++ [family m] }

def dated : DatedModel := { TzGlobal.dated with base := withMF TzGlobal.dated.base, years := TzGlobal.dated.years.map withMF }

end TzGlobal.MF
