import MgGlobal.Model
import MgGlobal.Y2026.Model
import MgGlobal.Y2026.Income
import TaxKernel.Global2

/-!
# MG: statutory corrections to the household and company lines (cover/MF), 2025 and the 2026 key

Madagascar: 2025 adapter retained. Selected resident ordinary IR/IS rules on2026 from actual DGI CDI-LFI2026; taxpayer classification/minimum facts required, otherwise carried forward, 2026 unverified.

* Household `dividends`: impôt sur les revenus des capitaux mobiliers, 20 %, libératoire (art. 01.04.04): the model's own `incomes` family, run on the aggregate.
* Household `rentalIncome` and adults' `selfEmployment`: impôt sur les revenus (IR) of individuals on non-salary income, 20 % of the taxable income (CGI art. 01.01.14).

Every rule below reads the year's own model (`m.pit` is the PIT line of that tax year) and applies to the years listed
with it. Lines without the heads named below compute exactly as before.
-/

namespace MgGlobal.MF
open TaxKernel TaxKernel.Global Lean

def pct (bp x : Int) : Int := divR .down (bp * x) BP

/-- An adult's wages raised by `d` (the year's own PIT then taxes the amount at its scale). -/
def addWages (c : Canon) (i : Nat) (d : Int) : Canon :=
  { c with adults := c.adults.zipIdx.map (fun (a, k) => if k == i then { a with wages := a.wages + d } else a),
           raw := let as := arrField c.raw "adults"
                  if i < as.size then c.raw.setObjVal! "adults" (Json.arr (as.modify i fun a => a.setObjVal! "wages" (toJson (intField a "wages" + d)))) else c.raw }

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
  match g.raw.getObjVal? "incomePayers" with
  | .ok o => (match o.getObjVal? k with
      | .ok f => (match f.getObjVal? "payer" with | .ok (.str s) => s | _ => "")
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
    let ev := s!"income {n + 1}"
    ((f.run args g' []).filter (fun c => c.event == ev || c.event.startsWith (ev ++ " "))).map fun c => { c with event := event }

set_option linter.unusedVariables false in
def charges (m : GlobalModel) (args : List String) (g : CanonGlobal) : List Charge :=
  if g.companyOnly then [] else
  let h := g.household
  (if (m.year == "2025") && (true) then viaRecord m args g "1100 Impôt sur les revenus des capitaux mobiliers (dividendes)" .dividend (h.dividends) "household dividends" else [])
  ++ (if (m.year == "2026") && (true) then viaRecord m args g "1100 Impôt sur les revenus des capitaux mobiliers (dividendes)" .dividend (h.dividends) "household dividends" else [])
  ++ (if (m.year == "2025") then (let x := h.rentalIncome + isum ((g.incomes.filter (·.kind == .rent)).map (·.amount)); if 0 < x then [charge .pit "Impôt sur les revenus (revenus fonciers)" x (fun y => pct 10000 (pos y)) (fun y => pct 2000 y) (event := "household rent") (statute := "CGI art. 01.01.01, 01.01.14 (IR, 20 %)")] else []) else [])
  ++ (if m.year == "2026" then MgGlobal.Y2026.ordinaryCharges26 args g else [])
  ++ (if (m.year == "2025") then (((seOf g).filterMap fun (i, x) => if 0 < x then some (charge .pit "Impôt sur les revenus (revenus professionnels)" x id (fun y => pct 2000 y) (event := s!"adult {i + 1}") (statute := "CGI art. 01.01.01, 01.01.14 (IR, 20 %)")) else none)) else [])


set_option linter.unusedVariables false in
def coCharges (m : GlobalModel) (args : List String) (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else []

def family (m : GlobalModel) : Family :=
  { name := "statutory corrections (household heads)", covers := [],
     run := fun args g _ => charges m args g ++ coCharges m args g }

def withMF (m : GlobalModel) : GlobalModel := { m with families := m.families ++ [family m] }

def dated : DatedModel := { MgGlobal.dated with base := withMF MgGlobal.dated.base, years := MgGlobal.dated.years.map withMF }

end MgGlobal.MF
