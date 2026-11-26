import DoGlobal.Model
import DoGlobal.Y2026.Model
import TaxKernel.Global2

/-!
# DO: statutory corrections to the household and company lines (cover/MF), 2025 and the 2026 key

Dominican Republic, Código Tributario Título II (Ley 11-92 as amended by Ley 253-12; text ``).

* Household `interest`: art. 306 bis: interest paid or credited to resident individuals bears 10 % withheld as a single and definitive payment.
* Household `dividends`: art. 308: 10 % withheld on dividends as a single and definitive payment (art. 299 n leaves them out of the renta).
* Household `rentalIncome`: rent is renta bruta (art. 283) taxed at the art. 296 scale with the person's other income; stacked into the self-employment income the year's PIT line taxes in full at that scale.

Every rule below reads the year's own model (`m.pit` is the PIT line of that tax year) and applies to the years listed
with it. Lines without the heads named below compute exactly as before.
-/

namespace DoGlobal.MF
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
  (if true then (let x := h.interest + isum ((g.incomes.filter (·.kind == .interest)).map (·.amount)); if 0 < x then [charge .pit "Retención sobre intereses a personas físicas (pago único y definitivo)" x (fun y => pct 10000 (pos y)) (fun y => pct 1000 y) (event := "household interest") (statute := "Código Tributario art. 306 bis (Ley 253-12) (10 %)")] else []) else [])
  ++ (if true then (let x := h.dividends + isum ((g.incomes.filter (·.kind == .dividend)).map (·.amount)); if 0 < x then [charge .pit "Retención sobre dividendos (pago único y definitivo)" x (fun y => pct 10000 (pos y)) (fun y => pct 1000 y) (event := "household dividends") (statute := "Código Tributario art. 308 (10 %)")] else []) else [])
  ++ (if true then (let a := split g (h.rentalIncome + isum ((g.incomes.filter (·.kind == .rent)).map (·.amount))); if a.any (0 < ·.2) then [flatCharge .pit "Impuesto sobre la renta: alquileres (escala del art. 296)" (stackedFrom m args g "selfEmployment" ([]) a) (event := "household rent") (statute := "Código Tributario art. 283, 296") (base := sumInts (a.map (·.2)))] else []) else [])

set_option linter.unusedVariables false in
def coCharges (m : GlobalModel) (args : List String) (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else []

def family (m : GlobalModel) : Family :=
  { name := "statutory corrections (household heads)", covers := [],
     run := fun args g _ => charges m args g ++ coCharges m args g }

def withMF (m : GlobalModel) : GlobalModel := { m with families := m.families ++ [family m] }

-- base: DoGlobal.dated
def before : DatedModel := DoGlobal.dated

def dated : DatedModel := { before with base := withMF before.base, years := before.years.map withMF }

end DoGlobal.MF
