import MrGlobal.Model
import MrGlobal.Y2026.Model
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead
import MrGlobal.FamilyIds

/-!
# MR: statutory corrections to the household and company lines (cover/MF), 2025 and the 2026 key

Mauritania, Code général des impôts: household `dividends` (IRCM 10 %) and `rentalIncome` (impôt sur les revenus fonciers, 10 % of the rents due): the model's own `incomes` families, run on the aggregates.

Every rule below reads the year's own model (`m.pit` is the PIT line of that tax year) and applies to the years listed
with it. Lines without the heads named below compute exactly as before.
-/

namespace MrGlobal.MF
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
  (if true && (true) then viaRecord m args g "1100 Impôt sur le revenu des capitaux mobiliers, dividends (10 %)" .dividend (h.dividends) "household dividends" else [])
  ++ (if true && (true) then viaRecord m args g "1100 Impôt sur les revenus fonciers (10 % of rents due)" .rent (h.rentalIncome) "household rent" else [])

/-- CGI (Ministry edition, March 2023) art. 120 7): « Les plus-values des cessions directes ou indirectes de valeurs
mobilières » are within the IRCM; art. 125 5): base « la différence entre le prix de cession et le prix d'acquisition »;
art. 126: 10 % (20 % only for a seller established in a low-tax State); art. 130: declared and paid by the resident
seller. The household scalar `capitalGains` is the year's gains on securities; share disposal records are charged
when the scalar is not stated. -/
def gainCharges (g : CanonGlobal) : List Charge :=
  let x := if g.household.capitalGains != 0 then pos g.household.capitalGains
    else isum (g.disposals.map fun d => if d.kind.isShares then pos (d.proceeds - d.cost) else 0)
  if x <= 0 then [] else
  [charge .pit "Impôt sur le revenu des capitaux mobiliers, plus-values de cession de valeurs mobilières (10 %)" x pos
    (fun y => divR .down (1000 * y) BP) (event := "securities gains")
    (statute := "CGI arts. 120 7), 125 5), 126 (10 %), 130")]

/-- The 2025 key: the household scalar `interest` (IRCM art. 121, 126: 10 %) through the year's own interest family,
and the impôt sur les bénéfices d'affaires of individuals (arts. 77, 81, 87, 88: the same articles of the March 2023
edition as the 2026 key's family). The 2026 key already has both. -/
def charges25 (m : GlobalModel) (args : List String) (g : CanonGlobal) : List Charge :=
  if m.year != 2025 || g.companyOnly then [] else
  viaRecord m args g "1100 Impôt sur le revenu des capitaux mobiliers, interest on claims and deposits (10 %)" .interest g.household.interest "household interest"
  ++ MrGlobal.Y2026.business26.run args g []

set_option linter.unusedVariables false in
def coCharges (m : GlobalModel) (args : List String) (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else []

def family (m : GlobalModel) : Family :=
  { name := "statutory corrections (household heads)", id := some MrGlobal.FamilyIds.statutoryCorrectionsHouseholdHeads, covers := [],
     run := fun args g _ => charges m args g ++ coCharges m args g ++ charges25 m args g ++ (if g.companyOnly then [] else gainCharges g) }

def withMF (m : GlobalModel) : GlobalModel := { m with families := m.families ++ [family m] }

-- base: MrGlobal.dated
def before : DatedModel := MrGlobal.dated

def dated : DatedModel := { before with base := withMF before.base, years := before.years.map withMF }

end MrGlobal.MF
