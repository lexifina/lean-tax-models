import GaGlobal.Model
import GaGlobal.Y2026.Model
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# GA: statutory corrections to the household and company lines (cover/MF, cover/MF2), 2025 and the 2026 key

* Household rent (MF2): Gabon, CGI 2025 art. 384-387 (art. 385 as amended by LF 2024; `world/*/ga/law/cgi2025.txt`): the taxe spéciale immobilière sur les loyers, 15 % of the gross rents, owners receiving a monthly rent below XAF 200,000 exempt. The model already charges it on `incomes` records of kind rent (its family "1100 Taxe spéciale immobilière sur les loyers", in the 2025 model and the 2026 key) but booked 0 on the household's `rentalIncome`; the aggregate is now run through that same family as one more rent record. Rental income is also part of the IRPP's net global income (art. 73); that charge, and the IRPP on business income of individuals, are not added here (the model's IRPP computes wages only).

Every rule below reads the year's own model (`m.pit` is the PIT line of that tax year) and applies to the years listed
with it. Lines without the heads named below compute exactly as before.
-/

namespace GaGlobal.MF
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
  (if true && (true) then viaRecord m args g "1100 Taxe spéciale immobilière sur les loyers (15 % of gross rents; nil below 200 000 F a month)" .rent (h.rentalIncome) "household rent" else [])

/-- CGI arts. 120-126: gains of individuals on private assets other than company shares (art. 122: land, buildings,
movables, rights): price less selling costs less acquisition price and costs (art. 124), gains and losses of the year
set off and a 15 % allowance (art. 125), final tax of 20 % (art. 126). Share disposals are left out: art. 122 taxes them
only for a manager-shareholder family holding more than 25 % of the profits. Not charged when the household states the
scalar `capitalGains` (charged in the income-tax line; the records are then taken to be the same gains). -/
def gainCharges (g : CanonGlobal) : List Charge :=
  if g.household.capitalGains != 0 then [] else
  let net := sumInts (g.disposals.map fun d => if d.kind.isShares then 0 else d.proceeds - d.costs - d.cost)
  if net <= 0 then [] else
  [charge .pit "Impôt sur les plus-values des particuliers" net (fun x => x - divR .down (1500 * x) BP)
    (fun y => divR .down (2000 * pos y) BP) (event := "disposals") (onDisposal := true)
    (statute := "CGI arts. 120, 122, 124, 125 (abattement 15 %), 126 (impôt libératoire 20 %)")]

/-- CGI art. 63: 10 % final withholding on dividends of private securities « admises à la cote de la BVMAC »: an income
record of kind dividend with `"listed": true`; other dividends 20 % (art. 109, the family's rate). -/
def wrapDividend (f : Family) : Family :=
  { f with run := fun args g previous =>
      let flags := (TaxKernel.K.«incomes».arr g.raw).toList.map fun j => TaxKernel.K.«listed».bool j
      if g.entity == .company || flags.length != g.incomes.length || !flags.any id then f.run args g previous else
      let rest : CanonGlobal := { g with incomes := g.incomes.zipIdx.map fun (x, i) =>
        if x.kind == .dividend && flags.getD i false then { x with amount := 0 } else x }
      (f.run args rest previous).filter (fun c => c.base != 0) ++
        (g.incomes.zipIdx.filter fun (x, i) => x.kind == .dividend && !x.foreign && flags.getD i false).map fun (x, i) =>
          charge .pit "IRPP — retenue libératoire sur dividendes de valeurs cotées à la BVMAC (10 %)" x.amount id
            (fun y => divR .down (1000 * pos y) BP) (event := s!"income {i + 1} (dividend, listed)") (record := some i)
            (statute := "CGI art. 63: 10 % sur les dividendes des valeurs mobilières privées admises à la cote de la BVMAC, prélèvement libératoire") }

set_option linter.unusedVariables false in
def coCharges (m : GlobalModel) (args : List String) (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else []

def family (m : GlobalModel) : Family :=
  { name := "statutory corrections (household heads)", covers := [],
     run := fun args g _ => charges m args g ++ coCharges m args g ++ (if g.companyOnly then [] else gainCharges g) }

def withMF (m : GlobalModel) : GlobalModel :=
  { m with families := m.families.map (fun f => if f.isFamily GaGlobal.ircm then wrapDividend f else f) ++ [family m] }

-- base: GaGlobal.dated
def before : DatedModel := GaGlobal.dated

def dated : DatedModel := { before with base := withMF before.base, years := before.years.map withMF }

end GaGlobal.MF
