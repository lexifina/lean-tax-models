import EgGlobal.Model
import EgGlobal.Y2026.Model
import EgGlobal.CxeConcepts
import EgGlobal.HouseholdConcepts
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# EG: statutory corrections to the household and company lines (cover/MF), 2025 and the 2026 key

Egypt, Income Tax Law 91/2005 art. 46 bis 2 (Law 30/2023): Egyptian-source cash dividends of a resident individual bear 10% on gross, or 5% for securities listed on the Egyptian exchange. `incomePayers.dividends.listedOnEGX` qualifies only the household aggregate; `incomes[].listedOnEGX` qualifies only that income record.

Every rule below reads the year's own model (`m.pit` is the PIT line of that tax year) and applies to the years listed
with it. Lines without the heads named below compute exactly as before.
-/

namespace EgGlobal.MF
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

private def dividendItems (g : CanonGlobal) : List IncomeItem :=
  if g.companyOnly then [] else incomeItems { g with entity := .household } .dividend

private def shareDividend (item : IncomeItem) : Bool :=
  !item.foreign && !TaxKernel.K.«foreign».bool item.facts && TaxKernel.K.«payer».str item.facts != "fund"

private def egxListing? (facts : Json) : Option Bool :=
  match facts.getObjVal? TaxKernel.K.«listedOnEGX».name >>= Json.getBool? with
  | .ok b => some b
  | .error _ =>
    let venue := TaxKernel.K.«exchange».str facts
    if !venue.isEmpty then
      some (venue == "EGX" && TaxKernel.K.«listed».bool facts true)
    else
      match facts.getObjVal? TaxKernel.K.«listed».name >>= Json.getBool? with
      | .ok b => some b
      | .error _ => none

def charges (_model : GlobalModel) (_args : List String) (g : CanonGlobal) : List Charge :=
  let items := (dividendItems g).filter shareDividend
  let (listed, ordinary) := items.partition fun item => egxListing? item.facts == some true
  let levy (group : List IncomeItem) (rate : Int) (label event : String) : List Charge :=
    let gross := isum (group.map (·.amount))
    if gross <= 0 then [] else
      [charge .pit label gross pos (pct rate) (event := event)
        (statute := "Income Tax Law 91/2005 art. 46 bis 2, first paragraph (Law 30/2023)")]
  -- Art. 46 bis 2: «(١٠٪) وذلك دون خصم أية تكاليف»; «ويخفض هذا السعر إلى (٥٪) إذا كانت الأوراق المالية مقيدة في بورصة الأوراق المالية المصرية».
  levy ordinary 1000 "Tax on dividends distributed to individuals (10 %)" "household dividends" ++
    levy listed 500 "Tax on EGX-listed dividends distributed to individuals (5 %)" "EGX-listed dividends"

private def dividendNotes (g : CanonGlobal) : List String :=
  let items := dividendItems g
  (if items.any (fun item => !shareDividend item) then
    ["Foreign-source dividends and distributions identified as fund payments are outside the ordinary domestic share-dividend calculation."] else []) ++
  (if items.any (fun item => shareDividend item && (egxListing? item.facts).isNone) then
    ["Domestic ordinary cash dividends: 10% applied where Egyptian exchange listing is not established."] else [])

set_option linter.unusedVariables false in
def coCharges (m : GlobalModel) (args : List String) (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else []

def family (m : GlobalModel) : Family :=
  { name := "statutory corrections (household heads)", covers := [],
     run := fun args g _ => charges m args g ++ coCharges m args g }

def withMF (m : GlobalModel) : GlobalModel :=
  { m with families := m.families ++ [family m], unsupported := fun args g => m.unsupported args g ++ dividendNotes g }

-- base: EgGlobal.dated
def before : DatedModel := EgGlobal.dated

def dated : DatedModel := { before with base := withMF before.base, years := before.years.map withMF }

end EgGlobal.MF
