import VcGlobal.Model
import VcGlobal.Y2026.Model
import VcGlobal.HouseholdConcepts
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# VC: statutory corrections to the household and company lines (cover/MF, cover/MF2), 2025 and the 2026 key

* Personal income tax (MF2; the model's income tax was a stub booking 0): Saint Vincent and the Grenadines, Income Tax Act Cap. 435 (`world/B13-caribbean/vc/law/rescue/Cap435.txt`): tax on the chargeable income of every individual (s. 7, s. 75) at the rates of the Fifth Schedule after the personal allowance of s. 47 (1) (b). Rates as amended by the Finance Act 2023 (No. 10 of 2023, from 1.1.2023): 10 % on the first XCD 5,000, 20 % on 5,001-10,000, 28 % above (formerly 30 %); allowance (standard deduction) XCD 25,000 from 1.1.2024 (Inland Revenue Department PAYE tax tables, code 245, effective 1 January 2024: the monthly table reproduces these bands). No later amending act or table was found (official sites and held texts), so the 2025 model and the 2026 key apply these figures. Income: each adult's wages, self-employment income and pension; the household's interest, dividends and rent and the reduced allowance of s. 47 (1) (a) for mixed income are not applied here.

Every rule below reads the year's own model (`m.pit` is the PIT line of that tax year) and applies to the years listed
with it. Lines without the heads named below compute exactly as before.
-/

namespace VcGlobal.MF
open TaxKernel TaxKernel.Global Lean

def pct (bp x : Int) : Int := divR .down (bp * x) BP

/-- An adult's wages raised by `d` (the year's own PIT then taxes the amount at its scale). -/
def addWages (c : Canon) (i : Nat) (d : Int) : Canon :=
  { c with adults := c.adults.zipIdx.map (fun (a, k) => if k == i then { a with wages := a.wages + d } else a),
           raw := let as := TaxKernel.K.«adults».arr c.raw
                  if i < as.size then c.raw.setObjVal! TaxKernel.K.«adults».name (Json.arr (as.modify i fun a => a.setObjVal! TaxKernel.K.«wages».name (toJson (TaxKernel.K.«wages».int a + d)))) else c.raw }

/-- An adult's self-employment income raised by `d` (for models whose PIT taxes it at the scale). -/
def addSE (c : Canon) (i : Nat) (d : Int) : Canon :=
  { c with adults := c.adults.zipIdx.map (fun (a, k) => if k == i then { a with selfEmployment := a.selfEmployment + d } else a),
           raw := let as := TaxKernel.K.«adults».arr c.raw
                  if i < as.size then c.raw.setObjVal! TaxKernel.K.«adults».name (Json.arr (as.modify i fun a => a.setObjVal! TaxKernel.K.«selfEmployment».name (toJson (TaxKernel.K.«selfEmployment».int a + d)))) else c.raw }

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
    let ev := s!"income {n + 1}"
    ((f.run args g' []).filter (fun c => c.event == ev || c.event.startsWith (ev ++ " "))).map fun c => { c with event := event }

set_option linter.unusedVariables false in
def charges (m : GlobalModel) (args : List String) (g : CanonGlobal) : List Charge :=
  if g.companyOnly then [] else
  let h := g.household
  -- 2 Dec 2026, rent (Income Tax Act Cap. 435, held text): s. 33 (1) (c) and s. 37 (a): «the gross rental payable by
  -- the lessee, tenant or occupier of any property» is charged as rental income (s. 27 exempts only construction
  -- «in pursuance of an agreement with the Government»). The household's rentalIncome is assessed on the first
  -- adult (the line names no owner; expenses of s. 39 are not on the line), with the same year's trading loss set
  -- off (s. 43 (1)). Allowance: s. 47 (1) (b) is for income «entirely» from employment, agriculture, fishing or
  -- business; s. 47 (3) keeps it while the other income «does not exceed ten per cent of the total assessable
  -- income»; otherwise s. 47 (1) (a): 1,200 plus the lesser of one tenth of earned income and 500, and s. 48: 700
  -- for a spouse, less the spouse's assessable income above 700.
  let rentOf := fun (i : Nat) => if i == 0 then pos h.rentalIncome else 0
  let spouseOf := fun (i : Nat) =>
    if !h.married then 0 else
    match h.adults[1 - i]? with
    | some s => if h.adults.length < 2 then 700 else pos (700 - pos (pos s.wages + pos s.selfEmployment + pos s.pension + rentOf (1 - i) - 700))
    | none => 700
  (if true then (h.adults.zipIdx.filterMap fun (a, i) => (let rent := rentOf i; let earned := pos a.wages + pos a.selfEmployment + pos a.pension; let total := if rent > 0 then pos (pos a.wages + a.selfEmployment + pos a.pension + rent) else earned; let mixed := rent > 0 && rent * 10 > total; let ci := pos (total - (if mixed then 1200 + min (earned / 10) 500 + spouseOf i else 25000)); if 0 < ci && mixed then some (flatCharge .pit "Personal income tax (Fifth Schedule)" (pct 1000 (min ci 5000) + pct 2000 (pos (min ci 10000 - 5000)) + pct 2800 (pos (ci - 10000))) (event := s!"adult {i + 1}") (statute := "Income Tax Act Cap. 435 ss. 33 (1) (c), 37 (a), 43 (1), 47 (1) (a) and (3), 48, 75, Fifth Schedule (10 % to 5,000, 20 % to 10,000, 28 % above; Finance Act 2023); gross rent, no expenses on the line") (base := ci)) else if 0 < ci then some (flatCharge .pit "Personal income tax (Fifth Schedule)" (pct 1000 (min ci 5000) + pct 2000 (pos (min ci 10000 - 5000)) + pct 2800 (pos (ci - 10000))) (event := s!"adult {i + 1}") (statute := "Income Tax Act Cap. 435 s. 47 (1) (b) (XCD 25,000), s. 75, Fifth Schedule (10 % to 5,000, 20 % to 10,000, 28 % above; Finance Act 2023)") (base := ci)) else none)) else [])

set_option linter.unusedVariables false in
def coCharges (m : GlobalModel) (args : List String) (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else []

def family (m : GlobalModel) : Family :=
  { name := "statutory corrections (household heads)", covers := [],
     run := fun args g _ => charges m args g ++ coCharges m args g }

def withMF (m : GlobalModel) : GlobalModel := { m with families := m.families ++ [family m] }

-- base: VcGlobal.dated
def before : DatedModel := VcGlobal.dated

def dated : DatedModel := { before with base := withMF before.base, years := before.years.map withMF }

end VcGlobal.MF
