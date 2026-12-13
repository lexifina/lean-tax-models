import UyGlobal.Model
import UyGlobal.Y2026.Model
import UyGlobal.HouseholdConcepts
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# UY: statutory corrections to the household and company lines (cover/MF, cover/MF6), 2025 and the 2026 key

Uruguay: annual IASS on domestic recurring pensions, assessed for each recipient independently of IRPF (Ley 18.314 arts. 2, 5, 7, 8, 11). The 108/180/600 BPC bands carry 0/6/24/30 percent in both 2025 and 2026 (Ley 20.124 art. 3 and Ley 20.212 art. 564). BPC is UYU 6576 in 2025 and 6864 in 2026 (DGI table, Decretos 05/025 and 11/026). Adult pension aggregates represent ordinary domestic pensions. Additional pension records retain person attribution; foreign records are outside the IASS base under art. 2. No new input. Part-year assessment, special capital payments and the housing-rent credit require further inputs and are not computed here.

Every rule below reads the year's own model (`m.pit` is the PIT line of that tax year) and applies to the years listed
with it. Lines without the heads named below compute exactly as before.
-/

namespace UyGlobal.MF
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
  (if (m.year == 2025 || m.year == 2026) then (let bpc : Int := if m.year == 2026 then 6864 else 6576
  let scale := Schedule.ofList [(0, 0), (108 * bpc, 600), (180 * bpc, 2400), (600 * bpc, 3000)]
  let ps := g.incomes.filter fun p => p.kind == .pension && !p.foreign
  let n := max h.adults.length (ps.foldl (fun n p => max n (p.person + 1)) 0)
  (List.range n).filterMap fun i =>
    let a := h.adults[i]?.getD default
    let amount := pos a.pension + isum ((ps.filter (fun p => p.person == i)).map (fun p => pos p.amount))
    if amount == 0 then none else
    some (charge .pit "IASS" amount id (fun x => scale.tax { mode := .halfUp, step := 1 } x)
      (event := s!"adult {i + 1}")
      (statute := "Ley 18.314 arts. 2, 5, 7, 8, 11; Ley 20.124 art. 3; Ley 20.212 art. 564; BPC: Decretos 05/025 and 11/026"))) else [])

set_option linter.unusedVariables false in
def coCharges (m : GlobalModel) (args : List String) (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else []

def family (m : GlobalModel) : Family :=
  { name := "statutory corrections (household heads)", covers := [.pit],
     run := fun args g _ => charges m args g ++ coCharges m args g }

def withMF (m : GlobalModel) : GlobalModel := { m with families := m.families ++ [family m] }

-- base: UyGlobal.dated
def before : DatedModel := UyGlobal.dated

def dated : DatedModel := { before with base := withMF before.base, years := before.years.map withMF }

-- O6C pins (13 Dec 2026). Ley 18.314 art. 8 (law/impo_ley18314_art8_o6c.txt): exempt «hasta 108 BPC»; «Más de 108 BPC y
-- hasta 180 BPC» 6 % «a partir del 1º de enero de 2025»; «Más de 180 BPC y hasta 600 BPC 24%»; «Más de 600 BPC 30%».
-- provenance: statute (2026, BPC 6 864: 108/180/600 BPC = 741 312 / 1 235 520 / 4 118 400; pension 5 000 000:
-- 6 % of 494 208 = 29 652.48 + 24 % of 2 882 880 = 691 891.2 + 30 % of 881 600 = 264 480 -> 986 023.68 -> 986 024)
#guard ((charges UyGlobal.Y2026.model [] (CanonGlobal.ofCanon { id := "h", year := 2026, adults := [{ pension := 5000000 }] })).map (·.due)) == [986024]
-- provenance: statute (2025, BPC 6 576: 710 208 / 1 183 680 / 3 945 600; 6 % of 473 472 = 28 408.32 + 24 % of 2 761 920 =
-- 662 860.8 + 30 % of 1 054 400 = 316 320 -> 1 007 589.12 -> 1 007 589)
#guard ((charges { UyGlobal.Y2026.model with year := 2025 } [] (CanonGlobal.ofCanon { id := "h", year := 2025, adults := [{ pension := 5000000 }] })).map (·.due)) == [1007589]

end UyGlobal.MF
