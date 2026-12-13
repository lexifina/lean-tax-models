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

/-- Fifth Schedule (1) (individuals), Income Tax Act Cap. 435: "On the first – $5,000 ... 10%", "On $5,001 – $10,000
... 20%"; Finance Act No. 10 of 2023 s. 8 (b) (i): "On $10, 001 - $30,000.......28%" (from 1.1.2023; the model applies
28 % to all chargeable income above 10,000). Rates in basis points. -/
def pitBand1 : Int := 5000
def pitBand2 : Int := 10000
def pitRate1 : Int := 1000
def pitRate2 : Int := 2000
def pitRate3 : Int := 2800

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
  (if true then (h.adults.zipIdx.filterMap fun (a, i) => (let rent := rentOf i; let earned := pos a.wages + pos a.selfEmployment + pos a.pension; let total := if rent > 0 then pos (pos a.wages + a.selfEmployment + pos a.pension + rent) else earned; let mixed := rent > 0 && rent * 10 > total; let ci := pos (total - (if mixed then 1200 + min (earned / 10) 500 + spouseOf i else 25000)); if 0 < ci && mixed then some (flatCharge .pit "Personal income tax (Fifth Schedule)" (pct pitRate1 (min ci pitBand1) + pct pitRate2 (pos (min ci pitBand2 - pitBand1)) + pct pitRate3 (pos (ci - pitBand2))) (event := s!"adult {i + 1}") (statute := "Income Tax Act Cap. 435 ss. 33 (1) (c), 37 (a), 43 (1), 47 (1) (a) and (3), 48, 75, Fifth Schedule (10 % to 5,000, 20 % to 10,000, 28 % above; Finance Act 2023); gross rent, no expenses on the line") (base := ci)) else if 0 < ci then some (flatCharge .pit "Personal income tax (Fifth Schedule)" (pct pitRate1 (min ci pitBand1) + pct pitRate2 (pos (min ci pitBand2 - pitBand1)) + pct pitRate3 (pos (ci - pitBand2))) (event := s!"adult {i + 1}") (statute := "Income Tax Act Cap. 435 s. 47 (1) (b) (XCD 25,000), s. 75, Fifth Schedule (10 % to 5,000, 20 % to 10,000, 28 % above; Finance Act 2023)") (base := ci)) else none)) else [])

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

-- provenance: statute (Income Tax Act Cap. 435 s. 47 (1) (a), law/ita_cap435_section-047.md: "an allowance of twelve hundred dollars" and "one tenth of the amount of such earned income or five hundred dollars, whichever is the lesser"; s. 48, law/ita_cap435_section-048.md: "seven hundred dollars" reduced "by one dollar for every dollar of the excess" of the spouse's assessable income over "seven hundred dollars"; Fifth Schedule 10 % / 20 % / 28 %)
/- married couple, wages 4,327 and 1,307, rent 44,431 (first adult). Adult 1: total 4,327 + 44,431 = 48,758; rent is more
   than ten per cent of it (s. 47 (3) not met), so s. 47 (1) (a): 1,200 + min(4,327 / 10 = 432, 500) = 432; spouse
   allowance 700 - (1,307 - 700 = 607) = 93; chargeable 48,758 - 1,725 = 47,033; tax 5,000 x 10 % + 5,000 x 20 %
   + 37,033 x 28 % = 500 + 1,000 + 10,369.24 = 11,869 (down). Adult 2: employment only, 1,307 is below the s. 47 (1) (b)
   allowance, no tax. -/
#guard ((charges VcGlobal.dated.base [] (CanonGlobal.ofCanon { id := "h", adults := [{ wages := 4327 }, { wages := 1307 }], married := true, rentalIncome := 44431 })).map (·.due)) == [11869]
-- provenance: statute (Income Tax Act Cap. 435 s. 47 (1) (a) and s. 48 (1), as above)
/- married, one adult on the line (spouse's income not given): wages 12,313, rent 10,059; total 22,372, mixed;
   allowance 1,200 + min(1,231, 500) = 500 + spouse 700 = 2,400; chargeable 19,972; tax 500 + 1,000 + 9,972 x 28 %
   = 500 + 1,000 + 2,792.16 = 4,292 (down) -/
#guard ((charges VcGlobal.dated.base [] (CanonGlobal.ofCanon { id := "h", adults := [{ wages := 12313 }], married := true, rentalIncome := 10059 })).map (·.due)) == [4292]
-- provenance: statute (Income Tax Act Cap. 435 s. 47 (3): other income that "does not exceed ten per cent of the total assessable income" keeps the s. 47 (1) (b) allowance)
/- wages 19,011, rent 1,999: total 21,010; rent is 9.5 % of it (1,999 x 10 = 19,990 <= 21,010), so s. 47 (1) (b)
   applies; total 21,010 is below the allowance (22,000 from the Finance Act 2023, 25,000 in the model), no tax -/
#guard ((charges VcGlobal.dated.base [] (CanonGlobal.ofCanon { id := "h", adults := [{ wages := 19011 }], rentalIncome := 1999 })).map (·.due)) == []

end VcGlobal.MF
