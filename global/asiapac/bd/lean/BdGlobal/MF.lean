import BdGlobal.Model
import BdGlobal.Y2026.Model
import BdGlobal.Periods
import BdGlobal.HouseholdConcepts
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# BD: statutory corrections to the household and company lines (cover/MF, cover/MF6), 2025 and the 2026 key

BD: `incomes[]` records of the kinds no family of this model reads (interest, dividend, rent) are added to the household's aggregates the income tax sees (MF6; BS9 item 9, MF4's records scan): the composer lands such income as aggregates for this model, and the same amount given as a record was taxed 0. No other correction.

Every rule below reads the year's own model (`m.pit` is the PIT line of that tax year) and applies to the years listed
with it. Lines without the heads named below compute exactly as before.
-/

namespace BdGlobal.MF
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
  []

set_option linter.unusedVariables false in
def coCharges (m : GlobalModel) (args : List String) (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else []

def family (m : GlobalModel) : Family :=
  { name := "statutory corrections (household heads)", covers := [],
     run := fun args g _ => charges m args g ++ coCharges m args g }

/-- MF4: `incomes[]` records of the kinds no family of this model reads (interest, dividend, rent) are the household's
aggregates for the income tax (the composer lands such income as aggregates for this model; a line given records directly
was taxed 0 on them). -/
def foldRecords (ks : List IncomeKind) (g : CanonGlobal) (c : HouseholdLine) : HouseholdLine :=
  -- ITA2023 s66(d): preserve global recipient records for personal other-source income.
  let c := match g.raw.getObjVal? TaxKernel.K.«transfers».name with
    | .ok ts => { c with raw := c.raw.setObjVal! TaxKernel.K.«transfers».name ts }
    | .error _ => c
  let s (k : IncomeKind) : Int := if ks.contains k then isum ((g.incomes.filter (·.kind == k)).map (·.amount)) else 0
  let i := s .interest
  let d := s .dividend
  let r := s .rent
  -- 2 Dec 2026: Income-tax Act 2023 ss. 57-58 and Seventh Schedule para 1: a gain on a capital asset disposed of within
  -- five years «shall be included in the total income and tax on total income shall be at regular rate»: the net gain
  -- of bond disposals held up to 60 months joins the household's capital gains (bonds held longer, 15 %, are not read).
  let bg0 := isum ((g.disposals.filter fun x => x.kind == .bonds && x.heldMonths ≤ 60).map (·.gain))
  let bg := if g.entity == .household && bg0 > 0 then bg0 else 0
  -- Income-tax Act 2023 Sixth Schedule Part 1 para (36) and Seventh Schedule para 1 (b): disposal records of listed
  -- shares (not those of a sponsor, director or placement holder: record flags `sponsor`, `director`, `placement`) are
  -- each person's annual listed-share gain: exempt up to Tk 50 lakh a person, 15 % above. They are passed on as the
  -- classified record the income tax already reads (`bdListedShareGains`), when the household states no other gain.
  let lraws := (TaxKernel.K.«disposals».arr g.raw).toList
  let lgOf (p : Nat) : Int := pos (isum ((g.disposals.zipIdx.filter fun (x, k) => x.kind == .listedShares && x.person == p &&
      (let rj := lraws.getD k Lean.Json.null
       !(TaxKernel.K.«sponsor».bool rj false) && !(TaxKernel.K.«director».bool rj false) && !(TaxKernel.K.«placement».bool rj false))).map (·.1.gain)))
  let lgs := (List.range c.adults.length).map lgOf
  let lg := if g.entity == .household && c.capitalGains == 0 && bg == 0 && c.adults.length ≤ 2
      && !(c.raw.getObjVal? TaxKernel.K.«bdListedShareGains».name).isOk then isum lgs else 0
  if i == 0 && d == 0 && r == 0 && bg == 0 && lg == 0 then c else
  let raw1 := (((c.raw.setObjVal! TaxKernel.K.«interest».name (toJson (c.interest + i))).setObjVal! TaxKernel.K.«dividends».name
             (toJson (c.dividends + d))).setObjVal! TaxKernel.K.«rentalIncome».name (toJson (c.rentalIncome + r))).setObjVal! TaxKernel.K.«capitalGains».name (toJson (c.capitalGains + bg + lg))
  let recs : List Lean.Json := (lgs.zipIdx.filter fun (x, _) => x > 0).map fun (x, p) =>
    Lean.Json.mkObj [("person", toJson p), ("annualNetGain", toJson x), ("resident", Lean.Json.bool true),
      ("listedCompanyShares", Lean.Json.bool true), ("sponsor", Lean.Json.bool false), ("director", Lean.Json.bool false),
      ("placement", Lean.Json.bool false)]
  { c with interest := c.interest + i, dividends := c.dividends + d, rentalIncome := c.rentalIncome + r,
           capitalGains := c.capitalGains + bg + lg,
           raw := if lg > 0 then raw1.setObjVal! TaxKernel.K.«bdListedShareGains».name (Lean.Json.arr recs.toArray) else raw1 }

def withMF (m : GlobalModel) : GlobalModel :=
  { m with families := m.families ++ [family m], route := fun g => foldRecords [.interest, .dividend, .rent] g (m.route g) }

-- base: BdGlobal.dated
def before : DatedModel := BdGlobal.dated

def dated : DatedModel := { before with base := withMF before.base, years := before.years.map withMF }

end BdGlobal.MF
