import UsGlobal.Model
import UsGlobal.CxxConcepts
import UsGlobal.Y2026.Model
import UsGlobal.HouseholdConcepts
import UsGlobal.CxeConcepts
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead
import UsGlobal.FamilyIds

/-!
# US: statutory corrections to the household and company lines (cover/MF), 2025 and the 2026 key

* Company `disposals`: United States: a corporation's gains on the sale of property are gross income (26 U.S.C. § 61 (a) (3), § 1001) taxed at the § 11 (b) rate of 21 % (§ 1201: no lower rate for corporations); a net capital loss is not deductible (§ 1211 (a)) and is not carried here.
* Company `dividendsReceived`: 26 U.S.C. § 243 (a), (c): a corporation deducts 50 % of dividends from domestic corporations, 65 % when it owns 20 % or more of the payer, 100 % for a member of its affiliated group (80 % or more, § 243 (a) (3), (b), § 1504); the § 246 holding period and the § 246A debt-financed reduction need inputs not in the line.

Every rule below reads the year's own model (`m.pit` is the PIT line of that tax year) and applies to the years listed
with it. Lines without the heads named below compute exactly as before.
-/

namespace UsGlobal.MF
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
    -- L057 (reviewer D10): the record's charges by the index the making rule tags (`Charge.record`), not by the event text
    ((f.run args g' []).filter (fun c => c.record == some n)).map fun c => { c with event := event, record := none }

set_option linter.unusedVariables false in
def charges (m : GlobalModel) (args : List String) (g : CanonGlobal) : List Charge :=
  if g.companyOnly then [] else
  let h := g.household
  []

/-- Dividends a company receives that the statute leaves out of its taxable profit (participation or intercorporate
dividend rule; see the module doc). `company.foreignDividendsReceived`: the part of `dividendsReceived` paid by
non-resident companies, outside the domestic rule (absent: 0). -/
def exemptDivs (m : GlobalModel) (g : CanonGlobal) (federalLimit : Bool := true) : Int :=
  -- 26 U.S.C. §§ 243(a), 671, 701, 1363(a): § 243 applies only to corporations, not trusts or pass-through entities
  if UsGlobal.CorpX.isTrust g || UsGlobal.CorpX.isS g || UsGlobal.CorpX.isPass g then 0 else
  let co := g.company
  let dom := pos (co.dividendsReceived - pos (TaxKernel.K.«foreignDividendsReceived».int (match g.raw.getObjVal? TaxKernel.K.«company».name with | .ok j => j | _ => Json.null) 0))
  let rate := if co.participationBp ≥ 8000 then 10000 else if co.participationBp ≥ 2000 then 6500 else 5000
  if federalLimit then DividendDeduction.allowed dom rate (co.profit + co.addBacks - co.exemptIncome - DividendDeduction.stateTax co 0)
  else pct rate dom

set_option linter.unusedVariables false in
/-- The taxable part of the net gain on a company line's `disposals` (proceeds less indexed cost and costs; a net
loss is not set off here: see the module doc). -/
def coGains (m : GlobalModel) (g : CanonGlobal) : Int :=
  (if true then pct 10000 (pos (isum (g.disposals.map fun d => d.proceeds - divR .down (d.cost * d.indexBp) BP - d.costs))) else 0)

def adjust (m : GlobalModel) (g : CanonGlobal) (isCa : Bool := false) : CanonGlobal :=
  -- Cal. R&TC § 23151(f)(2): ordinary portfolio dividends are not deductible for California franchise tax (R&TC § 24402 invalid)
  let ex := if isCa then 0 else exemptDivs m g true
  let ga := coGains m g
  let co := g.company
  let co' : Company := { co with profit := co.profit - ex + ga, dividendsReceived := co.dividendsReceived - ex }
  let full := if isCa then 0 else exemptDivs m g false
  let raw := if !isCa && ex > 0 then
    let j := g.raw.getObjValD TaxKernel.K.«company».name
    g.raw.setObjVal! TaxKernel.K.«company».name (j.setObjVal! TaxKernel.K.«federalDividendStateTax».name (toJson (DividendDeduction.stateTax { co with profit := co.profit + ga } 0)))
    else g.raw
  { g with company := co', raw }

/-- The corporate income tax families see the company with the exempt dividends taken out of profit (federal only) and the taxable
gains on its disposals added. -/
def wrapCit (m : GlobalModel) (f : Family) : Family :=
  if f.covers.any (· == .cit) then
    { f with run := fun a g p =>
        let isCa := f.id == some UsGlobal.FamilyIds.caFranchise
        if g.entity == .company && ((!isCa && 0 < exemptDivs m g) || coGains m g != 0) then f.run a (adjust m g isCa) p else f.run a g p }
  else f

set_option linter.unusedVariables false in
def coCharges (m : GlobalModel) (args : List String) (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else []

def family (m : GlobalModel) : Family :=
  { name := "statutory corrections (household heads)", covers := [],
     run := fun args g _ => charges m args g ++ coCharges m args g }

/-- 26 U.S.C. §§ 1(h), 61(a)(3)-(5),(7),(10), 163(d), 1411(c)(1): preserve top-level household fields in `Canon.raw` when `g.raw` carries `"household"`, leaving legacy 1.x lines (`CanonGlobal.ofCanon`) unchanged. -/
def nonHouseholdTopKeys : List String :=
  ["household", "entity", "schema", "country", "kind", "incomes", "assets", "disposals", "transfers", "purchases", "consumption", "company", "incomePayers"]

def mergeTopHousehold (g : CanonGlobal) (c : Canon) : Canon :=
  if g.entity == .company then c else
  match g.raw, g.raw.getObjVal? TaxKernel.K.«household».name, c.raw with
  | .obj topKvs, .ok (.obj _), .obj _ =>
    let raw' := topKvs.toList.foldl (fun acc (k, v) =>
      if !(nonHouseholdTopKeys.contains k) then match acc.getObjVal? k with | .ok _ => acc | .error _ => acc.setObjVal! k v else acc) c.raw
    { c with
      interest := if c.interest != 0 then c.interest else TaxKernel.K.«interest».int raw',
      dividends := if c.dividends != 0 then c.dividends else TaxKernel.K.«dividends».int raw',
      capitalGains := if c.capitalGains != 0 then c.capitalGains else TaxKernel.K.«capitalGains».int raw',
      rentalIncome := if c.rentalIncome != 0 then c.rentalIncome else TaxKernel.K.«rentalIncome».int raw',
      charitable := if c.charitable != 0 then c.charitable else TaxKernel.K.«charitable».int raw',
      pensionContributions := if c.pensionContributions != 0 then c.pensionContributions else TaxKernel.K.«pensionContributions».int raw',
      raw := raw' }
  | _, _, _ => c

def withMF (m : GlobalModel) : GlobalModel :=
  { m with route := fun g => mergeTopHousehold g (m.route g),
           families := m.families.map (wrapCit m) ++ [family m] }

-- base: UsGlobal.dated
def before : DatedModel := UsGlobal.dated

def dated : DatedModel := { before with base := withMF before.base, years := before.years.map withMF }

end UsGlobal.MF
