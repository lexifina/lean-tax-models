import AdGlobal.Model
import AdGlobal.Y2026.Model
import AdGlobal.HouseholdConcepts
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# AD: statutory corrections to the household and company lines (cover/MF, cover/MF6), 2025 and the 2026 key

AD: `incomes[]` records of the kinds no family of this model reads (interest, dividend) are added to the household's aggregates the income tax sees (MF6; BS9 item 9, MF4's records scan): the composer lands such income as aggregates for this model, and the same amount given as a record was taxed 0.

AD domestic company dividends: Llei95/2010 art20, replaced by Llei5/2023 art13 (periods beginning from2024-01-01), both2025 and2026: "estan totalment exempts"; "igual o superior al 5%"; "de manera ininterrompuda durant l'any anterior ... o ... posteriorment ... completar aquest periode". Applies to ordinary domestic payers subject without exemption to the general IS rate. Canonical company amounts describe one holding or a pool with common qualification; participationBp is the stake those dividends come from, participationHeldDays is continuous holding including later completion when permitted. No new confirmation flag gates the ordinary rule. An omitted holding duration follows the existing neutral mature-holding convention (36500 days); this is an input default, not a statutory duration. Explicit0 represents no completed holding period and does not qualify. Explicit company.flags exceptions adDividendPayerExempt/adDividendPayerReducedRate/adIndirectParticipationNotQualified deny the exemption for that pool. Lower-tier participation qualification is required unless its income was already taxed without participation relief. Mixed payers with different eligibility need separate correctly qualified pools; the composer's maximum-stake aggregation cannot establish that condition.

Only dividendsReceived minus foreignDividendsReceived is removed from profit; foreign relief and share gains are unchanged. "No es procedent l'exempcio ... que generin ... una despesa fiscalment deduible": dividendsDeductibleAtSource remains taxable. On a mixed domestic/foreign pool that field must denote the domestic deductible-source portion for this correction; otherwise disaggregate. "les despeses vinculades ... no son deduibles": linked expense add-backs remain in canonical company.addBacks, already taxed by the existing IS family.

The duration is one calendar year. company.dividendDate, otherwise global date, determines whether the preceding anniversary interval contains leap day; an undated annual record uses31December. For2025 January/February the minimum is366 days, other2025 dates and2026 dates365. Inputs must be truthful about uninterrupted holding and related-person periods; explicit future completion is already part of the registered participationHeldDays definition. Source URL https://bopadocuments.blob.core.windows.net/bopa-documents/035017/html/CGL20230206_12_17_34.html SHA256513621dd2a927784b6b292f1f8cba639bbf6cd108eb58fed10cb01597e2c2bee.

Every rule below reads the year's own model (`m.pit` is the PIT line of that tax year) and applies to the years listed
with it. Lines without the heads named below compute exactly as before.
-/

namespace AdGlobal.MF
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

/-- Dividends a company receives that the statute leaves out of its taxable profit (participation or intercorporate
dividend rule; see the module doc). `company.foreignDividendsReceived`: the part of `dividendsReceived` paid by
non-resident companies, outside the domestic rule (absent: 0). -/
def exemptDivs (m : GlobalModel) (g : CanonGlobal) : Int :=
  let co := g.company
  let dom := pos (co.dividendsReceived - pos (TaxKernel.K.«foreignDividendsReceived».int (match g.raw.getObjVal? TaxKernel.K.«company».name with | .ok j => j | _ => Json.null) 0))
  min (pos co.dividendsReceived) (0)

set_option linter.unusedVariables false in
/-- The taxable part of the net gain on a company line's `disposals` (proceeds less indexed cost and costs; a net
loss is not set off here: see the module doc). -/
def coGains (m : GlobalModel) (g : CanonGlobal) : Int :=
  0

set_option linter.unusedVariables false in
/-- Amounts the statute adds to or takes from the company's profit (Llei95/2010 art20(1)(a)-(b),20(2)(b)-(c), redaccio Llei5/2023 art13, effective periods from2024-01-01; national AD,2025/2026. Official BOPA035017 and original Catalan quotes in owners/AD/COMPANY_LAW_REVIEW.md.). -/
def coBase (m : GlobalModel) (g : CanonGlobal) : Int :=
  (if (m.year == 2025 || m.year == 2026) then (let j := g.raw.getObjValD TaxKernel.K.«company».name; let dom := pos (g.company.dividendsReceived - pos (TaxKernel.K.«foreignDividendsReceived».int j 0)); let dt := TaxKernel.K.«dividendDate».str j (TaxKernel.K.«date».str g.raw s!"{g.year}-12-31"); let month := (((dt.splitOn "-").getD 1 "12").toNat?).getD 12; let need : Int := if g.year == 2025 && decide (month ≤ 2) then 366 else 365; let denied := g.company.flags.any (fun f => ["adDividendPayerExempt", "adDividendPayerReducedRate", "adIndirectParticipationNotQualified"].contains f); if decide (500 ≤ g.company.participationBp) && decide (need ≤ TaxKernel.K.«participationHeldDays».int j 36500) && !denied then -pos (dom - pos (TaxKernel.K.«dividendsDeductibleAtSource».int j 0)) else 0) else 0)

def adjust (m : GlobalModel) (g : CanonGlobal) : CanonGlobal :=
  let ex := exemptDivs m g
  let ga := coGains m g + coBase m g
  let co := g.company
  let co' : Company := { co with profit := co.profit - ex + ga, dividendsReceived := co.dividendsReceived - ex }
  { g with company := co' }

/-- The corporate income tax families see the company with the exempt dividends taken out of profit and the taxable
gains on its disposals added. -/
def wrapCit (m : GlobalModel) (f : Family) : Family :=
  if f.covers.any (· == .cit) then
    { f with run := fun a g p =>
        if g.entity == .company && (0 < exemptDivs m g || coGains m g + coBase m g != 0) then f.run a (adjust m g) p else f.run a g p }
  else f

set_option linter.unusedVariables false in
def coCharges (m : GlobalModel) (args : List String) (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else []

def family (m : GlobalModel) : Family :=
  { name := "statutory corrections (household heads)", covers := [],
     run := fun args g _ => charges m args g ++ coCharges m args g }

/-- MF4: `incomes[]` records of the kinds no family of this model reads (interest, dividend) are the household's
aggregates for the income tax (the composer lands such income as aggregates for this model; a line given records directly
was taxed 0 on them). -/
def foldRecords (ks : List IncomeKind) (g : CanonGlobal) (c : HouseholdLine) : HouseholdLine :=
  let s (k : IncomeKind) : Int := if ks.contains k then isum ((g.incomes.filter (·.kind == k)).map (·.amount)) else 0
  let i := s .interest
  let d := s .dividend
  let r := s .rent
  if i == 0 && d == 0 && r == 0 then c else
  { c with interest := c.interest + i, dividends := c.dividends + d, rentalIncome := c.rentalIncome + r,
           raw := ((c.raw.setObjVal! TaxKernel.K.«interest».name (toJson (c.interest + i))).setObjVal! TaxKernel.K.«dividends».name
             (toJson (c.dividends + d))).setObjVal! TaxKernel.K.«rentalIncome».name (toJson (c.rentalIncome + r)) }

def withMF (m : GlobalModel) : GlobalModel :=
  { m with families := m.families.map (wrapCit m) ++ [family m], route := fun g => foldRecords [.interest, .dividend] g (m.route g) }

-- base: AdGlobal.dated
def before : DatedModel := AdGlobal.dated

def dated : DatedModel := { before with base := withMF before.base, years := before.years.map withMF }

end AdGlobal.MF
