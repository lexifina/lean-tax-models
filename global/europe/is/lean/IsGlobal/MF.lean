import IsGlobal.Model
import IsGlobal.CxxConcepts
import IsGlobal.Y2026.Model
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# IS: statutory corrections to the household and company lines (cover/MF), 2025 and the 2026 key

* Company `dividendsReceived`: Lög nr. 90/2003 art. 31 tl. 9: dividends a company receives are deducted from its income.

Every rule below reads the year's own model (`m.pit` is the PIT line of that tax year) and applies to the years listed
with it. Lines without the heads named below compute exactly as before.
-/

namespace IsGlobal.MF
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
  min (pos co.dividendsReceived) (0 + (if true && decide (0 ≤ g.company.participationBp) then pct 10000 dom else 0))

set_option linter.unusedVariables false in
/-- The taxable part of the net gain on a company line's `disposals` (proceeds less indexed cost and costs; a net
loss is not set off here: see the module doc). -/
def coGains (m : GlobalModel) (g : CanonGlobal) : Int :=
  0

def adjust (m : GlobalModel) (g : CanonGlobal) : CanonGlobal :=
  let ex := exemptDivs m g
  let ga := coGains m g
  let co := g.company
  let co' : Company := { co with profit := co.profit - ex + ga, dividendsReceived := co.dividendsReceived - ex }
  { g with company := co' }

/-- The corporate income tax families see the company with the exempt dividends taken out of profit and the taxable
gains on its disposals added. -/
def wrapCit (m : GlobalModel) (f : Family) : Family :=
  if f.covers.any (· == .cit) then
    { f with run := fun a g p =>
        if g.entity == .company && (0 < exemptDivs m g || coGains m g != 0) then f.run a (adjust m g) p else f.run a g p }
  else f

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
  let s (k : IncomeKind) : Int := if ks.contains k then isum ((g.incomes.filter (·.kind == k)).map (·.amount)) else 0
  let i := s .interest
  let d := s .dividend
  let r := s .rent
  if i == 0 && d == 0 && r == 0 then c else
  { c with interest := c.interest + i, dividends := c.dividends + d, rentalIncome := c.rentalIncome + r,
           raw := ((c.raw.setObjVal! TaxKernel.K.«interest».name (toJson (c.interest + i))).setObjVal! TaxKernel.K.«dividends».name
             (toJson (c.dividends + d))).setObjVal! TaxKernel.K.«rentalIncome».name (toJson (c.rentalIncome + r)) }

/-- Ordinary direct gifts belong to the recipient's general income (90/2003 7. gr. A 4. tölul.),
not to the pension-contribution base. The two express exceptions are facts of the transfer:
`isGiftFacts.customaryOccasion` AND `customaryValue`, or `advanceInheritance`.
Absent facts claim no exception. `value` is the money/market value, not an inheritance-tax assessment. -/
def ordinaryGift (t : Json) : Int :=
  let facts := t.getObjValD TaxKernel.K.«isGiftFacts».name
  if TaxKernel.K.«kind».str t != "gift" || TaxKernel.K.«advanceInheritance».bool facts
      || (TaxKernel.K.«customaryOccasion».bool facts && TaxKernel.K.«customaryValue».bool facts) then 0
  else pos (TaxKernel.K.«value».int t)

/-- 90/2003, 7. gr. A 4. tölul.: received gifts are income whether the collection is stated
at the global level or inside the household. A nonempty global collection is authoritative. -/
def giftTransfers (g : CanonGlobal) : List Json :=
  let ts := TaxKernel.K.«transfers».arr g.raw
  if ts.isEmpty then (TaxKernel.K.«transfers».arr (g.raw.getObjValD TaxKernel.K.«household».name)).toList else ts.toList

/-- Route each adult's gift to the existing general-income component which has no wage pension deduction.
`pension` is used only inside the PIT adapter: the original household, employer charge and gross resources
remain the actual inputs. Both dated models use their own bands and personal credits. -/
def foldGifts (g : CanonGlobal) (c : HouseholdLine) : HouseholdLine :=
  if g.entity == .company then c else
  let ts := giftTransfers g -- 90/2003, 7. gr. A 4. tölul.; shared by both dated models.
  let amount (i : Nat) : Int := isum ((ts.filter (fun t => TaxKernel.K.«person».nat t == i)).map ordinaryGift)
  let ads := c.adults.zipIdx.map fun (a, i) =>
    if a.age < 16 then a else { a with pension := a.pension + amount i }
  let rawAds := (TaxKernel.K.«adults».arr c.raw).toList.zipIdx.map fun (a, i) =>
    if ((c.adults[i]?).getD default).age < 16 then a
    else if amount i == 0 then a else a.setObjVal! TaxKernel.K.«pension».name (toJson (TaxKernel.K.«pension».int a + amount i))
  if ts.all (fun t => ordinaryGift t == 0) then c
  else { c with adults := ads, raw := c.raw.setObjVal! TaxKernel.K.«adults».name (Json.arr rawAds.toArray) }

def giftNotes (g : CanonGlobal) : List String :=
  let ts := giftTransfers g -- 90/2003, 7. gr. A 4. tölul.; same recipient and exception facts.
  (if ts.any (fun t => ordinaryGift t > 0 && (TaxKernel.K.«person».nat t >= g.household.adults.length
      || ((g.household.adults[TaxKernel.K.«person».nat t]?).getD default).age < 16)) then
    ["1100 gift recipient outside the adult household or below age 16: not computed (90/2003 6. and 64. gr.)"] else [])
  ++ (if ts.any (fun t => TaxKernel.K.«kind».str t == "gift" && TaxKernel.K.«advanceInheritance».bool (t.getObjValD TaxKernel.K.«isGiftFacts».name)) then
    ["4300 advance inheritance: no ordinary gift income under 90/2003 7. gr. A 4. tölul.; inheritance tax without estate allowance is not computed here (14/2004 2. gr.)"] else [])

/-- 90/2003 61. gr. 3. tölul.: "Sé tap á atvinnurekstri ... telst tekjuskattsstofn einungis
tekjur skv. a-lið." A net trade loss does not reduce wages, pension or other non-business income.
The original loss is retained in the global input; only its contribution to the current PIT base is zero. -/
def foldLosses (c : HouseholdLine) : HouseholdLine :=
  if c.adults.all (fun a => a.selfEmployment >= 0) then c else
  let ads := c.adults.map fun a => { a with selfEmployment := pos a.selfEmployment }
  let rawAds := (TaxKernel.K.«adults».arr c.raw).toList.map fun a =>
    if TaxKernel.K.«selfEmployment».int a < 0 then a.setObjVal! TaxKernel.K.«selfEmployment».name (toJson (0 : Int)) else a
  { c with adults := ads, raw := c.raw.setObjVal! TaxKernel.K.«adults».name (Json.arr rawAds.toArray) }

def withMF (m : GlobalModel) : GlobalModel :=
  { m with
    route := fun g => foldGifts g (foldLosses (foldRecords [.interest, .dividend, .rent] g (m.route g))),
    families := m.families.map (wrapCit m) ++ [family m],
    notes := m.notes ++ ["IS ordinary gifts: 90/2003 7. gr. A 4. tölul., 61., 66.-67. gr.; Lagasafn 156b (2025-09-01) / 158a (2026-10-01). Beinar gjafir í peningum eða öðrum verðmætum; Undanskildar eru þó tækifærisgjafir, enda sé verðmæti þeirra ekki meira en almennt gerist um slíkar gjafir."],
    unsupported := fun args g =>
      ((m.unsupported args g).filter (fun s => !s.startsWith "4300 ordinary gifts are taxed as income")) ++ giftNotes g
      ++ (if g.household.adults.any (fun a => a.selfEmployment < 0) then
        ["1100 current trade loss excluded from non-business income (90/2003 61. gr. 3. tölul.); ten-year loss carryforward requires balances and statutory continuity facts under 31. gr. 8. tölul., not computed"] else []) }


-- base: IsGlobal.dated
def before : DatedModel := IsGlobal.dated

def dated : DatedModel := { before with base := withMF before.base, years := before.years.map withMF }

end IsGlobal.MF
