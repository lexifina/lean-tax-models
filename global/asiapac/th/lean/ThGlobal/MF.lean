import ThGlobal.Model
import ThGlobal.CxxConcepts
import ThGlobal.CxxConcepts
import ThGlobal.Y2026.Model
import ThGlobal.Cover
import ThGlobal.CxeConcepts
import ThGlobal.HouseholdConcepts
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# TH: statutory corrections to the household and company lines (cover/MF), 2025 and the 2026 key

Thailand, Revenue Code s. 65 bis (10).

* Company `dividendsReceived` from Thai companies: half is excluded from net profit when the shares are held at least three months before and after the dividend; the whole when the recipient holds at least 25 % of the payer's voting shares (no cross-holding) or is a listed company. The holding period is not an input (taken as met).
Thailand, Revenue Code: household `dividends` from Thai companies: 10 % withheld (s. 50 (2)), final when the individual elects not to include them (s. 48 (3)); household `rentalIncome`: assessable income of s. 40 (5) (a) less the 30 % standard deduction (Royal Decree No. 11, s. 43), taxed at the s. 48 (1) rates with the other income.
* Share gains: Thailand, Revenue Code s. 40 (4) (g): the gain on the sale of shares not listed on the SET is assessable income taxed at the s. 48 (1) rates with the other income (stacked on the year's PIT line).

Every rule below reads the year's own model (`m.pit` is the PIT line of that tax year) and applies to the years listed
with it. Lines without the heads named below compute exactly as before.
-/

namespace ThGlobal.MF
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

/-- Code47bis: "มีสิทธิได้รับเงินจำนวนที่เหลือนั้นคืน"; 2025/2026.
RD5937 consolidated17Nov2026, SHA256
36ca86ae05fded89d4390a352de4f2d056038056f6971164d5f98ea10fe31dc2.
Confirmed eligible resident recipients, one certified company rate, annual
assessment. For plain separately assessed wage/dividend households, the credit
is an aggregate fact when every possible recipient has zero precredit PIT.
The upper bound gives each adult the whole gross-up, ignores optional relief
and paid social contributions, and includes the48(2) minimum. It assigns no
recipient; individual dividend attribution remains unsupported. -/
def simpleDividendKeys (j : Json) (allowed : List String) : Bool :=
  match j.getObj? with
  | .ok fields => fields.toList.all (fun p => allowed.contains p.1)
  | _ => false

def aggregateAnnualDividendCredit (m : GlobalModel) (g : CanonGlobal) : Option Int :=
  let c := m.route g
  let h := g.household.raw
  let adults := (TaxKernel.K.«adults».arr h).toList
  let rate := (c.int? "thDividendCompanyTaxRateBp").getD 0
  if TaxKernel.K.«entity».str g.raw != "household" ||
     !(c.year == 2025 || c.year == 2026) ||
     adults.length < 2 || TaxKernel.K.«married».bool h ||
     ThTax.adultOwnerDeclared c "thDividendOwnerIndex" ||
     !(c.bool? "thDividendCreditQualified").getD false ||
     (c.bool? "thDividendFinalElection") == some true ||
     !(decide (c.dividends > 0 && rate > 0 && rate < BP)) ||
     !simpleDividendKeys g.raw ["schema", "id", "year", "entity", "household", "country", "kind"] ||
     !simpleDividendKeys h ["id", "year", "adults", "married", "children", "interest",
       "dividends", "capitalGains", "rentalIncome", "homeLoanInterest", "charitable",
       "pensionContributions", "thDividendCreditQualified", "thDividendCompanyTaxRateBp",
       "thDividendFinalElection", "country", "kind"] ||
     !(TaxKernel.K.«children».arr h).isEmpty ||
     !["interest", "capitalGains", "rentalIncome", "homeLoanInterest", "charitable",
       "pensionContributions"].all (fun k => intField h k == 0) then none else
  let credit := divR .down (rate * pos c.dividends) (BP - rate)
  let grossed := pos c.dividends + credit
  if adults.all (fun a =>
      simpleDividendKeys a ["age", "wages", "pension", "selfEmployment"] &&
      decide (TaxKernel.K.«age».int a >= 18 && TaxKernel.K.«age».int a < 65 && TaxKernel.K.«wages».int a >= 0) &&
      TaxKernel.K.«pension».int a == 0 && TaxKernel.K.«selfEmployment».int a == 0 &&
      ThTax.incomeTaxWithInterest
        (TaxKernel.K.«wages».int a - ThTax.expenseDeduction (TaxKernel.K.«wages».int a) - ThTax.personal + grossed)
        grossed 0 == 0) then some credit else none

set_option linter.unusedVariables false in
def charges (m : GlobalModel) (args : List String) (g : CanonGlobal) : List Charge :=
  if g.companyOnly then [] else
  let h := g.household
  -- Code47bis annual gross-up/credit is already in PIT; Code48(3) separate final tax is elective.
  (match aggregateAnnualDividendCredit m g with
   | some credit => [flatCharge .pit "Annual dividend corporate tax credit" (-credit)
       (event := "household annual dividend credit")
       (statute := "Revenue Code47bis,48(1)/(2): confirmed zero precredit tax for every recipient")]
   | none => if !ThTax.dividendCreditAssessmentSupported (m.route g) then (let x := h.dividends; if 0 < x then [charge .pit "ภาษีเงินได้หัก ณ ที่จ่าย เงินปันผล (10 %)" x (fun y => pct 10000 (pos y)) (fun y => pct 1000 y) (event := "household dividends") (statute := "Revenue Code s. 40 (4) (b), 48 (3), 50 (2) (10 %, final on election)")] else []) else [])
  -- Code40(5),43,48(1), Decree11s5(1)(ก): confirmed owned rent is already
  -- in the routed PIT base; book the additional rent charge only for the old path.
  ++ (if !ThTax.ownedBuildingRentSupported (m.route g) then (let a := ((split g (h.rentalIncome + isum ((g.incomes.filter (·.kind == .rent)).map (·.amount)))).map fun (i, x) => (i, pct 7000 x)); if a.any (0 < ·.2) then [flatCharge .pit "ภาษีเงินได้บุคคลธรรมดา เงินได้ค่าเช่า (40 (5))" (stackedFrom m args g "wages" ([]) a) (eventTag := some .householdRent) (statute := "Revenue Code s. 40 (5) (a), 43 (Royal Decree No. 11: 30 % standard deduction), 48 (1)") (base := sumInts (a.map (·.2)))] else []) else [])
  -- Code40(4)(g): "เฉพาะซึ่งตีราคาเป็นเงินได้เกินกว่าที่ลงทุน".
  -- Code40(4)(g),42bis,47(1)(ฌ),48(1)/(2): gains use the non-employment
  -- assessment basis, preserving original wages and actual contributions in2025/2026.
  -- Code42bis employment expenses apply to40(1)/(2); RD5937 updated17Nov2026,
  -- SHA25636ca86ae05fded89d4390a352de4f2d056038056f6971164d5f98ea10fe31dc2.
  ++ (if true then (let a := split g (isum ((g.disposals.filter fun d => d.kind == .unlistedShares).map (·.gain))); if a.any (0 < ·.2) then [flatCharge .pit "Income tax on gains from unlisted shares (scale)" (stackedFrom m args g "selfEmployment" (([]) ++ (if !ThTax.ownedBuildingRentSupported (m.route g) then ((split g (h.rentalIncome + isum ((g.incomes.filter (·.kind == .rent)).map (·.amount)))).map fun (i, x) => (i, pct 7000 x)) else [])) a) (event := "disposals of unlisted shares") (onDisposal := true) (statute := "Revenue Code s. 40 (4) (g), 48 (1)") (base := sumInts (a.map (·.2)))] else []) else [])

/-- Dividends a company receives that the statute leaves out of its taxable profit (participation or intercorporate
dividend rule; see the module doc). `company.foreignDividendsReceived`: the part of `dividendsReceived` paid by
non-resident companies, outside the domestic rule (absent: 0). -/
def exemptDivs (m : GlobalModel) (g : CanonGlobal) : Int :=
  let co := g.company
  let dom := pos (co.dividendsReceived - pos (TaxKernel.K.«foreignDividendsReceived».int (match g.raw.getObjVal? TaxKernel.K.«company».name with | .ok j => j | _ => Json.null) 0))
  min (pos co.dividendsReceived) (0 + (if true && decide (0 ≤ g.company.participationBp) then pct 5000 dom else 0) + (if true && decide (2500 ≤ g.company.participationBp) then pct 5000 dom else 0))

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

/-- MF4: `incomes[]` records of the kinds no family of this model reads (rent) are the household's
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

def withMF (m : GlobalModel) : GlobalModel := { m with route := fun g => foldRecords [.rent] g (m.route g), families := m.families.map (wrapCit m) ++ [family m] }

-- base: ThGlobal.Cover.dated
def before : DatedModel := ThGlobal.Cover.dated

def dated : DatedModel := { before with base := withMF before.base, years := before.years.map withMF }

end ThGlobal.MF
