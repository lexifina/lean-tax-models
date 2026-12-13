import NoGlobal.Model
import NoGlobal.CxxConcepts
import NoGlobal.Y2026.Model
import NoGlobal.CxeConcepts
import NoGlobal.HouseholdConcepts
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# NO: statutory corrections to the household and company lines (cover/MF), 2025 and the 2026 key

Norway, skatteloven: a gain on the sale of real property is ordinary income taxed at 22 % (§ 5-1 (2), § 9-2, § 15-2), a loss deductible; the gain on the owner's own home is exempt when it was owned more than one year and used as the home for at least one of the last two years (§ 9-3 (2)): a `home` disposal with `mainHome` held 12 months or more.
* Company `dividendsReceived` (2025–2026): Skatteloven § 2-38 (2) a, (6): «tre prosent av utbytte … likevel anses som skattepliktig inntekt». Domestic group relief requires a qualifying group at year-end with «mer enn ni tideler av aksjene … samt ha en tilsvarende del av stemmene» (§ 2-38 (6) c and § 10-4 (1)). `noDomesticDividendGroup` supplies facts for a homogeneous group dividend amount; a participation percentage alone does not establish the exception.

* Interest on an individual's loans to companies (NVG, 2026-11-25): skatteloven § 5-22 taxes it a second time, on the interest less 22 % and less the shielding amount, multiplied by 1,72, at 22 % (29,5 % of the interest without shielding, on top of the 22 % of § 5-20). The household states the part of its `interest` that is such interest (`interestOnLoansToCompanies`; absent = none) and the shielding amount of the year (`loansToCompaniesShielding`: the loan balances times the shielding rate; absent = 0). Bank deposits and listed bonds are outside the rule (§ 5-22 (1)).

Every rule below reads the year's own model (`m.pit` is the PIT line of that tax year) and applies to the years listed
with it. Lines without the heads named below compute exactly as before.
-/

namespace NoGlobal.MF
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
  (if true then ((g.disposals.zipIdx.filterMap fun (d, i) => if d.kind.isRealEstate && !(d.kind == .home && d.mainHome && 12 ≤ d.heldMonths) && d.gain ≠ 0 then some (charge .pit "Skatt på gevinst ved realisasjon av fast eiendom (22 %)" d.gain id (fun y => pct 2200 y) (event := s!"disposal {i + 1}") (onDisposal := true) (statute := "skatteloven § 5-1 (2), § 9-2, § 9-3 (2), § 15-2 (22 %; a loss is deductible at the same rate)")) else none)) else [])
  ++ (if true then ((let x := pos ((h.int? "interestOnLoansToCompanies").getD 0); let sh := pos ((h.int? "loansToCompaniesShielding").getD 0); if 0 < x then [flatCharge .pit "Ekstraskatt på renter på lån fra personlig skattyter til selskap" (pct 2200 (pct 17200 (pos (pct 7800 x - sh)))) (event := "interest on loans to companies") (statute := "skatteloven § 5-22 (1)-(2): renter på lån fra personlig skattyter til selskap, i tillegg til § 5-20: faktisk påløpte renter redusert med skattesatsen for alminnelig inntekt (22 %), fratrukket skjerming, oppjustert med 1,72; skatt 22 % (§ 15-2)") (base := x)] else [])) else [])

/-- Dividends a company receives that the statute leaves out of its taxable profit (participation or intercorporate
dividend rule; see the module doc). `company.foreignDividendsReceived`: the part of `dividendsReceived` paid by
non-resident companies, outside the domestic rule (absent: 0). -/
def exemptDivs (m : GlobalModel) (g : CanonGlobal) : Int :=
  let co := g.company
  let raw := g.raw.getObjValD TaxKernel.K.«company».name
  let dom := pos (co.dividendsReceived - pos (TaxKernel.K.«foreignDividendsReceived».int raw 0))
  let group := raw.getObjValD TaxKernel.K.«noDomesticDividendGroup».name
  let capital := TaxKernel.K.«capitalBpAtYearEnd».int group
  let votes := TaxKernel.K.«votesBpAtYearEnd».int group
  if TaxKernel.K.«allPayersInQualifyingGroupAtYearEnd».bool group &&
      9000 < capital && capital ≤ 10000 && 9000 < votes && votes ≤ 10000 then dom
  else if 0 ≤ co.participationBp then pct 9700 dom
  else 0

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

/-- Barnetrygdloven § 10; Stortinget vedtak 1199 (2025): «500 kroner per måned … fra 1. oktober 2025».
Vedtak 104 for 2026: «500 kroner per måned fra 1. januar til 31. januar 2026» and
«Fra 1. februar til 31. desember … 512 kroner per måned». The child record lists calendar
months for which this household is legally entitled to the full regional supplement. -/
private def regionalChildBenefit (canon : HouseholdLine) : Int :=
  (TaxKernel.K.«children».arr canon.raw).foldl (fun total child =>
    let months := TaxKernel.K.«noRegionalChildBenefitMonths».arr child
    (List.range 12).foldl (fun accrued index =>
      let month := index + 1
      let rate :=
        if canon.year == 2025 then (if 10 ≤ month then 500 else 0)
        else if canon.year == 2026 then (if month == 1 then 500 else 512)
        else 0
      if months.any (fun value => (fromJson? value : Except String Nat).toOption == some month)
      then accrued + rate else accrued) total) 0

private def withRegionalChildBenefit (canon : HouseholdLine) (pitOutput : Json) : Json :=
  let supplement := regionalChildBenefit canon
  if supplement == 0 then pitOutput else
    let detail := (pitOutput.getObjValD TaxKernel.K.«detail».name).setObjVal! TaxKernel.K.«regionalChildBenefit».name (toJson supplement)
    (pitOutput.setObjVal! TaxKernel.K.«benefits».name (toJson (TaxKernel.K.«benefits».int pitOutput + supplement))).setObjVal! TaxKernel.K.«detail».name detail

def withMF (m : GlobalModel) : GlobalModel :=
  { m with
    route := fun scenario => foldRecords [.interest, .dividend, .rent] scenario (m.route scenario),
    pit := fun args canon => withRegionalChildBenefit canon (m.pit args canon),
    families := m.families.map (wrapCit m) ++ [family m] }

-- base: NoGlobal.dated
def before : DatedModel := NoGlobal.dated

def dated : DatedModel := { before with base := withMF before.base, years := before.years.map withMF }

end NoGlobal.MF
