import PsGlobal.Model
import PsGlobal.CxxConcepts
import PsGlobal.Y2026.Model
import PsGlobal.HouseholdConcepts
import PsGlobal.CxeConcepts
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead
import PsGlobal.FamilyIds

/-!
# PS: statutory corrections to the household and company lines (cover/MF, cover/MF6), 2025 and the 2026 key

PS: `incomes[]` records of the kinds no family of this model reads (dividend, rent) are added to the household's aggregates the income tax sees (MF6; BS9 item 9, MF4's records scan): the composer lands such income as aggregates for this model, and the same amount given as a record was taxed 0. No other correction.

Every rule below reads the year's own model (`m.pit` is the PIT line of that tax year) and applies to the years listed
with it. Lines without the heads named below compute exactly as before.
-/

namespace PsGlobal.MF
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

/-- The supplied adult index must identify an adult. Missing uses canonical zero.
    Official WAFA ITL 8/2011 art. 14 and existing Income.person contract;
    source/conditions: owners/PS/INCOME_PERSON_SCOPE_REVIEW.md. No tariff. -/
def incomePersonIssue (g : CanonGlobal) (r : Income) (i : Nat) : String :=
  let raw := (TaxKernel.K.«incomes».arr g.raw).toList.getD i Json.null
  match raw.getObjVal? TaxKernel.K.«person».name with
  | .error _ =>
    if r.person ≥ g.household.adults.length then "person does not identify a household adult" else ""
  | .ok _ =>
    match raw.getObjValAs? Nat "person" with
    | .ok n => if n ≥ g.household.adults.length then "person does not identify a household adult" else ""
    | .error _ => "person is not a nonnegative integer"

/-- Foreign rental qualification and source-credit settlement need facts beyond
    the canonical foreign/withheld fields. No exemption, rate or refund is inferred.
    Official WAFA ITL 8/2011 arts. 7(15), 31(10)-(11);
    source/current-year limits: owners/PS/RENT_SOURCE_CREDIT_REVIEW.md. -/
def rentalRecordIssue (r : Income) : String :=
  if r.foreign then
    if r.withheld != 0 then
      "foreign-source rental qualification and source-withholding credit settlement are not modelled"
    else "foreign-source rental qualification is not modelled; the exception for funds or deposits in Palestine has not been established"
  else if r.withheld != 0 then
    "source-withholding credit settlement on rent is not modelled; source, remittance and credit-period conditions have not been established"
  else ""

/-- Only supplied Boolean source flags and numeric withholding amounts can be read.
    Missing/null keep the canonical absent defaults; numeric rounding is unchanged.
    Official ITL 8/2011 arts. 7(15), 31(10)-(11) and existing Income contract;
    conditions/current-year limits: owners/PS/RENT_FIELD_VALIDATION_REVIEW.md. -/
def rentalFieldIssue (g : CanonGlobal) (i : Nat) : String :=
  let raw := (TaxKernel.K.«incomes».arr g.raw).toList.getD i Json.null
  let foreignBad := match raw.getObjVal? TaxKernel.K.«foreign».name with
    | .error _ | .ok .null | .ok (.bool _) => false
    | _ => true
  let withheldBad := match raw.getObjVal? TaxKernel.K.«withheld».name with
    | .error _ | .ok .null | .ok (.num _) => false
    | _ => true
  if foreignBad && withheldBad then "foreign is not a Boolean and withheld is not a numeric amount"
  else if foreignBad then "foreign is not a Boolean"
  else if withheldBad then "withheld is not a numeric amount"
  else ""

/-- Foreign dividends need the funds/deposits qualification in ITL art. 7(15).
    The separate dividend source clause in DL 4/2014 art. 3 is not the
    resident-payer rule in ITL art. 31(2). No credit or exemption is inferred.
    Official words/current-year limits: owners/PS/DIVIDEND_SOURCE_REVIEW.md. -/
def dividendSourceIssue (g : CanonGlobal) (r : Income) (i : Nat) : String :=
  let raw := (TaxKernel.K.«incomes».arr g.raw).toList.getD i Json.null
  let malformed := match raw.getObjVal? TaxKernel.K.«foreign».name with
    | .error _ | .ok .null | .ok (.bool _) => false
    | _ => true
  if malformed then "foreign is not a Boolean; dividend source qualification is unreadable"
  else if r.foreign then
    "foreign-source dividend qualification is not modelled; the exception for funds or deposits in Palestine has not been established"
  else ""

def foldedIncomeIssue (g : CanonGlobal) (r : Income) (i : Nat) : String :=
  let personIssue := incomePersonIssue g r i
  if personIssue != "" then personIssue
  else if r.kind == .rent then
    let fieldIssue := rentalFieldIssue g i
    if fieldIssue != "" then fieldIssue else rentalRecordIssue r
  else if r.kind == .dividend then dividendSourceIssue g r i
  else ""

def incomePersonNotes (g : CanonGlobal) : List String :=
  if g.companyOnly then [] else
  g.incomes.zipIdx.filterMap fun (r, i) =>
    if (r.kind != .rent && r.kind != .dividend) || r.amount == 0 then none else
    let why := foldedIncomeIssue g r i
    if why == "" then none else
      some s!"Income record {i + 1} ({r.kind.name}): not computed: {why}"

/-- MF4: `incomes[]` records of the kinds no family of this model reads (dividend, rent) are the household's
aggregates for the income tax (the composer lands such income as aggregates for this model; a line given records directly
was taxed 0 on them). -/
def foldRecords (ks : List IncomeKind) (g : CanonGlobal) (c : HouseholdLine) : HouseholdLine :=
  let s (k : IncomeKind) : Int := if ks.contains k then
    isum ((g.incomes.zipIdx.filter (fun (r, i) => r.kind == k &&
      (g.companyOnly || foldedIncomeIssue g r i == ""))).map (fun (r, _) => r.amount)) else 0
  let i := s .interest
  let d := s .dividend
  let r := s .rent
  if i == 0 && d == 0 && r == 0 then c else
  { c with interest := c.interest + i, dividends := c.dividends + d, rentalIncome := c.rentalIncome + r,
           raw := ((c.raw.setObjVal! TaxKernel.K.«interest».name (toJson (c.interest + i))).setObjVal! TaxKernel.K.«dividends».name
             (toJson (c.dividends + d))).setObjVal! TaxKernel.K.«rentalIncome».name (toJson (c.rentalIncome + r)) }

/-- Official MOLG consolidated General Pension Law 7/2005, arts. 1, 2, 8, 9, 16-18;
    owner source/conditions: owners/PS/PENSION_REVIEW.md, PDF SHA256
    c248ae002f93255996042abf917747c0f547f7c21cfa1c0733117dd2930c124a.
    The private social-security suspension is not a blanket employer-contribution absence. -/
def pensionScopeNote : String := "Employer retirement contributions: General Pension Law 7/2005 arts. 1, 2, 8, 9, 16-18 establish covered pension schemes; scheme/cohort and monthly statutory salary are not modelled. Suspension of private Social Security Law 19/2016 by DL 4/2019 does not establish absence of all employer contributions."

/-- Official MOLG Gazette copies: Regulation 24/2021 arts. 1, 6, 7 and
    Regulation 3/2024 arts. 2, 3. Source URLs, hashes, operative Arabic and
    both-year limits: owners/PS/EDUCATION_TAX_REVIEW25.md.
    Building assets do not establish occupier, assessment or exemption facts. -/
def educationTaxNotes (g : CanonGlobal) : List String :=
  g.assets.zipIdx.filterMap fun (a, i) =>
    if a.kind == .home || a.kind == .realEstate then
      some s!"Education tax for building asset {i + 1}: not computed; occupier, taxable use and exemptions, assessed local net annual rent and current-year implementing rules are not modelled (Regulation 24/2021 arts. 1, 6, 7; Regulation 3/2024 arts. 2, 3)"
    else none

/-- Nonzero household interest records have no computed treatment in this model.
    Implementation scope only; no rate or exemption introduced.
    Sources and current-year limits: owners/PS/INTEREST_RECORD_SCOPE.md. -/
def interestRecordNotes (g : CanonGlobal) : List String :=
  if g.companyOnly then [] else
  g.incomes.zipIdx.filterMap fun (r, i) =>
    if r.kind == .interest && r.amount != 0 then
      some s!"Interest income record {i + 1}: income-tax treatment is not modelled; current statutory treatment has not been established, so no income tax is computed for this record"
    else none

/-- Wage records are additional annual amounts for the specified adult, read by the
    existing year's resident-individual PIT. Official WAFA DL 8/2011 arts. 3, 4,
    6, 14, 31; SHA256 d1adb1879aba85401ffba44cc34c5661a8ac266b7857674d1a15388afe603480.
    No rate introduced; current-year and unmodelled conditions are documented in
    owners/PS/WAFA_INCOME_REVIEW.md and WAGE_FIELD_SHAPE_REVIEW23.md. -/
def wageRecordIssue (g : CanonGlobal) (r : Income) (i : Nat) : String :=
  let personIssue := incomePersonIssue g r i
  let fieldIssue := rentalFieldIssue g i
  if personIssue != "" then personIssue
  else if fieldIssue != "" then fieldIssue
  else if r.foreign then "foreign-source treatment is not modelled"
  else if r.withheld != 0 then "source-withholding credit treatment is not modelled"
  else if r.amount < 0 then "negative wage adjustment treatment is not modelled"
  else
    if PsTax.explicitNonresident g.household r.person then
      "nonresident wage treatment is not modelled"
    else
      let raw := (TaxKernel.K.«incomes».arr g.raw).toList.getD i Json.null
      let date := TaxKernel.K.«date».str raw (attrLineDate g)
      -- The event-year pass retains the declared annual year in raw.
      let annualYear := TaxKernel.K.«year».nat g.raw g.year
      if date == "" then "" else
      match date.splitOn "-" with
      | [ys, ms, ds] =>
        match ys.toNat?, ms.toNat?, ds.toNat? with
        | some y, some m, some d =>
          let monthDays := [31, if isLeapYear y then 29 else 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31]
          if ys.length == 4 && ms.length == 2 && ds.length == 2 && y == annualYear &&
              decide (1 ≤ m ∧ m ≤ 12 ∧ 1 ≤ d ∧ d ≤ monthDays.getD (m - 1) 0) then ""
          else "date is invalid or outside the selected annual period"
        | _, _, _ => "date is invalid or outside the selected annual period"
      | _ => "date is invalid or outside the selected annual period"

def foldWageRecords (g : CanonGlobal) (c : HouseholdLine) : HouseholdLine :=
  if g.companyOnly then c else
  g.incomes.zipIdx.foldl (fun acc (r, i) =>
    if r.kind == .wages && r.amount != 0 && wageRecordIssue g r i == "" then
      addWages acc r.person r.amount
    else acc) c

def wageRecordNotes (g : CanonGlobal) : List String :=
  if g.companyOnly then [] else
  g.incomes.zipIdx.filterMap fun (r, i) =>
    if r.kind != .wages || r.amount == 0 then none else
    let why := wageRecordIssue g r i
    if why == "" then none else
      some s!"Wage income record {i + 1}: not computed: {why}"


/-- Ordinary self-employment detail amounts use the same supplied annual taxable
    net-income convention as the existing adult field, not gross business receipts.
    Official WAFA ITL 8/2011 arts. 1, 3-6, 8-10, 14 and DL 14/2016 art. 3;
    mapping, conditions and current-year limits: owners/PS/SELF_EMPLOYMENT_MAPPING_REVIEW.md. -/
def selfEmploymentRecordIssue (g : CanonGlobal) (r : Income) (i : Nat) : String :=
  let personIssue := incomePersonIssue g r i
  let fieldIssue := rentalFieldIssue g i
  if personIssue != "" then personIssue
  else if fieldIssue != "" then fieldIssue
  else if r.foreign then "foreign-source qualification is not modelled"
  else if r.withheld != 0 then "source-withholding settlement is not modelled"
  else if r.amount < 0 then "qualifying net loss and proper-account conditions are not modelled"
  else if PsTax.explicitNonresident g.household r.person then "nonresident self-employment assessment is not modelled"
  else ""

def foldSelfEmploymentRecords (g : CanonGlobal) (c : HouseholdLine) : HouseholdLine :=
  if g.companyOnly then c else
  g.incomes.zipIdx.foldl (fun acc (r, i) =>
    if r.kind == .selfEmployment && r.amount != 0 && selfEmploymentRecordIssue g r i == "" then
      addSE acc r.person r.amount
    else acc) c

/-- Remaining uncomputed self-employment records retain their indexed scope note. -/
def selfEmploymentRecordNotes (g : CanonGlobal) : List String :=
  if g.companyOnly then [] else
  g.incomes.zipIdx.filterMap fun (r, i) =>
    if r.kind == .selfEmployment && r.amount != 0 && selfEmploymentRecordIssue g r i != "" then
      some s!"Self-employment income record {i + 1}: income-tax calculation is not modelled for this record; taxable net income, exempt activity and qualifying loss treatment have not been established"
    else none

/-- Implementation limits, with official sources/Arabic words/current-year limits
    in owners/PS/YEAR_SCOPE_REVIEW.md: VAT DL 26/2024 arts. 1, 3, 32, 33;
    ITL 8/2011 art. 10. No numerical rule introduced. -/
def lossScopeNote : String := "Loss carry-forward: the model offsets the given scalar in full; taxable-source origin, age and proper-account conditions (DL 8/2011 art. 10) are not modelled"

def fuelScopeNote : String := "Fuel excise and purchase-tax calculation is not modelled; applicable classification and current domestic tariff orders have not been established"

def financialVatScopeNote : String := "Financial-activity VAT on profits and wages is not modelled; statutory institution classification, period-specific adjusted profit and remuneration bases, distributions and loss ordering need separate treatment. Ordinary supplies VAT does not compute this calculation (VAT DL 26/2024 arts. 1, 3)"

def correctedScopeNote (n : String) : String :=
  if n.startsWith "losses:" then lossScopeNote else n

def additionalScopeNotes (g : CanonGlobal) : List String :=
  let consumptionNotes := PsGlobal.consumptionUnsupported g
  let common := consumptionNotes.filter fun n =>
    !n.startsWith "VAT 1/1-29/6/2025:" && !n.startsWith "purchase tax and fuel excise"
  let fuel := if consumptionNotes.any (·.startsWith "purchase tax and fuel excise") then [fuelScopeNote] else []
  let identities := g.company.flags ++ (companySectors g).getD []
  let financial := if g.entity == .company && (identities.contains "bank" || identities.contains "insurer" || identities.contains "lifeInsurance") then
    [financialVatScopeNote] else []
  common ++ (PsGlobal.corporateUnsupported g).map correctedScopeNote ++ fuel ++ financial


/-- Official WAFA Basic Law 2003 arts. 88, 118 do not give a closed tax list.
    HTML SHA256 c85064d5fa498829dd47b5565cd1fb63a29380e558ed87bd340ad264145ae921.
    Current-year inventories remain unread; owners/PS/ABSENCE_SCOPE_REVIEW.md. -/
def absenceScopeNote : String := "Wealth, inheritance/estate/gift and other-tax coverage: current-year levying or absence has not been established. Basic Law 2003 arts. 88, 118 reserve tax changes to law and retain prior legislation; they do not provide a closed tax list. Income Tax DL 8/2011 art. 7(17) concerns inheritance income, not a blanket absence of estate/gift or transfer levies. These headings remain uncomputed without an absence claim"

/-- Official PMOF VAT DL 26/2024 arts. 36-38; implementation scope only.
    PDF SHA256 29eda2aa6b614daee463dcfe3d4a9524edfca529f30b87d0f7e5356da6d9d6bb.
    Original Arabic/year/conditions: owners/PS/VAT_INPUT_SCOPE_REVIEW.md. -/
def inputVatScopeNotes (g : CanonGlobal) : List String :=
  if g.entity == .company && g.company.inputs.any (fun s => s.net != 0) then
    ["Input VAT and any negative VAT balance: computation uses supplied purchase amounts; invoice/import/approved-document identity, claim period, eligible use, registration and refund conditions are not modelled (VAT DL 26/2024 arts. 36-38). A negative ledger balance does not establish a cash refund"] else []

/-- Official WAFA DL 4/2014 art. 2 replaces ITL art. 7(16): securities portfolios.
    HTML SHA256 010bdba248824eddcb01a20e2376274fb53d3563ae3c1a9f51c7c8a393fd2393.
    No current blanket exemption established; owners/PS/INVESTMENT_GAIN_SCOPE_REVIEW.md. -/
def investmentGainScopeNotes (g : CanonGlobal) : List String :=
  if g.entity == .company then [] else
  g.disposals.zipIdx.filterMap fun (d, i) =>
    if d.kind != .business && d.gain != 0 then
      some s!"Investment-disposal record {i + 1} ({d.kind.name}): taxable/exempt classification is not modelled; ITL art. 7(16), replaced by DL 4/2014 art. 2, concerns securities sold from investment portfolios, not a blanket exemption for all asset kinds. Portfolio/trading qualification and current-year versions have not been established; the generated investment-gain exemption is not used"
    else none

def withoutUnverifiedInvestmentZeros (f : Family) : Family :=
  if (f.id != some PsGlobal.FamilyIds.fam1100IncomeTaxOnGainsAgentF2) then f else
  { f with run := fun args g prev => (f.run args g prev).filter fun c =>
      !c.isId PsGlobal.ChargeIds.GainsInvestmentsExempt || c.due != 0 }

/-- Annual net rental records belong to their existing, validated adult index.
    No change to source, credits, periods, amounts or the legacy aggregate convention.
    Official WAFA ITL 8/2011 art. 14; owners/PS/RENT_OWNERSHIP_REVIEW.md. -/
def assignedRent (g : CanonGlobal) : List Int :=
  if g.companyOnly then [] else
  (List.range g.household.adults.length).map fun person =>
    isum ((g.incomes.zipIdx.filter fun (r, i) =>
      r.kind == .rent && r.person == person && foldedIncomeIssue g r i == "").map fun (r, _) => r.amount)

/-- Internal route data, recomputed from incomes[]; no public input flag. -/
def withRentAllocation (g : CanonGlobal) (c : HouseholdLine) : HouseholdLine :=
  if g.companyOnly || c.adults.isEmpty then c else
  { c with raw := c.raw.setObjVal! TaxKernel.K.«__psAssignedRentalIncome».name (toJson (assignedRent g)) }

/-- Both current PS year plans use the same native PIT; their pitCharges retain
    the plan's year citations. No assigned rent delegates to the original PIT. -/
def pitWithRentAllocation (m : GlobalModel) (args : List String) (c : HouseholdLine) : Json :=
  match c.raw.getObjValAs? (List Int) "__psAssignedRentalIncome" with
  | .ok assigned => if assigned.all (· == 0) then m.pit args c
                   else (PsTax.outWithRentAllocation c assigned).toJson
  | .error _ => m.pit args c

def withMF (m : GlobalModel) : GlobalModel :=
  { m with
    pit := pitWithRentAllocation m,
    absent := m.absent.filter (fun a => a.oecd != .sscEmployer && a.oecd != .wealth && a.oecd != .estate && a.oecd != .other),
    unsupported := fun args g =>
      let prior := ((m.unsupported args g).map correctedScopeNote).filter (fun n => !n.startsWith "purchase tax and fuel excise")
      prior ++ ((PsGlobal.propertyRegionNotes g) ++ educationTaxNotes g ++ additionalScopeNotes g).filter (fun n => !prior.contains n) ++ [pensionScopeNote] ++ interestRecordNotes g ++ wageRecordNotes g ++ selfEmploymentRecordNotes g ++ incomePersonNotes g ++ inputVatScopeNotes g ++ investmentGainScopeNotes g ++ [absenceScopeNote],
    families := (m.families.map withoutUnverifiedInvestmentZeros) ++ [family m],
    route := fun g => withRentAllocation g (foldSelfEmploymentRecords g (foldWageRecords g (foldRecords [.dividend, .rent] g (m.route g)))) }

-- base: PsGlobal.dated
def before : DatedModel := PsGlobal.dated

def dated : DatedModel := { before with base := withMF before.base, years := before.years.map withMF }

end PsGlobal.MF
