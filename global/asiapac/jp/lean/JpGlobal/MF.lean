import JpGlobal.Model
import JpGlobal.CxxConcepts
import JpGlobal.Y2026.Model
import JpGlobal.Cover
import JpGlobal.HouseholdConcepts
import JpGlobal.CxeConcepts
import TaxKernel.Global2

/-!
# JP: statutory corrections to the household and company lines (cover/MF, cover/MF2), 2025 and the 2026 key

Japan, 法人税法 第23条 (受取配当等の益金不算入).

* Company `dividendsReceived` from domestic companies: excluded from gross revenue by the stake held: 完全子法人株式等 (100 %) and 関連法人株式等 (more than one third) 100 % (less the related debt interest of 23条4項, no input); その他の株式等 (more than 5 % up to one third) 50 %; 非支配目的株式等 (5 % or less) 20 %.

* National pension of the self-employed (MF2): a resident aged 20 to 59 who is not an employee or a dependent spouse (category 1 insured, 国民年金法 第7条第1項第1号) pays the national pension premium, a flat monthly amount each fiscal year (第87条): JPY 16,980 (FY2024), 17,510 (FY2025), 17,920 (FY2026) (日本年金機構); calendar 2025 and 2026: JPY 208,530 and 213,810. The model computes it (Cover.lean `niCharges`, with the municipal national health insurance) only when the household sets `nationalInsurance`; without that key it booked nothing, although the premium is owed by law. It is now charged, at the model's own amounts, to an adult with self-employment income and no wages when the line does not set `nationalInsurance` (with the key, the model's own computation applies unchanged). A spouse of an employee with self-employment income below JPY 1,300,000 is taken as a dependent spouse (category 3, no premium). National health insurance needs the municipality's rates (`nhiIncomeRateBp`) and is not added.
* Income tax deduction of these contributions (MF2): the premium is deducted from income (所得税法 第74条, 地方税法 第314条の2); computed with the year's own income tax on the self-employment income less the deductible amount.

Every rule below reads the year's own model (`m.pit` is the PIT line of that tax year) and applies to the years listed
with it. Lines without the heads named below compute exactly as before.
-/

namespace JpGlobal.MF
open TaxKernel TaxKernel.Global Lean

def pct (bp x : Int) : Int := divR .down (bp * x) BP

/-- An adult's wages raised by `d` (the year's own PIT then taxes the amount at its scale). -/
def addWages (c : Canon) (i : Nat) (d : Int) : Canon :=
  { c with adults := c.adults.zipIdx.map (fun (a, k) => if k == i then { a with wages := a.wages + d } else a),
           raw := let as := arrField c.raw "adults"
                  if i < as.size then c.raw.setObjVal! "adults" (Json.arr (as.modify i fun a => a.setObjVal! "wages" (toJson (intField a "wages" + d)))) else c.raw }

/-- An adult's self-employment income raised by `d` (for models whose PIT taxes it at the scale). -/
def addSE (c : Canon) (i : Nat) (d : Int) : Canon :=
  { c with adults := c.adults.zipIdx.map (fun (a, k) => if k == i then { a with selfEmployment := a.selfEmployment + d } else a),
           raw := let as := arrField c.raw "adults"
                  if i < as.size then c.raw.setObjVal! "adults" (Json.arr (as.modify i fun a => a.setObjVal! "selfEmployment" (toJson (intField a "selfEmployment" + d)))) else c.raw }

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
  match g.raw.getObjVal? "incomePayers" with
  | .ok o => (match o.getObjVal? k with
      | .ok f => (match f.getObjVal? "payer" with | .ok (.str s) => s | _ => "")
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
  (if true then ((let hj := (match g.raw.getObjVal? "household" with | .ok j => j | _ => g.raw); let ni := (match hj.getObjVal? "nationalInsurance" with | .ok _ => true | _ => false); let explicitPeriod := JpGlobal.Social.nationalPeriodEnabled g; if ni || explicitPeriod then [] else h.adults.zipIdx.filterMap fun (a, i) => if 0 < a.selfEmployment ∧ a.wages ≤ 0 ∧ 20 ≤ a.age ∧ a.age < 60 ∧ ¬ (h.married = true ∧ h.adults.zipIdx.any (fun (b, k) => k != i && decide (0 < b.wages)) = true ∧ a.selfEmployment < 1300000) then some (flatCharge .sscSelf "国民年金保険料（第1号被保険者）" (if m.year == "2026" then 3 * 17510 + 9 * 17920 else 3 * 16980 + 9 * 17510) (event := s!"adult {i + 1}") (level := .social) (statute := "国民年金法 第7条第1項第1号, 第87条 (月額 令和6年度 16,980円, 令和7年度 17,510円, 令和8年度 17,920円)") (base := pos a.selfEmployment)) else none)) else [])
  ++ (if !(g.year == 2025 || g.year == 2026) && !JpGlobal.Social.nationalPeriodEnabled g then (h.adults.zipIdx.filterMap fun (a, i) => if 0 < a.selfEmployment ∧ a.wages ≤ 0 ∧ 20 ≤ a.age ∧ a.age < 60 ∧ ¬ (h.married = true ∧ h.adults.zipIdx.any (fun (b, k) => k != i && decide (0 < b.wages)) = true ∧ a.selfEmployment < 1300000) then (let ni := (match (match g.raw.getObjVal? "household" with | .ok j => j | _ => g.raw).getObjVal? "nationalInsurance" with | .ok _ => true | _ => false); let c := (if ni then 0 else (if m.year == "2026" then 3 * 17510 + 9 * 17920 else 3 * 16980 + 9 * 17510)); let d := stackedFrom m args g "selfEmployment" [] [(i, -(min c (pos a.selfEmployment)))]; if d != 0 then some (flatCharge .pit "社会保険料控除（国民年金保険料）" d (event := s!"adult {i + 1}") (statute := "所得税法 第74条 (社会保険料控除); 地方税法 第314条の2") (base := c)) else none) else none) else [])

/-- Dividends a company receives that the statute leaves out of its taxable profit (participation or intercorporate
dividend rule; see the module doc). `company.foreignDividendsReceived`: the part of `dividendsReceived` paid by
non-resident companies, outside the domestic rule (absent: 0). -/
def exemptDivs (m : GlobalModel) (g : CanonGlobal) : Int :=
  let co := g.company
  let dom := pos (co.dividendsReceived - pos (intField (match g.raw.getObjVal? "company" with | .ok j => j | _ => Json.null) "foreignDividendsReceived" 0))
  min (pos co.dividendsReceived) (0 + (if true && decide (0 ≤ g.company.participationBp) then pct 2000 dom else 0) + (if true && decide (501 ≤ g.company.participationBp) then pct 3000 dom else 0) + (if true && decide (3334 ≤ g.company.participationBp) then pct 5000 dom else 0))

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
  { name := "statutory corrections (household heads)", covers := [.sscSelf],
     run := fun args g _ => charges m args g ++ coCharges m args g }


private def rentalRecipient (g : CanonGlobal) (record : Json) (key : String) : Option Nat :=
  (record.getObjValAs? Nat key).toOption.bind fun index =>
    if index < g.household.adults.length then some index else none

private def rentalAmounts (g : CanonGlobal) : List (Option Nat × Int) :=
  if g.companyOnly || !(g.year == 2025 || g.year == 2026) then [] else
  let receipts := (arrField g.raw "incomes").toList.filter fun record =>
    IncomeKind.ofString (strField record "kind") == .rent
  (rentalRecipient g g.household.raw "jpRentalIncomePerson", g.household.rentalIncome) ::
    receipts.map (fun record => (rentalRecipient g record "person", intField record "amount"))

private def rentalAllocationNotes (g : CanonGlobal) : List String :=
  if g.household.adults.length > 1 && (rentalAmounts g).any (fun (owner, amount) => owner.isNone && amount != 0) then
    ["Unassigned net rent uses an equal-share estimate across the adults, not a finding of ownership. Supply the beneficial recipient for each net rent receipt (incomes[].person), or household.jpRentalIncomePerson for the household rentalIncome alone. For one recipient with unchanged expenses and deductions, exchanging net trade and rental income does not change their combined contribution to general income."]
  else []

/-- 所得税法12・22(2)・26(2)・27(2): preserve each stated recipient's net rent; only unassigned amounts enter the household split. -/
def foldRecords (ks : List IncomeKind) (g : CanonGlobal) (c : Canon) : Canon :=
  let s (k : IncomeKind) : Int := if ks.contains k then isum ((g.incomes.filter (·.kind == k)).map (·.amount)) else 0
  let i := s .interest
  let d := s .dividend
  let named : List (Nat × Int) := if ks.contains .rent then (rentalAmounts g).filterMap (fun (owner, amount) => owner.map (fun index => (index, amount))) else []
  let r := s .rent - isum (named.map (·.2))
  if i == 0 && d == 0 && r == 0 && named.all (·.2 == 0) then c else
  let raw := if named.all (·.2 == 0) then c.raw else
    let people := (arrField c.raw "adults").toList.zipIdx.map fun (adult, index) =>
      let amount := named.foldl (fun (total : Int) (entry : Nat × Int) => if entry.1 == index then total + entry.2 else total) 0
      if amount == 0 then adult else adult.setObjVal! "rentalIncome" (toJson (intField adult "rentalIncome" + amount))
    c.raw.setObjVal! "adults" (toJson people)
  { c with interest := c.interest + i, dividends := c.dividends + d, rentalIncome := c.rentalIncome + r,
           raw := ((raw.setObjVal! "interest" (toJson (c.interest + i))).setObjVal! "dividends"
             (toJson (c.dividends + d))).setObjVal! "rentalIncome" (toJson (c.rentalIncome + r)) }

/-- The pre-existing default annual pension population. This is not a new
eligibility decision; final CategoryI and payment histories require explicit facts. -/
def defaultPensionParticipant (h : Canon) (a : Adult) (i : Nat) : Bool :=
  decide (0 < a.selfEmployment && a.wages <= 0 && 20 <= a.age && a.age < 60) &&
    !(h.married && h.adults.zipIdx.any (fun (b, k) => k != i && decide (0 < b.wages)) &&
      decide (a.selfEmployment < 1300000))

/-- Valid dated keys use the deduction input, not business-income stacking. -/
def pensionDeductionYear (g : CanonGlobal) : Bool := g.year == 2025 || g.year == 2026

/-- IncomeTaxAct74 and LocalTaxAct314-2(1)(3): pension payments are deductions,
not reductions of business/total income. Explicit assessed amounts do not imply payment.
Default full-year payments retain the prior model convention and published JPS amounts. -/
def pensionPayments (g : CanonGlobal) (c : Canon) : Canon :=
  if !pensionDeductionYear g then c else
  let hj := (g.raw.getObjVal? "household").toOption.getD g.raw
  -- 所得税法74条・地方税法34条/314条の2: route actual paid amounts, not assessed liabilities.
  if (hj.getObjVal? "nationalInsurance").isOk then
    if (c.raw.getObjVal? "jpNationalPensionPaidAmounts").isOk then c else
    match g.raw.getObjVal? "jpNationalPensionPaidAmounts" with
    | .ok (.arr paid) => { c with raw := c.raw.setObjVal! "jpNationalPensionPaidAmounts" (.arr paid) }
    | _ => c
  else
  let explicitPeriod := JpGlobal.Social.nationalPeriodEnabled g
  let paid := arrField g.raw "jpNationalPensionPaidAmounts"
  let annual := JpGlobal.Cover.npPremium g.year
  let amounts := g.household.adults.zipIdx.map fun (a, i) =>
    if explicitPeriod then
      if JpGlobal.Social.nationalParticipant g a i then
        pos ((fromJson? (paid[i]?.getD Json.null) : Except String Int).toOption.getD 0)
      else 0
    else if defaultPensionParticipant g.household a i then annual else 0
  if !explicitPeriod && amounts.all (· == 0) then c else
  { c with raw := c.raw.setObjVal! "jpNationalPensionPaidAmounts" (toJson amounts) }

def pensionPaymentNotes (g : CanonGlobal) : List String :=
  if pensionDeductionYear g && !JpGlobal.Social.nationalPeriodEnabled g &&
      !(g.household.raw.getObjVal? "nationalInsurance").isOk &&
      g.household.adults.zipIdx.any (fun (a,i) => defaultPensionParticipant g.household a i) then
    ["Default national-pension calculation assumes resident CategoryI status throughout twelve months and the normal assessed premiums paid by each participant in this income year. The existing business/wage/spouse-income proxy is not a final eligibility decision; CategoryII/III, old-age exclusions, exemption decisions, changing coverage and actual payment histories require further facts. Use the explicit CategoryI period/payment profile when final status and payment amounts are supplied. The annual payment enters social-insurance deductions without reducing business or total income."]
  else []

def withMF (m : GlobalModel) : GlobalModel :=
  { m with
    route := fun g => pensionPayments g (foldRecords [.rent] g (m.route g)),
    families := m.families.map (wrapCit m) ++ [family m],
    unsupported := fun args g => m.unsupported args g ++ pensionPaymentNotes g ++ rentalAllocationNotes g }

-- base: JpGlobal.Cover.dated
def before : DatedModel := JpGlobal.Cover.dated

def dated : DatedModel := { before with base := withMF before.base, years := before.years.map withMF }

end JpGlobal.MF
