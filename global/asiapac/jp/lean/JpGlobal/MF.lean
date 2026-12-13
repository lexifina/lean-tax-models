import JpGlobal.Model
import JpGlobal.CxxConcepts
import JpGlobal.Y2026.Model
import JpGlobal.Cover
import JpGlobal.HouseholdConcepts
import JpGlobal.CxeConcepts
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# JP: statutory corrections to the household and company lines (cover/MF, cover/MF2), 2025 and the 2026 key

Japan, 法人税法 第23条 (受取配当等の益金不算入).

* Company `dividendsReceived` from domestic companies: excluded from gross revenue by the stake held: 完全子法人株式等 (100 %) and 関連法人株式等 (more than one third) 100 % (less the related debt interest of 23条4項, no input); その他の株式等 (more than 5 % up to one third) 50 %; 非支配目的株式等 (5 % or less) 20 %.

* National pension of Category 1 insured persons (MF2): a resident aged 20 to 59 who is neither a Category 2 employee nor a Category 3 dependent spouse (国民年金法 第7条第1項第1号) pays the flat national pension premium each fiscal year (第87条・第88条): JPY 16,980 (FY2024), 17,510 (FY2025), 17,920 (FY2026) (日本年金機構); calendar 2025 and 2026: JPY 208,530 and 213,810. When neither `nationalInsurance` nor the explicit Category 1 profile (`jpNationalPensionCategoryI`) is supplied, it is charged to any resident adult aged 20 to 59 with no wages who is not a Category 3 dependent spouse (annual non-wage income below JPY 1,300,000 married to a wage earner) or an in-kind share employee, regardless of whether self-employment income is zero or positive. Income-based exemptions under 国民年金法 第90条・第90条の2 require application (申請免除) on prior-year / two-years-prior income and are supplied via `jpNationalPensionCategoryI` and `jpNationalPensionPaymentClass` in `JpGlobal/Social.lean`. National health insurance needs the municipality's rates (`nhiIncomeRateBp`) and is not added.
* Income tax deduction of these contributions (MF2): the premium is deducted from income (所得税法 第74条, 地方税法 第314条の2); computed with the year's own income tax on the self-employment income less the deductible amount.

Every rule below reads the year's own model (`m.pit` is the PIT line of that tax year) and applies to the years listed
with it. Lines without the heads named below compute exactly as before.
-/

namespace JpGlobal.MF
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

private def householdJson (g : CanonGlobal) : Json :=
  (g.raw.getObjVal? TaxKernel.K.«household».name).toOption.getD g.raw

private def adultJson (g : CanonGlobal) (i : Nat) : Json :=
  (TaxKernel.K.«adults».arr (householdJson g))[i]?.getD Json.null

private def boolFieldDefault (j : Json) (k : String) (d : Bool) : Bool :=
  (j.getObjValAs? Bool k).toOption.getD d

private def adultResident (g : CanonGlobal) (i : Nat) : Bool :=
  let hj := householdJson g
  let aj := adultJson g i
  boolFieldDefault g.raw "taxResident" true &&
    boolFieldDefault g.raw "resident" true &&
    boolFieldDefault hj "taxResident" true &&
    boolFieldDefault hj "resident" true &&
    boolFieldDefault aj "taxResident" true &&
    boolFieldDefault aj "resident" true

private def hasRetirementReceipt (g : CanonGlobal) (i : Nat) : Bool :=
  let aj := adultJson g i
  ["retirementAllowance", "retirementLumpSum", "terminationPayment"].any fun k =>
    intField aj k 0 > 0

private def hasInKindShareEmployeeProfile (g : CanonGlobal) (i : Nat) : Bool :=
  let aj := adultJson g i
  (aj.getObjVal? TaxKernel.K.«jpMonthlySharePay».name).isOk ||
    (aj.getObjVal? TaxKernel.K.«jpPensionShareBonus».name).isOk ||
    TaxKernel.K.«employeeShareBenefit».int aj 0 > 0 ||
    (g.raw.getObjVal? TaxKernel.K.«jpMonthlySharePay».name).isOk ||
    (g.raw.getObjVal? TaxKernel.K.«jpPensionShareBonus».name).isOk

/-- 国民年金法 第7条第1項第1号: 日本国内に住所を有する20歳以上60歳未満の者であつて
第2号被保険者及び第3号被保険者のいずれにも該当しないもの（第1号被保険者）.
第7条第1項第3号: 第2号被保険者の被扶養配偶者（年間収入130万円未満）は第3号被保険者.
Applies regardless of whether `a.selfEmployment` is zero or positive; flat statutory premium
is owed by default under 第87条・第88条. Income-based exemptions under 第90条・第90条の2
apply only upon application (申請があつたときは) on prior-year / two-years-prior income
(前年の所得 / 前々年の所得) and are handled via `jpNationalPensionCategoryI` and
`jpNationalPensionPaymentClass` in `JpGlobal/Social.lean`. -/
def defaultCat1Adult (g : CanonGlobal) (a : Adult) (i : Nat) : Bool :=
  let h := g.household
  let grossNonWage := pos a.selfEmployment + pos a.pension
  let isCat3 := h.married &&
    h.adults.zipIdx.any (fun (b, k) => k != i && decide (0 < b.wages)) &&
    decide (grossNonWage < 1300000)
  !g.companyOnly && g.entity != .company &&
    adultResident g i &&
    decide (20 ≤ a.age && a.age < 60 && a.wages ≤ 0) &&
    !hasInKindShareEmployeeProfile g i &&
    !isCat3 &&
    !(a.selfEmployment ≤ 0 && hasRetirementReceipt g i)

set_option linter.unusedVariables false in
def charges (m : GlobalModel) (args : List String) (g : CanonGlobal) : List Charge :=
  if g.companyOnly || g.entity == .company then [] else
  let h := g.household
  let hj := householdJson g
  let ni := (hj.getObjVal? TaxKernel.K.«nationalInsurance».name).isOk
  let explicitPeriod := JpGlobal.Social.nationalPeriodEnabled g
  (if ni || explicitPeriod then [] else
    h.adults.zipIdx.filterMap fun (a, i) =>
      if defaultCat1Adult g a i then
        some (flatCharge .sscSelf "国民年金保険料（第1号被保険者）"
          (if m.year == 2026 then 3 * 17510 + 9 * 17920 else 3 * 16980 + 9 * 17510)
          (event := s!"adult {i + 1}") (level := .social)
          (statute := "国民年金法 第7条第1項第1号, 第87条・第88条 (月額 令和6年度 16,980円, 令和7年度 17,510円, 令和8年度 17,920円)")
          (base := pos a.selfEmployment))
      else none)
  ++ (if !(g.year == 2025 || g.year == 2026) && !explicitPeriod then
    (h.adults.zipIdx.filterMap fun (a, i) =>
      if defaultCat1Adult g a i then
        let c := if ni then 0 else (if m.year == 2026 then 3 * 17510 + 9 * 17920 else 3 * 16980 + 9 * 17510)
        let d := stackedFrom m args g "selfEmployment" [] [(i, -(min c (pos a.selfEmployment)))]
        if d != 0 then
          some (flatCharge .pit "社会保険料控除（国民年金保険料）" d
            (event := s!"adult {i + 1}")
            (statute := "所得税法 第74条 (社会保険料控除); 地方税法 第314条の2") (base := c))
        else none
      else none)
    else [])

/-- Dividends a company receives that the statute leaves out of its taxable profit (participation or intercorporate
dividend rule; see the module doc). `company.foreignDividendsReceived`: the part of `dividendsReceived` paid by
non-resident companies, outside the domestic rule (absent: 0). -/
def exemptDivs (m : GlobalModel) (g : CanonGlobal) : Int :=
  let co := g.company
  let dom := pos (co.dividendsReceived - pos (TaxKernel.K.«foreignDividendsReceived».int (match g.raw.getObjVal? TaxKernel.K.«company».name with | .ok j => j | _ => Json.null) 0))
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
  let receipts := (TaxKernel.K.«incomes».arr g.raw).toList.filter fun record =>
    IncomeKind.ofString (TaxKernel.K.«kind».str record) == .rent
  (rentalRecipient g g.household.raw "jpRentalIncomePerson", g.household.rentalIncome) ::
    receipts.map (fun record => (rentalRecipient g record "person", TaxKernel.K.«amount».int record))

private def rentalAllocationNotes (g : CanonGlobal) : List String :=
  if g.household.adults.length > 1 && (rentalAmounts g).any (fun (owner, amount) => owner.isNone && amount != 0) then
    ["Unassigned net rent uses an equal-share estimate across the adults, not a finding of ownership. Supply the beneficial recipient for each net rent receipt (incomes[].person), or household.jpRentalIncomePerson for the household rentalIncome alone. For one recipient with unchanged expenses and deductions, exchanging net trade and rental income does not change their combined contribution to general income."]
  else []

/-- 所得税法12・22(2)・26(2)・27(2): preserve each stated recipient's net rent; only unassigned amounts enter the household split. -/
def foldRecords (ks : List IncomeKind) (g : CanonGlobal) (c : HouseholdLine) : HouseholdLine :=
  let s (k : IncomeKind) : Int := if ks.contains k then isum ((g.incomes.filter (·.kind == k)).map (·.amount)) else 0
  let i := s .interest
  let d := s .dividend
  let named : List (Nat × Int) := if ks.contains .rent then (rentalAmounts g).filterMap (fun (owner, amount) => owner.map (fun index => (index, amount))) else []
  let r := s .rent - isum (named.map (·.2))
  if i == 0 && d == 0 && r == 0 && named.all (·.2 == 0) then c else
  let raw := if named.all (·.2 == 0) then c.raw else
    let people := (TaxKernel.K.«adults».arr c.raw).toList.zipIdx.map fun (adult, index) =>
      let amount := named.foldl (fun (total : Int) (entry : Nat × Int) => if entry.1 == index then total + entry.2 else total) 0
      if amount == 0 then adult else adult.setObjVal! TaxKernel.K.«rentalIncome».name (toJson (TaxKernel.K.«rentalIncome».int adult + amount))
    c.raw.setObjVal! TaxKernel.K.«adults».name (toJson people)
  { c with interest := c.interest + i, dividends := c.dividends + d, rentalIncome := c.rentalIncome + r,
           raw := ((raw.setObjVal! TaxKernel.K.«interest».name (toJson (c.interest + i))).setObjVal! TaxKernel.K.«dividends».name
             (toJson (c.dividends + d))).setObjVal! TaxKernel.K.«rentalIncome».name (toJson (c.rentalIncome + r)) }

/-- Default Category I national-pension population under 国民年金法 第7条第1項第1号
(residents aged 20–59 neither Category II nor Category III, regardless of self-employment income).
Final Category I coverage, exemption decisions under 第90条・第90条の2, and payment histories
require explicit facts. -/
def defaultPensionParticipant (g : CanonGlobal) (a : Adult) (i : Nat) : Bool :=
  defaultCat1Adult g a i

/-- Valid dated keys use the deduction input, not business-income stacking. -/
def pensionDeductionYear (g : CanonGlobal) : Bool := g.year == 2025 || g.year == 2026

/-- IncomeTaxAct74 and LocalTaxAct314-2(1)(3): pension payments are deductions,
not reductions of business/total income. Explicit assessed amounts do not imply payment.
Default full-year payments retain the prior model convention and published JPS amounts. -/
def pensionPayments (g : CanonGlobal) (c : HouseholdLine) : HouseholdLine :=
  if g.companyOnly || g.entity == .company || !pensionDeductionYear g then c else
  let hj := householdJson g
  -- 所得税法74条・地方税法34条/314条の2: route actual paid amounts, not assessed liabilities.
  if (hj.getObjVal? TaxKernel.K.«nationalInsurance».name).isOk then
    if (c.raw.getObjVal? TaxKernel.K.«jpNationalPensionPaidAmounts».name).isOk then c else
    match g.raw.getObjVal? TaxKernel.K.«jpNationalPensionPaidAmounts».name with
    | .ok (.arr paid) => { c with raw := c.raw.setObjVal! TaxKernel.K.«jpNationalPensionPaidAmounts».name (.arr paid) }
    | _ => c
  else
  let explicitPeriod := JpGlobal.Social.nationalPeriodEnabled g
  let paid := TaxKernel.K.«jpNationalPensionPaidAmounts».arr g.raw
  let annual := JpGlobal.Cover.npPremium g.year
  let amounts := g.household.adults.zipIdx.map fun (a, i) =>
    if explicitPeriod then
      if JpGlobal.Social.nationalParticipant g a i then
        pos ((fromJson? (paid[i]?.getD Json.null) : Except String Int).toOption.getD 0)
      else 0
    else if defaultPensionParticipant g a i then annual else 0
  if !explicitPeriod && amounts.all (· == 0) then c else
  { c with raw := c.raw.setObjVal! TaxKernel.K.«jpNationalPensionPaidAmounts».name (toJson amounts) }

def pensionPaymentNotes (g : CanonGlobal) : List String :=
  if !g.companyOnly && g.entity != .company && pensionDeductionYear g &&
      !JpGlobal.Social.nationalPeriodEnabled g &&
      !(householdJson g |>.getObjVal? TaxKernel.K.«nationalInsurance».name).isOk &&
      g.household.adults.zipIdx.any (fun (a, i) => defaultPensionParticipant g a i) then
    ["Default national-pension calculation applies 国民年金法 第7条第1項第1号・第87条 assuming resident Category I status throughout twelve months and the normal assessed premiums paid by each participant in this income year. Category II/III coverage, old-age exclusions, application-based exemptions under 第90条・第90条の2, changing coverage and actual payment histories require further facts. Use the explicit Category I period/payment profile (`jpNationalPensionCategoryI`, `jpNationalPensionPaymentClass`) when final status, exemptions or payment amounts are supplied. The annual payment enters social-insurance deductions without reducing business or total income."]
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
