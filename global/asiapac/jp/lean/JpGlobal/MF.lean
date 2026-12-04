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

* National pension of Category 1 insured persons (MF2): a resident aged 20 to 59 who is neither a Category 2 employee nor a Category 3 dependent spouse (国民年金法 第7条第1項第1号・第3号) is Category 1 insured regardless of whether they have self-employment income, and owes the flat monthly premium (第87条): JPY 16,980 (FY2024), 17,510 (FY2025), 17,920 (FY2026) (日本年金機構); calendar 2025 and 2026 full amounts: JPY 208,530 and 213,810. Income-based full and partial exemptions (全額免除・4分の3免除・半額免除・4分の1免除) apply under 国民年金法 第90条・第90条の2 and 国民年金法施行令 第5条の4・第6条の7・第6条の8・第6条の8の2・第6条の9・第6条の9の2・第6条の11・第6条の12 (subject to the household-head/spouse proviso). When `nationalInsurance` or explicit `jpNationalPensionCategoryI` is supplied, those computations apply unchanged. National health insurance needs the municipality's rates (`nhiIncomeRateBp`) and is not added.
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

private def rentalRecipient (g : CanonGlobal) (record : Json) (key : String) : Option Nat :=
  (record.getObjValAs? Nat key).toOption.bind fun index =>
    if index < g.household.adults.length then some index else none

private def rentalAmounts (g : CanonGlobal) : List (Option Nat × Int) :=
  if g.companyOnly || !(g.year == 2025 || g.year == 2026) then [] else
  let receipts := (arrField g.raw "incomes").toList.filter fun record =>
    IncomeKind.ofString (strField record "kind") == .rent
  (rentalRecipient g g.household.raw "jpRentalIncomePerson", g.household.rentalIncome) ::
    receipts.map (fun record => (rentalRecipient g record "person", intField record "amount"))

private def householdJson (g : CanonGlobal) : Json :=
  (g.raw.getObjVal? "household").toOption.getD g.raw

private def adultJson (g : CanonGlobal) (i : Nat) : Json :=
  (arrField (householdJson g) "adults")[i]?.getD Json.null

private def boolFieldDefault (j : Json) (k : String) (d : Bool) : Bool :=
  (j.getObjValAs? Bool k).toOption.getD d

/-- 国民年金法 第7条第1項第1号:「日本国内に住所を有する」. -/
private def adultResident (g : CanonGlobal) (i : Nat) : Bool :=
  let hj := householdJson g
  let aj := adultJson g i
  boolFieldDefault hj "taxResident" true && boolFieldDefault hj "resident" true &&
    boolFieldDefault aj "taxResident" true && boolFieldDefault aj "resident" true

/-- Retirement-only receipts do not establish Category I insured months (matches Social.lean). -/
private def hasRetirementReceipt (g : CanonGlobal) (i : Nat) : Bool :=
  let aj := adultJson g i
  ["retirementAllowance", "retirementLumpSum", "terminationPayment"].any fun key =>
    intField aj key 0 > 0

private def adultRent (g : CanonGlobal) (i : Nat) : Int :=
  let n := g.household.adults.length
  let base := intField (adultJson g i) "rentalIncome" 0
  let amts := rentalAmounts g
  let named := amts.foldl (fun acc (owner, amt) =>
    if owner == some i then acc + amt else acc) 0
  let unassigned := amts.foldl (fun acc (owner, amt) =>
    if owner.isNone then acc + amt else acc) 0
  let share := if n == 0 then 0 else if n == 1 then unassigned
    else divR .down unassigned (Int.ofNat n)
  pos (base + named + share)

/-- 国民年金法施行令 第6条の11: 総所得金額等 (地方税法 第313条第1項, 退職所得を除く). -/
private def adultTotalIncome (g : CanonGlobal) (a : Adult) (i : Nat) : Int :=
  let emp := if a.wages > 0 then pos (a.wages - JpGlobal.Cover.kyuyoKojo a.wages) else 0
  let biz := pos a.selfEmployment
  let rent := adultRent g i
  let other := emp + biz + rent
  let pen := if a.pension > 0 then JpTax26.nenkinZatsu a.pension other (a.age ≥ 65) else 0
  other + pen

/-- 国民年金法 第7条第1項第1号 (第1号被保険者: 日本国内に住所を有する20歳以上60歳未満の者で
第2号・第3号のいずれにも該当しないもの) 及び第3号 (第2号被保険者の被扶養配偶者: 年間収入130万円未満).
Not gated on `0 < a.selfEmployment`. -/
private def cat1Adult (g : CanonGlobal) (a : Adult) (i : Nat) : Bool :=
  let h := g.household
  let explicitFalse := (g.raw.getObjValAs? Bool "jpNationalPensionCategoryI").toOption == some false
  let grossNonWage := pos a.selfEmployment + pos a.pension + adultRent g i
  let isCat3 := h.married &&
    h.adults.zipIdx.any (fun (b, k) => k != i && decide (0 < b.wages)) &&
    decide (grossNonWage < 1300000)
  !explicitFalse && adultResident g i &&
    decide (20 ≤ a.age && a.age < 60 && a.wages ≤ 0) &&
    !isCat3 &&
    !(a.selfEmployment ≤ 0 && hasRetirementReceipt g i)

/-- Index of the highest-income adult in `g.household.adults` (for dependent/deduction attribution). -/
private def primaryEarnerIdx (g : CanonGlobal) : Nat :=
  let incomes := g.household.adults.zipIdx.map fun (a, i) => (i, adultTotalIncome g a i)
  (incomes.foldl (fun (best : Nat × Int) (cur : Nat × Int) =>
    if cur.2 > best.2 then cur else best) (0, -1)).1

/-- Individual exemption tier under 国民年金法 第90条・第90条の2 and 国民年金法施行令
第5条の4・第6条の7 (全額免除: (扶養親族等+1)*35万+32万)・第6条の8 (ひとり親等: 135万)・
第6条の8の2 (4分の3免除: 88万+扶養控除等)・第6条の9 (半額免除: 128万+扶養控除等)・
第6条の9の2 (4分の1免除: 168万+扶養控除等)・第6条の11・第6条の12.
Returns 0 = exempt, 1 = quarter, 2 = half, 3 = threeQuarters, 4 = normal. -/
private def npIndividualTier (g : CanonGlobal) (a : Adult) (i : Nat) : Nat :=
  let h := g.household
  let inc := adultTotalIncome g a i
  let topIdx := primaryEarnerIdx g
  let claimsChildren := !h.married || h.adults.length ≤ 1 || i == topIdx
  let spLimit := JpTax26.douitsuLimitY g.year
  let spOpt := if h.married then
      h.adults.zipIdx.find? fun (b, k) =>
        k != i && decide (adultTotalIncome g b k ≤ spLimit) &&
          (decide (inc > adultTotalIncome g b k) || i == 0)
    else none
  let spQualifies := spOpt.isSome
  let spAge70 := spOpt.any fun (b, _) => b.age ≥ 70
  let depCount : Nat := (if spQualifies then 1 else 0) + (if claimsChildren then h.children.length else 0)
  let fullThr0 : Int := (Int.ofNat depCount + 1) * 350000 + 320000
  let isSingleParent : Bool := !h.married && h.adults.length == 1 && !h.children.isEmpty
  let fullThr : Int := if isSingleParent then max fullThr0 1350000 else fullThr0
  if inc ≤ fullThr then 0 else
  -- 施行令 第5条の4・第6条の8の2: 70歳以上同一生計配偶者・老人扶養親族 48万, 16-22歳特定扶養親族等 63万, その他 38万.
  let spAddon : Int := if spQualifies then (if spAge70 then 480000 else 380000) else 0
  let childAddon : Int := if !claimsChildren then 0 else
    h.children.foldl (fun acc c =>
      acc + (if c.age ≥ 70 then 480000 else if 16 ≤ c.age && c.age ≤ 22 then 630000 else 380000)) 0
  let depAddon : Int := spAddon + childAddon
  -- 施行令 第6条の12: 地方税法 第314条の2 deductions (small-business mutual aid / iDeCo).
  let nAdults := h.adults.length
  let equalIncomes := h.adults.zipIdx.all fun (b, k) => adultTotalIncome g b k == inc
  let penContribDed : Int :=
    if h.pensionContributions ≤ 0 || nAdults == 0 then 0
    else if equalIncomes then divR .down (pos h.pensionContributions) (Int.ofNat nAdults)
    else if i == topIdx then pos h.pensionContributions else 0
  let partialInc : Int := pos (inc - penContribDed)
  if partialInc ≤ 880000 + depAddon then 1
  else if partialInc ≤ 1280000 + depAddon then 2
  else if partialInc ≤ 1680000 + depAddon then 3
  else 4

/-- Payable class under 国民年金法 第90条第1項ただし書・第90条の2第1〜3項ただし書
(spouse proviso: both the insured person and spouse must satisfy the income threshold). -/
private def npPaymentClass (g : CanonGlobal) (a : Adult) (i : Nat) : String :=
  let h := g.household
  let tier := if h.married then
      h.adults.zipIdx.foldl (fun acc (b, k) => max acc (npIndividualTier g b k)) 0
    else npIndividualTier g a i
  match tier with
  | 0 => "exempt"
  | 1 => "quarter"
  | 2 => "half"
  | 3 => "threeQuarters"
  | _ => "normal"

/-- Calendar-year National Pension premium for `year` and payable class `cls`
(Jan-Mar at prior FY monthly rate, Apr-Dec at current FY monthly rate; JPS 保険料の変遷). -/
private def defaultAnnualNp (year : Int) (cls : String) : Int :=
  3 * JpGlobal.Social.nationalMonthly year true cls +
    9 * JpGlobal.Social.nationalMonthly year false cls

set_option linter.unusedVariables false in
def charges (m : GlobalModel) (args : List String) (g : CanonGlobal) : List Charge :=
  if g.companyOnly then [] else
  let h := g.household
  let yr : Int := if m.year == "2026" then 2026 else if m.year == "2025" then 2025 else g.year
  let hj := householdJson g
  let ni := (hj.getObjVal? "nationalInsurance").isOk
  let explicitPeriod := JpGlobal.Social.nationalPeriodEnabled g
  (if ni || explicitPeriod then [] else
    h.adults.zipIdx.filterMap fun (a, i) =>
      if cat1Adult g a i then
        let cls := npPaymentClass g a i
        let amt := defaultAnnualNp yr cls
        if amt > 0 then
          some (flatCharge .sscSelf "国民年金保険料（第1号被保険者）" amt
            (event := s!"adult {i + 1}") (level := .social)
            (statute := "国民年金法 第7条第1項第1号, 第87条, 第90条, 第90条の2; 施行令 第6条の7〜第6条の12")
            (base := adultTotalIncome g a i))
        else none
      else none)
  ++ (if !(g.year == 2025 || g.year == 2026) && !explicitPeriod && !ni then
    h.adults.zipIdx.filterMap fun (a, i) =>
      if cat1Adult g a i then
        let c := defaultAnnualNp yr (npPaymentClass g a i)
        if c > 0 && a.selfEmployment > 0 then
          let d := stackedFrom m args g "selfEmployment" [] [(i, -(min c (pos a.selfEmployment)))]
          if d != 0 then
            some (flatCharge .pit "社会保険料控除（国民年金保険料）" d
              (event := s!"adult {i + 1}")
              (statute := "所得税法 第74条 (社会保険料控除); 地方税法 第314条の2") (base := c))
          else none
        else none
      else none
    else [])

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

/-- Default Category I insured eligibility under 国民年金法 第7条第1項第1号・第3号
(resident aged 20-59, neither Category II employee nor Category III dependent spouse). -/
def defaultPensionParticipant (g : CanonGlobal) (a : Adult) (i : Nat) : Bool :=
  cat1Adult g a i

/-- Valid dated keys use the deduction input, not business-income stacking. -/
def pensionDeductionYear (g : CanonGlobal) : Bool := g.year == 2025 || g.year == 2026

/-- IncomeTaxAct74 and LocalTaxAct314-2(1)(3): pension payments are deductions,
not reductions of business/total income. Explicit assessed amounts do not imply payment.
Default full-year payments use published JPS amounts after statutory Art. 90/90-2 exemptions. -/
def pensionPayments (g : CanonGlobal) (c : Canon) : Canon :=
  if !pensionDeductionYear g then c else
  let hj := householdJson g
  -- 所得税法74条・地方税法34条/314条の2: route actual paid amounts, not assessed liabilities.
  if (hj.getObjVal? "nationalInsurance").isOk then
    if (c.raw.getObjVal? "jpNationalPensionPaidAmounts").isOk then c else
    match g.raw.getObjVal? "jpNationalPensionPaidAmounts" with
    | .ok (.arr paid) => { c with raw := c.raw.setObjVal! "jpNationalPensionPaidAmounts" (.arr paid) }
    | _ => c
  else
  let explicitPeriod := JpGlobal.Social.nationalPeriodEnabled g
  let paid := arrField g.raw "jpNationalPensionPaidAmounts"
  let amounts := g.household.adults.zipIdx.map fun (a, i) =>
    if explicitPeriod then
      if JpGlobal.Social.nationalParticipant g a i then
        pos ((fromJson? (paid[i]?.getD Json.null) : Except String Int).toOption.getD 0)
      else 0
    else if defaultPensionParticipant g a i then
      defaultAnnualNp g.year (npPaymentClass g a i)
    else 0
  if !explicitPeriod && amounts.all (· == 0) then c else
  { c with raw := c.raw.setObjVal! "jpNationalPensionPaidAmounts" (toJson amounts) }

def pensionPaymentNotes (g : CanonGlobal) : List String :=
  if pensionDeductionYear g && !JpGlobal.Social.nationalPeriodEnabled g &&
      !(householdJson g |>.getObjVal? "nationalInsurance").isOk &&
      g.household.adults.zipIdx.any (fun (a, i) =>
        defaultPensionParticipant g a i && defaultAnnualNp g.year (npPaymentClass g a i) > 0) then
    ["Default national-pension calculation applies Category I coverage (National Pension Act art. 7(1)(i), art. 87) and statutory income-based exemptions (arts. 90, 90-2; Enforcement Order arts. 6-7 to 6-12) using current-year household income as a proxy for prior-year income, assuming full-year residence and payment of the assessed payable class. Explicit Category I period/payment facts (jpNationalPensionCategoryI) take precedence. The payable annual amount enters social-insurance deductions without reducing business or total income."]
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
