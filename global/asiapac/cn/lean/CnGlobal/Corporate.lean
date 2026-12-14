import CnGlobal.Pit
import CnGlobal.Qualification
import TaxKernel.Global2.Attributes
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed
import CnGlobal.ChargeIds

/-!
# China 2025: enterprise income tax and withholding on non-resident enterprises (1200)

Sources: flk.npc.gov.cn official docx (`cn/law/flk/cit_law_2018.*`, `cit_regs_2024.*`).
* **企业所得税法 (2018-12-29) art. 4**: "企业所得税的税率为25％"; non-resident enterprises' art. 3 (3) income 20 %.
* **art. 28**: small low-profit enterprises 20 %, high and new technology enterprises 15 % (`hnte`).
* **art. 26 (2)**: dividends between resident enterprises exempt (participation, any stake).
* **实施条例 (2024-12-06 version, in force 2025-01-20) art. 91**: art. 27 (5) income of non-resident enterprises "减按10%的税率".

FT review (2026-11-21): **财政部 税务总局公告2023年第12号** (2023-08-02; gov.cn 国务院部门文件,
`cn/law/mof/mof_sat_2023_12.html`, sha256 in `SOURCES.tsv`):
* **三**: "对小型微利企业减按25%计算应纳税所得额，按20%的税率缴纳企业所得税政策，延续执行至2027年12月31日" (2025: 5 % of
  the taxable income).
* **五**: "小型微利企业，是指从事国家非限制和禁止行业，且同时符合年度应纳税所得额不超过300万元、从业人数不超过300人、资产总额
  不超过5000万元等三个条件的企业" (replacing, for the notice, 实施条例 art. 92's 30万元 / 100 or 80 / 3000 or 1000万元).
The test is applied to the entity's own taxable profit, employees and assets (the quarterly averages taken as the
entity's values); flag `restrictedIndustry` excludes it. A bare classification flag cannot override the statutory conditions. A company that is both a high
and new technology enterprise (15 %) and a small low-profit enterprise pays the lower.
-/

namespace CnGlobal.Corporate
open TaxKernel TaxKernel.Global

/-- The regime before the rate (taxable profit only; same fields as `cit`). -/
def base : CorpRegime := { name := "企业所得税 (enterprise income tax)", chargeId := some CnGlobal.ChargeIds.enterpriseIncomeTax, sched := Schedule.flat 2500, participationBp := 10000 }

-- provenance: property (well-formedness of the parameter record)
theorem base_valid : TaxKernel.Global.CorpRegime.wf base = true := by decide
/-- 公告2023年第12号 五: 年度应纳税所得额 ≤ 300万元, 从业人数 ≤ 300人, 资产总额 ≤ 5000万元, non-restricted industry. -/
def smallLowProfit (co : Company) : Bool :=
  (!co.flags.contains "restrictedIndustry" && decide (base.taxableProfit co ≤ 3000000) && decide (co.employees ≤ 300)
    && decide (co.assets ≤ 50000000))
/-- art. 4 25 %; art. 28 (2) high and new technology enterprise 15 %; 公告2023年第12号 三: 25 % of the income at 20 % = 5 %. -/
def rateOf (co : Company) : Int := if smallLowProfit co then 500 else if co.flags.contains "hnte" then 1500 else 2500

def cit (co : Company) : CorpRegime :=
  { name := "企业所得税 (enterprise income tax)", chargeId := some CnGlobal.ChargeIds.enterpriseIncomeTax,
    sched := Schedule.flat (rateOf co),
    participationBp := 10000 }

def citStatute : String := "企业所得税法 (2018) art. 4, art. 28; 财政部 税务总局公告2023年第12号 三, 五 (small low-profit enterprises, to 2027-12-31)"

def wht : Wht :=
  { name := "Withholding tax on payments to non-residents", rules := [
      { kind := .dividend, toCompany := some false, rateBp := 2000, statute := "个人所得税法 art. 3 (3) (20 %); 实施条例 art. 3 (5) (China-source)" },
      { kind := .interest, toCompany := some false, rateBp := 2000, statute := "个人所得税法 art. 3 (3) (20 %); 实施条例 art. 3 (5)" },
      { kind := .services, toCompany := some false, rateBp := 0, statute := "个人所得税法实施条例 art. 3 (1): services performed outside China are not China-source" },
      { kind := .services, rateBp := 0, statute := "企业所得税法实施条例 art. 7 (2): services income is sourced where the services are performed; 企业所得税法 art. 3: a non-resident enterprise is taxed on China-source income only" },
      { kind := .dividend, toCompany := some true, rateBp := 1000, statute := "企业所得税法 3 (3), 27 (5); 实施条例 91" },
      { kind := .interest, toCompany := some true, rateBp := 1000, statute := "实施条例 91" },
      { kind := .royalty, toCompany := some true, rateBp := 1000, statute := "实施条例 91" }] }

-- provenance: property (well-formedness of the parameter record)
theorem wht_valid : TaxKernel.Global.Wht.wf wht = true := by decide


/-- Non-resident individuals' royalties (个人所得税法 2018 art. 2 (1) 4, art. 6 (1) 2: 每次收入额; art. 6 para. 2: 收入额 =
收入 less 20 %; 附表一 注2: the 综合所得 table of art. 3 converted to a month: 3 000 / 12 000 / 25 000 / 35 000 / 55 000 /
80 000 yuan; art. 11 para. 3: withheld by the payer, no annual settlement). -/
def nrMonthly : Schedule := Schedule.ofList [(0, 300), (3000, 1000), (12000, 2000), (25000, 2500), (35000, 3000), (55000, 3500), (80000, 4500)]

-- provenance: property (well-formedness of the parameter record)
theorem nrMonthly_valid : TaxKernel.Schedule.wf nrMonthly = true := by decide

def royaltyIndTax (amt : Int) : Int := nrMonthly.tax {} (pos amt * 8 / 10)

def royaltyIndCharges (co : Company) : List Charge :=
  co.paymentsAbroad.zipIdx.filterMap fun (p, i) =>
    if p.kind == .royalty && !p.toCompany then
      some (charge .pit "个人所得税 (非居民个人 特许权使用费所得)" p.amount (fun a => pos a * 8 / 10) (fun b => nrMonthly.tax {} b)
        (event := s!"payment {i + 1} ({p.kind.name})") (bearer := .withheld)
        (statute := "个人所得税法 (2018) art. 3, art. 6 (1) 2 and para. 2 (收入额 80 %), art. 11 para. 3; 附表一 注2 (按月换算)"))
    else none


/-- L057 (reviewer D5 2026-12-12): one-off or continuous labour (`cnLabourMode`; the reader admits no other); was a String. -/
inductive LabourMode where
  | oneOff | continuous
  deriving Repr, BEq, DecidableEq, Inhabited

/-- IITLaw2018 arts1,2(2),3(1),6(1)(2)/6(2),9,11(3),tableI note2;
2018Reg arts3(1),6(2),14(1),18: “在中国境内提供劳务”, “减除百分之二十”,
“同一项目连续性收入…一个月内取得的收入为一次”. National, both2025/2026.
Complete classified domestic-payer receipts; source/condition review:
owners/CN/NONRESIDENT_LABOUR_REVIEW.md. -/
-- L057 (D5): the recipient and the event / project are input identifiers (`TaxKernel.Global.RecordId`), compared for equality only.
structure LabourReceipt where
  amount : Int
  recipient : TaxKernel.Global.RecordId
  mode : LabourMode
  groupId : TaxKernel.Global.RecordId
  month : Int
  first : Nat

def labourPaymentSelected (j : Lean.Json) : Bool :=
  TaxKernel.K.«kind».str j == "services" &&
  (j.getObjValD TaxKernel.K.«amount».name).getInt?.toOption != some 0 &&
  ["cnIncomeClass", "cnServicePlace", "cnRecipientId", "cnLabourMode", "cnLabourEvent", "cnLabourProject"].any
    (fun k => let v := j.getObjValD k
      v != Lean.Json.null && v != Lean.Json.bool false && v != Lean.Json.str "" &&
        v.getInt?.toOption != some 0)

def labourPaymentRecords (g : CanonGlobal) : List (Lean.Json × Nat) :=
  (TaxKernel.K.«paymentsAbroad».arr (g.raw.getObjValD TaxKernel.K.«company».name)).toList.zipIdx.filter
    (fun (j, _) => labourPaymentSelected j)

def labourReceipt (g : CanonGlobal) (j : Lean.Json) (k : Nat) : Option LabourReceipt := do
  let amount ← (j.getObjValD TaxKernel.K.«amount».name).getInt?.toOption
  if amount <= 0 || j.getObjValD TaxKernel.K.«toCompany».name != Lean.Json.bool false ||
      TaxKernel.K.«cnIncomeClass».str j != "labourRemuneration" || TaxKernel.K.«cnServicePlace».str j != "CN" then none else pure ()
  match TaxKernel.K.«foreign».readFlag j with
  | .absent | .flag false => pure ()
  | _ => none
  if TaxKernel.K.«recipientState».str j == "CN" then none else pure ()
  let date := TaxKernel.K.«date».str j
  if !validDate date then none else pure ()
  let day ← dateKey? date
  if day / 10000 != g.year then none else pure ()
  let recipient := TaxKernel.K.«cnRecipientId».str j
  let mode := TaxKernel.K.«cnLabourMode».str j
  let groupId := if mode == "oneOff" then TaxKernel.K.«cnLabourEvent».str j else TaxKernel.K.«cnLabourProject».str j
  let nonblank := fun (s : String) => s.toList.any (fun c => !c.isWhitespace)
  if !nonblank recipient || !nonblank groupId || !(["oneOff", "continuous"].contains mode) then none else pure ()
  some { amount, recipient := ⟨recipient⟩, mode := if mode == "oneOff" then .oneOff else .continuous, groupId := ⟨groupId⟩, month := if mode == "continuous" then day / 100 else 0, first := k }

def labourReceipts (g : CanonGlobal) : List LabourReceipt :=
  (labourPaymentRecords g).filterMap fun (j, k) => labourReceipt g j k

def labourInputReady (g : CanonGlobal) : Bool :=
  g.entity == .company && (g.year == 2025 || g.year == 2026) &&
    (labourPaymentRecords g).all (fun (j, k) => (labourReceipt g j k).isSome)

def labourSameGroup (a b : LabourReceipt) : Bool :=
  a.recipient == b.recipient && a.mode == b.mode && a.groupId == b.groupId && a.month == b.month

def labourGroups (g : CanonGlobal) : List LabourReceipt :=
  (labourReceipts g).foldl (fun groups p =>
    if groups.any (labourSameGroup p) then
      groups.map (fun a => if labourSameGroup a p then { a with amount := a.amount + p.amount } else a)
    else groups ++ [p]) []

/-- Exclude explicitly requested labour receipts from the old foreign-services zero.
Incomplete groups are left unread rather than carrying a contradictory zero citation. -/
def ordinaryPaymentCharges (g : CanonGlobal) : List Charge :=
  g.company.paymentsAbroad.zipIdx.filterMap fun (p, k) =>
    let j := (TaxKernel.K.«paymentsAbroad».arr (g.raw.getObjValD TaxKernel.K.«company».name)).getD k Lean.Json.null
    if labourPaymentSelected j then none else some (wht.chargeOf p k)

def labourPaymentCharges (g : CanonGlobal) : List Charge :=
  if !labourInputReady g then [] else
  (labourReceipts g).filterMap fun p =>
    match (labourGroups g).find? (labourSameGroup p) with
    | none => none
    | some group =>
      let first := p.first == group.first
      some (charge .pit "个人所得税 (非居民个人 境内劳务报酬)" (if first then group.amount else 0)
        (fun a => pos a * 8 / 10) (fun b => nrMonthly.tax {} b)
        (event := s!"payment {p.first + 1} (services)") (bearer := .withheld)
        (statute := "个人所得税法2018 arts1,2(2),3(1),6(1)(2)/6(2),9,11(3),tableI note2; 实施条例2018 arts3(1),6(2),14(1),18; nonresident labour wholly performed in China and borne by domestic payer, gross80%base with monthly-converted schedule, both2025/2026; " ++
          (if first then "complete occasion or recipient/project/calendar-month group" else s!"component included in the group booked at payment {group.first + 1}; no duplicate liability") ++
          "; unrelieved domestic withholding, treaty/personal relief and credits not computed"))

def labourPaymentWarnings (g : CanonGlobal) : List String :=
  if g.entity != .company || (labourPaymentRecords g).isEmpty then [] else
  if labourInputReady g then
    ["1100 nonresident labour: complete domestic-payer receipts grouped by person/occasion or person/project/month before80%base and monthly schedule; treaty/personal relief, gross-up and credits not computed"]
  else
    ["1100 grade C: nonresident labour input set needs explicit individual recipient, labour classification, wholly China performance, positive whole-CNY amount, actual recipient/event or project identity and selected-year receipt date; incomplete or unsupported set not computed"]

/-- Notice2023 No12 V: explicit nonnegative staff/assets; parser defaults are not evidence. -/
def hasSmallFacts (g : CanonGlobal) : Bool :=
  let j := g.raw.getObjValD TaxKernel.K.«company».name
  match Qualification.number j "employees", Qualification.number j "assets" with
  | .ok _, .ok _ => true
  | _, _ => false

def smallInputWarnings (g : CanonGlobal) : List String :=
  if g.entity != .company || Qualification.hasSmall g then []
  else if !hasSmallFacts g then
    ["1200 grade C: employee and asset facts are missing or invalid; small-enterprise entitlement not established; ordinary or separately established high-technology rate applied"]
  else
    ["1200 small-enterprise qualification: supplied staff/assets used as annual quarterly-average proxies; unrestricted industry assumed unless restrictedIndustry is set; partial-year averaging not computed"]

/-- Explicit evidence selects a rate on the final statutory taxable-profit base. -/
def factualRate (g : CanonGlobal) : Int :=
  let small := if Qualification.hasSmall g then
      (Qualification.small g (base.taxableProfit g.company)).decision == CnQualification.Decision.accepted
    else hasSmallFacts g && smallLowProfit g.company
  let high := if Qualification.hasHigh g then
      (Qualification.high g).decision == CnQualification.Decision.accepted
    else g.company.flags.contains "hnte"
  if small then 500 else if high then 1500 else 2500

def factualCit (g : CanonGlobal) : CorpRegime :=
  { cit g.company with sched := Schedule.flat (factualRate g) }

def factualCitation (g : CanonGlobal) : String :=
  citStatute ++ (if Qualification.hasSmall g then "; Notice2023 No12 V: explicit quarterly business qualification" else "") ++
    (if Qualification.hasHigh g then "; Guo Ke Fa Huo [2016]32 arts.2,9-13,16-19: explicit recognition evidence" else "")

def families : List Family :=
  [{ name := "1200 corporate income tax and withholding", covers := [.cit],
     run := fun _ g _ => if g.entity != .company then [] else
       [(factualCit g).citCharge g.company (factualCitation g)]
       ++ ordinaryPaymentCharges g ++ labourPaymentCharges g
       ++ royaltyIndCharges g.company }]

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  if g.entity != .company then [] else
  (if true then ["the art. 30 super deductions not modelled; small low-profit test on the entity's own year-end employees and assets (not the quarterly averages of 公告2023年第12号 五), industry taken as non-restricted unless flagged `restrictedIndustry`"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (cit { profit := 1000000, employees := 301 }).citTax { profit := 1000000, employees := 301 } == 250000
#guard (cit { profit := 1000000, employees := 301, flags := ["hnte"] }).citTax { profit := 1000000, employees := 301, flags := ["hnte"] } == 150000
#guard wht.amount { kind := .dividend, amount := 1000, toCompany := true } == 100
#guard wht.amount { kind := .interest, amount := 1000, toCompany := true } == 100
#guard wht.amount { kind := .royalty, amount := 1000, toCompany := true } == 100
-- 公告2023年第12号 三, 五: 5 % up to 3,000,000 of taxable income, 300 employees, 50,000,000 of assets
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (cit { profit := 3000000, employees := 300, assets := 50000000 }).citTax { profit := 3000000, employees := 300, assets := 50000000 } == 150000
#guard (cit { profit := 3000001, employees := 300, assets := 50000000 }).citTax { profit := 3000001, employees := 300, assets := 50000000 } == 750000
#guard (cit { profit := 1000000, employees := 300, assets := 50000001 }).citTax { profit := 1000000, employees := 300, assets := 50000001 } == 250000
#guard (cit { profit := 1000000, flags := ["restrictedIndustry"] }).citTax { profit := 1000000 } == 250000
#guard wht.amount { kind := .dividend, amount := 1000, toCompany := false } == 200
#guard wht.amount { kind := .services, amount := 1000 } == 0
#guard royaltyIndTax 10000 == 590
#guard royaltyIndTax 0 == 0
#guard royaltyIndTax 200000 == 56840

/- PwC WWTS China, Individual - Taxes on personal income (22 July 2026), Table II monthly:
   "0 to 3,000 3 0; Over 3,000 to 12,000 10 210": 10,000 -> 3,000 x 3 % + 7,000 x 10 % = 790.
   Corporate - Taxes on corporate income (22 July 2026): "the standard tax rate is 25%"; "new/high tech
   enterprises ... reduced CIT rate of 15%"; small and thin-profit "up to 3 million ... effective CIT rate of 5%". -/
-- provenance: independent (secondary: PwC, Worldwide Tax Summaries: China, People's Republic of, 2026)
#guard nrMonthly.tax {} 10000 == 790
-- provenance: independent (secondary: PwC, Worldwide Tax Summaries: China, People's Republic of, 2026)
#guard rateOf { profit := 1000000, employees := 10, assets := 1000000 } == 500
-- provenance: independent (secondary: PwC, Worldwide Tax Summaries: China, People's Republic of, 2026)
#guard factualRate { (default : CanonGlobal) with company := { profit := 5000000, employees := 10, assets := 1000000 } } == 2500
-- provenance: independent (secondary: PwC, Worldwide Tax Summaries: China, People's Republic of, 2026)
#guard factualRate { (default : CanonGlobal) with company := { profit := 5000000, flags := ["hnte"] } } == 1500

end CnGlobal.Corporate
