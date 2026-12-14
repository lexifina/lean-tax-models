import TaxKernel.World
import TaxKernel.Extra38
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# Mongolia: personal income tax on employment income, social and health insurance, 2025

Access tier A (statute and amounts as dated law). Sources (saved in `mn/law/`, sha256 in PROGRESS.md):
* Law on Personal Income Tax (Хувь хүний орлогын албан татварын тухай хууль, revised 2019-03-22, in force
  2020-01-01; Global law `mongolia/national/acts/law/2019/14410`, official https://legalinfo.mn/mn/detail?lawId=14410).
  Global law holds only the 2026-10-28 consolidated text, whose art. 21.1 and 23.1 were replaced/repealed by the law of
  2026-06-26 **from 2027-01-01**; the wording in force in 2025 is read from the archived official page
  (an archived copy 2025-06-25 of legalinfo.mn/mn/detail/14410, `wb_14410_20250625081427.html`):
  - art. 21.1 (as reworded by the law of 2022-11-11): "0-120 000 000 хүртэлх төгрөгийн албан татвар ногдуулах орлого
    олсон тохиолдолд 10 хувиар, 120 000 001-180 000 000 хүртэлх ... 12 000 000 төгрөг дээр 120 000 000 төгрөгөөс дээш
    давсан орлогод 15 хувиар, 180 000 000 төгрөгөөс дээш ... 21 000 000 төгрөг дээр ... 20 хувиар".
  - art. 14.1: taxable employment income = income of art. 7.1 less "эрүүл мэндийн болон нийгмийн даатгалд төлсөн
    шимтгэл" (health and social insurance contributions paid).
  - art. 23.1: annual tax credit on art. 7.1.1-7.1.5, 7.1.7 income by annual taxable income: 0-6m 240,000;
    6-12m 216,000; 12-18m 192,000; 18-24m 168,000; 24-30m 144,000; 30-36m 120,000; 36m and over: none.
    art. 23.14: a credit is not granted beyond the tax; the 23.1 credit is not refunded.
  - art. 16.1.3/16.1.4 + 21.2.4: dividends and interest at 10 % of the gross amount; 16.1.1 rent net of documented
    costs at 10 %; art. 8 + 15.1 + 21.2.4 business income at 10 % of income less costs.
  - art. 22.1.1: pensions and benefits paid under the law are exempt.
* Social Insurance General Law (Нийгмийн даатгалын ерөнхий хууль, revised 2023-07-07; lawId 16760148379551), text in
  force 2025 from the archived official page (snapshot 2025-08-09): art. 18.1 employee rates pension 8.5 %, benefits
  0.8 %, unemployment 0.2 % ("Шимтгэлийн дүн ... 9.5"); art. 19.4 monthly ceiling "сарын хөдөлмөрийн хөлсний доод
  хэмжээг 10 дахин" (10 x the monthly minimum wage) for compulsory insured persons.
* Health Insurance Law (2015, lawId 10922) art. 8.1.1/8.2.1 and Government resolution No. 02 of 2025-01-02
  (lawId 17355469261271): employee 2 % of monthly wages ("ажилтан 2 хувь"); the law sets no ceiling.
* Minimum wage 792,000 MNT a month from 2025-04-01 (Tripartite National Committee resolution 03 of 2024-10-07), as
  published by the General Authority for Social Insurance (ndaatgal.mn, 2025-03-28 and 2025-04-21; official secondary).
  January-March 2025: 660,000 MNT (ndaatgal.mn post 14188, 2025-02-18: "03 дугаар сарын 31-ны өдрийг дуустал
  хөдөлмөрийн хөлсний доод хэмжээ 660.0 мянган төгрөгөөс"). Post 14668 (2025-03-28): "2025 оны 04 дүгээр сарын
  01-ний өдрөөс 792 000 төгрөг"; post 18455 (2026-01-06) confirms 792,000 for 2026. National rule.
Unit: individual (each adult files alone; investment income split equally between spouses, contract rule).
-/

namespace MnTax
open TaxKernel

/-- PIT Law art. 21.1 (2025 wording): 10 % to 120m, 15 % to 180m, 20 % above, on the year's taxable employment income. -/
def sched : Schedule := Schedule.ofList [(0, 1000), (120000000, 1500), (180000000, 2000)]

-- provenance: property (well-formedness of the parameter record)
theorem sched_valid : TaxKernel.Schedule.wf sched = true := by decide

/- The statute's printed fixed sums: 12,000,000 at 120m and 21,000,000 at 180m. -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard sched.ticks 120000000 = 12000000 * BP ∧ sched.ticks 180000000 = 21000000 * BP

/-- art. 23.1 credit table (annual taxable income; the printed rows overlap at each 6m boundary: "0-6 000 000
хүртэл", "6 000 000-12 000 000 хүртэл"; read here as upper bounds inclusive). -/
def credit (ti : Int) : Int :=
  if ti ≤ 6000000 then 240000 else if ti ≤ 12000000 then 216000 else if ti ≤ 18000000 then 192000
  else if ti ≤ 24000000 then 168000 else if ti ≤ 30000000 then 144000 else if ti ≤ 36000000 then 120000 else 0

def minWage : Int := 792000
/-- National minimum through 2025-03-31: "660.0 мянган төгрөгөөс", ndaatgal.mn post 14188. -/
def minWage2025Q1 : Int := 660000
/-- SIGL 18.1: "Шимтгэлийн дүн ... 9.5"; 19.4: "тухайн үед мөрдөж байгаа сарын хөдөлмөрийн хөлсний доод хэмжээг 10 дахин". -/
def siMonthlyWithMinimum (minimumWage m : Int) : Int :=
  divR .down (950 * min (pos m) (10 * minimumWage)) BP
def siMonthly (m : Int) : Int := siMonthlyWithMinimum minWage m
/-- Health insurance: employee 2 % of monthly wages, no ceiling (Gov. res. 02/2025). -/
def hiMonthly (m : Int) : Int := divR .down (200 * pos m) BP

/-- SIGL 18.1/19.4: monthly cap uses the minimum then in force; full-year even wage allocation.
National minimum: 660,000 Jan-Mar 2025, 792,000 Apr-Dec 2025 and all 2026. HI remains uncapped. -/
def employeeSocial (wages : Int) (year : Nat := 2025) : Int :=
  perPeriodIdx 12 (fun month m =>
    siMonthlyWithMinimum (if year == 2025 && month < 3 then minWage2025Q1 else minWage) m) wages
    + perPeriod 12 hiMonthly wages
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem employeeSocial_2026_unchanged (wages : Int) :
    employeeSocial wages 2026 = perPeriod 12 siMonthly wages + perPeriod 12 hiMonthly wages := by rfl

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard employeeSocial 79200000 2025 == 9108000 && employeeSocial 79200000 2026 == 9108000
#guard employeeSocial 95040000 2025 == 10553400 && employeeSocial 95040000 2026 == 10929600
#guard employeeSocial 120000000 2025 == 11052600 && employeeSocial 120000000 2026 == 11428800

/-- Health Insurance Law (2015, lawId 10922) arts. 4.2, 6.1.1-6.1.12, 8.1.2, 8.2.2, 8.2.3;
Gov. Res. No. 02 (2025-01-02) and Gov. Res. No. 01 (2026-01-07) para. 2:
"хөдөлмөрийн хөлсний доод хэмжээ, түүнтэй адилтгах орлогын 2 хувь".
Working-age Mongolian citizens not covered by payroll employment (art. 6.1.1), not minors
(art. 6.1.5, age <= 18), not pension-only citizens with no other regular monetary income
(art. 6.1.6, "тэтгэврээс өөр тогтмол мөнгөн орлогогүй иргэн"), and not state-funded
(arts. 6.1.7-6.1.8, 6.1.10-6.1.11 via `mnHealthStateFunded`) pay 2 % of monthly minimum wage
themselves (arts. 6.1.2, 6.1.12, 8.1.2, 8.2.2): 2026 full year 12 * 2 % * 792,000 = 190,080 MNT.
2025 retains the released own-account-only gate (182,160 MNT when selfEmployment > 0). -/
def ownAccountHealth (c : HouseholdLine) (a : Adult) (raw : Lean.Json) : Int :=
  let nationality := match raw.getObjVal? TaxKernel.K.«nationality».name with
    | .ok (.str s) => s
    | _ => "MN"
  let pensionOnly := a.pension > 0 && a.selfEmployment ≤ 0
  if a.wages > 0 || a.age ≤ 18 || nationality != "MN"
      || !TaxKernel.K.«national».bool raw true || TaxKernel.K.«mnHealthStateFunded».bool raw
      || TaxKernel.K.«mnHealthPayrollCovered».bool raw then 0
  else if c.year == 2025 then
    if a.selfEmployment > 0 then 182160 else 0
  else if c.year == 2026 then
    if pensionOnly then 0 else 190080
  else 0

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ownAccountHealth { id := "t", year := 2026 } { age := 45 } Lean.Json.null == 190080
#guard ownAccountHealth { id := "t", year := 2026 } { age := 45, selfEmployment := 1 } Lean.Json.null == 190080
#guard ownAccountHealth { id := "t", year := 2026 } { age := 65, pension := 10000000 } Lean.Json.null == 0
#guard ownAccountHealth { id := "t", year := 2026 } { age := 65, pension := 10000000, selfEmployment := 1000000 } Lean.Json.null == 190080
#guard ownAccountHealth { id := "t", year := 2026 } { age := 18 } Lean.Json.null == 0
#guard ownAccountHealth { id := "t", year := 2026 } { age := 45, wages := 12000000 } Lean.Json.null == 0
#guard ownAccountHealth { id := "t", year := 2025 } { age := 45 } Lean.Json.null == 0
#guard ownAccountHealth { id := "t", year := 2025 } { age := 45, selfEmployment := 1 } Lean.Json.null == 182160

def invRate : Int := 1000

/-- PIT 21.5/25.1.7 (2025 and 2026): "НЭЭЛТТЭЙ АРИЛЖААЛАГДАХ ... НОГДОЛ АШГИЙН ОРЛОГОД 5 ХУВИАР".
The receipt flags assert publicly traded shares (`listed`) and a Mongolian resident issuer
(`issuerResident`); domestic or international primary/secondary markets qualify. -/
def qualifyingPublicDividend (raw : Lean.Json) : Bool :=
  TaxKernel.K.«listed».bool raw && TaxKernel.K.«issuerResident».bool raw

/-- Unclassified/private-company dividends retain PIT 21.2.4: "10 хувиар". -/
def dividendTax (year : Nat) (raw : Lean.Json) (amount : Int) : Int :=
  let rate := if (year == 2025 || year == 2026) && qualifyingPublicDividend raw then 500 else invRate
  divR .down (rate * pos amount) BP

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard dividendTax 2025 ((Lean.Json.parse "{\"listed\":true,\"issuerResident\":true}").toOption.getD Lean.Json.null) 4752000 == 237600
#guard dividendTax 2026 ((Lean.Json.parse "{\"listed\":true,\"issuerResident\":true}").toOption.getD Lean.Json.null) 23760000 == 1188000
#guard dividendTax 2025 ((Lean.Json.parse "{\"listed\":false,\"issuerResident\":true}").toOption.getD Lean.Json.null) 4752000 == 475200
#guard dividendTax 2026 ((Lean.Json.parse "{\"listed\":true,\"issuerResident\":false}").toOption.getD Lean.Json.null) 23760000 == 2376000
#guard dividendTax 2025 Lean.Json.null 4752000 == 475200 && dividendTax 2026 Lean.Json.null 4752000 == 475200

/-- Shared CONTRACT.md: canonical capitalGains are domestic, long-held listed-share gains.
PIT Law 17.1.3: gain after acquisition price and documented acquisition costs; 21.2.4: 10 %.
Art. 23.17, official pages dated 2025-06-25 and 2026-03-15:
"2024-2026 ОНД 90 ХУВИАР ... ХӨНГӨЛНӨ". Both model years retain 10 % of the tax,
an effective 1 % of a positive gain. Shares outside that contract use explicit disposal records. -/
def listedCapitalGainsTax (gain : Int) : Int := divR .down (100 * pos gain) BP

/-- Child Money cash benefit (Хүүхдийн мөнгөн тэтгэмж), 2026 (national rule, all of Mongolia).
Sources (fetched live from official legalinfo.mn in 2026, status "Хүчинтэй эрх зүйн акт"):
* Social Welfare Law (2012-01-19, lawId=393, sha256 d2347b8596ebe592...) arts. 4.1, 13.1.6 ("хүүхдийн мөнгөн тэтгэмж"),
  13.14 (protected from debt deduction), 13.15 (Government sets disbursement rules).
* Parliament Resolution No. 71 of 2022-11-11 (lawId=16532125719341, sha256 ad1c2399102ee327...), cl. 1 as reworded by
  Parliament Resolution No. 45 of 2023-06-16 (sole amendment on dvid=1594867474310172, sha256 fa8774291cadfd15...;
  fixed non-indexed statutory rate in force in 2026):
  "1.Эцэг, эх, асран хамгаалагч, харгалзан дэмжигчийн гаргасан хүсэлтэд үндэслэн Монгол Улсын 0-18 хүртэлх насны
  хүүхэд бүрд 100,000 /зуун мянга/ төгрөгийн хүүхдийн мөнгөн тэтгэмжийг сар бүр олгосугай."
  Universal since 2023-06-16 (no household livelihood score threshold): 100,000 MNT/month = 1,200,000 MNT/year per child.
* Government Resolution No. 236 of 2023-06-21 (lawId=16759738288411, sha256 49c1ce9f1c923a94...) & active Annex
  (lawId=16759738360881&showType=1, sha256 44f39e93e6e6703d...), as amended by Govt. Res. No. 247 of 2025-05-21
  (lawId=17431488013042, sha256 2dec074622dcb578...):
  - cl. 1.1: eligible child aged 0 to under 18 of a Mongolian citizen or a lawful resident foreign/stateless person
    covered by a social-protection treaty with Mongolia;
  - cl. 2.1: paid upon application (e-Mongolia / eHalamj / social worker);
  - cl. 3.1 & 4.1.4: optional redirection to the Children's Fund terminates direct cash payment;
  - cl. 4.1.1: "4.1.1.хүүхэд 18 нас хүрсэн;" (ceases at age 18); cl. 4.1.3 (ceases on loss of MN citizenship).
* Law on Personal Income Tax (2019-03-22, lawId=14410) art. 22.1.1: statutory benefits are exempt from PIT.
Conditions:
- Age 0 to under 18 (cl. 1.1, 4.1.1): modelled (`ch.age < 18`).
- Mongolian citizen or treaty-covered lawful resident (cl. 1.1, 4.1.3): modelled (`nationality` defaults to `"MN"` and
  `national` to `true`, checked on child then household raw JSON; input flag `socialSecurityTreaty` defaults to `false`).
- Application submitted & not redirected to Children's Fund (Res. 71 cl. 1; Annex 2.1, 3.1, 4.1.4): full take-up assumed;
  input flag `childMoneyToFund` (defaults to `false`) opts a child or household out.
- Mid-year birth, turning 18 mid-year, mid-year application, or suspension under Annex 4.2: not modelled (annual model).
Guarded strictly to tax year 2026 so 2025 outputs remain unchanged. -/
def childMoneyMonthly : Int := 100000

def childMoneyChild (c : HouseholdLine) (ch : Child) (childRaw : Lean.Json) : Int :=
  if c.year != 2026 || ch.age ≥ 18 then 0
  else
    let nat := match childRaw.getObjVal? TaxKernel.K.«nationality».name with
      | .ok (.str s) => s
      | _ => match c.raw.getObjVal? TaxKernel.K.«nationality».name with
        | .ok (.str s) => s
        | _ => "MN"
    let isNational := nat == "MN" && TaxKernel.K.«national».bool childRaw (TaxKernel.K.«national».bool c.raw true)
    let hasTreaty := TaxKernel.K.«socialSecurityTreaty».bool childRaw (TaxKernel.K.«socialSecurityTreaty».bool c.raw false)
    let optedToFund := TaxKernel.K.«childMoneyToFund».bool childRaw (TaxKernel.K.«childMoneyToFund».bool c.raw false)
    if (isNational || hasTreaty) && !optedToFund then 12 * childMoneyMonthly else 0

def childMoney (c : HouseholdLine) : Int :=
  if c.year != 2026 then 0
  else
    let rawChildren := TaxKernel.K.«children».arr c.raw
    sumInts (c.children.zipIdx.map fun (ch, i) =>
      childMoneyChild c ch (rawChildren.getD i Lean.Json.null))

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard childMoney { id := "t", year := 2025, children := [{ age := 5 }, { age := 10 }] } == 0
#guard childMoney { id := "t", year := 2026, children := [] } == 0
#guard childMoney { id := "t", year := 2026, children := [{ age := 0 }, { age := 17 }] } == 2400000
#guard childMoney { id := "t", year := 2026, children := [{ age := 18 }] } == 0
#guard childMoney { id := "t", year := 2026, children := [{ age := 5 }], raw := (Lean.Json.parse "{\"nationality\":\"US\"}").toOption.getD Lean.Json.null } == 0
#guard childMoney { id := "t", year := 2026, children := [{ age := 5 }], raw := (Lean.Json.parse "{\"nationality\":\"US\",\"socialSecurityTreaty\":true}").toOption.getD Lean.Json.null } == 1200000
#guard childMoney { id := "t", year := 2026, children := [{ age := 5 }], raw := (Lean.Json.parse "{\"childMoneyToFund\":true}").toOption.getD Lean.Json.null } == 0

/-- One adult: (income tax on employment income after the credit, tax before the credit, taxable income, contributions). -/
def person (a : Adult) (year : Nat := 2025) : Int × Int × Int × Int :=
  let ss := employeeSocial a.wages year
  let ti := pos (a.wages - ss)
  let t0 := sched.tax Rule.unitDown ti
  let t := pos (t0 - (if a.wages > 0 then credit ti else 0))
  (t, t0, ti, ss)

def out (c : HouseholdLine) : Out :=
  let n : Int := c.adults.length
  let share (x : Int) (i : Nat) : Int := if n = 1 then x else if i = 0 then half1 x else half2 x
  let ps := c.adults.map (fun a => person a c.year)
  let wageTax := sumInts (ps.map (·.1))
  let publicDividends := (c.year == 2025 || c.year == 2026) && qualifyingPublicDividend c.raw
  let invBase (i : Nat) : Int := share c.interest i + (if publicDividends then 0 else share c.dividends i) + pos (share c.rentalIncome i)
  let gainTax := if c.year == 2025 || c.year == 2026 then
    sumInts ((List.range c.adults.length).map fun i => listedCapitalGainsTax (share c.capitalGains i)) else 0
  let divTax := if publicDividends then sumInts ((List.range c.adults.length).map fun i => dividendTax c.year c.raw (share c.dividends i)) else 0
  let invTax := sumInts ((List.range c.adults.length).map fun i => divR .down (invRate * invBase i) BP) + gainTax + divTax
  let seTax := sumInts (c.adults.map fun a => divR .down (invRate * pos a.selfEmployment) BP)
  let ownHealth := sumInts (c.adults.zipIdx.map fun (a, i) =>
    ownAccountHealth c a ((TaxKernel.K.«adults».arr c.raw).getD i Lean.Json.null))
  let ss := sumInts (ps.map (·.2.2.2)) + ownHealth
  let childBenefit := childMoney c
  Out.make c "MN" "MNT" wageTax (surtaxes := [("investmentIncomeTax", invTax), ("businessIncomeTax", seTax)])
    (employeeSocial := ss)
    (benefits := childBenefit)
    (detail := [Out.d "taxableIncome" (sumInts (ps.map (·.2.2.1))),
      Out.d "taxBeforeCredits" (sumInts (ps.map (·.2.1))),
      Out.dStr "note" "pensions paid under the law are exempt (art. 22.1.1); self-employment taxed at 10 % of the given net income (art. 15.1, 21.2.4); its voluntary social insurance is not modelled"]
      ++ (if childBenefit > 0 then [Out.d "childMoney" childBenefit] else []))
    (unsupported := (if c.capitalGains ≠ 0 && c.year != 2025 && c.year != 2026 then ["capital gains: PIT law arts. 17.1.3, 21.2.4, 23.17 relief for this year has not been read"] else []) ++
      (if c.adults.any (fun a => a.selfEmployment > 0 && a.wages ≤ 0) then
        ["Own-account health insurance (Health Insurance Law arts. 6.1.2, 8.1.2, 8.2.2; Gov. Res. 02/2025 and 01/2026 para. 2): ordinary national full-year worker pays 2 % of each month's minimum wage (2025 182,160; 2026 190,080 MNT). Age <=18 is state-paid. Explicit non-national status is unsupported; nationality defaults to MN. State-paid coverage and other payroll coverage can be stated by mnHealthStateFunded and mnHealthPayrollCovered. Partial-year status and zero-profit own-account activity are not inferred from annual net income; voluntary social insurance remains separate."] else []))

def country : Country := { code := "MN", name := "Mongolia", currency := "MNT", year := "2025", compute := out }
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)

theorem sched_progressive : sched.progressive = true := by decide

/- Credit notches: at 6m, 12m, ... 30m the credit falls by 24,000 for one more tugrik; at 36m it falls by 120,000. -/
def netTaxAt (t : Int) : Int := pos (sched.tax Rule.unitDown t - credit t)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard netTaxAt 36000001 - netTaxAt 36000000 = 120000
#guard (List.range 5).all fun k =>
  let t : Int := 6000000 * (k + 1)
  (pos (sched.tax Rule.unitDown (t + 1) - credit (t + 1))) - (pos (sched.tax Rule.unitDown t - credit t)) = 24000

/- PwC Mongolia, individual taxes on personal income (last reviewed 08 Jun 2026): 10% band, "MNT 12 million plus 15%
on income exceeding MNT 120 million", "MNT 21 million plus 20% on income exceeding MNT 180 million"; corporate other
taxes: "the increase in the minimum wage from MNT 660,000 to MNT 792,000". 200m: 21m + 20% x 20m = 25m. -/
-- provenance: independent (secondary: PwC, Worldwide Tax Summaries Mongolia, 2026)
#guard sched.ticks 100000000 = 10000000 * BP ∧ sched.ticks 120000000 = 12000000 * BP ∧ sched.ticks 180000000 = 21000000 * BP ∧ sched.ticks 200000000 = 25000000 * BP ∧ minWage = 792000

end MnTax
