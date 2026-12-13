import TaxKernel.Global
import TaxKernel.Global2.Sector
import R5Common
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# Syria 2025: real profits tax on companies (1200)

Income Tax Law No. 24 of 2003, art. 16 as replaced by Legislative Decree No. 30 of 2023 (Damascus, 28 August 2023;
full text as published by the Ministry of Agriculture and Agrarian Reform, 1.x `law/rescue3/ld30_2023_moaar.pdf`;
art. 29(a): the new rates apply to business from 1 January 2024). The rates include the national defence, schools,
municipal and sustainable-development additions, but not the local administration addition nor the national
reconstruction contribution (other laws, not read: not computed):
* art. 16(b), capital companies: 15 % for joint-stock companies with more than 40 % of their shares publicly
  subscribed (flag `publicOver40`); 20 % for other joint-stock companies, limited liability companies and public and
  mixed-sector companies; 25 % for banks, insurance and reinsurance and financial brokerage (flag `financial`);
  35 % for oil and gas investment companies (flag `oilGas`);
* art. 16(a), partnerships and other persons (flag `partnership`): 10 % up to 10,000,000 SYP, 14 % to 30,000,000,
  18 % to 100,000,000, 22 % to 500,000,000, 25 % above (the exempt minimum of art. 20 not read: taxed from the first
  pound).
Changes after December 2024 were not checked.
-/

namespace SyGlobal
open TaxKernel TaxKernel.Global R5Common

def partnershipSched : Schedule :=
  Schedule.ofUpper [(10000000, 1000), (30000000, 1400), (100000000, 1800), (500000000, 2200)] 2500

-- provenance: property (well-formedness of the parameter record)
theorem partnershipSched_valid : TaxKernel.Schedule.wf partnershipSched = true := by decide

def syRate (co : Company) : Int :=
  if co.flags.contains "oilGas" then 3500 else if co.flags.contains "financial" then 2500
  else if co.flags.contains "publicOver40" then 1500 else 2000

def syRegime (co : Company) : CorpRegime :=
  { name := "ضريبة الأرباح الحقيقية",
    sched := if co.flags.contains "partnership" then partnershipSched else Schedule.flat (syRate co) }

private def workforceDetail (g : CanonGlobal) : Lean.Json :=
  (g.raw.getObjValD TaxKernel.K.«company».name).getObjValD TaxKernel.K.«syIndustrialWorkforce».name

private def workforcePoints (g : CanonGlobal) : Option Nat := do
  let detail := workforceDetail g
  let count ← (detail.getObjValD TaxKernel.K.«insuredEmployees».name).getNat?.toOption
  let form ← (detail.getObjValD TaxKernel.K.«capitalForm».name).getStr?.toOption
  if form == "state" then return 0
  guard ((companySectors g).getD [] == ["manufacturing"])
  if let some total := ((g.raw.getObjValD TaxKernel.K.«company».name).getObjValD TaxKernel.K.«employees».name).getNat?.toOption then
    guard (count <= total)
  if ["privateJointStock", "mixedJointStock"].contains form then
    let offer ← (detail.getObjValD TaxKernel.K.«publicOfferBp».name).getNat?.toOption
    guard (offer <= 10000)
    if offer >= 5000 then return 0
    guard (offer <= 4000)
  else
    guard (["privateLLC", "mixedLLC"].contains form)
  guard (syRate g.company == 2000 && !g.company.flags.contains "partnership")
  return if count >= 150 then 3 else if count >= 75 then 2 else if count >= 25 then 1 else 0

private def workforceUnsupported (g : CanonGlobal) : List String :=
  let detail := workforceDetail g
  if (detail.getObjValD TaxKernel.K.«capitalForm».name) == .null && (detail.getObjValD TaxKernel.K.«insuredEmployees».name) == .null then []
  else match workforcePoints g with
    | none => ["SY industrial workforce: the employee reduction is not established for the supplied company class, public offer or insured count; ordinary treatment retained"]
    | some 0 => []
    | some _ => ["SY industrial workforce: only the insured-worker rate reduction is computed; separately designated locations and Cabinet decisions are not assessed"]

private def microDetail (g : CanonGlobal) : Lean.Json :=
  (g.raw.getObjValD TaxKernel.K.«company».name).getObjValD TaxKernel.K.«syMicrofinanceBank».name

private def microDeclared (g : CanonGlobal) : Bool :=
  let detail := microDetail g
  ["origin", "form"].any fun key => detail.getObjValD key != .null

private def microDate (value : Lean.Json) : Option Nat := do
  let text ← value.getStr?.toOption
  guard (validDate text)
  dateKey? text

private def microRate (g : CanonGlobal) : Option Int := do
  let company := g.raw.getObjValD TaxKernel.K.«company».name
  let detail := microDetail g
  guard (TaxKernel.K.«resident».bool g.raw true && detail.getObjValD TaxKernel.K.«origin».name == .str "new")
  guard ((companySectors g).getD [] |>.all fun sector => sector == "bank" || sector == "general")
  guard (!g.company.flags.contains "partnership" && !g.company.flags.contains "oilGas" &&
         company.getObjValD TaxKernel.K.«syTourismActivity».name == .null)
  let form ← (detail.getObjValD TaxKernel.K.«form».name).getStr?.toOption
  guard (["privateJointStock", "publicJointStock"].contains form)
  let start ← microDate (company.getObjValD TaxKernel.K.«businessStartedOn».name)
  guard (start >= 20210220)
  let first := detail.getObjValD TaxKernel.K.«periodFrom».name
  let last := detail.getObjValD TaxKernel.K.«periodThrough».name
  let year := g.year
  let jan := year * 10000 + 101
  let (periodFrom, periodThrough) ← if first == .null && last == .null then do
    let months := company.getObjValD TaxKernel.K.«accountingPeriodMonths».name
    let opening := company.getObjValD TaxKernel.K.«businessYearStart».name
    guard (months == .null || months.getNat?.toOption == some 12)
    guard (opening == .null || microDate opening == some jan)
    pure (jan, year * 10000 + 1231)
  else do pure (← microDate first, ← microDate last)
  guard (periodFrom / 10000 == year && periodThrough / 10000 == year &&
         start <= periodFrom && periodFrom <= periodThrough)
  if periodThrough < (start / 10000 + 5) * 10000 + 101 then
    guard (detail.getObjValD TaxKernel.K.«operatingProfitOnly».name == .bool true)
    return 0
  guard (periodFrom >= start + 50000)
  return if form == "privateJointStock" then 1400 else 1000

private def microCharges (g : CanonGlobal) : List Charge :=
  match microRate g with
  | none => []
  | some rate =>
    let regime : CorpRegime := { syRegime g.company with sched := Schedule.flat rate }
    let provision := if rate == 0 then "16(a)" else if rate == 1400 then "16(b)" else "16(c)"
    [regime.citCharge g.company s!"SY Law 8/2021 art. {provision} ({rate / 100} %)"]

private def ordinaryCorporate : Family :=
  let base := corpFamily "1200 ضريبة الأرباح الحقيقية" syRegime
    (fun co => if co.flags.contains "partnership" then "ITL 24/2003 art. 16(a) as replaced by LD 30/2023 (10-25 %)"
      else s!"ITL 24/2003 art. 16(b) as replaced by LD 30/2023 ({syRate co / 100} %)")
    { rules := [] }
  { base with run := fun args g prior =>
      let sectors := (companySectors g).getD []
      if sectors.contains "bank" || sectors.contains "insurer" then
        let company := { g.company with flags := "financial" :: g.company.flags }
        base.run args { g with company := company } prior
      else
        let points := (workforcePoints g).getD 0
        if points == 0 then base.run args g prior else
          let rate : Int := 2000 - 100 * Int.ofNat points
          let industrial := corpFamily "1200 ضريبة الأرباح الحقيقية"
            (fun company => { syRegime company with sched := Schedule.flat rate })
            (fun _ => s!"ITL 24/2003 art. 16(b) as replaced by LD 30/2023; LD 51/2006 art. 5(b),(d) ({rate / 100} %)")
            { rules := [] }
          industrial.run args g prior }

private def tourismDetail (g : CanonGlobal) : Lean.Json :=
  (g.raw.getObjValD TaxKernel.K.«company».name).getObjValD TaxKernel.K.«syTourismActivity».name

private def tourismReceipts (detail : Lean.Json) : Option Nat :=
  (detail.getObjValD TaxKernel.K.«taxableReceipts».name).getNat?.toOption

private def tourismProfit (detail : Lean.Json) : Option Int :=
  (detail.getObjValD TaxKernel.K.«profitIncluded».name).getInt?.toOption

private def tourismCharge (receipts : Nat) : Charge :=
  charge .cit "ضريبة الدخل من رقم العمل الإجمالي للمنشأة السياحية" receipts id (fun gross => gross / 50)
    (statute := "LD 51/2006 art. 6(a)-(b), as amended by LD 30/2023 art. 5")

def corporate : Family :=
  { ordinaryCorporate with run := fun args g prior =>
      let ordinary := fun (company : Company) => ordinaryCorporate.run args { g with company := company } prior
      if g.entity != .company then []
      else if (microDeclared g) then (microCharges g) else
        let detail := tourismDetail g
        match tourismReceipts detail, tourismProfit detail with
        | some receipts, some included =>
          tourismCharge receipts :: ordinary { g.company with profit := g.company.profit - included }
        | some (receipts + 1), none =>
          tourismCharge (receipts + 1) :: (ordinary g.company).filter (fun item => item.oecd != .cit || item.bearer != .entity)
        | _, _ => ordinary g.company }

private def tourismUnsupported (g : CanonGlobal) : List String :=
  let detail := tourismDetail g
  if detail == .null then
    if ((companySectors g).getD []).contains "tourism" then
      ["SY tourism sector alone does not identify a classified operator or its taxable receipts; only the ordinary profit method is shown"]
    else []
  else match tourismReceipts detail, tourismProfit detail with
    | none, _ => ["SY tourism activity requires nonnegative taxable receipts; no turnover tax computed, ordinary profit treatment retained"]
    | some (.succ _), none => ["SY tourism receipts: ordinary profit tax not computed; supply the signed activity result included in company profit and allocate ordinary adjustments separately"]
    | _, _ => []

def corporateUnsupported (g : CanonGlobal) : List String :=
  if g.entity != .company then [] else
  ["local administration addition and national reconstruction contribution (other laws) not computed; post-2024 changes not checked"]
  ++ (if g.company.flags.contains "partnership" then ["partnership scale: exempt minimum (art. 20) not applied"] else [])
  ++ (if g.company.lossesForward ≠ 0 then ["losses brought forward: carry-forward rule not read; offset in full"] else [])
  ++ (if TaxKernel.K.«charitableDonations».int (g.raw.getObjValD TaxKernel.K.«company».name) > 0 then
        ["SY company donations booked in profit: the statutory deduction limit, receipt and accounting requirements are not checked; no donation-specific adjustment is computed"] else [])
  ++ (if ((companySectors g).getD []).contains "bank" && TaxKernel.K.«resident».bool g.raw true &&
        (TaxKernel.K.«interestIncome».int (g.raw.getObjValD TaxKernel.K.«company».name) > 0 ||
         (TaxKernel.K.«incomes».arr g.raw).any (fun item =>
           let income := parseIncome item
           income.kind == .interest && income.foreign && income.amount > 0)) then
        ["SY bank interest: separate tax on qualifying foreign receipts is not computed; ordinary profit tax is not a substitute"] else [])
  ++ (if microDeclared g && (microRate g).isNone then
        ["SY microfinance bank: national profit tax not computed for this formation, company form or profit period; ordinary bank tax is not substituted"] else [])
  ++ workforceUnsupported g
  ++ tourismUnsupported g
  ++ corpInputsUnread g false true true false

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (syRegime {}).citTax { profit := 1000000 } == 200000
#guard partnershipSched.tax {} 30000000 == 3800000

-- O8b pins (2026 key; expected values from the statute and hand arithmetic)
-- provenance: statute (ITL 24/2003 art. 16(a) as replaced by LD 30/2023 art. 4: 10 % to 10,000,000; 14 % to 30,000,000; 18 % to 100,000,000; 22 % to 500,000,000; 25 % above. 612,345,678: 1,000,000 + 2,800,000 + 12,600,000 + 88,000,000 + 112,345,678 x 25 % = 28,086,419.5 -> 132,486,419.5, whole SYP down)
#guard partnershipSched.tax {} 612345678 == 132486419
-- provenance: statute (ITL 24/2003 art. 16(b) as replaced by LD 30/2023: 35 % oil and gas investment companies: 1,234,567 x 35 % = 432,098.45 -> 432,098)
#guard (syRegime { profit := 1234567, flags := ["oilGas"] }).citTax { profit := 1234567, flags := ["oilGas"] } == 432098
-- provenance: statute (ITL 24/2003 art. 16(b) as replaced by LD 30/2023: 25 % banks, insurance, financial brokerage: 1,234,567 x 25 % = 308,641.75 -> 308,641)
#guard (syRegime { profit := 1234567, flags := ["financial"] }).citTax { profit := 1234567, flags := ["financial"] } == 308641
-- provenance: statute (ITL 24/2003 art. 16(b) as replaced by LD 30/2023: 15 % joint-stock companies with more than 40 % of shares publicly subscribed: 1,234,567 x 15 % = 185,185.05 -> 185,185)
#guard (syRegime { profit := 1234567, flags := ["publicOver40"] }).citTax { profit := 1234567, flags := ["publicOver40"] } == 185185
-- provenance: statute (ITL 24/2003 art. 16(b) as replaced by LD 30/2023: 20 % other joint-stock and limited liability companies: 1,234,567 x 20 % = 246,913.4 -> 246,913)
#guard (syRegime { profit := 1234567 }).citTax { profit := 1234567 } == 246913
-- provenance: statute (LD 51/2006 art. 5(b): the 20 % rate of ITL art. 16(b) (LD 30/2023) is reduced by 1, 2 or 3 points for industrial private companies employing 25, 75 or 150 insured workers; 20 % (24 insured workers, below 25: no point))
#guard (match Lean.Json.parse "{\"id\":\"t\",\"schema\":\"global/2.0\",\"year\":2026,\"entity\":\"company\",\"company\":{\"profit\":1234567,\"sector\":\"manufacturing\",\"syIndustrialWorkforce\":{\"insuredEmployees\":24,\"capitalForm\":\"privateLLC\"}}}" with
  | .ok j => (match TaxKernel.Global.parseGlobal j with
    | .ok g => (corporate.run [] g []).map (·.due) == [246913]
    | .error _ => false)
  | .error _ => false)

-- provenance: statute (LD 51/2006 art. 5(b): the 20 % rate of ITL art. 16(b) (LD 30/2023) is reduced by 1, 2 or 3 points for industrial private companies employing 25, 75 or 150 insured workers; 19 % (25 workers: 1 point): 1,234,567 x 19 % = 234,567.73 -> 234,567)
#guard (match Lean.Json.parse "{\"id\":\"t\",\"schema\":\"global/2.0\",\"year\":2026,\"entity\":\"company\",\"company\":{\"profit\":1234567,\"sector\":\"manufacturing\",\"syIndustrialWorkforce\":{\"insuredEmployees\":25,\"capitalForm\":\"privateLLC\"}}}" with
  | .ok j => (match TaxKernel.Global.parseGlobal j with
    | .ok g => (corporate.run [] g []).map (·.due) == [234567]
    | .error _ => false)
  | .error _ => false)

-- provenance: statute (LD 51/2006 art. 5(b): the 20 % rate of ITL art. 16(b) (LD 30/2023) is reduced by 1, 2 or 3 points for industrial private companies employing 25, 75 or 150 insured workers; 19 % (74 workers: 1 point))
#guard (match Lean.Json.parse "{\"id\":\"t\",\"schema\":\"global/2.0\",\"year\":2026,\"entity\":\"company\",\"company\":{\"profit\":1234567,\"sector\":\"manufacturing\",\"syIndustrialWorkforce\":{\"insuredEmployees\":74,\"capitalForm\":\"privateLLC\"}}}" with
  | .ok j => (match TaxKernel.Global.parseGlobal j with
    | .ok g => (corporate.run [] g []).map (·.due) == [234567]
    | .error _ => false)
  | .error _ => false)

-- provenance: statute (LD 51/2006 art. 5(b): the 20 % rate of ITL art. 16(b) (LD 30/2023) is reduced by 1, 2 or 3 points for industrial private companies employing 25, 75 or 150 insured workers; 18 % (75 workers: 2 points): 1,234,567 x 18 % = 222,222.06 -> 222,222)
#guard (match Lean.Json.parse "{\"id\":\"t\",\"schema\":\"global/2.0\",\"year\":2026,\"entity\":\"company\",\"company\":{\"profit\":1234567,\"sector\":\"manufacturing\",\"syIndustrialWorkforce\":{\"insuredEmployees\":75,\"capitalForm\":\"privateLLC\"}}}" with
  | .ok j => (match TaxKernel.Global.parseGlobal j with
    | .ok g => (corporate.run [] g []).map (·.due) == [222222]
    | .error _ => false)
  | .error _ => false)

-- provenance: statute (LD 51/2006 art. 5(b): the 20 % rate of ITL art. 16(b) (LD 30/2023) is reduced by 1, 2 or 3 points for industrial private companies employing 25, 75 or 150 insured workers; 18 % (149 workers: 2 points))
#guard (match Lean.Json.parse "{\"id\":\"t\",\"schema\":\"global/2.0\",\"year\":2026,\"entity\":\"company\",\"company\":{\"profit\":1234567,\"sector\":\"manufacturing\",\"syIndustrialWorkforce\":{\"insuredEmployees\":149,\"capitalForm\":\"privateLLC\"}}}" with
  | .ok j => (match TaxKernel.Global.parseGlobal j with
    | .ok g => (corporate.run [] g []).map (·.due) == [222222]
    | .error _ => false)
  | .error _ => false)

-- provenance: statute (LD 51/2006 art. 5(b): the 20 % rate of ITL art. 16(b) (LD 30/2023) is reduced by 1, 2 or 3 points for industrial private companies employing 25, 75 or 150 insured workers; 17 % (150 workers: 3 points): 1,234,567 x 17 % = 209,876.39 -> 209,876)
#guard (match Lean.Json.parse "{\"id\":\"t\",\"schema\":\"global/2.0\",\"year\":2026,\"entity\":\"company\",\"company\":{\"profit\":1234567,\"sector\":\"manufacturing\",\"syIndustrialWorkforce\":{\"insuredEmployees\":150,\"capitalForm\":\"privateLLC\"}}}" with
  | .ok j => (match TaxKernel.Global.parseGlobal j with
    | .ok g => (corporate.run [] g []).map (·.due) == [209876]
    | .error _ => false)
  | .error _ => false)

-- provenance: statute (LD 51/2006 art. 5(d): a joint-stock company offering at least 50 % of its shares to the public is outside the reduction; 150 workers, offer 50.00 %: ordinary 20 % = 246,913, no open note)
#guard (match Lean.Json.parse "{\"id\":\"t\",\"schema\":\"global/2.0\",\"year\":2026,\"entity\":\"company\",\"company\":{\"profit\":1234567,\"sector\":\"manufacturing\",\"syIndustrialWorkforce\":{\"insuredEmployees\":150,\"capitalForm\":\"privateJointStock\",\"publicOfferBp\":5000}}}" with
  | .ok j => (match TaxKernel.Global.parseGlobal j with
    | .ok g => (corporate.run [] g []).map (·.due) == [246913] && !(corporateUnsupported g).any (fun n => n.startsWith "SY industrial workforce: the employee reduction is not established")
    | .error _ => false)
  | .error _ => false)

-- provenance: statute (LD 51/2006 art. 5(b),(d) with ITL art. 16(b): private joint-stock company, offer 40.00 % (not above 40 %, so 20 % class), 150 workers: 17 % = 209,876)
#guard (match Lean.Json.parse "{\"id\":\"t\",\"schema\":\"global/2.0\",\"year\":2026,\"entity\":\"company\",\"company\":{\"profit\":1234567,\"sector\":\"manufacturing\",\"syIndustrialWorkforce\":{\"insuredEmployees\":150,\"capitalForm\":\"privateJointStock\",\"publicOfferBp\":4000}}}" with
  | .ok j => (match TaxKernel.Global.parseGlobal j with
    | .ok g => (corporate.run [] g []).map (·.due) == [209876]
    | .error _ => false)
  | .error _ => false)

-- provenance: statute (ITL art. 16(b) 15 % class begins above 40 %; art. 5(d) exclusion begins at 50 %: an offer of 40.01 % or 49.99 % leaves the reduction undetermined without the 15 % flag -> open note, ordinary 20 %)
#guard (match Lean.Json.parse "{\"id\":\"t\",\"schema\":\"global/2.0\",\"year\":2026,\"entity\":\"company\",\"company\":{\"profit\":1234567,\"sector\":\"manufacturing\",\"syIndustrialWorkforce\":{\"insuredEmployees\":150,\"capitalForm\":\"privateJointStock\",\"publicOfferBp\":4001}}}" with
  | .ok j => (match TaxKernel.Global.parseGlobal j with
    | .ok g => (corporate.run [] g []).map (·.due) == [246913] && (corporateUnsupported g).any (fun n => n.startsWith "SY industrial workforce: the employee reduction is not established")
    | .error _ => false)
  | .error _ => false)

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (match Lean.Json.parse "{\"id\":\"t\",\"schema\":\"global/2.0\",\"year\":2026,\"entity\":\"company\",\"company\":{\"profit\":1234567,\"sector\":\"manufacturing\",\"syIndustrialWorkforce\":{\"insuredEmployees\":150,\"capitalForm\":\"privateJointStock\",\"publicOfferBp\":4999}}}" with
  | .ok j => (match TaxKernel.Global.parseGlobal j with
    | .ok g => (corporateUnsupported g).any (fun n => n.startsWith "SY industrial workforce: the employee reduction is not established")
    | .error _ => false)
  | .error _ => false)

-- provenance: property (a public-offer share above 100.00 % is not a valid input: open note)
#guard (match Lean.Json.parse "{\"id\":\"t\",\"schema\":\"global/2.0\",\"year\":2026,\"entity\":\"company\",\"company\":{\"profit\":1234567,\"sector\":\"manufacturing\",\"syIndustrialWorkforce\":{\"insuredEmployees\":150,\"capitalForm\":\"privateJointStock\",\"publicOfferBp\":10001}}}" with
  | .ok j => (match TaxKernel.Global.parseGlobal j with
    | .ok g => (corporateUnsupported g).any (fun n => n.startsWith "SY industrial workforce: the employee reduction is not established")
    | .error _ => false)
  | .error _ => false)

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (match Lean.Json.parse "{\"id\":\"t\",\"schema\":\"global/2.0\",\"year\":2026,\"entity\":\"company\",\"company\":{\"profit\":1234567,\"sector\":\"manufacturing\",\"syIndustrialWorkforce\":{\"insuredEmployees\":150,\"capitalForm\":\"privateJointStock\",\"publicOfferBp\":10000}}}" with
  | .ok j => (match TaxKernel.Global.parseGlobal j with
    | .ok g => !(corporateUnsupported g).any (fun n => n.startsWith "SY industrial workforce: the employee reduction is not established")
    | .error _ => false)
  | .error _ => false)

-- provenance: independent (Law 8/2021 (microfinance banks) text not held (mirror and raw GitHub 404): model rule pinned as read, see progress no_text; art. 16(b) 14 % for a new private joint-stock bank after its first five years: started 2021-02-20, period from 2026-02-20 = start + 5 years: 1,234,567 x 14 % = 172,839.38 -> 172,839)
#guard (match Lean.Json.parse "{\"id\":\"t\",\"schema\":\"global/2.0\",\"year\":2026,\"entity\":\"company\",\"company\":{\"profit\":1234567,\"sector\":\"bank\",\"businessStartedOn\":\"2021-02-20\",\"syMicrofinanceBank\":{\"origin\":\"new\",\"form\":\"privateJointStock\",\"periodFrom\":\"2026-02-20\",\"periodThrough\":\"2026-12-31\"}}}" with
  | .ok j => (match TaxKernel.Global.parseGlobal j with
    | .ok g => (corporate.run [] g []).map (·.due) == [172839]
    | .error _ => false)
  | .error _ => false)

-- provenance: independent (Law 8/2021 (microfinance banks) text not held (mirror and raw GitHub 404): model rule pinned as read, see progress no_text; art. 16(c) 10 % for a public joint-stock bank: 1,234,567 x 10 % = 123,456.7 -> 123,456)
#guard (match Lean.Json.parse "{\"id\":\"t\",\"schema\":\"global/2.0\",\"year\":2026,\"entity\":\"company\",\"company\":{\"profit\":1234567,\"sector\":\"bank\",\"businessStartedOn\":\"2021-02-20\",\"syMicrofinanceBank\":{\"origin\":\"new\",\"form\":\"publicJointStock\",\"periodFrom\":\"2026-02-20\",\"periodThrough\":\"2026-12-31\"}}}" with
  | .ok j => (match TaxKernel.Global.parseGlobal j with
    | .ok g => (corporate.run [] g []).map (·.due) == [123456]
    | .error _ => false)
  | .error _ => false)

-- provenance: independent (Law 8/2021 (microfinance banks) text not held (mirror and raw GitHub 404): model rule pinned as read, see progress no_text; the law applies to banks formed from its entry into force, 20 Feb 2021: start 2021-02-19 is outside -> no charge)
#guard (match Lean.Json.parse "{\"id\":\"t\",\"schema\":\"global/2.0\",\"year\":2026,\"entity\":\"company\",\"company\":{\"profit\":1234567,\"sector\":\"bank\",\"businessStartedOn\":\"2021-02-19\",\"syMicrofinanceBank\":{\"origin\":\"new\",\"form\":\"privateJointStock\",\"periodFrom\":\"2026-02-20\",\"periodThrough\":\"2026-12-31\"}}}" with
  | .ok j => (match TaxKernel.Global.parseGlobal j with
    | .ok g => (corporate.run [] g []).map (·.due) == []
    | .error _ => false)
  | .error _ => false)

-- provenance: independent (Law 8/2021 (microfinance banks) text not held (mirror and raw GitHub 404): model rule pinned as read, see progress no_text; period from 2026-02-19 is one day before start + 5 years -> not the 14 % case, no exemption flag -> no charge)
#guard (match Lean.Json.parse "{\"id\":\"t\",\"schema\":\"global/2.0\",\"year\":2026,\"entity\":\"company\",\"company\":{\"profit\":1234567,\"sector\":\"bank\",\"businessStartedOn\":\"2021-02-20\",\"syMicrofinanceBank\":{\"origin\":\"new\",\"form\":\"privateJointStock\",\"periodFrom\":\"2026-02-19\",\"periodThrough\":\"2026-12-31\"}}}" with
  | .ok j => (match TaxKernel.Global.parseGlobal j with
    | .ok g => (corporate.run [] g []).map (·.due) == []
    | .error _ => false)
  | .error _ => false)

-- provenance: independent (Law 8/2021 (microfinance banks) text not held (mirror and raw GitHub 404): model rule pinned as read, see progress no_text; art. 16(a) exemption of operating profit in the first five years: started 2022-01-01, calendar 2026 ends before 2027-01-01 -> 0 % charge; a 12-month period from 1 January is the default)
#guard (match Lean.Json.parse "{\"id\":\"t\",\"schema\":\"global/2.0\",\"year\":2026,\"entity\":\"company\",\"company\":{\"profit\":1234567,\"sector\":\"bank\",\"businessStartedOn\":\"2022-01-01\",\"accountingPeriodMonths\":12,\"businessYearStart\":\"2026-01-01\",\"syMicrofinanceBank\":{\"origin\":\"new\",\"form\":\"privateJointStock\",\"operatingProfitOnly\":true}}}" with
  | .ok j => (match TaxKernel.Global.parseGlobal j with
    | .ok g => (corporate.run [] g []).map (·.due) == [0]
    | .error _ => false)
  | .error _ => false)

-- provenance: independent (Law 8/2021 (microfinance banks) text not held (mirror and raw GitHub 404): model rule pinned as read, see progress no_text; started 2021-03-01, period through 2026-12-31 is after start year + 5 (2026-01-01) -> exemption ended; period from 2026-03-01 = start + 5 years -> 14 %)
#guard (match Lean.Json.parse "{\"id\":\"t\",\"schema\":\"global/2.0\",\"year\":2026,\"entity\":\"company\",\"company\":{\"profit\":1234567,\"sector\":\"bank\",\"businessStartedOn\":\"2021-03-01\",\"syMicrofinanceBank\":{\"origin\":\"new\",\"form\":\"privateJointStock\",\"periodFrom\":\"2026-03-01\",\"periodThrough\":\"2026-12-31\",\"operatingProfitOnly\":true}}}" with
  | .ok j => (match TaxKernel.Global.parseGlobal j with
    | .ok g => (corporate.run [] g []).map (·.due) == [172839]
    | .error _ => false)
  | .error _ => false)

-- provenance: statute (LD 51/2006 art. 6(b) as amended by LD 30/2023 art. 5: 2 % of the gross turnover of a classified tourist establishment: 1,234,567 x 2 % = 24,691.34 -> 24,691)
#guard (match Lean.Json.parse "{\"id\":\"t\",\"schema\":\"global/2.0\",\"year\":2026,\"entity\":\"company\",\"company\":{\"profit\":0,\"syTourismActivity\":{\"taxableReceipts\":1234567,\"profitIncluded\":0}}}" with
  | .ok j => (match TaxKernel.Global.parseGlobal j with
    | .ok g => ((corporate.run [] g []).map (·.due)).head? == some 24691
    | .error _ => false)
  | .error _ => false)


end SyGlobal
