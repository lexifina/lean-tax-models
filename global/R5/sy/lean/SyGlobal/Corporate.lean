import TaxKernel.Global
import TaxKernel.Global2.Sector
import R5Common

/-!
# Syria 2025: real profits tax on companies (1200)

Income Tax Law No. 24 of 2003, art. 16 as replaced by Legislative Decree No. 30 of 2023 (Damascus, 28 August 2023;
full text as published by the Ministry of Agriculture and Agrarian Reform, 1.x;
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

def syRate (co : Company) : Int :=
  if co.flags.contains "oilGas" then 3500 else if co.flags.contains "financial" then 2500
  else if co.flags.contains "publicOver40" then 1500 else 2000

def syRegime (co : Company) : CorpRegime :=
  { name := "ضريبة الأرباح الحقيقية",
    sched := if co.flags.contains "partnership" then partnershipSched else Schedule.flat (syRate co) }

private def workforceDetail (g : CanonGlobal) : Lean.Json :=
  (g.raw.getObjValD "company").getObjValD "syIndustrialWorkforce"

private def workforcePoints (g : CanonGlobal) : Option Nat := do
  let detail := workforceDetail g
  let count ← (detail.getObjValD "insuredEmployees").getNat?.toOption
  let form ← (detail.getObjValD "capitalForm").getStr?.toOption
  if form == "state" then return 0
  guard ((companySectors g).getD [] == ["manufacturing"])
  if let some total := ((g.raw.getObjValD "company").getObjValD "employees").getNat?.toOption then
    guard (count <= total)
  if ["privateJointStock", "mixedJointStock"].contains form then
    let offer ← (detail.getObjValD "publicOfferBp").getNat?.toOption
    guard (offer <= 10000)
    if offer >= 5000 then return 0
    guard (offer <= 4000)
  else
    guard (["privateLLC", "mixedLLC"].contains form)
  guard (syRate g.company == 2000 && !g.company.flags.contains "partnership")
  return if count >= 150 then 3 else if count >= 75 then 2 else if count >= 25 then 1 else 0

private def workforceUnsupported (g : CanonGlobal) : List String :=
  let detail := workforceDetail g
  if (detail.getObjValD "capitalForm") == .null && (detail.getObjValD "insuredEmployees") == .null then []
  else match workforcePoints g with
    | none => ["SY industrial workforce: the employee reduction is not established for the supplied company class, public offer or insured count; ordinary treatment retained"]
    | some 0 => []
    | some _ => ["SY industrial workforce: only the insured-worker rate reduction is computed; separately designated locations and Cabinet decisions are not assessed"]

private def microDetail (g : CanonGlobal) : Lean.Json :=
  (g.raw.getObjValD "company").getObjValD "syMicrofinanceBank"

private def microDeclared (g : CanonGlobal) : Bool :=
  let detail := microDetail g
  ["origin", "form"].any fun key => detail.getObjValD key != .null

private def microDate (value : Lean.Json) : Option Nat := do
  let text ← value.getStr?.toOption
  guard (validDate text)
  dateKey? text

private def microRate (g : CanonGlobal) : Option Int := do
  let company := g.raw.getObjValD "company"
  let detail := microDetail g
  guard (boolField g.raw "resident" true && detail.getObjValD "origin" == .str "new")
  guard ((companySectors g).getD [] |>.all fun sector => sector == "bank" || sector == "general")
  guard (!g.company.flags.contains "partnership" && !g.company.flags.contains "oilGas" &&
         company.getObjValD "syTourismActivity" == .null)
  let form ← (detail.getObjValD "form").getStr?.toOption
  guard (["privateJointStock", "publicJointStock"].contains form)
  let start ← microDate (company.getObjValD "businessStartedOn")
  guard (start >= 20210220)
  let first := detail.getObjValD "periodFrom"
  let last := detail.getObjValD "periodThrough"
  let year := g.year
  let jan := year * 10000 + 101
  let (periodFrom, periodThrough) ← if first == .null && last == .null then do
    let months := company.getObjValD "accountingPeriodMonths"
    let opening := company.getObjValD "businessYearStart"
    guard (months == .null || months.getNat?.toOption == some 12)
    guard (opening == .null || microDate opening == some jan)
    pure (jan, year * 10000 + 1231)
  else do pure (← microDate first, ← microDate last)
  guard (periodFrom / 10000 == year && periodThrough / 10000 == year &&
         start <= periodFrom && periodFrom <= periodThrough)
  if periodThrough < (start / 10000 + 5) * 10000 + 101 then
    guard (detail.getObjValD "operatingProfitOnly" == .bool true)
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
  (g.raw.getObjValD "company").getObjValD "syTourismActivity"

private def tourismReceipts (detail : Lean.Json) : Option Nat :=
  (detail.getObjValD "taxableReceipts").getNat?.toOption

private def tourismProfit (detail : Lean.Json) : Option Int :=
  (detail.getObjValD "profitIncluded").getInt?.toOption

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
  ++ (if intField (g.raw.getObjValD "company") "charitableDonations" > 0 then
        ["SY company donations booked in profit: the statutory deduction limit, receipt and accounting requirements are not checked; no donation-specific adjustment is computed"] else [])
  ++ (if ((companySectors g).getD []).contains "bank" && boolField g.raw "resident" true &&
        (intField (g.raw.getObjValD "company") "interestIncome" > 0 ||
         (arrField g.raw "incomes").any (fun item =>
           let income := parseIncome item
           income.kind == .interest && income.foreign && income.amount > 0)) then
        ["SY bank interest: separate tax on qualifying foreign receipts is not computed; ordinary profit tax is not a substitute"] else [])
  ++ (if microDeclared g && (microRate g).isNone then
        ["SY microfinance bank: national profit tax not computed for this formation, company form or profit period; ordinary bank tax is not substituted"] else [])
  ++ workforceUnsupported g
  ++ tourismUnsupported g
  ++ corpInputsUnread g false true true false

#guard (syRegime {}).citTax { profit := 1000000 } == 200000
#guard partnershipSched.tax {} 30000000 == 3800000

end SyGlobal
