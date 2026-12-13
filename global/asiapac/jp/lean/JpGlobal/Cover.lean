import JpGlobal.Y2026.Model
import TaxKernel.Global2
import JpGlobal.ResidentialUnitValuation
import TaxKernel.Keys
import TaxKernel.KeyRead
import JpGlobal.FamilyIds

/-!
# Japan: optional statutory inputs (absent by default)

A line without these keys computes exactly as before: the wrapped families run on the unchanged entity and the added
family books nothing. Tax year 2025 (calendar) for the 2025 key, 2026 for the 2026 key.

**Income tax**
* 所得税法 30条 (退職所得): (allowance − 退職所得控除) × 1/2, the deduction 40万 × years up to 20 years, then 800万 +
  70万 × (years − 20), at least 80万 (30条 3項-5項); no halving for 特定役員退職手当等 (officers, 5 years or less) and,
  for other service of 5 years or less, halving only on the first 300万 (30条 2項); taxed separately at the 89条 table,
  復興特別所得税 2.1 % (復興財源確保法 13条), residence tax 10 % (地方税法 50条の4, 328条の3). Adult keys
  `retirementAllowance`, `serviceYears`, `officer`.
* 租税特別措置法 41条 (住宅借入金等特別控除): 0.7 % of the year-end balance up to the cap for the home's kind and the
  year of entry (2024-2025: 認定住宅 4,500万, ZEH 3,500万, 省エネ基準 3,000万, households raising children or young
  couples 5,000万 / 4,500万 / 4,000万; other new homes 0; existing homes 3,000万 certified, 2,000万 other; 2022-2023:
  5,000万 / 4,500万 / 4,000万 / 3,000万; 2026-2030: 認定住宅 4,500万 / 5,000万, ZEH and existing 認定住宅 / ZEH
  3,500万 / 4,500万, 省エネ基準 2,000万 / 3,000万, other existing 2,000万); 13 years for new homes and, from 2026, for
  existing 認定住宅等, 10 for other existing homes; total income at most 2,000万;
  credit against income tax, the remainder against residence tax up to 5 % of taxable income and 97,500円 (地方税法
  附則 5条の4の2). Adult keys `mortgageBalance`, `homeKind`, `homeMovedInYear`, `childRearing`.
* 所得税基本通達 36-37 (2021): an insurance policy a company transfers to an officer or employee is valued at its
  surrender value, but at the amount the company carries as an asset when the surrender value is under 70 % of it; the
  difference from the price paid is salary. `incomes[]` kind `insurancePolicyTransfer` (`assetValue`, `surrenderValue`,
  `paid`).
* 耐用年数省令 3条 1項 2号: a used asset's life is the statutory life less the elapsed years plus 20 % of them (20 % of
  the life when fully elapsed), at least 2 years; 租税特別措置法 41条の4の3: the part of a real-estate loss from
  depreciation of a used building abroad computed that way is disregarded. `incomes[]` kind `rentalBuilding` (`cost`,
  `lifeYears`, `elapsedYears`, `used`, `foreign`, `rent`).
**Shinjuku national health insurance**: household `nhiShinjukuAssessment` supplies complete final statutory
full fiscal-year census, prior-year income and unchanged fiscal categories. Other premium reliefs must be absent,
or final `maternityRelief` / `unemploymentRelief` records with statutory qualification, evidence, date basis,
unadjusted additive salary records, compatible relief declarations and timely assessment confirmed.
新宿区国民健康保険条例14–19-5/24-6・付則3 applies actual FY2025/2026 rates, separate household component caps,
lowincome and preschool relief, and FY2026 child-support fees/cohorts. Continuous former members include
recognized65–74 later-elder insured (高齢者医療確保法50(2), 国保法6(8), ordinance19-2); final statutory
regional-union disability recognition is required in addition to continuity/census facts. Complete statutory separation
records can supply prior-year salary income for the30% substitution (Order29-7-2/ordinance19-3), with original
aggregate-income and earner predicates preserved. Explicit no-adjustment/loss-interaction facts are required;
only a whole active or inactive fiscal year is computed, with maternity when stated. This is an annual premium assessment;
calendar payments, deductible payments and changing eligibility require separate records.
**National pension and legacy health-insurance rate inputs** (household flag `nationalInsurance`): 国民年金法 87条: monthly premium
16,980円 (FY2024), 17,510円 (FY2025), 17,920円 (FY2026) for adults 20-59 who are not insured employees (厚生年金保険法
12条: monthly wage under 88,000円) and not dependent spouses (国民年金法 7条 1項 3号; 健康保険法 3条 7項: annual income
under 130万); 国民健康保険 (国民健康保険法 76条, 地方税法 703条の4) at the municipality's income rate `nhiIncomeRateBp`
on income less 43万 plus `nhiPerCapita`, at most 109万 (令 29条の7).
**Inheritance and gift tax** (相続税法): with `statutoryHeirs` on an inheritance: basic exemption 3,000万 + 600万 per
statutory heir (15条), adopted children counted up to one when a natural child exists, two otherwise (15条 2項;
`adoptedChildren`, `naturalChildren`); death benefits exempt up to 500万 per statutory heir (12条 1項 5号,
`lifeInsurance`); total tax from each heir's statutory share (16条: the spouse half with `spouseHeir`, the rest
equally) at the 16条 table, shared by the acquired value (`estateValue`); 20 % more for an heir other than a spouse,
parent or child (18条, `relation`); spouse credit (19条の2) up to 1億6,000万 or the statutory share. Small residential
land (租税特別措置法 69条の4): 80 % off up to 330 m² for a home site, 400 m² business, 50 % off up to 200 m² rented
(`homeLandValue`, `homeLandM2`, `landUse`). Condominium units: statutory value at least 60 % of `marketValue` (財産評価
基本通達, 2024 区分所有補正, `condominium`). Gifts: 租税特別措置法 70条の2の2 (education funds in trust to a lineal
descendant, contract age under30 and additional-receipt age under30, up to 1,500万, made by31March2026) and
70条の2の3 (marriage and childcare, up to1,000万, by31March2027) (`educationTrust`, `weddingTrust`, `date`).
Both receipt kinds require explicit managed-gift contract, income, prior-pool, declared amount and complete annual
assessment facts; the selector alone supplies none of them. `educationFundLifecycle` supplies final statutory
termination/funding/cohort/expenditure/prior-inheritance records for separate annual assessment. 相続税法 1条の3, 1条の4: assets abroad given to a recipient
abroad are outside the tax only if the recipient has had no domicile in Japan for 10 years (or is not a national) and
the donor has had none for 10 years (`foreignAsset`, `recipientYearsAbroad`, `recipientNational`, `donorYearsAbroad`).
**Companies**: 租税特別措置法 59条の3 (innovation box, fiscal years from 1 April 2025): 30 % of the income from
qualifying patents and software, times the share of qualifying R&D (`qualifyingIpIncome`, `nexusBp`), is deducted;
67条の5 (SMEs): assets under 30万円 each deducted at once, up to 300万円 a year (`smallAssetsCost`,
`smallAssetsLifeYears`); 法人税基本通達 9-3-5の2: term insurance with a peak surrender ratio over 50 % is carried as an
asset for 40 % (to 70 %), 60 % (to 85 %), or the ratio × 90 % of the premium (`insurancePremium`, `peakSurrenderBp`);
法人税法 23条, 61条の2 17項: a deemed dividend on a buy-back is excluded and, in a wholly-owned group, the capital loss is
not recognised (`buybackDeemedDividend`, `buybackCapitalLoss`, `whollyOwnedGroup`). Consumption tax: 消費税法 37条
(簡易課税: base-period taxable sales up to 5,000万, deemed purchase rates 90/80/70/60/50/40 % by business type 1-6;
`simplifiedMethod`, `businessType`, `baseSales`); 30条 10項 (no input credit for residential rental buildings of 1,000万
or more, from 1 October 2020; `inputs[]` with `residentialRentalBuilding`).
-/

namespace JpGlobal.Cover
open TaxKernel TaxKernel.Global Lean

def jArr (j : Json) (k : String) : List Json := (arrField j k).toList
def has (j : Json) (k : String) : Bool := match j.getObjVal? k with | .ok _ => true | _ => false
def coRaw (g : CanonGlobal) : Json := match g.raw.getObjVal? TaxKernel.K.«company».name with | .ok j => j | _ => Json.null
def hhRaw (g : CanonGlobal) : Json := g.household.raw
def incomesOf (g : CanonGlobal) (k : String) : List Json := (jArr g.raw "incomes").filter (strField · "kind" == k)
def sumI (l : List Json) (f : Json → Int) : Int := l.foldl (fun a x => a + f x) 0
def mulBp (x bp : Int) : Int := (x * bp + 5000) / 10000
/-- concept `lawAsOf` (CXX): the date whose law applies, read on the line, the household or the company; `lawDate` is its alias -/
def lawDate (g : CanonGlobal) : String :=
  TaxKernel.K.«lawAsOf».str g.raw (TaxKernel.K.«lawAsOf».str g.household.raw (TaxKernel.K.«lawAsOf».str (g.raw.getObjValD TaxKernel.K.«company».name) (TaxKernel.K.«lawDate».str g.raw "9999-12-31")))
def down (x u : Int) : Int := if x ≤ 0 then x else x / u * u
def bumpAdult (h : Json) (i : Nat) (k : String) (d : Int) : Json :=
  if d == 0 then h else
  let as := TaxKernel.K.«adults».arr h
  if i < as.size then h.setObjVal! TaxKernel.K.«adults».name (Json.arr (as.modify i fun a => a.setObjVal! k (toJson (intField a k + d))))
  else h
def bumpTop (h : Json) (k : String) (d : Int) : Json := if d == 0 then h else h.setObjVal! k (toJson (intField h k + d))
def adults (g : CanonGlobal) : List Json := (TaxKernel.K.«adults».arr (hhRaw g)).toList
def pitTax (pit : List String → Json → Json) (args : List String) (h : Json) : Int := jsonIncomeTax (pit args h)

/-! ## 退職所得 -/

def retireTaxable (a : Json) : Int := down (retireIncome a) 1000

/-- 所得税法 89条 (quick-deduction form of the table) -/
def table89 (x : Int) : Int :=
  if x ≤ 1950000 then x * 5 / 100 else if x ≤ 3300000 then x * 10 / 100 - 97500
  else if x ≤ 6950000 then x * 20 / 100 - 427500 else if x ≤ 9000000 then x * 23 / 100 - 636000
  else if x ≤ 18000000 then x * 33 / 100 - 1536000 else if x ≤ 40000000 then x * 40 / 100 - 2796000
  else x * 45 / 100 - 4796000

def retireTax (a : Json) : Int :=
  let t := retireTaxable a
  let it := table89 t
  let rec_ := it * 21 / 1000
  down (it + rec_) 100 + down (t / 10) 100

private def retirementServiceDiagnostics (g : CanonGlobal) : List String :=
  if g.entity == .company then [] else
  (adults g).zipIdx.filterMap fun (adult, index) =>
    -- 所得税法30条2項・3項1号: 勤続年数 determines the deduction and short-service treatment.
    if !TaxKernel.K.«serviceYears».hasEntry adult && ["retirementAllowance", "terminationPayment", "retirementLumpSum"].any (fun key => intField adult key > 0) then
      some s!"Retirement tax for adult {index + 1} is an estimate: serviceYears was not supplied. The calculation assumes 1 credited year; supply the actual credited service period to determine the deduction and short-service treatment."
    else none

private def retirementFields (record : Json) (allowed inactive : List String) : Bool :=
  match record with
  | .obj fields => fields.toList.all fun (key, value) => allowed.contains key ||
      (inactive.contains key && (if ["children", "incomes", "assets", "disposals", "transfers", "purchases", "consumption"].contains key
        then value == Json.arr #[] else value == toJson (0 : Int)))
  | _ => false

private def retirementResident (record : Json) : Bool :=
  (!TaxKernel.K.«country».hasEntry record || TaxKernel.K.«country».str record == "JP") &&
    (!TaxKernel.K.«resident».hasEntry record || (record.getObjValAs? Bool "resident").toOption == some true) &&
    (!TaxKernel.K.«residence».hasEntry record || TaxKernel.K.«residence».str record == "JP")

private def retirementOnlyReturn (g : CanonGlobal) : Bool :=
  let household := hhRaw g
  -- 所得税法83の2,86,87(2): determine each spouse's annual entitlement from both declared receipts, regardless of alias evaluation order.
  let people := (adults g).map fun person =>
    if TaxKernel.K.«terminationPayment».hasEntry person && !TaxKernel.K.«retirementAllowance».hasEntry person then
      person.setObjVal! TaxKernel.K.«retirementAllowance».name (person.getObjValD TaxKernel.K.«terminationPayment».name)
    else person
  let ordinary := fun person => retirementFields person
      ["age", "retirementAllowance", "serviceYears", "officer", "resident", "residence", "terminationPayment"]
      ["wages", "selfEmployment", "pension"] && retirementResident person &&
    (!TaxKernel.K.«officer».hasEntry person || (person.getObjValAs? Bool "officer").toOption == some false) &&
    ((person.getObjValAs? Nat "serviceYears").toOption.any (· > 0)) &&
    ((person.getObjValAs? Nat "retirementAllowance").toOption.any (· > 0)) &&
    (!TaxKernel.K.«terminationPayment».hasEntry person || TaxKernel.K.«terminationPayment».int person == TaxKernel.K.«retirementAllowance».int person)
  -- 所得税法83,83の2,86,87(2): isolate returns with no other income or competing deductions.
  (!TaxKernel.K.«household».hasEntry g.raw || retirementFields g.raw ["id", "year", "country", "entity", "household", "kind", "schema"]
    ["incomes", "assets", "disposals", "transfers", "purchases", "consumption"]) &&
    (!TaxKernel.K.«kind».hasEntry g.raw || TaxKernel.K.«kind».str g.raw == "household") &&
    (!TaxKernel.K.«schema».hasEntry g.raw || TaxKernel.K.«schema».str g.raw == "global/2.0") &&
    retirementFields household ["id", "year", "country", "entity", "adults", "married", "resident", "residence", "jpRetirementSettlement", "kind", "schema"]
      ["children", "interest", "dividends", "capitalGains", "rentalIncome", "charitable", "pensionContributions"] &&
    (!TaxKernel.K.«kind».hasEntry household || TaxKernel.K.«kind».str household == "household") &&
    (!TaxKernel.K.«schema».hasEntry household || TaxKernel.K.«schema».str household == "global/2.0") &&
    retirementResident g.raw && retirementResident household &&
    (!TaxKernel.K.«jpRetirementSettlement».hasEntry household || TaxKernel.K.«jpRetirementSettlement».str household == "final") &&
    (!TaxKernel.K.«married».hasEntry household || (household.getObjValAs? Bool "married").isOk) &&
    people.all ordinary && (!TaxKernel.K.«married».bool household || (people.length == 2 && people.all (fun person => retireIncome person > 1330000)))

private def retirementFinalCharge (yr : Nat) (person : Json) (index : Nat) : Charge :=
  let income := retireIncome person
  -- 所得税法30,86,87(2),89; 措置法41の16の2: apply the year's allowance before rounding the national base.
  let basic := if yr == 2026 then JpTax26.kisoKojo2026 income else JpTax.kisoKojo income
  let nationalBase := down (pos (income - basic)) 1000
  let national := down (table89 nationalBase * 1021 / 1000) 100
  let localBase := down income 1000
  let localDue := down (localBase * 4 / 100) 100 + down (localBase * 6 / 100) 100
  flatCharge .pit s!"退職所得 (adult {index + 1})" (national + localDue) (base := nationalBase)
    (statute := "所得税法30,86,87(2),89・措置法41の16の2・復興財源確保法13・国税通則法118,119: annual resident retirement-only assessment; national base after unused basic deduction. 地方税法20の4の2,50の3-4,328の2-3: prefectural and municipal retirement levies separately on retirement income before that deduction, not withholding settlement.")

/-! ## 住宅借入金等特別控除 -/

def loanCap (a : Json) : Int :=
  let k := TaxKernel.K.«homeKind».str a "other"
  let yr := TaxKernel.K.«homeMovedInYear».int a 2024
  let cr := TaxKernel.K.«childRearing».bool a
  if yr ≤ 2023 then
    match k with
    | "certified" => 50000000 | "zeh" => 45000000 | "energy" => 40000000 | "existingCertified" => 30000000
    | "existing" => 20000000 | _ => 30000000
  else if yr ≤ 2025 then
    match k with
    | "certified" => if cr then 50000000 else 45000000
    | "zeh" => if cr then 45000000 else 35000000
    | "energy" => if cr then 40000000 else 30000000
    | "existingCertified" => 30000000 | "existing" => 20000000 | _ => 0
  else
    -- 居住年 令和8-12 (2026-2030), 租税特別措置法 41条 as in force 2026 (law/egov/sozeitokubetsu_2026-12-11.txt):
    -- 7項2号ロ 認定住宅 4,500万円 (9項1号 特例対象個人 5,000万円); 7項4号ロ(1) 特定エネルギー消費性能向上住宅 (ZEH) and
    -- 7項4号ロ(2) 認定住宅 / ZEH by 既存認定住宅等の取得 3,500万円 (9項2号ロ 4,500万円); 7項6号 エネルギー消費性能向上住宅
    -- 2,000万円 (9項4号 3,000万円); 3項3号 other existing homes 2,000万円. `existingCertified` = an existing 認定住宅 or ZEH.
    match k with
    | "certified" => if cr then 50000000 else 45000000
    | "zeh" => if cr then 45000000 else 35000000
    | "energy" => if cr then 30000000 else 20000000
    | "existingCertified" => if cr then 45000000 else 35000000
    | "existing" => 20000000 | _ => 0

/-- 租税特別措置法 41条1項: 10 years (13 for new homes entered in 2022-2023); 6項: 13 years for 認定住宅等 newly built
or bought from a reseller and entered in 2022-2025, and for every 認定住宅等 (new or existing) entered in 2026-2030
("同日の属する年が令和八年から令和十二年までの各年である場合には、十三年間"). -/
def loanYears (a : Json) : Int :=
  let k := TaxKernel.K.«homeKind».str a "other"
  if k == "existingCertified" && 2026 ≤ TaxKernel.K.«homeMovedInYear».int a 2024 then 13
  else if k.startsWith "existing" then 10 else 13

def loanCredit (yr : Nat) (a : Json) : Int :=
  let since := (yr : Int) - TaxKernel.K.«homeMovedInYear».int a 2024
  if since < 0 || since ≥ loanYears a then 0 else
  down (mulBp (min (pos (TaxKernel.K.«mortgageBalance».int a)) (loanCap a)) 70) 100

/-! ## National pension and health insurance -/

/-- 給与所得 in the income base of the 国民健康保険 premium of fiscal year `yr`. The 所得割 is spread over 地方税法 第314条の2
第1項's 総所得金額 (国民健康保険法施行令 第29条の7 第2項第4号, e-Gov revision 333CO0000000362_20260801,
`law/egov/kokuho_rei_2026-12-11.txt`), the 市町村民税 base, which 地方税法 第313条 takes from "前年の所得" (第1項) computed
"所得税法...の計算の例により" (第2項) (`law/egov/chihozei_2026-12-11.txt`). So FY`yr` uses the 給与所得 of `yr - 1` under
所得税法 第28条 第3項・第4項 and 別表第五 as they apply to that year (MQ2, 12 Dec 2026, deciding the A14 queue item; this
replaced `kyuyoKojo`, the 令和7年分 formula without 別表第五 used for every year):
* FY2025 → 令和6年分: 550,000 yen minimum (`JpTax26.kyuyoShotoku2024`);
* FY2026 → 令和7年分: 650,000 yen minimum (`JpTax26.kyuyoShotoku`);
* FY2027 on → 令和8年分 (令和8年法律第12号 附則第3条: 新所得税法第28条 "令和八年分以後の所得税について適用"): 690,000 yen
  minimum, "６９１，０００円未満 ０", "６９１，０００ ２，０２６，０００ 給与等の金額から６９０，０００円を控除した金額"
  (`JpTax26.kyuyoShotokuLocal2026`; 租税特別措置法 第29条の4's 740,000 is an income-tax measure 地方税法 does not adopt). -/
def kyuyoShotokuNhi (yr : Nat) (w : Int) : Int :=
  if yr ≤ 2025 then JpTax26.kyuyoShotoku2024 w
  else if yr == 2026 then JpTax26.kyuyoShotoku w
  else JpTax26.kyuyoShotokuLocal2026 w

def npPremium (yr : Nat) : Int := if yr ≥ 2026 then 3 * 17510 + 9 * 17920 else 3 * 16980 + 9 * 17510

/-- Months insured as an employee in year `yr` (JpTax26.coverMonths: weekly hours, insured staff, student, and the
88,000 yen monthly wage until 30 September 2026). -/
def coverMonthsOf (yr : Nat) (a : Json) : Nat := JpGlobal.Y2026.RetainedSocial.coverOfJson (yr : Int) (TaxKernel.K.«wages».int a) a

/-- Insured as an employee for the whole year (厚生年金保険法 12条; 健康保険法 3条 1項 9号). -/
def insuredEmployee (a : Json) (yr : Nat) : Bool := coverMonthsOf yr a == 12

def incomeOf (yr : Nat) (a : Json) : Int := pos (kyuyoShotokuNhi yr (pos (TaxKernel.K.«wages».int a))) + pos (TaxKernel.K.«selfEmployment».int a)

-- 国民健康保険法施行令 29条の7 2項 4号: the income levy is spread over "地方税法第三百十四条の二第一項に規定する総所得金額及び
-- 山林所得金額並びに他の所得と区分して計算される所得の金額の合計額から同条第二項の規定による控除をした後の" amount
-- (基礎控除後の総所得金額等). 総所得金額 holds the public-pension 雑所得 (所得税法 35条 2項 1号: receipts less 公的年金等控除額);
-- a retirement lump sum (退職所得) is not named in the definition and stays outside.
def nhiIncomeOf (yr : Nat) (a : Json) : Int :=
  let other := incomeOf yr a
  other + JpTax.nenkinZatsu (pos (TaxKernel.K.«pension».int a)) other (decide (TaxKernel.K.«age».int a 40 ≥ 65))

def dependentSpouse (g : CanonGlobal) (i : Nat) (a : Json) : Bool :=
  TaxKernel.K.«married».bool (hhRaw g) && i == 1 && insuredEmployee ((adults g).getD 0 Json.null) g.year
    && TaxKernel.K.«wages».int a + TaxKernel.K.«selfEmployment».int a < 1300000

/-! ## 新宿区: annual municipal premium
source ledger LAW_NHI_REVIEW.md. Subnationalplace 東京都・新宿区.
FY2025/2026 ordinance14–19-5/24-6 and Supplement3; NHIAct76/81/110-2; CareAct9.
Complete final statutory census/income/category records for full fiscalyear only.
Final maternity records may be supplied; qualification, evidence, effective date basis,
timeliness and one annual period per insured are input facts. Other premium reliefs
and changing membership require further records and rules.
Fiscal assessment does not establish calendar cash payments or their tax deduction. -/

def nhiShinjukuRaw (g : CanonGlobal) : Json :=
  ((hhRaw g).getObjVal? TaxKernel.K.«nhiShinjukuAssessment».name).toOption.getD Json.null

def nhiShinjukuPresent (g : CanonGlobal) : Bool :=
  ![Json.null, Json.mkObj [], toJson ([] : List Json), toJson false,
    toJson (0 : Int), toJson ""].contains (nhiShinjukuRaw g)

def nhiShinjukuFlags : List String :=
  ["fullFiscalYearMembershipAndCensusConfirmed", "unchangedFiscalCategoriesConfirmed",
   "completePriorYearStatutoryIncomeRecordsConfirmed", "otherPremiumReliefsAbsentConfirmed",
   "annualFiscalAssessmentOnlyConfirmed"]

def nhiShinjukuBool (p : Json) (k : String) : Bool :=
  (p.getObjValAs? Bool k).isOk

def nhiShinjukuInt (p : Json) (k : String) : Bool :=
  (p.getObjValAs? Int k).isOk

def nhiShinjukuMemberValid (p : Json) : Bool :=
  let insured := TaxKernel.K.«insured».bool p
  let former := TaxKernel.K.«continuousFormerMember».bool p
  let category := TaxKernel.K.«fiscalCategory».str p
  let id := TaxKernel.K.«memberId».str p
  !id.isEmpty && ["insured", "continuousFormerMember", "head"].all (nhiShinjukuBool p) &&
    ["incomeForAssessment", "aggregateIncomeForBasicAllowance", "incomeForLowIncomeAssessment"].all (nhiShinjukuInt p) &&
    nhiShinjukuBool p "qualifyingSalaryOrPensionIncome" &&
    !(insured && former) &&
    -- 高齢者医療確保法50(2)「六十五歳以上七十五歳未満…認定を受けた」;
    -- NHIAct6(8) excludes recognized later-elder insured from current NHI.
    !(insured && (p.getObjValAs? Bool "laterElderDisabilityRecognitionConfirmed").toOption == some true) &&
    (if insured then ["preschool", "under18", "adultUnder40", "care40to64", "adult65to74"].contains category
     else if former then category == "former75plus" ||
       (category == "former65to74" &&
        (p.getObjValAs? Bool "laterElderDisabilityRecognitionConfirmed").toOption == some true)
     else TaxKernel.K.«head».bool p && category == "headOtherInsurance")

/-- Annual maternity records: both-year ordinance19-5/24-6 and NHIRegulation
FY2025 32-10-2 / FY2026 32-10-3. Final qualification, evidence, notice basis,
timely assessment (Act110-2), and one annual period per insured remain input facts. -/
def nhiShinjukuMaternityRaw (p : Json) : Json :=
  (p.getObjVal? TaxKernel.K.«maternityRelief».name).toOption.getD Json.null

def nhiShinjukuMaternityPresent (p : Json) : Bool :=
  ![Json.null, Json.mkObj [], toJson ([] : List Json), toJson false,
    toJson (0 : Int), toJson ""].contains (nhiShinjukuMaternityRaw p)

def nhiShinjukuMaternityDate (r : Json) : String :=
  if TaxKernel.K.«dateBasis».str r == "expectedBeforeBirthNotification" then
    TaxKernel.K.«expectedBirthDate».str r else TaxKernel.K.«actualBirthDate».str r

def nhiShinjukuMaternityDateValid (r : Json) : Bool :=
  let xs := (nhiShinjukuMaternityDate r).splitOn "-"
  let ys := (xs[0]?).getD ""
  let ms := (xs[1]?).getD ""
  let ds := (xs[2]?).getD ""
  let y := ys.toNat?.getD 0
  let m := ms.toNat?.getD 0
  let day := ds.toNat?.getD 0
  let days := if m == 2 then (if y % 4 == 0 && (y % 100 != 0 || y % 400 == 0) then 29 else 28)
    else if [4,6,9,11].contains m then 30 else 31
  xs.length == 3 && ys.length == 4 && ms.length == 2 && ds.length == 2 &&
    decide (0 < y && 1 <= m && m <= 12 && 1 <= day && day <= days)

/-- Both-year Order29-7-2 and ward19-3/24-5. Final ordinary entitlement,
event-date reason/age, notice/evidence and unadjusted prior salary records are facts.
Salary adjustments and loss interactions are expressly outside this branch. -/
def nhiShinjukuUnemploymentRaw (p : Json) : Json :=
  (p.getObjVal? TaxKernel.K.«unemploymentRelief».name).toOption.getD Json.null

def nhiShinjukuUnemploymentPresent (p : Json) : Bool :=
  ![Json.null, Json.mkObj [], toJson ([] : List Json), toJson false,
    toJson (0 : Int), toJson ""].contains (nhiShinjukuUnemploymentRaw p)

def nhiShinjukuSeparationDateValid (r : Json) : Bool :=
  nhiShinjukuMaternityDateValid (Json.mkObj [
    ("dateBasis", toJson "actualAfterBirthNotification"),
    ("actualBirthDate", toJson (TaxKernel.K.«separationDate».str r))])

/-- Ward19: 「…となつた日の属する月から、月割」. Order29-7-2(2):
「離職の日の翌日の属する年度の翌年度の末日まで」. -/
def nhiShinjukuUnemploymentMonths (yr : Nat) (r : Json) : Int :=
  let xs := (TaxKernel.K.«separationDate».str r).splitOn "-"
  let y := ((xs[0]?).getD "").toInt?.getD 0
  let m := ((xs[1]?).getD "").toInt?.getD 0
  let day := ((xs[2]?).getD "").toInt?.getD 0
  let days := if m == 2 then (if y % 4 == 0 && (y % 100 != 0 || y % 400 == 0) then 29 else 28)
    else if [4,6,9,11].contains m then 30 else 31
  let first := y * 12 + m + (if day == days then 1 else 0)
  let nextFiscalYear := (first - 4) / 12
  let last := nextFiscalYear * 12 + 27
  pos (min last ((yr : Int) * 12 + 15) - max first ((yr : Int) * 12 + 4) + 1)

def nhiShinjukuUnemploymentValid (p : Json) : Bool :=
  let relief := nhiShinjukuUnemploymentRaw p
  let records := JpGlobal.Cover.jArr relief "records"
  let people := JpGlobal.Cover.jArr p "members"
  let yr := (TaxKernel.K.«fiscalYear».nat p)
  (p.getObjValAs? Bool "otherPremiumReliefsAbsentConfirmed").toOption == some false &&
    ["completeStatutorySeparationAndIncomeRecordsConfirmed", "timelyEffectiveAssessmentChangeConfirmed",
     "unadjustedPriorYearIncomeRecordsConfirmed", "nonMaternityAndUnemploymentPremiumReliefsAbsentConfirmed"].all
      (fun k => (relief.getObjValAs? Bool k).toOption == some true) &&
    (relief.getObjValAs? Bool "nonUnemploymentPremiumReliefsAbsentConfirmed").toOption ==
      some (!nhiShinjukuMaternityPresent p) &&
    !records.isEmpty && records.all (fun r =>
      ["ageAtSeparation", "salaryIncomeBeforeRelief", "incomeCalendarYear", "officialReasonCode"].all (nhiShinjukuInt r) &&
      ["ordinaryBenefitEntitlementConfirmed", "statutoryReasonQualificationAtSeparationConfirmed",
       "statutoryAgeAtSeparationConfirmed", "effectiveMunicipalNoticeAndEvidenceConfirmed",
       "incomeAdjustmentsAndLossInteractionsAbsentConfirmed", "singleQualificationPeriodAndNoOverlapConfirmed"].all
        (fun k => (r.getObjValAs? Bool k).toOption == some true) &&
      -- Official ward 「離職日時点で65歳未満」; ordinary entitlement excludes high-age benefits.
      decide (0 ≤ TaxKernel.K.«ageAtSeparation».int r && TaxKernel.K.«ageAtSeparation».int r < 65 &&
        0 ≤ TaxKernel.K.«salaryIncomeBeforeRelief».int r && TaxKernel.K.«incomeCalendarYear».int r == (yr : Int) - 1) &&
      ((TaxKernel.K.«qualification».str r == "specialRecipient" &&
        [11,12,21,22,31,32].contains (TaxKernel.K.«officialReasonCode».int r)) ||
       (TaxKernel.K.«qualification».str r == "specialReasonSeparating" &&
        [23,33,34].contains (TaxKernel.K.«officialReasonCode».int r))) &&
      nhiShinjukuSeparationDateValid r &&
      (nhiShinjukuUnemploymentMonths yr r == 0 || nhiShinjukuUnemploymentMonths yr r == 12) &&
      people.any (fun m => (TaxKernel.K.«insured».bool m || TaxKernel.K.«continuousFormerMember».bool m) &&
        TaxKernel.K.«memberId».str m == TaxKernel.K.«memberId».str r &&
        decide (TaxKernel.K.«incomeForAssessment».int m ≥ TaxKernel.K.«salaryIncomeBeforeRelief».int r &&
          TaxKernel.K.«incomeForLowIncomeAssessment».int m ≥ TaxKernel.K.«salaryIncomeBeforeRelief».int r))) &&
    (records.map (strField · "memberId")).eraseDups.length == records.length

/-- Salary only: 「同条第2項…100分の30」. Preserve tenths, other income,
the original 合計所得 allowance selector and original earner census predicates. -/
def nhiShinjukuSalaryReductionTenths (p : Json) (m : Json) : Int :=
  if !nhiShinjukuUnemploymentValid p then 0 else
  let r := ((JpGlobal.Cover.jArr (nhiShinjukuUnemploymentRaw p) "records").find? fun r =>
    TaxKernel.K.«memberId».str r == TaxKernel.K.«memberId».str m).getD Json.null
  if nhiShinjukuUnemploymentMonths (TaxKernel.K.«fiscalYear».nat p) r == 12 then
    TaxKernel.K.«salaryIncomeBeforeRelief».int r * 7 else 0

def nhiShinjukuMaternityValid (p : Json) : Bool :=
  let relief := nhiShinjukuMaternityRaw p
  let records := JpGlobal.Cover.jArr relief "records"
  let people := JpGlobal.Cover.jArr p "members"
  (p.getObjValAs? Bool "otherPremiumReliefsAbsentConfirmed").toOption == some false &&
    ["completeStatutoryMaternityRecordsConfirmed", "timelyEffectiveAssessmentChangeConfirmed"].all
      (fun k => (relief.getObjValAs? Bool k).toOption == some true) &&
    (if nhiShinjukuUnemploymentPresent p then
       (relief.getObjValAs? Bool "nonMaternityPremiumReliefsAbsentConfirmed").toOption == some false &&
       nhiShinjukuUnemploymentValid p
     else (relief.getObjValAs? Bool "nonMaternityPremiumReliefsAbsentConfirmed").toOption == some true) &&
    !records.isEmpty && records.all (fun r =>
      nhiShinjukuBool r "multiplePregnancy" &&
      ["qualifyingChildbirthConfirmed", "statutoryNoticeOrMunicipalConfirmationComplete",
       "referenceDateBasisLegallyEffectiveConfirmed", "singleAnnualPeriodAndNoOverlapConfirmed"].all
        (fun k => (r.getObjValAs? Bool k).toOption == some true) &&
      ["expectedBeforeBirthNotification", "actualAfterBirthNotification",
       "actualAfterBirthMunicipalConfirmation"].contains (TaxKernel.K.«dateBasis».str r) &&
      nhiShinjukuMaternityDateValid r &&
      people.any (fun m => TaxKernel.K.«insured».bool m &&
        TaxKernel.K.«memberId».str m == TaxKernel.K.«memberId».str r)) &&
    (records.map (strField · "memberId")).eraseDups.length == records.length

/-- Ordinance19-5(1): 「前月(多胎妊娠の場合には、3月前)…翌々月」;
「当該年度に属する月数」. Fiscal year is April through following March. -/
def nhiShinjukuMaternityMonths (yr : Nat) (r : Json) : Int :=
  let xs := (nhiShinjukuMaternityDate r).splitOn "-"
  let y := ((xs[0]?).getD "").toInt?.getD 0
  let m := ((xs[1]?).getD "").toInt?.getD 0
  let first := y * 12 + m - (if TaxKernel.K.«multiplePregnancy».bool r then 3 else 1)
  let last := y * 12 + m + 2
  let fiscalFirst := (yr : Int) * 12 + 4
  let fiscalLast := (yr : Int) * 12 + 15
  pos (min last fiscalLast - max first fiscalFirst + 1)

def nhiShinjukuFacts (yr : Nat) (g : CanonGlobal) : Bool :=
  let p := nhiShinjukuRaw g
  let people := JpGlobal.Cover.jArr p "members"
  !g.companyOnly && g.year == yr && (yr == 2025 || yr == 2026) && nhiShinjukuInt p "fiscalYear" &&
    TaxKernel.K.«fiscalYear».int p == (yr : Int) &&
    TaxKernel.K.«prefecture».str p == "東京都" && TaxKernel.K.«municipality».str p == "新宿区" &&
    TaxKernel.K.«levyType».str p == "premium" &&
    (nhiShinjukuFlags.filter (· != "otherPremiumReliefsAbsentConfirmed")).all
      (fun k => (p.getObjValAs? Bool k).toOption == some true) &&
    (((p.getObjValAs? Bool "otherPremiumReliefsAbsentConfirmed").toOption == some true &&
       !nhiShinjukuMaternityPresent p && !nhiShinjukuUnemploymentPresent p) ||
     (nhiShinjukuMaternityValid p &&
       (!nhiShinjukuUnemploymentPresent p || nhiShinjukuUnemploymentValid p)) ||
     (nhiShinjukuUnemploymentValid p && !nhiShinjukuMaternityPresent p)) &&
    !people.isEmpty && people.all nhiShinjukuMemberValid &&
    (people.filter (boolField · "head")).length == 1 &&
    people.any (boolField · "insured") &&
    (people.map (strField · "memberId")).eraseDups.length == people.length

/-- 地方税法314条の2(2), both years: 「二千四百万円以下…四十三万円」;
「二千四百五十万円以下…二十九万円」「二千五百万円以下…十五万円」.
The separate 合計所得 record selects the allowance; the NHI total selects the base. -/
def nhiShinjukuAllowance (p : Json) : Int :=
  let income := TaxKernel.K.«aggregateIncomeForBasicAllowance».int p
  if income ≤ 24000000 then 430000 else if income ≤ 24500000 then 290000
  else if income ≤ 25000000 then 150000 else 0

def nhiShinjukuBaseTenths (p : Json) (m : Json) : Int :=
  pos ((TaxKernel.K.«incomeForAssessment».int m - nhiShinjukuAllowance m) * 10 -
    nhiShinjukuSalaryReductionTenths p m)

/-- Ordinance19-2: FY2025「30万5,000円」「56万円」; FY2026「31万円」「57万円」.
Both: 「43万円」「給与所得者等の数から1…10万円」.
Only head/insured/continuous former members are in the supplied statutory census.
Dedicated lowincome records include Supplement3 and19-2 income adjustments. -/
def nhiShinjukuReliefBand (yr : Nat) (p : Json) : Nat :=
  let people := JpGlobal.Cover.jArr p "members"
  let income := sumI people fun m => TaxKernel.K.«incomeForLowIncomeAssessment».int m * 10 -
    nhiShinjukuSalaryReductionTenths p m
  let count := ((people.filter (fun m => TaxKernel.K.«insured».bool m || TaxKernel.K.«continuousFormerMember».bool m)).length : Int)
  let earners := ((people.filter (boolField · "qualifyingSalaryOrPensionIncome")).length : Int)
  let first := 430000 + pos (earners - 1) * 100000
  if income ≤ first * 10 then 1
  else if income ≤ (first + count * (if yr == 2025 then 305000 else 310000)) * 10 then 2
  else if income ≤ (first + count * (if yr == 2025 then 560000 else 570000)) * 10 then 3
  else 0

/-- (所得割bp, 均等割yen, household capyen); ordinance15-4/15-8/15-12/15-16/16-4/16-5/16-9/16-10. -/
def nhiShinjukuRates (yr : Nat) : List (Int × Int × Int) :=
  if yr == 2025 then
    -- FY2025医療「7.71」「4万7,300円」「66万円」.
    [(771, 47300, 660000),
     -- FY2025後期支援「2.69」「1万6,800円」「26万円」.
     (269, 16800, 260000),
     -- FY2025介護「2.25」「1万6,600円」「17万円」; no child component.
     (225, 16600, 170000)]
  else
    -- FY2026医療「7.51」「4万7,600円」「67万円」.
    [(751, 47600, 670000),
     -- FY2026後期支援「2.80」「1万7,600円」「26万円」.
     (280, 17600, 260000),
     -- FY2026介護「2.43」「1万7,800円」「17万円」.
     (243, 17800, 170000),
     -- FY2026子ども支援「0.27」「1,800円」「3万円」; adult addition below.
     (27, 1800, 30000)]

/-- Published「7割」「5割」「2割」relief, matching both-year ordinance19-2 exact fee reductions. -/
def nhiShinjukuReducedFee (fee : Int) (band : Nat) : Int :=
  if band == 1 then fee * 3 / 10 else if band == 2 then fee / 2
  else if band == 3 then fee * 4 / 5 else fee

private def nhiShinjukuAdultSupportExtra : Int := 73 -- FY2026 新宿区条例16条の9第3号「被保険者1人につき73円」.

def nhiShinjukuMemberFee (yr : Nat) (p : Json) (component : Nat) (m : Json) : Int :=
  let (_, fee, _) := (nhiShinjukuRates yr).getD component (0, 0, 0)
  let band := nhiShinjukuReliefBand yr p
  let category := TaxKernel.K.«fiscalCategory».str m
  if component == 3 then
    if category == "preschool" || category == "under18" then 0 else
    -- FY2026 16-9(3)「73円」; 19-2adult reductions「52円」「37円」「15円」.
    nhiShinjukuReducedFee fee band + nhiShinjukuAdultSupportExtra - (if band == 1 then 52 else if band == 2 then 37 else if band == 3 then 15 else 0)
  else
    let reduced := nhiShinjukuReducedFee fee band
    -- Both-year19-4 preschool: remaining medical/elder fee half, after19-2 relief.
    if component < 2 && category == "preschool" then reduced / 2 else reduced

/-- Ordinance19-5(2)「1円未満の端数…切り上げ」, separately for each listed
income/fee reduction, before household component caps. FY2026 item8 combines
ordinary and adult child-support fees; under18 final perhead fee stays zero. -/
def nhiShinjukuMaternityReduction (yr : Nat) (p : Json) (component : Nat) : Int :=
  let (rate, _, _) := (nhiShinjukuRates yr).getD component (0, 0, 0)
  let records := JpGlobal.Cover.jArr (nhiShinjukuMaternityRaw p) "records"
  sumI records fun r =>
    let m := ((JpGlobal.Cover.jArr p "members").find? fun m =>
      TaxKernel.K.«memberId».str m == TaxKernel.K.«memberId».str r).getD Json.null
    if component == 2 && TaxKernel.K.«fiscalCategory».str m != "care40to64" then 0 else
    let months := nhiShinjukuMaternityMonths yr r
    let incomeReduction := (nhiShinjukuBaseTenths p m * rate * months + 1199999) / 1200000
    let feeReduction := (nhiShinjukuMemberFee yr p component m * months + 11) / 12
    (incomeReduction + feeReduction) * 100000

def nhiShinjukuComponentNumerator (yr : Nat) (p : Json) (component : Nat) : Int :=
  let (rate, _, cap) := (nhiShinjukuRates yr).getD component (0, 0, 0)
  let people := (JpGlobal.Cover.jArr p "members").filter fun m =>
    TaxKernel.K.«insured».bool m && (component != 2 || TaxKernel.K.«fiscalCategory».str m == "care40to64")
  let fees := sumI people (nhiShinjukuMemberFee yr p component)
  let income := sumI people (nhiShinjukuBaseTenths p)
  let reduction := if nhiShinjukuMaternityValid p then nhiShinjukuMaternityReduction yr p component else 0
  -- Reduce uncapped household assessment; an already-capped household can stay capped.
  min (cap * 100000) (pos (fees * 100000 + income * rate - reduction))

def nhiShinjukuDue (yr : Nat) (p : Json) : Int :=
  let numerators := (List.range (if yr == 2025 then 3 else 4)).map (nhiShinjukuComponentNumerator yr p)
  -- 国等の債権債務等…法1/2:「確定金額に一円未満…切り捨て」; premium, not NHI tax.
  (numerators.foldl (· + ·) 0) / 100000

def nhiShinjukuCharge (yr : Nat) (g : CanonGlobal) : Charge :=
  flatCharge .sscSelf s!"国民健康保険料 (新宿区・令和{yr - 2018}年度・世帯)"
    (nhiShinjukuDue yr (nhiShinjukuRaw g)) (level := .local)
    (statute := if nhiShinjukuUnemploymentValid (nhiShinjukuRaw g) then
      "新宿区国民健康保険条例14-19-5/24-5/24-6・付則3; 国民健康保険法76/81/110-2; 同施行令29-7/29-7-2; 雇用保険法4(2)/13(3)/14(2)(1)/23(2); 所得税法28; 地方税法314-2(2); 国等の債権債務等の金額の端数計算法1/2 (full fiscalyear with final separation and salary records; maternity when stated)"
    else if nhiShinjukuMaternityValid (nhiShinjukuRaw g) then
      "新宿区国民健康保険条例14-19-5/24-6・付則3; 国民健康保険法76/81/110-2; 同施行令29-7(2025:5(8)/(9),2026:6(8)/(9)); 同施行規則(2025:32-10-2,2026:32-10-3); 地方税法314-2(2); 国等の債権債務等の金額の端数計算法1/2 (annual fiscal assessment with final maternity records)"
    else "新宿区国民健康保険条例14-19-4・付則3; 国民健康保険法76/81; 地方税法314-2(2); 国等の債権債務等の金額の端数計算法1/2 (full fiscalyear ordinary assessment)")

private def missingMunicipalAssessment (g : CanonGlobal) : Bool :=
  let legacy := TaxKernel.K.«nationalInsurance».bool (hhRaw g)
  !g.companyOnly && (adults g).zipIdx.any fun (adult, index) =>
    let missingRate := !(adult.getObjValAs? Int "nhiIncomeRateBp").isOk
    let retired := TaxKernel.K.«wages».int adult == 0 &&
      !((adult.getObjValAs? Nat "age").toOption.any (· ≥ 75)) && -- 国民健康保険法5・6・76・81: unknown age is not proof of exclusion.
      ["pension", "retirementAllowance", "retirementLumpSum", "terminationPayment"].any (fun key => intField adult key > 0)
    (legacy && missingRate && !insuredEmployee adult g.year && !dependentSpouse g index adult) ||
      (retired && (!legacy || missingRate))

private def nhiShinjukuSingleAdultSchedule (yr : Nat) (g : CanonGlobal) : List String :=
  -- 東京都新宿区条例15条の4(2), 15条の12(2), FY2026 16条の9(2),(3); schedule only, not an assessment.
  let household := hhRaw g
  let profile := nhiShinjukuRaw g
  let place := fun (record : Json) => TaxKernel.K.«prefecture».str record == "東京都" && TaxKernel.K.«municipality».str record == "新宿区"
  let localityMatches := ["prefecture", "municipality"].all fun key =>
    !(household.getObjVal? key).isOk || strField household key == strField profile key
  let eligibleProfile := if (household.getObjVal? TaxKernel.K.«nhiShinjukuAssessment».name).isOk then
    let members := JpGlobal.Cover.jArr profile "members"
    let member := members.headD Json.null
    localityMatches && place profile && TaxKernel.K.«fiscalYear».int profile == (yr : Int) && TaxKernel.K.«levyType».str profile == "premium" &&
      members.length == 1 && TaxKernel.K.«insured».bool member && !TaxKernel.K.«continuousFormerMember».bool member && TaxKernel.K.«fiscalCategory».str member == "adultUnder40"
    else place household
  let adult := (adults g).headD Json.null
  let age := TaxKernel.K.«age».int adult
  if g.companyOnly || g.year != yr || !(yr == 2025 || yr == 2026) || !eligibleProfile || (adults g).length != 1 ||
      TaxKernel.K.«married».bool household || !(TaxKernel.K.«children».arr household).isEmpty || age < 18 || age >= 40 || TaxKernel.K.«wages».int adult != 0 then [] else
  let fee := fun (component : Nat) => ((nhiShinjukuRates yr).getD component (0, 0, 0)).2.1
  let total := fee 0 + fee 1 + (if yr == 2026 then fee 3 + nhiShinjukuAdultSupportExtra else 0)
  [s!"Tokyo, Shinjuku ward FY{yr}: for one insured adult in the adult under-40 category throughout the fiscal year, the unreduced per-person component is JPY {total}, before the prior-income component and reliefs. This is a rate, not an amount due or a calendar-year payment; the membership period and prior-year household income are needed to assess the premium."]

def nhiShinjukuDiagnostics (yr : Nat) (g : CanonGlobal) : List String :=
  if !nhiShinjukuPresent g then
    -- 国民健康保険法5,6,76(1),81: omitted municipal facts do not establish a zero premium or a payroll liability.
    (if missingMunicipalAssessment g then
      ["Municipal National Health Insurance unassessed: current retirement receipts or the nationalInsurance flag do not establish municipal coverage or a zero premium. Supply age, membership and exclusions, municipality and premium-versus-tax choice, fiscal membership period, household and prior-year assessment/relief records. A complete Shinjuku premium is a household assessment (OECD 2300), not employee payroll (2100)."]
    else []) ++ nhiShinjukuSingleAdultSchedule yr g
  else
  if nhiShinjukuUnemploymentPresent (nhiShinjukuRaw g) then
    if nhiShinjukuFacts yr g then
      ["Shinjuku national health insurance uses confirmed statutory separation and unadjusted prior-year salary records. Salary income is 30 percent during a whole active fiscal year; inactive years retain ordinary premiums. Stated maternity periods are included. Other income, the original aggregate-income allowance selector and original earner census remain unchanged. Salary adjustments, loss interactions, partial-year qualification and calendar payment deductions require separate treatment."]
    else ["Shinjuku national health insurance with separation records requires ordinary benefit entitlement, statutory reason and age qualification at separation, effective municipal notice and evidence, timely assessment, final unadjusted prior-year salary and additive income records, and a whole active or inactive fiscal year. Incomplete records or conflicting relief flags do not compute the annual premium."]
  else if nhiShinjukuFacts yr g && nhiShinjukuMaternityValid (nhiShinjukuRaw g) then
    ["Shinjuku national health insurance includes the stated final maternity periods in the full fiscal-year assessment. Qualification, evidence, effective notice or municipal confirmation, timely assessment changes and one annual period per insured must be confirmed. Calendar payments and deductible payments require separate records."]
  else if nhiShinjukuMaternityPresent (nhiShinjukuRaw g) then
    ["Shinjuku national health insurance with maternity relief requires complete full-year statutory records, qualifying birth and evidence, an effective expected or actual date basis, timely notice or municipal confirmation, and one annual period per insured. Conflicting ordinary-relief flags or incomplete maternity records do not compute an annual premium."]
  else if nhiShinjukuFacts yr g then
    ["Shinjuku national health insurance is assessed for the full stated fiscal year from complete statutory census, income and stable category records. Calendar payments and deductible payments require separate records."]
  else
    ["Shinjuku national health insurance requires complete full-year membership, prior-year statutory income, household census and unchanged category records for the stated municipality and fiscal year, with other premium reliefs absent. The annual assessment is not computed from an incomplete profile."] ++ nhiShinjukuSingleAdultSchedule yr g


def legacyNiCharges (yr : Nat) (g : CanonGlobal) (assessmentRequested : Bool) : List Charge :=
  if !(TaxKernel.K.«nationalInsurance».bool (hhRaw g)) then [] else
  (adults g).zipIdx.flatMap fun (a, i) =>
    if insuredEmployee a yr || dependentSpouse g i a then [] else
    let age := TaxKernel.K.«age».int a 40
    -- the months not insured as an employee (12, or 9 when October-December 2026 is covered)
    let np := if 20 ≤ age && age ≤ 59 then npPremium yr * ((12 - coverMonthsOf yr a : Nat) : Int) / 12 else 0
    [flatCharge .sscSelf s!"国民年金保険料 (adult {i + 1})" np (statute := "国民年金法 7条 1項 1号, 87条 (FY premium by month)") (level := .social)] ++
    (if assessmentRequested then [] else
     match (a.getObjValAs? Int "nhiIncomeRateBp").toOption with
     | none => []
     | some rate =>
       -- 令 29条の7 (text in force 1 July 2026): 基礎賦課額 67万, 後期高齢者支援金等賦課額 26万, 介護納付金賦課額 17万,
       -- 子ども・子育て支援納付金賦課額 3万: 113万 in all from FY2026 (109万 before)
       let nhi := min (if yr ≥ 2026 then 1130000 else 1090000) (mulBp (pos (nhiIncomeOf yr a - 430000)) rate + pos (TaxKernel.K.«nhiPerCapita».int a))
       [flatCharge .sscSelf s!"国民健康保険 (adult {i + 1})" nhi (level := .local) (statute := "国民健康保険法 76条; 地方税法 703条の4 (municipal rate input); 令 29条の7 (賦課限度額: 109万, 113万 from FY2026)")])

def niCharges (yr : Nat) (g : CanonGlobal) : List Charge :=
  -- 国民健康保険法76(1),81: a requested municipal household assessment cannot be replaced by a per-adult estimate.
  legacyNiCharges yr g (nhiShinjukuPresent g) ++ (if nhiShinjukuFacts yr g then [nhiShinjukuCharge yr g] else [])

/-! ## Income-tax family -/

/-- the 70 % test applies to transfers from 1 July 2021 (line key `lawDate`: before, the surrender value) -/
def policyBenefit (ld : String) (j : Json) : Int :=
  let av := pos (TaxKernel.K.«assetValue».int j)
  -- the record's `amount` (the value transferred) stands for the surrender value when that is not given
  let sv := pos (TaxKernel.K.«surrenderValue».int j (TaxKernel.K.«amount».int j))
  let v := if ld ≥ "2021-07-01" && sv * 10 < av * 7 then av else sv
  pos (v - TaxKernel.K.«paid».int j)

def usedLife (j : Json) : Int :=
  let l := max 2 (TaxKernel.K.«lifeYears».int j 22)
  let e := pos (TaxKernel.K.«elapsedYears».int j)
  if !(TaxKernel.K.«used».bool j) then l else max 2 (if e ≥ l then l * 20 / 100 else l - e + e * 20 / 100)

def bldgDep (j : Json) : Int := pos (TaxKernel.K.«cost».int j) / usedLife j

/-- rental income change of one building record: rent less depreciation, the foreign used-building loss disregarded -/
def bldgNet (j : Json) : Int :=
  let r := pos (TaxKernel.K.«rent».int j)
  let n := r - bldgDep j
  if TaxKernel.K.«foreign».bool j && TaxKernel.K.«used».bool j then max 0 n else n

def anyPit (g : CanonGlobal) : Bool :=
  !(incomesOf g "insurancePolicyTransfer").isEmpty || !(incomesOf g "rentalBuilding").isEmpty

def adjustedHousehold (g : CanonGlobal) : Json :=
  let h1 := (incomesOf g "insurancePolicyTransfer").foldl (fun h j => bumpAdult h (TaxKernel.K.«person».nat j) "wages" (policyBenefit (lawDate g) j)) (hhRaw g)
  bumpTop h1 "rentalIncome" (sumI (incomesOf g "rentalBuilding") bldgNet)

def pitFamily (yr : Nat) (pit : List String → Json → Json) : Family :=
  { name := "optional statutory inputs (JP, individuals)", covers := [],
    run := fun args g _ =>
      if g.companyOnly then [] else
      let h := hhRaw g
      let adj := if anyPit g then [flatCharge .pit "所得税・住民税: optional inputs (給与 benefit, 不動産所得)" (pitTax pit args (adjustedHousehold g) - pitTax pit args h)
          (statute := "所得税基本通達 36-37; 耐用年数省令 3条 1項 2号; 租税特別措置法 41条の4の3; rates: 1.x model")] else []
      let retirees := (adults g).zipIdx.filter (fun (a, _) => TaxKernel.K.«retirementAllowance».hasEntry a)
      let finalOnly := !retirees.isEmpty && (yr == 2025 || yr == 2026) && !args.contains "--oecd" && retirementOnlyReturn g
      let ret := retirees.map fun (a, i) =>
        if finalOnly then retirementFinalCharge yr a i else flatCharge .pit s!"退職所得 (adult {i + 1})" (retireTax a) (base := retireTaxable a)
          (statute := "所得税法 30条, 89条; 復興財源確保法 13条 (2.1 %); 地方税法 50条の4, 328条の3 (10 %)")
      let hl := (adults g).zipIdx.filter (fun (a, _) => TaxKernel.K.«mortgageBalance».hasEntry a) |>.map fun (a, i) =>
        let cr := loanCredit yr a
        let pj := pit args (if anyPit g then adjustedHousehold g else h)
        let it := pos (TaxKernel.K.«incomeTax».int pj)
        let fromIt := min cr (it * 1000 / 1021)
        let fromRes := min (cr - fromIt) 97500
        flatCharge .pit s!"住宅借入金等特別控除 (adult {i + 1})" (-(fromIt * 1021 / 1000 + fromRes))
          (statute := "租税特別措置法 41条, 41条の2の2; 地方税法 附則 5条の4の2 (97,500円)")
      adj ++ ret ++ hl ++ niCharges yr g }

/-! ## Inheritance and gift tax -/

def inhTable (x : Int) : Int :=
  if x ≤ 0 then 0 else if x ≤ 10000000 then x / 10 else if x ≤ 30000000 then x * 15 / 100 - 500000
  else if x ≤ 50000000 then x * 20 / 100 - 2000000 else if x ≤ 100000000 then x * 30 / 100 - 7000000
  else if x ≤ 200000000 then x * 40 / 100 - 17000000 else if x ≤ 300000000 then x * 45 / 100 - 27000000
  else if x ≤ 600000000 then x * 50 / 100 - 42000000 else x * 55 / 100 - 72000000

def legacyStatValue (j : Json) (t : Transfer) : Int :=
  let base := if t.assessed ≥ 0 then t.assessed else t.value
  let b1 := if TaxKernel.K.«condominium».bool j && TaxKernel.K.«marketValue».hasEntry j then max base (TaxKernel.K.«marketValue».int j * 60 / 100) else base
  let lv := pos (TaxKernel.K.«homeLandValue».int j)
  let m2 := max 1 (TaxKernel.K.«homeLandM2».int j 330)
  let (lim, rate) := match TaxKernel.K.«landUse».str j "residence" with
    | "business" => ((400 : Int), (8000 : Int)) | "rental" => (200, 5000) | _ => (330, 8000)
  let red := if lv == 0 then 0 else mulBp (lv * min m2 lim / m2) rate
  pos (b1 - red)

def statValue (j : Json) (t : Transfer) : Int :=
  match ResidentialUnitValuation.total? j with
  | some v => v
  | none => legacyStatValue j t


def heirsCounted (j : Json) : Int :=
  let n := max 0 (TaxKernel.K.«statutoryHeirs».int j 1)
  let ad := pos (TaxKernel.K.«adoptedChildren».int j)
  n + min ad (if TaxKernel.K.«naturalChildren».int j 1 > 0 then 1 else 2)

def outsideScope (j : Json) : Bool :=
  TaxKernel.K.«foreignAsset».bool j &&
    (TaxKernel.K.«heirYearsNonResident».int j (TaxKernel.K.«recipientYearsAbroad».int j 0) > 10 || !(TaxKernel.K.«recipientNational».bool j true))
      && TaxKernel.K.«donorYearsNonResident».int j (TaxKernel.K.«donorYearsAbroad».int j 0) > 10

def inhTax (j : Json) (t : Transfer) : Int :=
  if outsideScope j then 0 else
  let n := heirsCounted j
  let mine := statValue j t
  let est := max mine (TaxKernel.K.«estateValue».int j mine)
  let ins := min (pos (TaxKernel.K.«lifeInsurance».int j)) (5000000 * n)
  let estTaxable := pos (est - ins - (30000000 + 6000000 * n))
  let sp := TaxKernel.K.«spouseHeir».bool j
  let others := if sp then n - 1 else n
  let shareOther := if others ≤ 0 then 0 else (if sp then estTaxable / 2 else estTaxable) / others
  -- 相続税法 15条, 16条: with no statutory heir the basic exemption is 3,000万 and the total tax is the table applied
  -- to the whole taxable amount (one share)
  let total := if n ≤ 0 then inhTable (down estTaxable 1000) else
    (if sp then inhTable (down (estTaxable / 2) 1000) else 0) + others * inhTable (down shareOther 1000)
  let myAcq := pos (mine - (if est == 0 then 0 else ins * mine / est))
  let estNet := pos (est - ins)
  let my := if estNet == 0 then 0 else total * myAcq / estNet
  let my2 := if [Relation.spouse, .child, .parent].contains t.relation then my else my * 12 / 10
  let spouseCredit := if t.relation == .spouse && estNet > 0 then
      min my2 (total * min myAcq (max 160000000 (estNet / 2)) / estNet) else 0
  down (pos (my2 - spouseCredit)) 100

/-- Initial monetary acquisition under SpecialMeasuresAct70-2-2/70-2-3, on2025/2026.
Eligibility facts are explicit; a generic education/wedding selector is not a valid claim.
Act70-2-3(1),(3)-(8), Order40-4-4(1)-(5),(8)-(12), Rules23-5-4(1),(3)-(6);
original sources, quotations, versions and flags: owners/JP/LAW_MANAGED_GIFT.md. -/
def managedGiftFlags : List String :=
  ["managedGiftInitialReceiptFactsComplete", "managedGiftJapaneseGiftTaxScopeConfirmed",
   "managedGiftNoOtherTaxBaseGiftsConfirmed", "managedGiftCalendarTaxAndNoOtherReliefsConfirmed",
   "managedGiftRecipientJanuary1AgeConfirmed", "managedGiftReceiptValuationConfirmed"]

def managedGiftQualificationFlags : List String :=
  ["managedGiftLinealDonorConfirmed", "managedGiftContractAndInstitutionConfirmed",
   "managedGiftTimelyDeclarationAndDocumentsConfirmed"]

def managedGiftDate (year : Nat) (j : Json) : Bool :=
  let d := TaxKernel.K.«date».str j
  let xs := d.splitOn "-"
  let ys := (xs[0]?).getD ""
  let ms := (xs[1]?).getD ""
  let ds := (xs[2]?).getD ""
  let y := ys.toNat?.getD 0
  let m := ms.toNat?.getD 0
  let day := ds.toNat?.getD 0
  let days := if m == 2 then (if y % 4 == 0 && (y % 100 != 0 || y % 400 == 0) then 29 else 28)
    else if [4,6,9,11].contains m then 30 else 31
  xs.length == 3 && ys.length == 4 && ms.length == 2 && ds.length == 2 &&
    y == year && decide (1 <= m && m <= 12 && 1 <= day && day <= days)

/-- Complete statutory final records for education-fund termination, both year keys.
Act70-2-2(17)/(18),Order40-4-3(26),2023Act3Suppl51(2)/Order145Suppl14,
oldAct70-2-2(15)/(16)/Order40-4-3(26)(4); source ledger LAW_EDUCATION_LIFECYCLE.md.
Earlier inheritance assessment and raw expense eligibility are separate inputs/rules. -/
def educationLifePresent (j : Json) : Bool :=
  let p := (j.getObjVal? TaxKernel.K.«educationFundLifecycle».name).toOption.getD Json.null
  ![Json.null, Json.mkObj [], toJson ([] : List Json), toJson false,
    toJson (0 : Int), toJson ""].contains p

def educationLifeRaw (j : Json) : Json :=
  (j.getObjVal? TaxKernel.K.«educationFundLifecycle».name).toOption.getD Json.null

def educationLifeFlags : List String :=
  ["educationFundTerminationFactsComplete", "educationFundApprovedContractAndExemptFundingConfirmed",
   "educationFundFinalInstitutionRecordsConfirmed", "educationFundPriorInheritanceRecordsConfirmed",
   "educationFundGiftTaxScopeAndDonorFactsConfirmed", "educationFundCalendarTaxAndNoOtherReliefsConfirmed",
   "educationFundAnnualGiftAndJanuary1AgeFactsConfirmed", "educationFundSpecialRateClaimsConfirmed"]

def educationLifeNonnegative (j : Json) (k : String) : Bool :=
  match j.getObjValAs? Int k with | .ok x => decide (0 <= x) | _ => false

def educationLifeArray (j : Json) (k : String) : Bool :=
  match j.getObjVal? k with | .ok (.arr xs) => !xs.isEmpty | _ => false

def educationLifeFunding (f : Json) : Int :=
  sumI (jArr f "donors") fun d => sumI (jArr d "fundings") fun x => TaxKernel.K.«exemptAmount».int x

def educationLifeInherited (f : Json) : Int :=
  sumI (jArr f "donors") fun d => TaxKernel.K.«priorInheritedManagementAmount».int d

def educationLifeBalance (f : Json) : Int :=
  if TaxKernel.K.«recipientDeceased».bool f then 0 else
  pos (educationLifeFunding f - TaxKernel.K.«schoolExpenditure».int f -
    min 5000000 (TaxKernel.K.«otherExpenditure».int f) - educationLifeInherited f)

def educationLifeWeights (f : Json) (janAge : Int) : Int × Int :=
  (jArr f "donors").foldl (fun acc d =>
    let oldSpecial := 18 <= janAge &&
      (!TaxKernel.K.«donorAliveAtTermination».bool d || TaxKernel.K.«linealAtTermination».bool d)
    let amount := sumI (jArr d "fundings") fun x =>
      TaxKernel.K.«exemptAmount».int x - TaxKernel.K.«priorInheritanceBasisExcludedAmount».int x
    let general := sumI (jArr d "fundings") fun x =>
      if "2023-04-01" <= TaxKernel.K.«date».str x || !oldSpecial then
        TaxKernel.K.«exemptAmount».int x - TaxKernel.K.«priorInheritanceBasisExcludedAmount».int x else 0
    (acc.1 + general, acc.2 + amount)) (0, 0)

def educationLifeFraction (n d : Int) : Int × Int :=
  let k := max 1 (Int.ofNat (Nat.gcd n.natAbs d.natAbs))
  (n / k, d / k)

def educationLifeGeneral (p : Json) (janAge : Int) : Int × Int :=
  (jArr p "funds").foldl (fun acc f =>
    let r := educationLifeBalance f
    let w := educationLifeWeights f janAge
    if r == 0 || w.2 == 0 then acc else
    educationLifeFraction (acc.1 * w.2 + r * w.1 * acc.2) (acc.2 * w.2))
    (TaxKernel.K.«otherAnnualGeneralGifts».int p, 1)

def educationLifeAnnualValue (p : Json) : Int :=
  sumI (jArr p "funds") educationLifeBalance +
    TaxKernel.K.«otherAnnualGeneralGifts».int p + TaxKernel.K.«otherAnnualSpecialGifts».int p

def educationLifeFacts (g : CanonGlobal) (j : Json) (t : Transfer) : Bool :=
  let p := educationLifeRaw j
  if !(g.year == 2025 || g.year == 2026) || g.entity != .household ||
    t.kind != .gift || t.person != 0 || !TaxKernel.K.«educationTrust».bool j || TaxKernel.K.«weddingTrust».bool j ||
    TaxKernel.K.«foreignAsset».bool j || TaxKernel.K.«managedGiftInitialReceiptFactsComplete».bool j ||
    !t.prior.isEmpty || t.homeValue != 0 || t.businessValue != 0 ||
    (g.transfers.filter (fun x => x.kind == .gift)).length != 1 || !managedGiftDate g.year j ||
    ![Json.null, Json.mkObj [], toJson ([] : List Json), toJson false, toJson (0 : Int), toJson ""].contains
      ((j.getObjVal? TaxKernel.K.«weddingFundLifecycle».name).toOption.getD Json.null) ||
    !educationLifePresent j || !educationLifeFlags.all (boolField p) ||
    !educationLifeArray p "funds" ||
    !["otherAnnualGeneralGifts", "otherAnnualSpecialGifts", "otherLifetimeExemptAmount"].all (educationLifeNonnegative p) ||
    !educationLifeNonnegative j "recipientAge" then false else
  let janAge := TaxKernel.K.«recipientAge».int j
  let fs := jArr p "funds"
  let valid := fs.all fun f =>
    (f.getObjValAs? Bool "recipientDeceased").isOk &&
    ["schoolExpenditure", "otherExpenditure"].all (educationLifeNonnegative f) &&
    managedGiftDate g.year f && TaxKernel.K.«date».str f <= TaxKernel.K.«date».str j &&
    educationLifeArray f "donors" &&
    (jArr f "donors").all (fun d =>
      (d.getObjValAs? Bool "donorAliveAtTermination").isOk &&
      (d.getObjValAs? Bool "linealAtTermination").isOk &&
      educationLifeNonnegative d "priorInheritedManagementAmount" &&
      educationLifeArray d "fundings" &&
      (jArr d "fundings").all (fun x =>
        ["exemptAmount", "priorInheritanceBasisExcludedAmount"].all (educationLifeNonnegative x) &&
        TaxKernel.K.«priorInheritanceBasisExcludedAmount».int x <= TaxKernel.K.«exemptAmount».int x &&
        (if TaxKernel.K.«donorAliveAtTermination».bool d then TaxKernel.K.«priorInheritanceBasisExcludedAmount».int x == 0 else true) &&
        managedGiftDate ((((TaxKernel.K.«date».str x).splitOn "-")[0]?.getD "").toNat?.getD 0) x &&
        "2013-04-01" <= TaxKernel.K.«date».str x && TaxKernel.K.«date».str x <= "2026-03-31" &&
        TaxKernel.K.«date».str x <= TaxKernel.K.«date».str f) &&
      TaxKernel.K.«priorInheritedManagementAmount».int d <=
        sumI (jArr d "fundings") (fun x => TaxKernel.K.«priorInheritanceBasisExcludedAmount».int x)) &&
    (educationLifeBalance f == 0 || (educationLifeWeights f janAge).2 > 0)
  valid && sumI fs educationLifeFunding + TaxKernel.K.«otherLifetimeExemptAmount».int p <= 15000000 &&
    (janAge >= 18 || TaxKernel.K.«otherAnnualSpecialGifts».int p == 0) &&
    t.value == educationLifeAnnualValue p && (t.assessed < 0 || t.assessed == t.value)

def educationLifeCharge (g : CanonGlobal) (j : Json) (t : Transfer) : Charge :=
  let p := educationLifeRaw j
  let total := educationLifeAnnualValue p
  let general := educationLifeGeneral p t.recipientAge
  let base := down (pos (total - 1100000)) 1000
  let generalTicks := (JpGlobal.Transfers.gift.classFor t).ticks base
  let specialTicks := (JpGlobal.Transfers.giftSp.classFor t).ticks base
  let tax := if total == 0 then 0 else
    (generalTicks * general.1 + specialTicks * (total * general.2 - general.1)) /
      (BP * total * general.2 * 100) * 100
  charge .estate "贈与税 (教育資金契約終了・暦年合算)" t.value (fun _ => base) (fun _ => tax)
    (event := s!"gift annual{g.year}, education fund termination")
    (statute := s!"租税特別措置法70-2-2(17)/(18),70-2-4,70-2-5;施行令40-4-3(26);令5法3附則51(2),令5令145附則14(1)/(5);旧70-2-2(15)/(16),旧40-4-3(26)(4);国税通則法118/119;{g.year}general={general.1}/{general.2};special={total * general.2 - general.1}/{general.2};final statutory records and annual facts supplied")

def educationLifeDiagnostics (g : CanonGlobal) : List String :=
  if !(jArr g.raw "transfers").any educationLifePresent then [] else
    ["Education-fund termination uses complete final statutory funding, expenditure, prior-inheritance and donor/cohort records, valid termination dates, recipient status and complete annual gift facts. Missing or contradictory records leave this stage uncomputed with a conditional ordinary assessment. Earlier donor-death inheritance assessment, raw receipt/category eligibility, settlement elections and decedent-estate tax require separate facts and rules."]

/-- Wedding/childcare final statutory records, both year keys.
Act70-2-3(12)-(15),Order40-4-4(25),2023Act3Suppl51(3)/Order145Suppl14(6),
legacyAct70-2-3(14)/Order40-4-4(25); source ledger LAW_WEDDING_LIFECYCLE.md. -/
def weddingLifeRaw (j : Json) : Json :=
  (j.getObjVal? TaxKernel.K.«weddingFundLifecycle».name).toOption.getD Json.null

def weddingLifePresent (j : Json) : Bool :=
  ![Json.null, Json.mkObj [], toJson ([] : List Json), toJson false,
    toJson (0 : Int), toJson ""].contains (weddingLifeRaw j)

def weddingLifeFlags : List String :=
  ["weddingFundTerminationFactsComplete", "weddingFundApprovedContractAndExemptFundingConfirmed",
   "weddingFundFinalInstitutionRecordsConfirmed", "weddingFundPriorInheritanceRecordsConfirmed",
   "weddingFundGiftTaxScopeAndDonorFactsConfirmed", "weddingFundCalendarTaxAndNoOtherReliefsConfirmed",
   "weddingFundAnnualGiftAndJanuary1AgeFactsConfirmed", "weddingFundSpecialRateClaimsConfirmed"]

def weddingLifeBalance (f : Json) : Int :=
  if TaxKernel.K.«recipientDeceased».bool f then 0 else
  pos (educationLifeFunding f - TaxKernel.K.«childcareExpenditure».int f -
    min 3000000 (TaxKernel.K.«marriageExpenditure».int f) - educationLifeInherited f)

def weddingLifeWeights (f : Json) (janAge : Int) : Int × Int :=
  (jArr f "donors").foldl (fun acc d =>
    if !TaxKernel.K.«donorAliveAtTermination».bool d then acc else
    let oldSpecial := 18 <= janAge && TaxKernel.K.«linealAtTermination».bool d
    let amount := sumI (jArr d "fundings") fun x => TaxKernel.K.«exemptAmount».int x
    let general := sumI (jArr d "fundings") fun x =>
      if "2023-04-01" <= TaxKernel.K.«date».str x || !oldSpecial then TaxKernel.K.«exemptAmount».int x else 0
    (acc.1 + general, acc.2 + amount)) (0, 0)

def weddingLifeGeneral (p : Json) (janAge : Int) : Int × Int :=
  (jArr p "funds").foldl (fun acc f =>
    let r := weddingLifeBalance f
    let w := weddingLifeWeights f janAge
    if r == 0 || w.2 == 0 then acc else
    educationLifeFraction (acc.1 * w.2 + r * w.1 * acc.2) (acc.2 * w.2))
    (TaxKernel.K.«otherAnnualGeneralGifts».int p, 1)

def weddingLifeAnnualValue (p : Json) : Int :=
  sumI (jArr p "funds") weddingLifeBalance +
    TaxKernel.K.«otherAnnualGeneralGifts».int p + TaxKernel.K.«otherAnnualSpecialGifts».int p

def weddingLifeFacts (g : CanonGlobal) (j : Json) (t : Transfer) : Bool :=
  let p := weddingLifeRaw j
  if !(g.year == 2025 || g.year == 2026) || g.entity != .household ||
    t.kind != .gift || t.person != 0 || !TaxKernel.K.«weddingTrust».bool j || TaxKernel.K.«educationTrust».bool j ||
    educationLifePresent j || TaxKernel.K.«foreignAsset».bool j || TaxKernel.K.«managedGiftInitialReceiptFactsComplete».bool j ||
    !t.prior.isEmpty || t.homeValue != 0 || t.businessValue != 0 ||
    (g.transfers.filter (fun x => x.kind == .gift)).length != 1 || !managedGiftDate g.year j ||
    !weddingLifePresent j || !weddingLifeFlags.all (boolField p) ||
    !educationLifeArray p "funds" ||
    !["otherAnnualGeneralGifts", "otherAnnualSpecialGifts", "otherLifetimeExemptAmount"].all (educationLifeNonnegative p) ||
    !educationLifeNonnegative j "recipientAge" then false else
  let janAge := TaxKernel.K.«recipientAge».int j
  let fs := jArr p "funds"
  let valid := fs.all fun f =>
    (f.getObjValAs? Bool "recipientDeceased").isOk &&
    ["childcareExpenditure", "marriageExpenditure", "terminationAge"].all (educationLifeNonnegative f) &&
    janAge <= TaxKernel.K.«terminationAge».int f && TaxKernel.K.«terminationAge».int f <= janAge + 1 &&
    (match TaxKernel.K.«terminationReason».str f with
     | "age50" => !TaxKernel.K.«recipientDeceased».bool f && TaxKernel.K.«terminationAge».int f == 50
     | "zeroAssetsAgreement" => !TaxKernel.K.«recipientDeceased».bool f && 18 <= TaxKernel.K.«terminationAge».int f && TaxKernel.K.«terminationAge».int f <= 50
     | "recipientDeath" => TaxKernel.K.«recipientDeceased».bool f && 18 <= TaxKernel.K.«terminationAge».int f && TaxKernel.K.«terminationAge».int f <= 50
     | _ => false) &&
    managedGiftDate g.year f && TaxKernel.K.«date».str f <= TaxKernel.K.«date».str j &&
    educationLifeArray f "donors" &&
    (jArr f "donors").all (fun d =>
      (d.getObjValAs? Bool "donorAliveAtTermination").isOk &&
      (d.getObjValAs? Bool "linealAtTermination").isOk &&
      educationLifeNonnegative d "priorInheritedManagementAmount" &&
      (if TaxKernel.K.«donorAliveAtTermination».bool d then TaxKernel.K.«priorInheritedManagementAmount».int d == 0 else true) &&
      educationLifeArray d "fundings" &&
      (jArr d "fundings").all (fun x =>
        educationLifeNonnegative x "exemptAmount" &&
        managedGiftDate ((((TaxKernel.K.«date».str x).splitOn "-")[0]?.getD "").toNat?.getD 0) x &&
        "2015-04-01" <= TaxKernel.K.«date».str x && TaxKernel.K.«date».str x <= "2027-03-31" &&
        TaxKernel.K.«date».str x <= TaxKernel.K.«date».str f) &&
      TaxKernel.K.«priorInheritedManagementAmount».int d <=
        sumI (jArr d "fundings") (fun x => TaxKernel.K.«exemptAmount».int x)) &&
    (weddingLifeBalance f == 0 || (weddingLifeWeights f janAge).2 > 0)
  valid && sumI fs educationLifeFunding + TaxKernel.K.«otherLifetimeExemptAmount».int p <= 10000000 &&
    (janAge >= 18 || TaxKernel.K.«otherAnnualSpecialGifts».int p == 0) &&
    t.value == weddingLifeAnnualValue p && (t.assessed < 0 || t.assessed == t.value)

def weddingLifeCharge (g : CanonGlobal) (j : Json) (t : Transfer) : Charge :=
  let p := weddingLifeRaw j
  let total := weddingLifeAnnualValue p
  let general := weddingLifeGeneral p t.recipientAge
  let base := down (pos (total - 1100000)) 1000
  let generalTicks := (JpGlobal.Transfers.gift.classFor t).ticks base
  let specialTicks := (JpGlobal.Transfers.giftSp.classFor t).ticks base
  let tax := if total == 0 then 0 else
    (generalTicks * general.1 + specialTicks * (total * general.2 - general.1)) /
      (BP * total * general.2 * 100) * 100
  charge .estate "贈与税 (結婚・子育て資金契約終了・暦年合算)" t.value (fun _ => base) (fun _ => tax)
    (event := s!"gift annual{g.year}, wedding and childcare fund termination")
    (statute := s!"租税特別措置法70-2-3(12)-(15),70-2-4,70-2-5;施行令40-4-4(25);令5法3附則51(3),令5令145附則14(6);旧70-2-3(14),旧40-4-4(25);国税通則法118/119;{g.year}general={general.1}/{general.2};special={total * general.2 - general.1}/{general.2};final statutory records and annual facts supplied")

def weddingLifeDiagnostics (g : CanonGlobal) : List String :=
  if !(jArr g.raw "transfers").any weddingLifePresent then [] else
    ["Wedding/childcare-fund termination uses complete final statutory funding, expenditure, prior-inheritance and surviving-donor/cohort records, valid termination reason/date/age and complete annual gift facts. Missing or contradictory records leave this stage uncomputed with a conditional ordinary assessment. Earlier donor-death inheritance assessment, raw receipt/category eligibility, settlement elections, combined education/wedding fund fractions and decedent-estate tax require separate facts and rules."]

def managedGiftFacts (g : CanonGlobal) (j : Json) (t : Transfer) : Bool :=
  if !(g.year == 2025 || g.year == 2026) || g.entity != .household ||
      t.kind != .gift || educationLifePresent j || weddingLifePresent j || TaxKernel.K.«weddingTrust».bool j == TaxKernel.K.«educationTrust».bool j ||
      TaxKernel.K.«foreignAsset».bool j || t.person != 0 || !t.prior.isEmpty ||
      t.homeValue != 0 || t.businessValue != 0 ||
      (g.transfers.filter (fun x => x.kind == .gift)).length != 1 ||
      !managedGiftDate g.year j || !managedGiftFlags.all (boolField j) ||
      !managedGiftQualificationFlags.all (fun k => (j.getObjValAs? Bool k).isOk) then false else
  match j.getObjValAs? Int "managedGiftContractAge",
        j.getObjValAs? Int "managedGiftPriorYearTotalIncome",
        j.getObjValAs? Int "managedGiftPreviouslyExemptAmount",
        j.getObjValAs? Int "managedGiftDeclaredExemptAmount",
        j.getObjValAs? Int "recipientAge" with
  | .ok age, .ok _, .ok used, .ok declared, .ok janAge =>
      decide (0 <= age && 0 <= janAge && 0 <= used && 0 <= declared && declared <= t.value) &&
        (t.assessed < 0 || t.assessed == t.value) &&
        (if TaxKernel.K.«educationTrust».bool j then
          (j.getObjValAs? Bool "managedGiftAdditionalReceiptConfirmed").isOk &&
          (match j.getObjValAs? Int "managedGiftReceiptAge" with
           | .ok receiptAge => decide (0 <= receiptAge)
           | _ => false)
         else true)
  | _, _, _, _, _ => false

/-- Act70-2-2(1),(4),(6): JPY15m less prior amounts, contract age<30;
additional receipt age<30, receipt through2026-03-31. Act70-2-3(1),(6): JPY10m,
18<=contract age<50, receipt through2027-03-31. Both prior-year total income<=JPY10m.
Rules23-5-3(5)(3),(6)(3)/23-5-4(4)(3),(5)(3): actual declared amount.
Qualified contract/documents are input facts; lifecycle treatment is separate. -/
def managedGiftExempt (j : Json) : Int :=
  let age := TaxKernel.K.«managedGiftContractAge».int j
  let income := TaxKernel.K.«managedGiftPriorYearTotalIncome».int j
  let used := TaxKernel.K.«managedGiftPreviouslyExemptAmount».int j
  let declared := TaxKernel.K.«managedGiftDeclaredExemptAmount».int j
  let date := TaxKernel.K.«date».str j
  let education := TaxKernel.K.«educationTrust».bool j
  let cap := if education then 15000000 else 10000000
  let ageOk := if education then
      age < 30 && (!TaxKernel.K.«managedGiftAdditionalReceiptConfirmed».bool j ||
        TaxKernel.K.«managedGiftReceiptAge».int j < 30)
    else 18 <= age && age < 50
  let dateOk := if education then "2013-04-01" <= date && date <= "2026-03-31"
    else "2015-04-01" <= date && date <= "2027-03-31"
  if managedGiftQualificationFlags.all (boolField j) && ageOk &&
      income <= 10000000 && dateOk && declared <= pos (cap - used) then declared else 0

/-- One complete annual tax-base receipt: Act70-2-4 annualJPY1.1m,70-2-5/21-7tables;
GeneralNationalTaxAct118/119: base1000/tax100 truncation. January1age is separate from contractage. -/
def managedGiftCharge (g : CanonGlobal) (j : Json) (t : Transfer) (i : Nat) : Charge :=
  let base := down (pos (t.value - managedGiftExempt j - 1100000)) 1000
  let cls := if TaxKernel.K.«managedGiftLinealDonorConfirmed».bool j && 18 <= t.recipientAge then
    JpGlobal.Transfers.giftSp.classFor t else JpGlobal.Transfers.gift.classFor t
  let due := divR .down (cls.ticks base) (BP * 100) * 100
  let education := TaxKernel.K.«educationTrust».bool j
  let name := if education then "贈与税 (教育資金の取得)" else "贈与税 (結婚・子育て資金の取得)"
  let statute := if education then
    s!"租税特別措置法70-2-2(1),(3)-(8),70-2-4,70-2-5;施行令40-4-3;施行規則23-5-3;相続税法21-7;国税通則法118/119;{g.year}complete monetary receipt, explicit contract/receipt-age/claim/prior-pool facts"
    else s!"租税特別措置法70-2-3(1),(3)-(8),70-2-4,70-2-5;施行令40-4-4;施行規則23-5-4;相続税法21-7;国税通則法118/119;{g.year}complete monetary receipt, explicit contract/claim/prior-pool facts"
  charge .estate name t.value (fun _ => base) (fun _ => due)
    (event := s!"gift annual{g.year}, receipt {i + 1}") (statute := statute)

def giftExempt (j : Json) (t : Transfer) : Int :=
  -- Managed education and wedding receipts use the complete-fact calculation below.
  if outsideScope j then t.value else 0

def inhKeys : List String := ["statutoryHeirs", "homeLandValue", "condominium", "foreignAsset", "lifeInsurance"]
def giftKeys : List String := ["educationTrust", "weddingTrust", "foreignAsset"]

def keyed (j : Json) (t : Transfer) : Bool :=
  (t.kind == .inheritance && (inhKeys.any (has j ·) || (ResidentialUnitValuation.present j "residentialUnitValuation" && (ResidentialUnitValuation.total? j).isSome))) || (t.kind == .gift && giftKeys.any (has j ·))

def wrapTransfers (f : Family) : Family :=
  { f with run := fun a g p =>
      let rs := jArr g.raw "transfers"
      if !(g.transfers.zipIdx.any fun (t, i) => keyed (rs.getD i Json.null) t) then f.run a g p else
      let ts := g.transfers.zipIdx.map fun (t, i) =>
        let j := rs.getD i Json.null
        if educationLifeFacts g j t || weddingLifeFacts g j t || managedGiftFacts g j t then { t with value := 0, assessed := 0 }
        else if !(keyed j t) then t
        else if t.kind == .inheritance then { t with value := 0, assessed := 0 }
        else { t with value := t.value - giftExempt j t, assessed := if t.assessed ≥ 0 then pos (t.assessed - giftExempt j t) else t.assessed }
      let own := g.transfers.zipIdx.filterMap fun (t, i) =>
        let j := rs.getD i Json.null
        if keyed j t && t.kind == .inheritance then
          some (flatCharge .estate s!"相続税 (transfer {i + 1}, statutory-share method)" (inhTax j t) (base := statValue j t)
            (statute := "相続税法 1条の3, 12条 1項 5号, 15条, 16条, 18条, 19条の2; 租税特別措置法 69条の4; 財産評価基本通達 (区分所有補正)" ++ (if ResidentialUnitValuation.present j "residentialUnitValuation" then "; NTA4667; 令5課評2-74 (explicit unit valuation facts)" else "")))
        else none
      let managed := g.transfers.zipIdx.filterMap fun (t, i) =>
        let j := rs.getD i Json.null
        if educationLifeFacts g j t then some (educationLifeCharge g j t)
        else if weddingLifeFacts g j t then some (weddingLifeCharge g j t)
        else if managedGiftFacts g j t then some (managedGiftCharge g j t i) else none
      f.run a { g with transfers := ts } p ++ own ++ managed }

/-! ## Companies -/

def ipDed (c : Json) : Int := mulBp (mulBp (pos (TaxKernel.K.«qualifyingIpIncome».int c)) (min 10000 (TaxKernel.K.«nexusBp».int c 10000))) 3000

def smallDed (c : Json) : Int :=
  let x := min (pos (TaxKernel.K.«smallAssetsCost».int c)) 3000000
  x - x / max 1 (TaxKernel.K.«smallAssetsLifeYears».int c 4)

def insAsset (c : Json) : Int :=
  let pr := pos (TaxKernel.K.«insurancePremium».int c)
  let r := TaxKernel.K.«peakSurrenderBp».int c
  if r ≤ 5000 then 0 else if r ≤ 7000 then pr * 40 / 100 else if r ≤ 8500 then pr * 60 / 100 else mulBp pr (r * 90 / 100)

/-- 法人税法 61条の2 17項 applies from 1 October 2010 (line key `lawDate`: before, the loss was recognised) -/
def buybackAdj (ld : String) (c : Json) : Int :=
  if TaxKernel.K.«whollyOwnedGroup».bool c && ld ≥ "2010-10-01" then 0 else -(pos (TaxKernel.K.«buybackCapitalLoss».int c))

def coKeys : List String :=
  ["qualifyingIpIncome", "smallAssetsCost", "insurancePremium", "buybackCapitalLoss", "buybackDeemedDividend"]

def profitAdj (g : CanonGlobal) : Int :=
  let c := coRaw g
  insAsset c + buybackAdj (lawDate g) c - ipDed c - smallDed c

def wrapCit (f : Family) : Family :=
  { f with run := fun a g p =>
      if g.entity != .company || !(coKeys.any (has (coRaw g) ·)) then f.run a g p else
      f.run a { g with company := { g.company with profit := g.company.profit + profitAdj g } } p }

def simpleRate (t : Int) : Int :=
  match t with | 1 => 9000 | 2 => 8000 | 3 => 7000 | 4 => 6000 | 5 => 5000 | _ => 4000

def vatAdj (g : CanonGlobal) : Int :=
  let c := coRaw g
  let v := JpGlobal.Consumption.vat
  let co := g.company
  let denied := if lawDate g < "2020-10-01" then 0 else sumI ((jArr c "inputs").filter (boolField · "residentialRentalBuilding")) fun j =>
    (v.rateOf (Good.ofString (TaxKernel.K.«good».str j)) * pos (TaxKernel.K.«net».int j)) / 10000
  let simple := if TaxKernel.K.«simplifiedMethod».bool c && TaxKernel.K.«baseSales».int c 0 ≤ 50000000 then
      let out := v.outputTax co.sales
      (out - mulBp out (simpleRate (TaxKernel.K.«businessType».int c 5))) - (out - v.inputTax co.inputs)
    else 0
  denied + simple

def coFamily : Family :=
  { name := "optional statutory inputs (JP, companies)", covers := [],
    run := fun _ g _ =>
      if g.entity != .company then [] else
      let a := vatAdj g
      (if a != 0 then [flatCharge .vat "消費税: 簡易課税 (37条) / 居住用賃貸建物 (30条 10項)" a (statute := "消費税法 30条 10項, 37条; 消費税法施行令 57条")] else []) }

def wrap (f : Family) : Family :=
  if f.id == some JpGlobal.FamilyIds.fam1200CorporateIncomeTaxAndWithholding then wrapCit f
  else if f.id == some JpGlobal.FamilyIds.fam4300 then wrapTransfers f else f

def managedGiftDiagnostics (g : CanonGlobal) : List String :=
  let rs := jArr g.raw "transfers"
  let wedding := if !(rs.any (fun j => TaxKernel.K.«weddingTrust».bool j && !weddingLifePresent j)) then [] else
    ["Managed wedding/childcare gift relief requires explicit initial-receipt facts, contract age, previous-year total income, prior tax-free pool, declared amount, qualified contract/institution and timely documents. January1 age determines the excess-gift table. A generic selector or incomplete profile does not decide relief: the existing ordinary assessment is conditional and relief is not computed. Payouts, donor death, termination balances, other annual tax-base gifts and settlement elections require separate facts."]
  let education := if !(rs.any (fun j => TaxKernel.K.«educationTrust».bool j && !educationLifePresent j)) then [] else
    ["Managed education gift relief requires explicit receipt facts, original contract age, additional-receipt status and receipt age, previous-year total income, prior tax-free pool, declared amount, qualified contract/institution and timely documents. January1 age determines the excess-gift table. A generic selector, ambiguous selectors or incomplete profile does not decide relief: the existing ordinary assessment is conditional and relief is not computed. Payouts, donor death, termination balances, other annual tax-base gifts and settlement elections require separate facts."]
  wedding ++ education

def withCover (m : GlobalModel) (yr : Nat) (pit : List String → Json → Json) : GlobalModel :=
  { m with families := m.families.map wrap ++ [pitFamily yr pit, coFamily], unsupported := fun args g => m.unsupported args g ++ ResidentialUnitValuation.diagnostics g ++ managedGiftDiagnostics g ++ educationLifeDiagnostics g ++ weddingLifeDiagnostics g ++ nhiShinjukuDiagnostics yr g ++ retirementServiceDiagnostics g }

def dated : DatedModel :=
  { base := withCover JpGlobal.model 2025 JpGlobal.pitLine,
    years := [withCover JpGlobal.Y2026.model 2026 JpGlobal.Y2026.pitLine26] }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard modelledYears dated.forYear == [2025, 2026]
#guard retireDeduction 30 == 15000000
#guard retireDeduction 1 == 800000
#guard table89 10000000 == 1764000
#guard inhTable 100000000 == 23000000
#guard heirsCounted (Json.mkObj [("statutoryHeirs", (1 : Nat)), ("adoptedChildren", (3 : Nat))]) == 2
#guard heirsCounted (Json.mkObj [("statutoryHeirs", (1 : Nat)), ("adoptedChildren", (3 : Nat)), ("naturalChildren", (0 : Nat))]) == 3
#guard ipDed (Json.mkObj [("qualifyingIpIncome", (100000000 : Nat)), ("nexusBp", (10000 : Nat))]) == 30000000
#guard simpleRate 5 == 5000

end JpGlobal.Cover


-- B1 helper tests: begin (behavioural tests of the shared helpers in this file; expected values fixed outside the model)
-- provenance: property (independent expected value: 10000 bp = 100 %, so 2,000 bp of 250,000 is 50,000)
example : JpGlobal.Cover.mulBp 250000 2000 = 50000 := by decide
-- provenance: property (independent expected value: 10000 bp = 100 % leaves the amount unchanged)
example : JpGlobal.Cover.mulBp 12345 10000 = 12345 := by decide
-- provenance: property (independent expected value: 1 bp of 10,000 is 1)
example : JpGlobal.Cover.mulBp 10000 1 = 1 := by decide
-- provenance: property (independent expected value: rounding to the nearest unit, 1 x 0.4999 = 0.4999 -> 0 and 1 x 0.5001 = 0.5001 -> 1)
example : JpGlobal.Cover.mulBp 1 4999 = 0 := by decide
example : JpGlobal.Cover.mulBp 1 5001 = 1 := by decide
-- B1 helper tests: end

-- B7 statute tests: begin (yen, FY2027 NHI base on 2026 income; expected values by arithmetic from the anchored 所得税法 第28条 amounts (JpGlobal/Anchors.lean); not the model's output)
/- 所得税法 第28条第3項第1号 and 別表第五 as amended by 令和8年法律第12号 (附則第3条: 令和八年分以後, i.e. 2026 income, read for the FY2027 NHI base): 給与所得控除額 at least 690,000 円, the
   minimum applying to receipts up to 2,025,999 円. The 国民健康保険 income adds business income. Wages 1,000,000: 310,000;
   690,999: 0; wages 691,000 with business income 50,000: 1,000 + 50,000 = 51,000. -/
-- provenance: statute (所得税法 第28条第3項第1号, 別表第五 (令和8年法律第12号), via anchor anchor_JpGlobal_Cover_kyuyoShotokuNhi_2027)
#guard [JpGlobal.Cover.incomeOf 2027 (Lean.Json.mkObj [("wages", (1000000 : Nat))]), JpGlobal.Cover.incomeOf 2027 (Lean.Json.mkObj [("wages", (690999 : Nat))]),
  JpGlobal.Cover.incomeOf 2027 (Lean.Json.mkObj [("wages", (691000 : Nat)), ("selfEmployment", (50000 : Nat))])] == [310000, 0, 51000]
-- B7 statute tests: end
