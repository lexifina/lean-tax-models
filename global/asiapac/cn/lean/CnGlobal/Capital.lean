import CnGlobal.Pit
import CnGlobal.Property
import TaxKernel.Global2.Attributes
import TaxKernel.Keys
import TaxKernel.KeyRead
import CnGlobal.FamilyIds

/-!
# China 2025: individual income tax on investment income and gains, stamp duty on share sales (1100, 4400)
* 个人所得税法 (2018-08-31) art. 3 (3) (`world/B02-g20/cn/law/iit_law_2018.txt`): "利息、股息、红利所得，财产租赁所得，
  财产转让所得和偶然所得，适用比例税率，税率为百分之二十". Deposit interest is exempt from 2008-10-09 (财税〔2008〕132号, B) and
  gains on listed A-shares are not taxed (财税字〔1998〕61号, B): modelled 20 % on dividends (not listed) and on gains from
  unlisted shares and real estate.
* 印花税法 (2021) 税目税率表 证券交易 千分之一 (seller), halved to 0.05 % from 2023-08-28 (财政部 税务总局公告2023年第39号, B).
-/

namespace CnGlobal.Capital
open TaxKernel TaxKernel.Global

/-- L057 (reviewer D5 2026-12-12): the lottery's issuing system (`lotteryType`, "welfare" / "sports"; the reader admits no
other) and draw mode (`lotteryMode`, "computerDraw" / "instantTicket"); were Strings compared in the grouping. -/
inductive LotterySystem where
  | welfare | sports
  deriving Repr, BEq, DecidableEq, Inhabited
inductive LotteryMode where
  | computerDraw | instantTicket
  deriving Repr, BEq, DecidableEq, Inhabited

/-- 公告2024年第12号 I-II: “不超过10000元暂免”; “同一人在同一期同一游戏中…全部奖金”;
“即开型彩票以一张彩票奖金为一次中奖收入”. IITLaw2018 arts2(9),3(3),6(6):
“税率为百分之二十”, “以每次收入额为应纳税所得额”. National, both2025/2026.
Actual ordinary-draw or physical-ticket identity is required; incomplete input sets
remain uncomputed. Sources, original words and conditions: owners/CN/LOTTERY_REVIEW.md. -/
-- L057 (D5): the game, draw issue and ticket are input identifiers (`TaxKernel.Global.RecordId`), compared for equality only.
structure LotteryPart where
  amount : Int
  person : Nat
  system : LotterySystem
  mode : LotteryMode
  game : TaxKernel.Global.RecordId
  issue : TaxKernel.Global.RecordId
  ticket : TaxKernel.Global.RecordId
  first : Nat

def lotteryRecords (g : CanonGlobal) : List (Lean.Json × Nat) :=
  (TaxKernel.K.«incomes».arr g.raw).toList.zipIdx.filter fun (j, _) =>
    TaxKernel.K.«kind».str j == "cnLotteryPrize" &&
      (j.getObjValD TaxKernel.K.«amount».name).getInt?.toOption != some 0

def lotteryPart (g : CanonGlobal) (j : Lean.Json) (k : Nat) : Option LotteryPart := do
  let amount ← (j.getObjValD TaxKernel.K.«amount».name).getInt?.toOption
  if amount <= 0 then none else pure ()
  let person ← match j.getObjVal? TaxKernel.K.«person».name with
    | .error _ => some 0
    | .ok v => v.getInt?.toOption
  if person < 0 || person >= (TaxKernel.K.«adults».arr g.household.raw).size ||
      person >= g.household.adults.length then none else pure ()
  match TaxKernel.K.«foreign».readFlag j with
  | .absent | .flag false => pure ()
  | _ => none
  let system := TaxKernel.K.«lotteryType».str j
  let mode := TaxKernel.K.«lotteryMode».str j
  if !(["welfare", "sports"].contains system) then none else pure ()
  let game := if mode == "computerDraw" then TaxKernel.K.«lotteryGame».str j else ""
  let issue := if mode == "computerDraw" then TaxKernel.K.«lotteryIssue».str j else ""
  let ticket := if mode == "instantTicket" then TaxKernel.K.«lotteryTicket».str j else ""
  let nonblank := fun (s : String) => s.toList.any (fun c => !c.isWhitespace)
  if !((mode == "computerDraw" && nonblank game && nonblank issue) ||
      (mode == "instantTicket" && nonblank ticket)) then none else pure ()
  some { amount, person := person.toNat, system := if system == "welfare" then .welfare else .sports, mode := if mode == "computerDraw" then .computerDraw else .instantTicket, game := ⟨game⟩, issue := ⟨issue⟩, ticket := ⟨ticket⟩, first := k }

def lotteryParts (g : CanonGlobal) : List LotteryPart :=
  (lotteryRecords g).filterMap fun (j, k) => lotteryPart g j k

def lotteryInputReady (g : CanonGlobal) : Bool :=
  g.entity == .household &&
  (lotteryRecords g).all (fun (j, k) => (lotteryPart g j k).isSome) &&
  (lotteryParts g).all (fun a => (lotteryParts g).all (fun b =>
    a.mode != LotteryMode.instantTicket || b.mode != LotteryMode.instantTicket ||
      a.system != b.system || a.ticket != b.ticket || a.person == b.person))

def lotterySameGroup (a b : LotteryPart) : Bool :=
  a.person == b.person && a.system == b.system && a.mode == b.mode &&
    a.game == b.game && a.issue == b.issue && a.ticket == b.ticket

def lotteryGroups (g : CanonGlobal) : List LotteryPart :=
  (lotteryParts g).foldl (fun groups p =>
    if groups.any (lotterySameGroup p) then
      groups.map (fun a => if lotterySameGroup a p then { a with amount := a.amount + p.amount } else a)
    else groups ++ [p]) []

def lotteryCharges (g : CanonGlobal) : List Charge :=
  if !lotteryInputReady g then [] else
  (lotteryGroups g).map fun p =>
    charge .pit "个人所得税 (福利彩票、体育彩票中奖)" p.amount id
      (fun b => if b <= 10000 then 0 else divR .down (20 * b) 100)
      (event := s!"income {p.first + 1}") (level := .central)
      (statute := "个人所得税法2018 arts2(9),3(3),6(6); 财政部等公告2024年第12号 I-II,VI; ordinary computer lottery combines same person's game/draw prizes, instant lottery combines physical-ticket prizes; gross group<=10000 exempt, above10000 full20%, both2025/2026; stakes, charity deductions and withholding credits not computed")

def lotteryWarnings (g : CanonGlobal) : List String :=
  if g.entity != .household || (lotteryRecords g).isEmpty then [] else
  if lotteryInputReady g then
    ["1100 lottery income: complete gross redeemed prize components and actual recipient/game/draw or physical-ticket identities supplied; components combined before the exemption test; special match/video periods, joint ownership, classified-income charity and withholding credits not computed"]
  else
    ["1100 grade C: lottery input set needs positive whole-CNY prize amounts, domestic welfare/sports classification, valid adult recipient indexes and ordinary game/draw or consistent physical-ticket identity; incomplete or unsupported set not computed"]

/-- IITLaw2018 art4(2): “国债和国家发行的金融债券利息” exempt.
2018Reg art9: “中华人民共和国财政部发行的债券”; “经国务院批准发行的金融债券”.
Actual issuer/issue-authority facts, not payer status. Same2025/2026.
Full sources and conditions: owners/CN/BOND_INTEREST_REVIEW.md. -/
def nationalBondClass (it : IncomeItem) : Bool :=
  (TaxKernel.K.«instrument».str it.facts == "bond" && TaxKernel.K.«issuer».str it.facts == "CN_MOF") ||
  (TaxKernel.K.«instrument».str it.facts == "financialBond" && TaxKernel.K.«issueApprovalAuthority».str it.facts == "CN_StateCouncil")

def nationalBondExempt (it : IncomeItem) : Bool :=
  nationalBondClass it && !it.foreign &&
    (match TaxKernel.K.«foreign».readFlag it.facts with
     | .absent | .flag false => true
     | _ => false)

/-- Keep the existing ordinary levy byte-for-byte for receipts outside the specific exemption. -/
def ordinaryInterestCharges (l : IncomeAttrLevy) (g : CanonGlobal) : List Charge :=
  (incomeItems g l.kind).filterMap fun it =>
    if nationalBondExempt it then none else
    match l.status g it with
    | .go a => some (charge l.oecd l.tax a (l.window.share g.year it.date.text)
        (fun x => divR .down (x * l.rateNum) l.rateDen) (event := it.event)
        (level := l.level) (bearer := l.bearer) (statute := l.statute ++ l.window.shareNote g.year it.date.text))
    | _ => none

def nationalBondCharges (g : CanonGlobal) : List Charge :=
  if g.entity != .household then [] else
  (incomeItems g .interest).filterMap fun it =>
    if nationalBondExempt it then
      some (charge .pit "个人所得税 (国债及国家批准金融债券利息)" it.amount (fun _ => 0)
        (fun _ => 0) (event := it.event) (level := .central)
        (statute := "个人所得税法2018 art4(2); 实施条例2018 art9; resident individual's interest on PRC Ministry-of-Finance bond or financial bond issued with State Council approval, exempt2025/2026; issuer/issuance facts supplied, no withholding credit computed"))
    else none

def nationalBondWarnings (g : CanonGlobal) : List String :=
  if g.entity != .household then [] else
  (incomeItems g .interest).filterMap fun it =>
    if !(["bond", "financialBond"].contains (TaxKernel.K.«instrument».str it.facts)) then none else
    if nationalBondExempt it then none else
      some ("1100 grade C: " ++ it.event ++ ": national bond-interest exemption needs actual CN_MOF issuer or financial-bond CN_StateCouncil issuance approval and consistent domestic-source facts; other bond preferences/credits not computed, prior ordinary treatment retained")

/-- National IIT, 2025 and 2026: ordinary domestic company-paid interest.
IIT Law (2018-08-31), arts. 2(6), 3(3): "利息、股息、红利所得" / "税率为百分之二十";
art. 6(6): "以每次收入额为应纳税所得额". Implementing Regulations (2018), art. 3(5):
"从中国境内企业、事业单位、其他组织以及居民个人取得的利息、股息、红利所得".
Held NPC sources, full hashes and condition mapping: owners/CN/FIXES.md.
Payer kind and domestic residence are explicit facts. Unclassified receipts, bank deposits,
government securities, foreign-source receipts and special personal relief are outside this addition. -/
def companyInterest : IncomeAttrLevy :=
  { tax := "个人所得税 (境内公司利息 20 %)", kind := .interest,
    conds := [.payer ["company"], .payerResident true, .foreign false],
    rateNum := 20, entity := some .household,
    statute := "个人所得税法 (2018) arts. 2(6), 3(3), 6(6), 9; 实施条例 (2018) art. 3(5); ordinary domestic company-paid interest, gross receipt at 20% (2025/2026)" }

/-- IITLaw2018 arts2(6)/3(3)/6(6): “税率为百分之二十”, “以每次收入额为应纳税所得额”.
2018Reg art3(5): “从中国境内企业、事业单位、其他组织以及居民个人取得的利息”.
Ordinary direct loans only; art4(2) securities are a distinct class. Both2025/2026.
Primary sources and conditions: owners/CN/INSTITUTIONAL_INTEREST_REVIEW.md. -/
def institutionalInterest : IncomeAttrLevy :=
  { tax := "个人所得税 (境内事业单位等借款利息 20 %)", kind := .interest,
    conds := [.payerResident true, .foreign false],
    rateNum := 20, entity := some .household,
    statute := "个人所得税法2018 arts2(6),3(3),4(2),6(6); 实施条例2018 arts3(5),6(6); ordinary direct loan interest from resident public institution/other organization, gross20%, both2025/2026; securities, deposits, special personal exemptions and withholding credits outside this branch" }

def institutionalLoanStatus (g : CanonGlobal) (it : IncomeItem) : PropStatus :=
  if nationalBondExempt it then .skip else
  if !(["publicInstitution", "otherOrganization"].contains (TaxKernel.K.«payer».str it.facts)) then .skip else
  match institutionalInterest.status g it with
  | .go amount =>
    match TaxKernel.K.«foreign».readFlag it.facts with
    | .flag true => .skip
    | .bad _ => .note "explicit foreign attribute is malformed; domestic source not established"
    | _ =>
      if TaxKernel.K.«instrument».str it.facts == "loan" then .go amount else
        .note "ordinary direct instrument=loan required; securities, deposits and unclassified receipts not computed"
  | s => s

def institutionalLoanCharges (g : CanonGlobal) : List Charge :=
  (incomeItems g .interest).filterMap fun it =>
    match institutionalLoanStatus g it with
    | .go amount => some (charge .pit institutionalInterest.tax amount pos
        (fun b => divR .down (20 * b) 100) (event := it.event) (level := .central)
        (statute := institutionalInterest.statute))
    | _ => none

def institutionalLoanWarnings (g : CanonGlobal) : List String :=
  (incomeItems g .interest).filterMap fun it =>
    match institutionalLoanStatus g it with
    | .note why => some ("1100 grade C: " ++ institutionalInterest.tax ++ ": " ++ it.event ++ ": " ++ why)
    | _ => none

/-- These two legal payer categories are checked by the country selector. They are
outside the shared parser's closed payer-name list, so unrelated company/individual
levies must not report them as unread payer spellings. -/
def nonInstitutionalInterestNotes (l : IncomeAttrLevy) (g : CanonGlobal) : List String :=
  (incomeItems g l.kind).filterMap fun it =>
    if nationalBondExempt it || ["publicInstitution", "otherOrganization"].contains (TaxKernel.K.«payer».str it.facts) then none else
    match l.status g it with
    | .note why => some (l.oecd.code ++ " " ++ l.tax ++ ": " ++ it.event ++ ": not computed: " ++ why)
    | _ => none

/-- IITLaw arts2(6)/3(3)/6(6)/9 and2018Reg art3(5):
“从中国境内企业、事业单位、其他组织以及居民个人取得的利息…所得”; “税率为百分之二十”.
Ordinary resident-individual payer; same rule2025/2026. Sources/conditions:
owners/CN/INDIVIDUAL_INTEREST_REVIEW.md. -/
def individualInterest : IncomeAttrLevy :=
  { tax := "个人所得税 (境内个人利息 20 %)", kind := .interest,
    conds := [.payer ["individual"], .payerResident true, .foreign false],
    rateNum := 20, entity := some .household,
    statute := "个人所得税法 (2018) arts2(6)/3(3)/6(6)/9; 实施条例 (2018) art3(5); ordinary interest from a resident individual, gross receipt20% (2025/2026)" }

/-- Interest paid by a company outside China to a resident individual (2 Dec 2026). 个人所得税法 (2018) art. 1:
“居民个人从中国境内和境外取得的所得，依照本法规定缴纳个人所得税”; art. 2(6) “利息、股息、红利所得”; art. 3(3)
“适用比例税率，税率为百分之二十”; art. 6(6) “以每次收入额为应纳税所得额”. The art. 4 exemptions cover state bonds,
state-issued financial bonds and (by State Council decision) savings-deposit interest, none of which is a loan to a
foreign company. Foreign tax paid is credited under art. 7 by the cross-border layer, not here. -/
def foreignCompanyInterest : IncomeAttrLevy :=
  { tax := "个人所得税 (境外公司利息 20 %)", kind := .interest,
    conds := [.payer ["company"], .payerResident false],
    rateNum := 20, entity := some .household,
    statute := "个人所得税法 (2018) arts. 1, 2(6), 3(3), 6(6): interest from a company outside China received by a resident individual, gross receipt at 20% (2025/2026); art. 7 foreign tax credit not computed here" }

def individualInterestWarnings (g : CanonGlobal) : List String :=
  let aggregate := (g.raw.getObjValD TaxKernel.K.«incomePayers».name).getObjValD TaxKernel.K.«interest».name
  if TaxKernel.K.«payer».str aggregate == "individual" ||
      (TaxKernel.K.«incomes».arr g.raw).toList.any (fun j => TaxKernel.K.«kind».str j == "interest" && TaxKernel.K.«payer».str j == "individual") then
    nonInstitutionalInterestNotes individualInterest g
  else []

/-- 公告2024年第21号 I: “个人领取的个人养老金不并入综合所得，单独按照3%的税率”.
II names the account bank as withholding agent; both2025/2026. Gross lawful
distribution from the national personal-pension account is an input classification.
Original source/remaining conditions: owners/CN/PERSONAL_PENSION_DISTRIBUTION_REVIEW.md. -/
def personalPensionDistributionBase (j : Lean.Json) : Option Int := do
  let amount ← (j.getObjValD TaxKernel.K.«amount».name).getInt?.toOption
  if amount < 0 then none else
  match j.getObjVal? TaxKernel.K.«foreign».name with
  | .error _ => some amount
  | .ok (.bool false) => some amount
  | _ => none

def personalPensionDistributionCharges (g : CanonGlobal) : List Charge :=
  if g.entity != .household then [] else
  (TaxKernel.K.«incomes».arr g.raw).toList.zipIdx.filterMap fun (j, i) =>
    if TaxKernel.K.«kind».str j != "cnPersonalPensionDistribution" then none else
    match personalPensionDistributionBase j with
    | some amount =>
      if amount <= 0 then none else
      some (charge .pit "个人养老金领取 (工资、薪金所得，单独 3 %)" amount id
        (fun b => divR .down (300 * b) BP) (event := s!"income {i + 1}") (level := .central)
        (statute := "财政部 税务总局公告2024年第21号 I-II,VI; lawful national personal-pension gross distribution, separate3%, not comprehensive income; bank withholding credits not computed"))
    | none => none

def personalPensionDistributionWarnings (g : CanonGlobal) : List String :=
  if g.entity != .household then [] else
  (TaxKernel.K.«incomes».arr g.raw).toList.zipIdx.flatMap fun (j, i) =>
    if TaxKernel.K.«kind».str j != "cnPersonalPensionDistribution" then [] else
    match personalPensionDistributionBase j with
    | some amount =>
      if amount <= 0 then [] else
      [s!"1100 income {i + 1}: declared lawful national personal-pension gross distribution; account/recipient/withdrawal/year facts supplied, no duplicate wages; separate3%liability, bank withholding credits and withdrawal administration not computed"]
    | none => [s!"1100 grade C: personal-pension distribution income {i + 1} needs nonnegative whole-CNY gross amount and foreign absent/false; no amount computed from contradictory or unreadable facts"]

/-- 财税〔2015〕101号 I: “超过1年的…暂免”; “1个月以内（含1个月）…全额”;
“1个月以上至1年（含1年）…50%”; “20%的税率”. 财税〔2012〕85号 I,III,VI(1),VIII
defines ordinary central-market acquisition, FIFO and natural-calendar holding periods.
Both2025/2026. Sources, quotations and narrow completed-lot scope:
owners/CN/LISTED_DIVIDEND_REVIEW.md. -/
def listedDividendRate (g : CanonGlobal) (j : Lean.Json) : Option Int := do
  if g.entity != .household || !( ["SSE", "SZSE"].contains (TaxKernel.K.«cnListedExchange».str j)) ||
      TaxKernel.K.«cnShareClass».str j != "A" || TaxKernel.K.«cnShareAcquisition».str j != "exchangeCentralTrading" then none else pure ()
  match j.getObjVal? TaxKernel.K.«foreign».name with
  | .ok (.bool false) | .error _ => pure ()
  | _ => none
  let acquired := TaxKernel.K.«acquired».str j
  let recordDate := TaxKernel.K.«cnDividendRecordDate».str j
  let settlement := TaxKernel.K.«cnShareSettlementDate».str j
  if !validDate acquired || !validDate recordDate || !validDate settlement then none else pure ()
  let a ← dateKey? acquired
  let r ← dateKey? recordDate
  let s ← dateKey? settlement
  if a > r || r >= s || r / 10000 != g.year || s / 10000 != g.year then none else pure ()
  let y := a / 10000
  let m := a / 100 % 100
  let d := a % 100
  let my := if m == 12 then y + 1 else y
  let mm := if m == 12 then 1 else m + 1
  if d > monthDays my mm || d > monthDays (y + 1) m then none else pure ()
  let monthEnd := my * 10000 + mm * 100 + d
  let yearEnd := (y + 1) * 10000 + m * 100 + d
  if s <= monthEnd then some 2000 else if s <= yearEnd then some 1000 else some 0

def dividendCharge (g : CanonGlobal) (i : Income) (k : Nat) : Charge :=
  let raw := (TaxKernel.K.«incomes».arr g.raw).getD k Lean.Json.null
  match listedDividendRate g raw with
  | some rate =>
    charge .pit "个人所得税 (上市A股股息)" i.amount pos (fun b => divR .down (rate * b) BP)
      (event := s!"income {k + 1}") (level := .central)
      (statute := "财税〔2015〕101号 I-III,V; 财税〔2012〕85号 I,III,VI(1),VIII; resident ordinary A-share central-market FIFO lot, completed same-year transfer; natural-month/year holding categories at effective20%/10%/0%; collection and credits not computed")
  | none =>
    charge .pit "个人所得税 (股息 20 %)" i.amount pos (fun b => divR .down (2000 * b) BP)
      (event := s!"income {k + 1}") (level := .central) (statute := "个人所得税法 art. 3 (3)")

def listedDividendWarnings (g : CanonGlobal) : List String :=
  if g.entity != .household then [] else
  g.incomes.zipIdx.flatMap fun (i, k) =>
    let raw := (TaxKernel.K.«incomes».arr g.raw).getD k Lean.Json.null
    if i.kind != .dividend || i.foreign || i.amount <= 0 || TaxKernel.K.«cnListedExchange».str raw == "" then [] else
    match listedDividendRate g raw with
    | some _ => [s!"1100 income {k + 1}: completed ordinary A-share lot holding period read from acquisition/record/settlement dates; FIFO attribution and allocation supplied; withholding collection/credits not computed"]
    | none => [s!"1100 grade C: dividend income {k + 1} has incomplete or unsupported listed-share facts; ordinary20% retained, holding-period relief not computed; requires SSE/SZSE A-share central-market lot, valid ordered same-year record/settlement and corresponding calendar anniversaries"]

/-- 财税〔2008〕24号 II(1): "对个人出租住房取得的所得减按10％的税率征收个人所得税".
IITLaw arts3(3),6(1)(4) and Reg14(2) retain the monthly expense base;
2021No24 VII repeals II(4), not II(1). National, both2025/2026.
One individual's declared dwelling receipts must exhaust the household rent.
Sources, original words, hashes and coverage: owners/CN/HOUSING_RENT_IIT_REVIEW.md. -/
def housingRentRateBase (g : CanonGlobal) (annualRent : Int := g.household.rentalIncome) : Option Int :=
  if g.entity != .household || g.household.adults.length != 1 ||
      !(g.year == 2025 || g.year == 2026) || annualRent <= 0 then none else
  let leases := g.assets.zipIdx.filter fun (_, i) =>
    CnGlobal.Property.ordinaryPropertyLet ((TaxKernel.K.«assets».arr g.raw).getD i Lean.Json.null)
  match leases with
  | [(a, i)] =>
    let raw := (TaxKernel.K.«assets».arr g.raw).getD i Lean.Json.null
    let place := CnGlobal.Property.propertyPlace g a.region
    let fullYear := match raw.getObjVal? TaxKernel.K.«months».name with
      | .error _ => true
      | .ok v => v.getInt?.toOption == some 12
    if a.kind != .home || a.person != 0 || !fullYear ||
        !(place == "CN" || place.startsWith "CN-") ||
        TaxKernel.K.«cnPropertyRentExVat».int raw != annualRent then none
    else some annualRent
  | _ => none

-- 财税〔2008〕24号 II(1): 10% individual dwelling rental IIT rate is routed directly
-- into `CnTax.out` via `CnGlobal.MF.routeHousingRentRate` (both 2025 and 2026), so no
-- separate negative adjustment charge is emitted here.
def housingRentRateCharges (_ : CanonGlobal) : List Charge := []

def housingRentWarnings (g : CanonGlobal) : List String :=
  if g.entity != .household || !(g.assets.zipIdx.any fun (a, i) =>
      a.kind == .home && CnGlobal.Property.ordinaryPropertyLet ((TaxKernel.K.«assets».arr g.raw).getD i Lean.Json.null)) then [] else
  match housingRentRateBase g with
  | some _ => ["1100: dwelling rent rate10% applied to the declared single-individual, single-lease full-year receipts; actual deductible tax/repair payments and uneven monthly receipts not computed"]
  | none => ["1100 grade C: dwelling rent rate adjustment needs one individual, one domestic dwelling lease, person0, full-year equal monthly receipts and matching household rentalIncome/asset cnPropertyRentExVat; multiple owners/leases, unlinked amounts, foreign property and part-year periods not computed"]


/-- 国税函〔2009〕639号 III(1), (4): paid rental property tax is deducted before the
IIT Law art. 6(1)(4) statutory expense allowance (800 yuan or 20% per monthly
assessment under Implementing Regulations art. 14(2)), taxed at 20% under IIT
Law art. 3(3). Applies in both 2025 and 2026 for a single-adult full-year
urban non-home operating lease matching CnGlobal.Property ordinary rental tax.
Sources, original words, hashes and coverage:
owners/CN/COMMERCIAL_RENT_IIT_DEDUCTION_REVIEW.md. -/
def nonHomeRentalTaxDedBase (g : CanonGlobal) (annualRent : Int := g.household.rentalIncome) : Option (Int × Int) :=
  if g.entity != .household || g.household.adults.length != 1 ||
      !(g.year == 2025 || g.year == 2026) || annualRent <= 0 then none else
  let leases := g.assets.zipIdx.filter fun (_, i) =>
    CnGlobal.Property.ordinaryPropertyLet ((TaxKernel.K.«assets».arr g.raw).getD i Lean.Json.null)
  match leases with
  | [(a, i)] =>
    let raw := (TaxKernel.K.«assets».arr g.raw).getD i Lean.Json.null
    let fullYear := match raw.getObjVal? TaxKernel.K.«months».name with
      | .error _ => true
      | .ok v => v.getInt?.toOption == some 12
    if !CnGlobal.Property.prop0.kinds.contains a.kind || a.person != 0 || !fullYear ||
        !CnGlobal.Property.ordinaryRentalPropertyPlace g a raw ||
        CnGlobal.Property.companyHomeArea raw == "rural" ||
        !CnGlobal.Property.companyHomeTaxArea raw ||
        TaxKernel.K.«cnPropertyRentExVat».int raw != annualRent then none
    else
      let annual := annualRent
      let propDue := CnGlobal.Property.personalRentalPropertyDue g (divR .down (1200 * annual) BP)
      if propDue <= 0 then none else some (annual, propDue)
  | _ => none

def fam0 : Family :=
  { name := "1100 capital income (final/schedular)", covers := [.pit],
    run := fun _ g _ => if g.entity == .company then [] else
      ((g.incomes.zipIdx.filter fun (i, _) => i.kind == .dividend && !i.foreign).map fun (i, k) =>
        dividendCharge g i k)
      ++ ordinaryInterestCharges companyInterest g ++ ordinaryInterestCharges individualInterest g ++ ordinaryInterestCharges foreignCompanyInterest g ++ institutionalLoanCharges g ++ nationalBondCharges g ++ personalPensionDistributionCharges g ++ lotteryCharges g ++ housingRentRateCharges g }

/-- IITLaw arts2(8),3(3),6(5): “财产转让所得”, “税率为百分之二十”,
“减除财产原值和合理费用后的余额”. National ordinary home-transfer charge, both2025/2026.
The five-year self-use/sole-family-home exception is restated in the operative
京政办发〔2013〕17号 II(7): “对个人转让自用5年以上，并且是家庭唯一生活用房取得的所得，继续免征个人所得税”.
https://www.beijing.gov.cn/zhengce/zhengcefagui/201905/t20190522_57486.html
This implements the continuing national exception; no municipal tax rate is inferred.
Sources, versions and conditions: owners/CN/HOME_TRANSFER_REVIEW.md. -/
def homeSaleRelief (j : Lean.Json) : Bool :=
  let useMonths := TaxKernel.K.«cnHomeSelfUseMonths».int j
  let consistent := match j.getObjVal? TaxKernel.K.«heldMonths».name with
    | .ok v => (v.getInt?.toOption).any (fun n => n >= useMonths)
    | .error _ => true
  TaxKernel.K.«cnSoleFamilyHome».bool j && useMonths >= 60 && consistent

def homeSaleBase (j : Lean.Json) (d : Disposal) : Option Int := do
  if homeSaleRelief j then return 0
  let proceeds ← (j.getObjValD TaxKernel.K.«proceeds».name).getInt?.toOption
  let cost ← (j.getObjValD TaxKernel.K.«cost».name).getInt?.toOption
  if proceeds < 0 || cost < 0 || d.costs < 0 then none
  else some (pos (proceeds - cost - d.costs))

def homeSaleCharges (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else
  g.disposals.zipIdx.filterMap fun (d, i) =>
    if d.kind != .home then none else
    let j := (TaxKernel.K.«disposals».arr g.raw).getD i Lean.Json.null
    (homeSaleBase j d).map fun b =>
      charge .pit "个人所得税 (住房转让所得)" b id (fun v => divR .down (2000 * v) BP)
        (event := s!"disposal {i + 1}") (disposal := some i) (level := .central)
        (statute := "个人所得税法 arts2(8),3(3),6(5); 国办发〔2013〕17号 II; five-year self-use and sole-family-home exemption restated in 京政办发〔2013〕17号 II(7); 财税〔2018〕164号 VIII")

def homeSaleWarnings (g : CanonGlobal) : List String :=
  if g.entity == .company then [] else
  g.disposals.zipIdx.filterMap fun (d, i) =>
    if d.kind != .home then none else
    let j := (TaxKernel.K.«disposals».arr g.raw).getD i Lean.Json.null
    if (homeSaleBase j d).isNone then
      some s!"1100 grade C: home transfer {i + 1} needs explicit nonnegative proceeds, original tax basis and deductible costs; deemed assessment not computed"
    else
      some s!"1100 home transfer {i + 1}: domestic individual sale and supplied statutory basis/costs; sole-family exemption needs cnSoleFamilyHome and at least60 cnHomeSelfUseMonths, consistent with any holding period; vouchers, valuation adjustments, special basis rules and later reinvestment refunds not computed"

def fam1 : Family :=
  { name := "1100 capital gains", id := some CnGlobal.FamilyIds.fam1100CapitalGains, covers := [.pit],
    run := fun _ g _ => if g.entity == .company then [] else
      ((g.disposals.zipIdx.filter fun (d, _) => [.unlistedShares, .realEstate, .land].contains d.kind).map fun (d, k) =>
        charge .pit "个人所得税 (财产转让所得 20 %)" d.gain pos (fun b => divR .down (2000 * b) BP) (event := s!"disposal {k + 1}") (disposal := some k) (level := .central) (statute := "个人所得税法 art. 2 (8), art. 3 (3)")) ++ homeSaleCharges g }

def fam2 : Family :=
  { name := "4400 securities transaction tax", covers := [.transactions],
    run := fun _ g _ => 
      ((g.disposals.zipIdx.filter fun (d, _) => [.listedShares].contains d.kind).map fun (d, k) =>
        charge .transactions "印花税 (证券交易, seller 0.05 %)" d.proceeds pos (fun b => divR .down (5 * b) BP) (event := s!"disposal {k + 1}") (disposal := some k) (statute := "印花税法 (2021) 税目税率表; 公告2023年第39号")) }

def families : List Family := [fam0, fam1, fam2]

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  (if g.incomes.zipIdx.any (fun (i, k) => i.kind == .dividend && (listedDividendRate g ((TaxKernel.K.«incomes».arr g.raw).getD k Lean.Json.null)).isNone) then ["listed-company dividends (财税〔2015〕101号: exempt after 1 year, 10 % 1 month-1 year) taken as 20 %"] else [])
  ++ (if g.entity == .company then
      (if g.disposals.any (fun d => d.kind == .home) then ["sale of a home: 20 % of the gain unless the sole home held 5 years (circulars), not modelled"] else [])
    else homeSaleWarnings g)

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (fam0.run [] { id := "t", household := { id := "t" }, incomes := [{ kind := .dividend, amount := 10000 }] } []).map (·.due) == [2000]
#guard (fam2.run [] { id := "t", household := { id := "t" }, disposals := [{ kind := .listedShares, proceeds := 100000, cost := 90000 }] } []).map (·.due) == [50]

end CnGlobal.Capital
