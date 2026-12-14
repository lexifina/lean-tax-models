import MnGlobal.Pit
import TaxKernel.Global2.Records
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# Mongolia 2025 & 2026: corporate income tax and withholding on non-residents (1200)

Grade A. Official primary sources:
* Аж ахуйн нэгжийн орлогын албан татварын тухай хууль (Corporate Income Tax Law, 2019-03-22,
  https://legalinfo.mn/mn/detail?lawId=14407):
  - 2025-2026 pre-2027 wording verified from archived official page (an archived copy 2026-05-18 of
    `https://legalinfo.mn/mn/detail/14407`, SHA-256
    `961c73e31e84c975ef603da765beb115bd18a17409a490cf9e09aae427714094`) and `mongolia-law.git` commit
    `fde23fa3066192315c2731e3d7d18e811278688c` (`law/2019/14407/zuil-14.md`, `18.md`, `19.md`, `20.md`,
    `21.md`, `22.md`, current consolidation to 2026-10-28):
* **art. 20.1** (in force 2025 & 2026; 2026-06-26 10/15/25 % rewrite applies from 2027-01-01 only):
  "0-6 тэрбум төгрөгийн албан татвар ногдуулах тухайн жилийн орлого олсон тохиолдолд 10 хувиар,
  6 тэрбум төгрөгөөс дээш ... 600 сая төгрөг дээр 6 тэрбумаас дээш давсан орлогод 25 хувиар" —
  10 % of taxable income up to MNT 6 bn, 25 % above.
* **art. 19.2** (in force 2025 & 2026; no 2025-2026 amendment notes):
  "ирээдүйд шилжүүлэн тооцох алдагдлыг тухайн алдагдал гарсан татварын жилийн дараах дараалсан дөрвөн
  жил бүр албан татвар ногдуулах орлогын нийт дүнгийн 50 хувиар хязгаарлан хасаж тооцно" —
  verified losses carried forward capped at 50 % of annual taxable income (`lossFull := 0, lossExcessBp := 5000`).
* **art. 18.6.5 & 20.2.3** (as amended 2025-05-30): corporate lottery winnings
  ("эд мөнгөний хонжворт сугалаанаас хожсон орлого") at 40 % ("40 хувиар") of gross winnings.
* **art. 20.2.4** (with arts. 4.1.7, 18.6.8, 24.1): non-residents' Mongolian-source dividends, interest,
  royalties and services at 20 % ("20 хувиар").
* **art. 20.2.7**: notwithstanding 20.1, a taxpayer whose income subject to tax under 18.2-18.5 for the year
  is up to MNT 300 m, outside the sectors of 22.1.1-22.1.3, is taxed at 1 % of its taxable income.
* **art. 22.1**: a taxpayer whose income subject to tax is not above MNT 1.5 bn (2.5 bn only from 1 January 2027
  by the law of 2026-06-26), outside mining (22.1.1), alcohol and tobacco (22.1.2) and petroleum products and
  fuel (22.1.3), gets 90 % of the 20.1 tax refunded on its annual return (22.2): 1 % of taxable income in effect.
  Modelled together: income subject to tax (the line's `turnover`) above 0 and up to 1.5 bn and no excluded
  sector (`company.sector` or `flags`) -> 1 %.
Related-party aggregation (22.3) is not applied; related-party interest limitations (arts. 14.2, 14.3, 14.6)
require related-party/investor loan facts not carried on `Company` and are flagged in `unsupported`.
-/

namespace MnGlobal.Corporate
open TaxKernel TaxKernel.Global

def wht : Wht :=
  { name := "Withholding tax on payments to non-residents", rules := [
      { kind := .dividend, rateBp := 2000, statute := "CIT law art. 20.2.4" },
      { kind := .interest, rateBp := 2000, statute := "CIT law art. 20.2.4" },
      { kind := .royalty, rateBp := 2000, statute := "CIT law art. 20.2.4" },
      { kind := .services, rateBp := 2000, statute := "CIT law art. 20.2.4" }] }

-- provenance: property (well-formedness of the parameter record)
theorem wht_valid : TaxKernel.Global.Wht.wf wht = true := by decide

/-- `company.sector` (string or array) and `flags` of the input line. -/
def sectorsOf (g : CanonGlobal) : List String :=
  (match (g.raw.getObjValD TaxKernel.K.«company».name).getObjValD TaxKernel.K.«sector».name with
   | Lean.Json.str s => [s]
   | Lean.Json.arr a => a.toList.filterMap fun j => match j with | Lean.Json.str s => some s | _ => none
   | _ => []) ++ g.company.flags
/-- CIT law art. 22.1.1-22.1.3: mining, alcohol and tobacco, petroleum products and fuel. -/
def excludedSectors : List String := ["mining", "petroleum", "fuel", "alcohol", "tobacco"]
/-- art. 20.2.7, 22.1 (2025 & 2026: limit MNT 1.5 bn): small entities pay 1 % of taxable income. -/
def smallEntity (g : CanonGlobal) : Bool :=
  decide (0 < g.company.turnover) && decide (g.company.turnover ≤ 1500000000) && !(sectorsOf g).any (fun s => excludedSectors.contains s)
/-- CIT law art. 20.1 / 20.2.7 / 22.1 with art. 19.2 50 % annual loss carryforward cap. -/
def cit (small : Bool) : CorpRegime :=
  { name := "Corporate income tax",
    sched := if small then Schedule.flat 100 else Schedule.ofList [(0, 1000), (6000000000, 2500)],
    lossFull := 0,
    lossExcessBp := 5000 }
def citStatuteOf (small : Bool) : String :=
  if small then "CIT law (2019) arts. 19.2, 20.2.7, 22.1 (income subject to tax not above MNT 1.5 bn: 1 % of taxable income; 50 % loss cap)" else "CIT law (2019) arts. 19.2, 20.1"

def isCorpPlayerLottery (r : Lean.Json) : Bool :=
  let kindOk := match readKey r TaxKernel.K.«kind».name (readKindVal .gambling) with | .text "lottery" => true | _ => false
  let roleOk := match TaxKernel.K.«role».readText r with | .absent | .text "player" => true | _ => false
  kindOk && roleOk

/-- CIT law (2019) art. 20.2.3: "энэ хуулийн 18.6.5-д заасан орлогод 40 хувиар" (basis points; in force 2026). -/
def citLotteryRateBp : Int := 4000

/-- CIT law (2019) art. 20.2.2: "энэ хуулийн 18.6.4-т заасан албан татвар ногдуулах орлогод 2 хувиар" (basis points; in force 2026). -/
def citRealEstateRateBp : Int := 200

def corpLotteryCharges (g : CanonGlobal) : List Charge :=
  match readRecs g.raw .gambling with
  | .list items => items.zipIdx.filterMap fun (r, idx) =>
      if !isCorpPlayerLottery r then none else
      match TaxKernel.K.«winnings».readNum r with
      | .num w => if w > 0 then some (charge .cit "ААНОАТ хонжворт сугалааны орлого (40 %)" w pos
          (fun b => divR .down (citLotteryRateBp * b) BP) (event := s!"gambling {idx + 1}") (level := .central)
          (statute := "CIT law (2019) arts. 18.6.5, 20.2.3 (40 % of gross lottery winnings)")) else none
      | _ => none
  | _ => []

/-- CIT law art. 19.6 & arts. 26.9-26.13: mineral, radioactive mineral and petroleum licence holders must
file separate returns per licence (losses ring-fenced by licence). -/
def extractiveSectors : List String := ["mining", "petroleum", "oil", "minerals", "radioactive"]
def isExtractive (g : CanonGlobal) : Bool := (sectorsOf g).any (fun s => extractiveSectors.contains s)

/-- CIT law (2019) art. 14 limits on interest paid to related parties, read from the company record
(`relatedLoanInterest` = that interest as deducted in the stated profit):
* art. 14.6: interest on a loan from an individual shareholder permanently resident in Mongolia is not deducted
  (`relatedLoanFromResidentIndividualShareholder`): the whole amount is added back;
* art. 14.3: interest on the part of an investor's loan above three times the investment the investor made earlier is
  not deducted (`relatedLoanFromInvestor`, `relatedLoanPrincipal`, `investorEquity`); its taxation as a dividend of
  the investor is not booked here;
* art. 14.2: the deduction of the remaining related-party interest is limited to 30 % of sales income less the
  qualifying expenses other than interest, depreciation and amortisation (`ebitda`; not stated: limit not applied).
Art. 14.5 (banks, non-bank financial institutions) is not tested. The amount returned is added back to the profit. -/
def interestDisallowed (g : CanonGlobal) : Int :=
  let c := g.raw.getObjValD TaxKernel.K.«company».name
  let interest := pos (TaxKernel.K.«relatedLoanInterest».int c)
  if g.entity != .company || interest == 0 then 0 else
  if TaxKernel.K.«relatedLoanFromResidentIndividualShareholder».bool c then interest else
  let principal := pos (TaxKernel.K.«relatedLoanPrincipal».int c)
  let equity := pos (TaxKernel.K.«investorEquity».int c)
  let d3 : Int := if TaxKernel.K.«relatedLoanFromInvestor».bool c && principal > 3 * equity then min interest (interest * (principal - 3 * equity) / principal) else 0
  let rest := interest - d3
  let d2 : Int := match c.getObjVal? TaxKernel.K.«ebitda».name with
    | .ok _ => pos (rest - 3000 * pos (TaxKernel.K.«ebitda».int c) / 10000)
    | _ => 0
  d3 + d2

/-- CIT law (2019) arts. 9.1.3, 18.6.2, 20.2.1 (10 % gross on dividends received, excluded from art. 20.1 / 20.2.7 / 22.1),
arts. 13.1, 18.2, 19.6, 26.9-26.13 (ringFencedLoss: ring-fenced per licence in extractive sectors, deductible otherwise),
and arts. 16.1.12, 22.7, 22.9 (CSR/charitable donation add-back and 1 % turnover CIT credit).
When dividendsReceived == 0, ringFencedLoss == 0, and charitableDonations == 0 the ordinary citCharge path is unchanged. -/
def corpCitCharges (g0 : CanonGlobal) : List Charge × Int :=
  let g : CanonGlobal := { g0 with company := { g0.company with addBacks := g0.company.addBacks + interestDisallowed g0 } }
  let small := smallEntity g
  let reg := cit small
  let compJ := g.raw.getObjValD TaxKernel.K.«company».name
  let div := pos g.company.dividendsReceived
  let rfl := pos (TaxKernel.K.«ringFencedLoss».int compJ)
  let rflDed := if isExtractive g then 0 else rfl
  let don := pos (TaxKernel.K.«charitableDonations».int compJ)
  let divCharges : List Charge :=
    if div == 0 then [] else
      [charge .cit "ААНОАТ ногдол ашгийн орлого (10 %)" div pos (fun b => divR .down (1000 * b) BP)
        (event := "dividends") (level := .central)
        (statute := "CIT law (2019) arts. 9.1.3, 18.6.2, 20.2.1 (10 % of gross dividends received; excluded from arts. 20.1, 20.2.7, 22.1)")]
  if div == 0 && rflDed == 0 && don == 0 then
    ([reg.citCharge g.company (citStatuteOf small)], reg.taxableProfit g.company)
  else
    let co := { g.company with profit := g.company.profit - div - rflDed, addBacks := g.company.addBacks + don }
    let citBefore := reg.citTax co
    let cap := if g.company.turnover > 0 then divR .down (100 * g.company.turnover) BP else 0
    let cred := if don > 0 && g.company.turnover > 0 then min don (min cap citBefore) else 0
    let st := citStatuteOf small
      ++ (if div > 0 then "; arts. 18.6.2, 20.2.1 (dividends taxed separately at 10 % gross)" else "")
      ++ (if rflDed > 0 then "; arts. 13.1, 18.2 (non-extractive project loss deducted)" else "")
      ++ (if don > 0 then "; arts. 16.1.12, 22.7, 22.9 (qualifying CSR/charitable donation credit capped at 1 % of gross taxable income)" else "")
    ([reg.citCharge co st (credit := cred)] ++ divCharges, reg.taxableProfit co)

/-- CIT law (2019) arts. 4.1.2, 9.1.1-9.1.4, 18.2, 18.6.1-18.6.3, 20.1, 20.2.1 (corporate investment/property incomes)
and arts. 23.1-23.5 (ordinary foreign tax credit capped at MN CIT due on the foreign income, non-refundable). -/
def corpIncomesOf (g : CanonGlobal) : List Income :=
  if g.incomes.isEmpty then (TaxKernel.K.«incomes».arr g.raw).toList.map parseIncome else g.incomes

def corpIncomeCharges (g : CanonGlobal) (baseTp : Int) : List Charge × Int :=
  let reg := cit (smallEntity g)
  let step (acc : Int × List Charge) (pair : Income × Nat) : Int × List Charge :=
    let (tp, out) := acc
    let (i, idx) := pair
    let amt := pos i.amount
    if amt == 0 then acc else
    if i.kind == .dividend || i.kind == .interest || i.kind == .royalty then
      let due := divR .down (1000 * amt) BP
      let lbl := match i.kind with
        | .dividend => if i.foreign then "ААНОАТ гадаадын ногдол ашиг (10 %)" else "ААНОАТ ногдол ашиг (10 %)"
        | .interest => if i.foreign then "ААНОАТ гадаадын хүү (10 %)" else "ААНОАТ хүү (10 %)"
        | _ => if i.foreign then "ААНОАТ гадаадын эрхийн шимтгэл (10 %)" else "ААНОАТ эрхийн шимтгэл (10 %)"
      let art := match i.kind with
        | .dividend => "18.6.2" | .interest => "18.6.3" | _ => "18.6.1"
      let c0 := charge .cit lbl amt pos (fun _ => due) (event := s!"income {idx + 1}") (level := .central)
        (statute := s!"CIT law (2019) arts. {art}, 20.2.1 (10 % of gross amount)")
      let cred := if i.foreign then min (pos i.withheld) due else 0
      let cs := if cred > 0 then
        [c0, flatCharge .cit "ААНОАТ гадаад улсад төлсөн татварын хөнгөлөлт (FTC)" (-cred)
          (event := s!"income {idx + 1}") (level := .central) (base := pos i.withheld)
          (statute := "CIT law (2019) arts. 23.1, 23.3.2, 23.5 (ordinary FTC capped at MN CIT due)")]
        else [c0]
      (tp, out ++ cs)
    else if i.kind == .rent then
      let due := reg.sched.tax reg.round (tp + amt) - reg.sched.tax reg.round tp
      let c0 := charge .cit (if i.foreign then "ААНОАТ гадаадын түрээс (art. 20.1)" else "ААНОАТ түрээс (art. 20.1)")
        amt id (fun _ => due) (event := s!"income {idx + 1}") (level := .central)
        (statute := "CIT law (2019) arts. 9.1.1, 18.2, 20.1 (rental income taxed under ordinary CIT schedule)")
      let cred := if i.foreign then min (pos i.withheld) due else 0
      let cs := if cred > 0 then
        [c0, flatCharge .cit "ААНОАТ гадаад улсад төлсөн татварын хөнгөлөлт (FTC)" (-cred)
          (event := s!"income {idx + 1}") (level := .central) (base := pos i.withheld)
          (statute := "CIT law (2019) arts. 23.1, 23.3.2, 23.5 (ordinary FTC capped at MN CIT due)")]
        else [c0]
      (tp + amt, out ++ cs)
    else acc
  let (tp', out) := (corpIncomesOf g).zipIdx.foldl step (baseTp, [])
  (out, tp')

/-- CIT law (2019) arts. 10.1.1, 18.6.4, 20.2.2 (immovable property: 2 % of gross proceeds), arts. 10.1.3, 18.3,
20.1 (shares/securities/bonds: net gain stacked on ordinary CIT schedule), and arts. 10.1.4, 18.5, 20.1 (movable
and other intangible assets: net gain stacked on ordinary CIT schedule). -/
def corpDisposalCharges (g : CanonGlobal) (baseTp : Int) : List Charge :=
  let reg := cit (smallEntity g)
  let step (acc : Int × List Charge) (pair : Disposal × Nat) : Int × List Charge :=
    let (tp, out) := acc
    let (d, idx) := pair
    if d.kind.isRealEstate then
      let c := charge .cit "ААНОАТ үл хөдлөх хөрөнгө борлуулсан (2 %)" d.proceeds pos
        (fun b => divR .down (citRealEstateRateBp * b) BP) (event := s!"disposal {idx + 1}") (onDisposal := true) (level := .central)
        (statute := "CIT law (2019) arts. 10.1.1, 18.6.4, 20.2.2 (2 % of gross proceeds on immovable property)")
      (tp, out ++ [c])
    else if d.kind.isShares || d.kind == .bonds then
      let gain := pos d.gain
      let due := reg.sched.tax reg.round (tp + gain) - reg.sched.tax reg.round tp
      let c := charge .cit "ААНОАТ хувьцаа, үнэт цаас борлуулсан (art. 20.1)" gain id (fun _ => due)
        (event := s!"disposal {idx + 1}") (onDisposal := true) (level := .central)
        (statute := "CIT law (2019) arts. 10.1.3, 18.3, 20.1 (net share/securities gain taxed under ordinary CIT schedule)")
      (tp + gain, out ++ [c])
    else if d.kind == .vehicle || d.kind == .business || d.kind == .other then
      let gain := pos d.gain
      let due := reg.sched.tax reg.round (tp + gain) - reg.sched.tax reg.round tp
      let c := charge .cit "ААНОАТ хөдлөх болон биет бус хөрөнгө борлуулсан (art. 20.1)" gain id (fun _ => due)
        (event := s!"disposal {idx + 1}") (onDisposal := true) (level := .central)
        (statute := "CIT law (2019) arts. 10.1.4, 18.5, 20.1 (net gain on movable/intangible assets taxed under ordinary CIT schedule)")
      (tp + gain, out ++ [c])
    else acc
  (g.disposals.zipIdx.foldl step (baseTp, [])).2

def families : List Family :=
  [{ name := "1200 corporate income tax and withholding", covers := [.cit],
     run := fun _ g _ => if g.entity != .company then [] else
       let (citChs, baseTp) := corpCitCharges g
       let (incChs, tpAfterInc) := corpIncomeCharges g baseTp
       wht.charges g.company
       ++ citChs
       ++ incChs
       ++ corpDisposalCharges g tpAfterInc
       ++ corpLotteryCharges g }]

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  if g.entity != .company then [] else
  (if g.company.turnover ≤ 0 then ["turnover (income subject to tax) not given: the 1 % regime for small entities (CIT law art. 20.2.7, 22.1: up to MNT 1.5 bn) not tested, art. 20.1 applied"] else [])
  ++ (if g.company.lossesForward > 0 then ["loss carryforward (CIT law art. 19.2): 50 % annual taxable income cap applied; 4-year expiry (arts. 19.2-19.3), tax-office certification (arts. 19.2, 19.9), foreign PE loss exclusion (art. 19.5), mining/petroleum ring-fencing (art. 19.6), and reorganization forfeiture (art. 19.8) are not tracked"] else [])
  ++ (if g.company.interestExpense > 0 then ["interest limitation (CIT law arts. 14.2, 14.3, 14.6): 30 % tax-EBITDA cap on related-party interest (exempting licensed banks/NBFIs under art. 14.5), 3:1 investor debt-to-equity thin-capitalisation rule, and non-deductibility of resident individual shareholder loan interest require lender-relationship facts not carried on company"] else [])
  ++ (match readRecs g.raw .gambling with
      | .absent => []
      | .bad _ => ["gambling: unreadable record list; CIT law arts. 18.6.5, 20.2.3 (40 % on lottery winnings) not computed"]
      | .list items =>
          if items.any (fun r => !isCorpPlayerLottery r) then
            ["non-lottery gambling/betting or operator records not taxed: amending law of 2025-05-30 repealed betting/gambling excises (Excise Law arts. 6.4-6.5) and restricted CIT arts. 18.6.5, 20.2.3 (40 %) to cash/in-kind lottery winnings (эд мөнгөний хонжворт сугалаа)"]
          else [])
  ++ (let don := pos (TaxKernel.K.«charitableDonations».int (g.raw.getObjValD TaxKernel.K.«company».name))
      if don > 0 then
        (if g.company.turnover > 0 then
          ["corporate charitable donations (CIT law arts. 16.1.12, 22.7, 22.9): added back and credited up to 1 % of annual gross taxable income (turnover); qualifying CSR categories (arts. 22.9.1-22.9.11), unrelated-recipient requirement, and attachment reporting (art. 22.13) are not verified"]
        else
          ["corporate charitable donations (CIT law arts. 16.1.12, 22.9): added back as non-deductible, but turnover (gross taxable income) is not given so the 1 % art. 22.9 CIT credit cap cannot be computed"])
      else [])
  ++ (if g.disposals.any (fun d => d.kind == .other || d.kind == .business) then
      ["corporate intangible/movable disposals: taxed under arts. 10.1.4, 18.5, 20.1; state-granted rights/licenses (10 % under arts. 10.1.2, 18.7, 20.2.1), IP rights (5 % under art. 20.2.8), and connected-party loss disallowance (art. 16.1.5) are not separately identified"] else [])
  ++ (if g.company.dividendsReceived > 0 then
      ["corporate dividends received (CIT law arts. 9.1.3, 18.6.2, 20.2.1): taxed separately at 10 % gross (excluded from arts. 20.1, 20.2.7, 22.1); 5 % rate on domestically listed non-mining/oil shares (art. 20.2.5), sovereign/PSA/SOE exemptions (arts. 21.1.2, 21.1.4, 21.1.7), and art. 24.1 domestic WHT / art. 23 FTC credits are not separated"] else [])
  ++ (let rfl := pos (TaxKernel.K.«ringFencedLoss».int (g.raw.getObjValD TaxKernel.K.«company».name))
      if rfl > 0 then
        (if isExtractive g then
          ["ring-fenced loss (CIT law arts. 19.6, 26.9-26.13): extractive licence losses are ring-fenced per licence and not offset against other licence profits; art. 26.10 adjacent-licence same-mineral consolidation election is not modelled"]
        else
          ["other-project loss (ringFencedLoss): deducted under CIT law arts. 13.1, 18.2 (no general per-project ring-fencing for non-extractive entities); foreign PE losses (art. 19.5) and art. 26.15 incentive-project losses remain separately ring-fenced"])
      else [])
  ++ (if (corpIncomesOf g).any (fun i => i.foreign && i.withheld > 0 && (i.kind == .dividend || i.kind == .interest || i.kind == .royalty || i.kind == .rent)) then
      ["corporate foreign tax credit (CIT law arts. 23.1-23.9): ordinary per-item credit capped at MN CIT due applied; EOI-partner jurisdiction list (art. 23.8), tax-office certification (arts. 23.6-23.7), per-country pooling (art. 23.4), and foreign-branch exclusion (art. 23.9) are not checked"] else [])
  ++ (if TaxKernel.K.«shareGain».int (g.raw.getObjValD TaxKernel.K.«company».name) > 0 then
      ["corporate share gain (company.shareGain): Mongolia has no participation exemption; share gains remain taxable inside ordinary profit under CIT law arts. 10.1.3, 18.3, 20.1 (art. 22.5.17 grants a 90 % credit only for securities publicly traded on the domestic primary/secondary market, not separated)"] else [])
  ++ (if TaxKernel.K.«ipRegimeIncome».int (g.raw.getObjValD TaxKernel.K.«company».name) > 0 then
      ["corporate IP income (company.ipRegimeIncome): Mongolia has no patent-box regime for ongoing IP licensing income (royalties are taxed at 10 % gross under CIT law arts. 9.1.2, 18.6.1, 20.2.1; art. 20.2.8 5 % applies only to sales of IP rights, and art. 22.5.4 applies only to qualifying startups in their first 5 years)"] else [])
  ++ (if TaxKernel.K.«turnoverRegime».bool (g.raw.getObjValD TaxKernel.K.«company».name) then
      ["turnover regime (company.turnoverRegime): CIT law (2019) has no turnover-based corporate tax; arts. 20.2.7 and 22.1 levy 1 % on taxable profit (not turnover) when annual taxable revenue is at most MNT 1.5 bn outside excluded sectors"] else [])
  ++ (if TaxKernel.K.«shareholderLoans».int (g.raw.getObjValD TaxKernel.K.«company».name) > 0 then
      ["shareholder loans (company.shareholderLoans): CIT law (2019) levies no separate company-level tax on loans to shareholders (arm's-length interest adjustments under GTL art. 27 and employee below-market loan indirect income under PIT law art. 11.1.6 require market-rate benchmark facts not carried on company)"] else [])
  ++ (if true then ["related-party aggregation of the small-entity limit (art. 22.3) not applied"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard wht.amount { kind := .dividend, amount := 1000 } == 200
#guard wht.amount { kind := .interest, amount := 1000 } == 200
#guard wht.amount { kind := .royalty, amount := 1000 } == 200
#guard wht.amount { kind := .services, amount := 1000 } == 200
#guard (cit false).citTax { profit := 7000000000 } == 850000000
#guard (cit true).citTax { profit := 100000000 } == 1000000
#guard (cit false).taxableProfit { profit := 1000000000, lossesForward := 800000000 } == 500000000
#guard (cit false).citTax { profit := 1000000000, lossesForward := 800000000 } == 50000000
#guard (cit false).taxableProfit { profit := 1000000000, lossesForward := 300000000 } == 700000000
#guard (cit false).citTax { profit := 1000000000, lossesForward := 300000000 } == 70000000
#guard (cit true).citTax { profit := 100000000, lossesForward := 100000000 } == 500000
#guard (corpLotteryCharges { id := "t", entity := .company, household := { id := "t" }, raw := (Lean.Json.parse "{\"gambling\":[{\"kind\":\"lottery\",\"winnings\":2000000}]}").toOption.getD Lean.Json.null }).map (·.due) == [800000]
#guard smallEntity { id := "t", household := { id := "t" }, company := { profit := 100000000, turnover := 1500000000 } } == true
#guard smallEntity { id := "t", household := { id := "t" }, company := { profit := 100000000, turnover := 1500000001 } } == false
#guard smallEntity { id := "t", household := { id := "t" }, company := { profit := 100000000, turnover := 900000000, flags := ["mining"] } } == false

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (corpDisposalCharges { id := "t", entity := .company, household := { id := "t" }, company := { profit := 5500000000 }, disposals := [{ kind := .realEstate, proceeds := 1000000000, cost := 600000000 }, { kind := .unlistedShares, proceeds := 1500000000, cost := 500000000 }] } 5500000000).map (·.due) == [20000000, 175000000]
#guard ((corpCitCharges { id := "t", entity := .company, household := { id := "t" }, company := { profit := 1900000000, turnover := 10000000000 }, raw := (Lean.Json.parse "{\"company\":{\"charitableDonations\":100000000}}").toOption.getD Lean.Json.null }).1.map (·.due)) == [100000000]
#guard ((corpCitCharges { id := "t", entity := .company, household := { id := "t" }, company := { profit := 1800000000, turnover := 10000000000 }, raw := (Lean.Json.parse "{\"company\":{\"charitableDonations\":200000000}}").toOption.getD Lean.Json.null }).1.map (·.due)) == [100000000]
#guard ((corpCitCharges { id := "t", entity := .company, household := { id := "t" }, company := { profit := 8000000000, dividendsReceived := 1000000000 } }).1.map (·.due)) == [850000000, 100000000]
#guard ((corpCitCharges { id := "t", entity := .company, household := { id := "t" }, company := { profit := 100000000, turnover := 100000000, dividendsReceived := 100000000 } }).1.map (·.due)) == [0, 10000000]
#guard ((corpCitCharges { id := "t", entity := .company, household := { id := "t" }, company := { profit := 100000000, dividendsReceived := 100000000, lossesForward := 100000000 } }).1.map (·.due)) == [0, 10000000]
#guard ((corpCitCharges { id := "t", entity := .company, household := { id := "t" }, company := { profit := 1000000000, flags := ["mining"] }, raw := (Lean.Json.parse "{\"company\":{\"ringFencedLoss\":400000000}}").toOption.getD Lean.Json.null }).1.map (·.due)) == [100000000]
#guard ((corpCitCharges { id := "t", entity := .company, household := { id := "t" }, company := { profit := 1000000000 }, raw := (Lean.Json.parse "{\"company\":{\"ringFencedLoss\":400000000}}").toOption.getD Lean.Json.null }).1.map (·.due)) == [60000000]
#guard (corpIncomeCharges { id := "t", entity := .company, household := { id := "t" }, incomes := [{ kind := .dividend, amount := 1000000, foreign := true, withheld := 60000 }, { kind := .interest, amount := 1000000, foreign := true, withheld := 200000 }] } 0).1.map (·.due) == [100000, -60000, 100000, -100000]
-- Rent income stacks before share disposal across the 6 bn art. 20.1 threshold: 5.5 bn profit + 1 bn rent -> tpAfterInc = 6.5 bn, so 1 bn share gain taxed at 25 % = 250m
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (let (incChs, tp1) := corpIncomeCharges { id := "t", entity := .company, household := { id := "t" }, company := { profit := 5500000000 }, incomes := [{ kind := .rent, amount := 1000000000 }] } 5500000000
        (incChs.map (·.due), (corpDisposalCharges { id := "t", entity := .company, household := { id := "t" }, company := { profit := 5500000000 }, disposals := [{ kind := .unlistedShares, proceeds := 2000000000, cost := 1000000000 }] } tp1).map (·.due))) == ([175000000], [250000000])

/- PwC Mongolia, corporate taxes on income (last reviewed 08 Jun 2026): "10% on the first MNT 6 billion of annual
taxable income. For annual taxable income exceeding MNT 6 billion, the tax is MNT 600 million plus 25% of the income
over MNT 6 billion"; "taxed at a rate of 1%"; deductions: "carried forward losses deductible from taxable income may
not exceed 50% of the taxable income". 7bn: 600m + 25% x 1bn = 850m. (PwC's small-entity revenue limit, MNT 300
million, differs from the model's 1.5bn in smallEntity; that item is not settled here.) -/
-- provenance: independent (secondary: PwC, Worldwide Tax Summaries Mongolia, 2026)
#guard (cit false).sched.ticks 6000000000 = 600000000 * BP ∧ (cit false).sched.ticks 7000000000 = 850000000 * BP ∧ (cit true).sched.ticks 100000000 = 1000000 * BP ∧ (cit false).lossExcessBp = 5000

end MnGlobal.Corporate
