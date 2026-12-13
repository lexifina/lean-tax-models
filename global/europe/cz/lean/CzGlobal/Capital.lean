import CzGlobal.Pit
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# CZ 2025: Capital family not reached (grade C)

* 1100 Gains of individuals on shares and property (disposals) (zákon 586/1992 Sb. § 4 (1) písm. b, w, § 10): tried the gains provisions were not read in the P3 pass (the 1.x model may tax the household's own `capitalGains`; the extra disposals are not routed); would unlock: the act's gains articles as in force 2025 (holding periods, main-home exemption, rate or routing into the 1.x model)


## 1100 gains of individuals stacked on the 1.x income tax (pass 10, kernel 2.5.0 StackRule)
Source: Zákon o daních z příjmů 586/1992 Sb., znění od 1. 7. 2025 (`cz/law/zdp_zneni-20250701.txt`); kernel 2.5.0 StackRule.
* § 4 odst. 1 písm. a): the sale of a family house or flat in which the seller lived for at least 2 years immediately before the sale is exempt
* § 4 odst. 1 písm. b): other real estate is exempt where more than 10 years pass between acquisition and sale; písm. t): aggregate annual securities proceeds up to CZK 100,000; písm. u): securities where more than 3 years pass
* § 10 odst. 1 písm. b), odst. 4: other gains are 'ostatní příjmy', proceeds less the acquisition price, in the general base taxed at 15 % / 23 % (§ 16)
* the net gain enters the seller's § 10 partial base; a documented § 7 or § 9 loss can reduce it under § 5(3), but cannot reduce wages. Unlisted shares are not included.
-/

namespace CzGlobal.Capital
open TaxKernel TaxKernel.Global

/-- ZDP § 10 odst. 1 písm. b) bod 2, odst. 4; § 4 odst. 1 písm. t), u): securities, subject to the aggregate-proceeds and holding-period exemptions. -/
def p10czSec : StackRule :=
  { name := "Daň z příjmů fyzických osob: prodej cenných papírů (§ 10)",   statute := "zákon 586/1992 Sb. § 5 odst. 3; § 10 odst. 1 písm. b), odst. 4; § 4 odst. 1 písm. t) (aggregate annual proceeds up to CZK 100,000), u) (exempt after 3 years); rates § 16 (1.x model)",   gainKinds := [.listedShares, .bonds], gainRule := { exemptAfterMonths := 37 }, into := .capitalGains }
/-- ZDP § 10 odst. 1 písm. b) bod 1; § 4 odst. 1 písm. a) (2 years' residence), písm. b) (10 years) -/
def p10czRe : StackRule :=
  { name := "Daň z příjmů fyzických osob: prodej nemovitých věcí (§ 10)",   statute := "zákon 586/1992 Sb. § 5 odst. 3; § 10 odst. 1 písm. b), odst. 4; § 4 odst. 1 písm. a) (main home, 2 years' residence), písm. b) (exempt after 10 years); rates § 16 (1.x model)",   gainKinds := [.home, .realEstate, .land], gainRule := { exemptAfterMonths := 121, mainHomeExempt := true }, into := .capitalGains }

/-- 2 Dec 2026: ZDP § 10 odst. 1 písm. c) (transfer of a share in a business corporation that is not a security), odst. 4;
§ 4 odst. 1 písm. q) of the text of 1.7.2025 (písm. r) in 2026): exempt only «přesahuje-li doba mezi jeho nabytím a úplatným převodem dobu 5 let». -/
def p10czShare : StackRule :=
  { name := "Daň z příjmů fyzických osob: převod podílu v obchodní korporaci (§ 10)",   statute := "zákon 586/1992 Sb. § 5 odst. 3; § 10 odst. 1 písm. c), odst. 4; § 4 odst. 1 písm. q) / r) (exempt after 5 years); rates § 16 (1.x model)",   gainKinds := [.unlistedShares], gainRule := { exemptAfterMonths := 61 }, into := .capitalGains }

def p10czStack : List StackRule := [p10czSec, p10czShare, p10czRe]

def isSecurity (d : Disposal) : Bool :=
  d.kind == .listedShares || d.kind == .bonds

/-- ZDP § 4 odst. 1 písm. t): the CZK 100,000 test is the taxpayer's aggregate
securities proceeds for the tax period, not a per-disposal gain test. -/
def securityProceedsFor (ds : List Disposal) (person : Nat) : Int :=
  isum ((ds.filter fun d => isSecurity d && d.person == person).map (fun d => pos d.proceeds))

private def securityDay? (text : String) : Option Nat := do
  let key ← dateKey? text
  let year := key / 10000
  let month := key / 100 % 100
  let days := if month == 2 then (if isLeapYear year then 29 else 28)
              else if [4, 6, 9, 11].contains month then 30 else 31
  guard (year > 0 && key % 100 ≤ days)
  return key

private def pastSecurityAnniversary (g : CanonGlobal) (facts : Lean.Json) : Bool := Id.run do
  let some bought := securityDay? (TaxKernel.K.«acquired».str facts (TaxKernel.K.«acquisitionDate».str facts)) | return false
  let some sold := securityDay? (TaxKernel.K.«date».str facts (TaxKernel.K.«date».str g.raw)) | return false
  return sold > bought + 30000  -- §4(1)(u): „přesáhne-li … dobu 3 let“, not on the anniversary.

private def securityCapUnpriced (g : CanonGlobal) : Bool := Id.run do
  if TaxKernel.K.«year».nat g.raw g.household.year != 2025 then return false
  let sales := g.disposals.zip (TaxKernel.K.«disposals».arr g.raw).toList
  let eligible := sales.filter fun (sale, facts) => isSecurity sale && !TaxKernel.K.«czSecurityBusinessExclusion».bool facts &&
    (pastSecurityAnniversary g facts || p10czSec.gainRule.exempt sale)
  return eligible.any fun (sale, _) => Id.run do
    if securityProceedsFor g.disposals sale.person ≤ 100000 then return false
    let potential := sales.filter fun (other, facts) => other.person == sale.person &&
      ((isSecurity other && !TaxKernel.K.«czSecurityBusinessExclusion».bool facts &&
        (pastSecurityAnniversary g facts || p10czSec.gainRule.exempt other)) ||
        [.unlistedShares, .business, .other].contains other.kind)
    -- §4(3), 2025: „přesahuje 40 000 000 Kč“; mixed legacy gains do not give gross proceeds.
    return g.household.capitalGains > 0 || isum (potential.map fun (other, _) => pos other.proceeds) > 40000000

/-- ZDP § 4 odst. 1 písm. t), u), 2025 and 2026: private securities disposals.
`disposals[].czSecurityBusinessExclusion` states that the security is business property,
or falls within the statutory period after cessation of the relevant independent activity.
Such a security receives neither the proceeds exemption nor the holding-period exemption.
For listed shares and bonds the period is three years; kmenové listy are outside these kinds.
Source: e-Sbírka /sb/1992/586/2025-10-01 and /2026-01-01, § 4 odst. 1 písm. t), u);
URL, hashes, operative words and conditions: global/owners/CZ/LAW.md. -/
def applySecurityProceedsExemption (g : CanonGlobal) : CanonGlobal :=
  { g with disposals := g.disposals.zipIdx.map fun (d, i) =>
      let facts := (TaxKernel.K.«disposals».arr g.raw).toList.getD i Lean.Json.null
      -- ZDP § 7a(1)(b)(1),(4): „příjmy od daně osvobozené“ are not counted as taxable receipts.
      if TaxKernel.K.«incomeTaxExempt».bool facts then { d with proceeds := 0, cost := 0, costs := 0 }
      else if isSecurity d && TaxKernel.K.«czSecurityBusinessExclusion».bool facts then { d with heldMonths := 0 }
      else if isSecurity d && securityProceedsFor g.disposals d.person ≤ 100000 then
        { d with proceeds := 0, cost := 0, costs := 0 }
      else if isSecurity d && pastSecurityAnniversary g facts then
        { d with proceeds := 0, cost := 0, costs := 0 }
      else d }

def disposalSlices (model : GlobalModel) (rules : List StackRule) (args : List String)
    (input : CanonGlobal) : List StackSlice := Id.run do
  if input.entity == .company || input.disposals.isEmpty then return []
  let assessed := applySecurityProceedsExemption input
  let mut household := householdWithIncomeRecords input (model.route input)
  let mut before := model.pit args household
  let mut slices := #[]
  let mut priced := true
  for rule in rules do
    if (rule.items assessed).isEmpty then continue
    priced := priced && (rule.unplaced household.adults.length assessed).isEmpty
    let amounts := rule.amounts household.adults.length assessed
    let mut raw := household.raw
    if priced then
      for (person, basis) in amounts do
        let receipts := isum ((assessed.disposals.filter fun sale => sale.person == person &&
          rule.gainKinds.contains sale.kind && !rule.gainRule.exempt sale).map (fun sale => pos sale.proceeds))
        -- ZDP § 5(3), § 10(4): net by seller and kind; § 7a(1)(b)(4) tests receipts rather than the gain.
        raw := jsonAddAdult (jsonAddAdult raw person "czDisposalBase" basis) person "czDisposalReceipts" receipts
    let after := if raw == household.raw then before else model.pit args { household with raw }
    slices := slices.push {
      rule, base := rule.base assessed, included := isum (amounts.map (·.2))
      before, after, event := rule.eventOf assessed, onDisposal := rule.onDisposalOf assessed, ok := priced, why := "disposal seller not identified in this household" }
    before := after
    household := { household with raw }
  return slices.toList

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "1100 gains stacked on the 1.x income tax (pass 10)", covers := [.pit],
     run := fun args g prev =>
       (disposalSlices base p10czStack args g).flatMap (·.charges) }]

def absent : List Absent :=
  []

def notes : List String := ["CZ 1100 gains stacked on the 1.x PIT, pass 10 (kernel 2.5.0)"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (disposalSlices base p10czStack args g).flatMap (·.unknown)
  ++ (if securityCapUnpriced g then ["1100 securities: the 2025 §4(3) annual exemption limit requires a proportional assessment across qualifying gross proceeds; any taxable portion above the limit is not included"] else [])
  ++ (if g.disposals.any (fun d => d.kind == .unlistedShares) then ["1100 gains: a share in a business corporation is exempt only after 5 years (§ 4 odst. 1 písm. q) of the 2025 text, r) in 2026); the shortening of the period and the § 4 odst. 3 limit are not applied"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard p10czStack.length == 3

end CzGlobal.Capital
