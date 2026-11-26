import CzGlobal.Pit
import TaxKernel.Global2

/-!
# CZ 2025: Capital family not reached (incomplete)

* 1100 Gains of individuals on shares and property (disposals) (zákon 586/1992 Sb. § 4 (1) písm. b, w, § 10): tried the gains provisions were not read (the 1.x model may tax the household's own `capitalGains`; the extra disposals are not routed); would unlock: the act's gains articles as in force 2025 (holding periods, main-home exemption, rate or routing into the 1.x model)


## 1100 gains of individuals stacked on the 1.x income tax (kernel 2.5.0 StackRule)
Source: Zákon o daních z příjmů 586/1992 Sb., znění od 1. 7. 2025; kernel 2.5.0 StackRule.
* § 4 odst. 1 písm. a): the sale of a family house or flat in which the seller lived for at least 2 years immediately before the sale is exempt
* § 4 odst. 1 písm. b): other real estate is exempt where more than 10 years pass between acquisition and sale; písm. t): aggregate annual securities proceeds up to CZK 100,000; písm. u): securities where more than 3 years pass
* § 10 odst. 1 písm. b), odst. 4: other gains are 'ostatní příjmy', proceeds less the acquisition price, in the general base taxed at 15 % / 23 % (§ 16)
* the net gain enters the 1.x line as the seller's wage (`into := .wages`): the 1.x model taxes wages in full at the § 16 scale on the total base (employee contributions are not in its income tax); unlisted shares are left out (s.r.o. shares: 5-year test not separable)
-/

namespace CzGlobal.Capital
open TaxKernel TaxKernel.Global

/-- ZDP § 10 odst. 1 písm. b) bod 2, odst. 4; § 4 odst. 1 písm. t), u): securities, subject to the aggregate-proceeds and holding-period exemptions. -/
def p10czSec : StackRule :=
  { name := "Daň z příjmů fyzických osob: prodej cenných papírů (§ 10)",   statute := "zákon 586/1992 Sb. § 10 odst. 1 písm. b), odst. 4; § 4 odst. 1 písm. t) (aggregate annual proceeds up to CZK 100,000), u) (exempt after 3 years); rates § 16 (1.x model)",   gainKinds := [.listedShares, .bonds], gainRule := { exemptAfterMonths := 37 }, into := .wages }
/-- ZDP § 10 odst. 1 písm. b) bod 1; § 4 odst. 1 písm. a) (2 years' residence), písm. b) (10 years) -/
def p10czRe : StackRule :=
  { name := "Daň z příjmů fyzických osob: prodej nemovitých věcí (§ 10)",   statute := "zákon 586/1992 Sb. § 10 odst. 1 písm. b), odst. 4; § 4 odst. 1 písm. a) (main home, 2 years' residence), písm. b) (exempt after 10 years); rates § 16 (1.x model)",   gainKinds := [.home, .realEstate, .land], gainRule := { exemptAfterMonths := 121, mainHomeExempt := true }, into := .wages }

def p10czStack : List StackRule := [p10czSec, p10czRe]

def isSecurity (d : Disposal) : Bool :=
  d.kind == .listedShares || d.kind == .bonds

/-- ZDP § 4 odst. 1 písm. t): the CZK 100,000 test is the taxpayer's aggregate
securities proceeds for the tax period, not a per-disposal gain test. -/
def securityProceedsFor (ds : List Disposal) (person : Nat) : Int :=
  isum ((ds.filter fun d => isSecurity d && d.person == person).map (fun d => pos d.proceeds))

/-- ZDP § 4 odst. 1 písm. t), u), 2025 and 2026: private securities disposals.
`disposals[].czSecurityBusinessExclusion` states that the security is business property,
or falls within the statutory period after cessation of the relevant independent activity.
Such a security receives neither the proceeds exemption nor the holding-period exemption.
For listed shares and bonds the period is three years; kmenové listy are outside these kinds.
Source: e-Sbírka /sb/1992/586/2025-10-01 and /2026-01-01, § 4 odst. 1 písm. t), u);
URL, hashes, operative words and conditions: global/owners/CZ/LAW.md. -/
def applySecurityProceedsExemption (g : CanonGlobal) : CanonGlobal :=
  { g with disposals := g.disposals.zipIdx.map fun (d, i) =>
      let businessExclusion := boolField ((arrField g.raw "disposals").toList.getD i Lean.Json.null)
        "czSecurityBusinessExclusion"
      if isSecurity d && businessExclusion then { d with heldMonths := 0 }
      else if isSecurity d && securityProceedsFor g.disposals d.person ≤ 100000 then
        { d with proceeds := d.cost + d.costs }
      else d }

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "1100 gains stacked on the 1.x income tax (10)", covers := [.pit],
     run := fun args g prev =>
       stackCharges base.pit base.route p10czStack args (applySecurityProceedsExemption g) }]

def absent : List Absent :=
  []

def notes : List String := ["CZ 1100 gains stacked on the 1.x PIT, (kernel 2.5.0)"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if !(stackUnknown base.pit base.route p10czStack args g).isEmpty then ["1100 gains: a stacked rule could not be priced on the 1.x line (incomplete)"] else [])
  ++ (if g.disposals.any (fun d => d.kind == .unlistedShares) then ["1100 gains: unlisted shares (an s.r.o. share is not a security: 5-year test of § 4 odst. 1 písm. r)) are not modelled (incomplete)"] else [])

#guard p10czStack.length == 2

end CzGlobal.Capital
