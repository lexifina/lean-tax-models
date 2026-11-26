import McGlobal.Pit

/-!
# MC 2025: Corporate family not reached (incomplete)

* 1200 Corporate income tax (Impôt sur les bénéfices (Ordonnance souveraine n° 3.152 du 19 mars 1964), 25 %): tried legimonaco.mc not captured; would unlock: the ISB ordinance in force 2025
* 1200 Withholding on payments abroad (statutory withholding on dividends, interest, royalties): tried legimonaco.mc not captured; would unlock: the ISB ordinance in force 2025


## 1200 Impôt sur les bénéfices
Source: Ordonnance Souveraine n° 3.152 du 19 mars 1964 instituant un impôt sur les bénéfices, Legimonaco, archived copy.
* art. 1: the tax falls on a) enterprises with an industrial or commercial activity in Monaco "lorsque leur chiffre d'affaires provient à concurrence de 25 % au moins, d'opérations faites ... en dehors du territoire monégasque", b) companies whose Monaco activity is collecting royalties from patents, trademarks, processes or literary and artistic property
* art. 21: "À compter du 1er janvier 2022, le taux normal est fixé à 25 %"
* a company below the 25 % test owes no profits tax: the model books none for it


## 1200 withholding still incomplete
* OS n° 3.152 (profits tax) read: it contains no withholding on payments abroad; no Monegasque text stating the absence of withholding was found
* would unlock: a Monegasque official text listing the taxes levied (Département des Finances) to cite the absence

## Ordinary industrial or commercial activity in Monaco, 2025 and 2026
Ordonnance Souveraine n° 3.152, art. 1(1)(a): « leur chiffre d'affaires provient à concurrence de 25 % au moins, d'opérations faites - directement ou par personne interposée - en dehors du territoire monégasque ». Art. 3 covers goods destined for abroad and services or rights used abroad; on-site retail cash sales in Monaco are not foreign operations. Classify external receipts under those rules with the sales field `export`. Use total annual turnover when supplied; absent a separate total, the itemised sales represent the turnover. With partial sales, only decide the threshold when allocating the balance all domestically or all abroad gives the same answer. This test does not decide the separate rights-collection limb in art. 1(1)(b).
-/

namespace McGlobal.Corporate
open TaxKernel TaxKernel.Global

def mcTurnoverScope (company : Company) : Option Bool :=
  let listed := company.sales.foldl (fun total sale => total + sale.net) 0
  let external := (company.sales.filter (·.exported)).foldl (fun total sale => total + sale.net) 0
  let turnover := if company.turnover == 0 then listed else company.turnover
  if turnover ≤ 0 || listed > turnover || company.sales.any (fun sale => sale.net < 0) then none
  else if 4 * external ≥ turnover then some true
  else if 4 * (external + turnover - listed) < turnover then some false
  else none

def mcIsbScope (company : Company) : Bool := mcTurnoverScope company == some true

def mcIsbNotes (entity : CanonGlobal) : List String :=
  if entity.entity == .company && (mcTurnoverScope entity.company).isNone then
    ["ISB art. 1(1)(a): external turnover is not sufficiently specified relative to total turnover; no charge determined on this basis"]
  else []

/-- Ordonnance Souveraine n° 3.152 du 19 mars 1964 art. 1 a), art. 21 (25 % from 1.1.2022) -/
def p9cit : CorpRegime :=
  { name := "Impôt sur les bénéfices", sched := Schedule.flat 2500 }

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "1200 Impôt sur les bénéfices (9)", covers := [.cit],
     run := fun args g prev =>
       (if g.entity == .company && mcIsbScope g.company then [p9cit.citCharge g.company "Ordonnance Souveraine n° 3.152 du 19 mars 1964 art. 1 a), art. 21 (25 % from 1.1.2022)"] else []) }]

def absent : List Absent :=
  []

def notes : List String := ["MC 1200 Impôt sur les bénéfices Legimonaco, copy of 2026-05-08"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if g.entity == .company then ["1200 Withholding on payments abroad: not modelled (incomplete: legimonaco.mc not captured)"] else [])
  ++ (if g.entity == .company then ["the 25 % test is read on the exported share of the company's sales; royalty-collecting companies (art. 1 b)) and the option of other companies are not tested"] else [])
  ++ mcIsbNotes g

#guard p9cit.citTax { profit := 100000, turnover := 10000000 } == 25000
#guard p9cit.citTax { profit := 0, turnover := 10000000 } == 0
#guard mcIsbScope { sales := [{ good := .other, net := 75, exported := false }, { good := .other, net := 25, exported := true }] } == true
#guard mcIsbScope { sales := [{ good := .other, net := 76, exported := false }, { good := .other, net := 24, exported := true }] } == false
#guard mcTurnoverScope { turnover := 100000, sales := [{ good := .other, net := 24999, exported := true }] } == none
#guard mcTurnoverScope { turnover := 100000, sales := [{ good := .other, net := 25000, exported := true }] } == some true

end McGlobal.Corporate
