import LcGlobal.Pit
import TaxKernel.WellFormed

/-!
# Saint Lucia 2025: income tax on companies (1200)

Source: Income Tax Act Cap. 15.02, Revised Laws of Saint Lucia (2023), attorneygeneralchambers.com (`lc/law/ita_s80.txt`,
`lc/law/ita_sch3.txt`, fetched 2026-11-21; Schedule 5 page held by the 1.x builder, `world/B13-caribbean/lc/law/
schedule-5.txt`). Grade A.
* s. 80 (1): tax charged "at the rates specified in Schedule 5"; Sched. 5 para 2 (a) (vi): companies "for income year
  2005 and subsequent income years-30%" (para (aa): the reduced rates need no arrears; assumed met).
* s. 80 (2) (b), Sched. 3 para 3 (S.I. 59/2010): payments to non-residents of royalty, management charges, commission
  or fee, premiums and other income payments 25 %; interest or discount 15 %; "final liability". Dividends excluded
  (para 1 (1) (g) (i)).

**Pass 7 (2026-11-21), withholding on payments abroad:** dividends are excluded from Sched. 3 (para 1 (1) (g) (i)): a cited 0.
-/

namespace LcGlobal.Corporate
open TaxKernel TaxKernel.Global AmerCommon LcGlobal

def regime : CorpRegime :=
  { name := "Income tax (companies)", sched := Schedule.flat 3000 }

-- provenance: property (well-formedness of the parameter record)
theorem regime_valid : TaxKernel.Global.CorpRegime.wf regime = true := by decide

def citStatute : String := "Income Tax Act Cap. 15.02 s. 80 (1), Sched. 5 para 2 (a) (vi): 'for income year 2005 and subsequent income years-30%'"

def wht : Wht :=
  { name := "Withholding tax (non-residents)", rules := [{ kind := .interest, rateBp := 1500, statute := "ITA Cap. 15.02 Sched. 3 para 3 (b) (15 %)" }, { kind := .royalty, rateBp := 2500, statute := "ITA Cap. 15.02 Sched. 3 para 3 (a) (25 %)" }, { kind := .services, rateBp := 2500, statute := "ITA Cap. 15.02 Sched. 3 para 3 (a) (management charges, fees: 25 %)" }, { kind := .dividend, rateBp := 0, statute := "ITA Cap. 15.02 Sched. 3 para 1 (1) (g) (i) (S.I. 59/2010): dividends excluded: none withheld" }] }

-- provenance: property (well-formedness of the parameter record)
theorem wht_valid : TaxKernel.Global.Wht.wf wht = true := by decide

def citF : Family := corpFamily "1200 Income tax (companies)" (fun _ => regime) (fun _ => citStatute) wht (fun _ => [])

def families : List Family := [citF]

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  when (g.entity == .company) "losses brought forward, interest limitation and participation exemptions not modelled: taxable profit = profit + add-backs − exempt income"

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard regime.citTax { profit := 1000000 } == 300000
#guard wht.amount { kind := .interest, amount := 1000000 } == 150000
#guard wht.amount { kind := .royalty, amount := 1000000 } == 250000
#guard wht.amount { kind := .services, amount := 1000000 } == 250000
#guard wht.amount { kind := .dividend, amount := 1000000 } == 0

end LcGlobal.Corporate

-- B3 statute tests: begin (expected values: arithmetic on the rates printed in the saved official text, found by the build tools and reviewed by B3; not the model's output)
-- provenance: statute (law/ird_a-z_of_taxes_2025-09-07.txt: "the commencement of this Act - (i) for income year 2003-33% (ii) for income year 2004 – 32% (iii) for income year 2005 and subsequent income years – 30% (b) The rates specified in items (i)", quoted): 30 % of the profit; a company with profit 1,000,000 / 10,000,000 and no other item owes 300,000 / 3,000,000
#guard LcGlobal.Corporate.regime.citTax { profit := 1000000, turnover := 0 } == 300000
#guard LcGlobal.Corporate.regime.citTax { profit := 10000000, turnover := 0 } == 3000000
-- B3 statute tests: end
