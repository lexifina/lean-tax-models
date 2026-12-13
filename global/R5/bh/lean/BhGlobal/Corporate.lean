import TaxKernel.Global
import R5Common
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# Bahrain 2025: income tax on oil companies (1200)

Legislative Decree No 22 of 1979 (Income Tax Law, replacing Decree 80/1955), Legislation & Legal Opinion Commission
English text published May 2024 (`lloc.gov.bh/FullEn/L2279.docx`, saved `law/lloc_FullEn_L2279.txt`): art. 2: income tax at "forty-six per cent (46%)" of each
taxable year's income of a company, wherever established, that directly explores for or produces crude oil (art. 1:
petroleum incl. condensate). Computed for a company flagged `oil`; other companies
bear no income tax under this law (no general corporate income tax).
Legislative Decree No 11 of 2024 (LLOC English June 2025, `law/lloc_FullEn_L1124.txt`): a domestic minimum top-up tax at
the "Minimum Rate ... fifteen percent (15%)" (art. 1) on constituent entities of multinational groups within its scope,
from fiscal years starting 1/1/2025. Computed at model level when `company.mneGroupRevenueEur` meets the art. 3 C revenue
test ("equal or exceeds EUR 750 million ... for at least two of the four Fiscal Years immediately preceding"; a number is
the revenue of each of those years, an array one figure per year): art. 9 A-C, tax = (15 % - ETR) x (net income -
substance-based income exclusion), ETR = covered taxes / net income (art. 8 A); the line's profit is the net GloBE
income and the oil income tax the covered tax; art. 10 exclusion: payroll (`company.payroll`) and the carrying value of
tangible assets (`company.tangibleAssets`) at the transitional rates of the Model Rules art. 9.2 that art. 10 caps
(9.6 % and 7.6 % for 2025; 9.4 % and 7.4 % for 2026). Not applied: the art. 12 de minimis election, the art. 13 safe
harbour, joint ventures, investment entities and additional current tax.
**Grade B** (official commission's English translation; the Arabic Gazette text not read).
-/

namespace BhGlobal
open TaxKernel TaxKernel.Global R5Common

def it : CorpRegime := { name := "Income tax (oil companies)", sched := Schedule.flat 4600 }

-- provenance: property (well-formedness of the parameter record)
theorem it_valid : TaxKernel.Global.CorpRegime.wf it = true := by decide

/-- LD 22/1979 art. 1(d), 2 (LLOC English text, May 2024): the income tax is levied only on bodies directly engaged in
hydrocarbon exploration or production, on their income from hydrocarbon sales; the Decree-Law has no tax on payments
to non-residents, and the DMTT Decree-Law 11/2024 charges only a group top-up tax (no withholding provision). -/
def bhWht : Wht :=
  { name := "Withholding tax", rules := Wht.zeroOn [.dividend, .interest, .royalty, .services]
      "LD 22/1979 art. 1(d), 2: income tax only on hydrocarbon producers' income; no tax on payments abroad (LD 11/2024: top-up tax only)" }

-- provenance: property (well-formedness of the parameter record)
theorem bhWht_valid : TaxKernel.Global.Wht.wf bhWht = true := by decide

/-- LD 11/2024 art. 3 C: group revenue of at least EUR 750 million in at least two of the four preceding fiscal years. -/
def dmttRevenueTest (co : Lean.Json) : Bool :=
  let big (v : Lean.Json) : Bool := match v with
    | .num n => decide (numToInt n ≥ 750000000)
    | _ => false
  match co.getObjVal? TaxKernel.K.«mneGroupRevenueEur».name with
  | .ok (.arr a) => decide (((a.toList.take 4).filter big).length ≥ 2)
  | .ok v => big v
  | _ => false

/-- LD 11/2024 art. 8-10: the domestic minimum top-up tax of one Bahraini constituent entity (model level). -/
def dmttCharges (g : CanonGlobal) : List Charge :=
  let j := g.raw.getObjValD TaxKernel.K.«company».name
  let income := g.company.profit
  if !dmttRevenueTest j || income ≤ 0 then [] else
  let covered := if g.company.flags.contains "oil" then it.citTax g.company else 0
  let pBp : Int := if g.year ≤ 2025 then 960 else 940
  let tBp : Int := if g.year ≤ 2025 then 760 else 740
  let sbie := (pBp * pos g.company.payroll + tBp * pos (TaxKernel.K.«tangibleAssets».int j 0)) / 10000
  if covered * 10000 ≥ 1500 * income then [] else
  let taxable := pos (income - sbie)
  let tax := (1500 * income - covered * 10000) * taxable / (income * 10000)
  [flatCharge .cit "Domestic minimum top-up tax (Legislative Decree 11/2024)" tax (base := taxable)
    (statute := s!"Legislative Decree 11/2024 art. 1 (minimum rate 15 %), 3 C (group revenue EUR 750 million in two of the four preceding years), 8 A, 9 A-C ((15 % - ETR) x (net income - substance-based income exclusion)), 10 (payroll {pBp / 100}.{pBp % 100} %, tangible assets {tBp / 100}.{tBp % 100} %)")]

def corporate : Family :=
  { name := "1200 Income tax (Legislative Decree 22/1979)", covers := [.cit],
    run := fun _ g _ =>
      if g.entity != .company then [] else
      (if !g.company.flags.contains "oil" then [] else
      [it.citCharge g.company "Legislative Decree 22/1979 art. 2 (46 %, crude oil exploration and production)"])
      ++ dmttCharges g
      ++ bhWht.charges g.company }

def corporateUnsupported (g : CanonGlobal) : List String :=
  if g.entity != .company then [] else
  (if g.company.flags.contains "oil" then corpInputsUnread g false true true true else [])
  ++ (if dmttRevenueTest (g.raw.getObjValD TaxKernel.K.«company».name) then
        ["domestic minimum top-up tax (Legislative Decree 11/2024) at model level: profit as net GloBE income, the oil income tax as covered tax; de minimis (art. 12), safe harbour (art. 13), joint ventures, investment entities and additional current tax not applied"]
      else ["domestic minimum top-up tax on multinational groups (Legislative Decree 11/2024, 15 %): computed only with company.mneGroupRevenueEur (art. 3 C revenue test)"])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard it.citTax { profit := 1000000 } == 460000
#guard dmttRevenueTest (Lean.Json.mkObj [("mneGroupRevenueEur", Lean.toJson [800000000, 700000000, 760000000, 0])]) == true
#guard dmttRevenueTest (Lean.Json.mkObj [("mneGroupRevenueEur", Lean.toJson [800000000, 700000000, 0, 0])]) == false

end BhGlobal

-- B3 statute tests: begin (expected values: arithmetic on the rates printed in the saved official text, found by the build tools and reviewed by B3, applied by B4; not the model's output)
-- provenance: statute (law/lloc_FullEn_L2279.txt: "rbon liquids extracted from gas by other than ordinary oil field processes. Article- 2- Income tax shall be levied at the rate of forty-six per cent (46%) on the income derived in each taxab", quoted): 46 % of the profit; a company with profit 1,000,000 / 10,000,000 and no other item owes 460,000 / 4,600,000
#guard BhGlobal.it.citTax { profit := 1000000, turnover := 0 } == 460000
#guard BhGlobal.it.citTax { profit := 10000000, turnover := 0 } == 4600000
-- B3 statute tests: end
