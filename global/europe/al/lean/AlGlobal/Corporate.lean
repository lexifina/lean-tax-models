import AlGlobal.Pit
import TaxKernel.WellFormed

/-!
# AL 2025: Tatimi mbi fitimin (1200) and withholding on payments abroad

Source: PwC Worldwide Tax Summaries, Albania, Corporate - Taxes on corporate income, accessed 2025-07-08 (an archived copy; `al/law/pwc_cit_wb2025.html`); the official act (qbz.gov.al ELI) is served by a script-only page; sha256 in `law/SHA256SUMS`.
* CIT 15 % (PwC page reviewed 30 June 2025)
* 5 % CIT: software production / development registered by 31.12.2023, to 31.12.2025; agricultural co-operation and agro-tourism 5 % to 2029


## 1200 Withholding tax (services): services (pass 8, grade B)
Source: PwC Worldwide Tax Summaries, Albania, Corporate - Withholding taxes, accessed 2026-11-21 (live page; `law/pwc_wht_live.txt`).
* 15 % of the gross fee for technical or managerial services, installation, assembly or supervision; also on pay to managers and board members
-/

namespace AlGlobal.Corporate
open TaxKernel TaxKernel.Global

def cit : CorpRegime :=
  { name := "Tatimi mbi fitimin", sched := Schedule.flat 1500,
    -- Ligji 29/2023 neni 69(1)(dh), 2025/2026: "me të ardhura bruto deri 14 milionë lekë në vit,
    -- norma e tatimit mbi të ardhurat 0% ... deri më 31 dhjetor 2029"; neni 41: "... është 15%".
    -- DPT consolidation including 81/2025 (11.12.2025), held exchange/law/AL/AL_income_29_2023.pdf,
    -- SHA256 46b7391bd5a4fd726a012ddad835fab5a358f5c89e4671ef22e6d0d3a63ad10f.
    smallTurnover := 14000000, smallSched := Schedule.flat 0 }

-- provenance: property (well-formedness of the parameter record)
theorem cit_valid : TaxKernel.Global.CorpRegime.wf cit = true := by decide

def wht : Wht :=
  { name := "withholding tax on payments abroad", rules := [
    { kind := .dividend, toCompany := none, minStakeBp := 0, rateBp := 800, statute := "Ligji 29/2023: 8 % on dividends (PwC)" },   { kind := .interest, toCompany := none, minStakeBp := 0, rateBp := 1500, statute := "15 % (PwC)" },   { kind := .royalty, toCompany := none, minStakeBp := 0, rateBp := 1500, statute := "15 % (PwC)" }] }

-- provenance: property (well-formedness of the parameter record)
theorem wht_valid : TaxKernel.Global.Wht.wf wht = true := by decide

def citStatute : String := "Ligji 29/2023 neni 69(1)(dh): të ardhura bruto deri 14 milionë lekë në vit, 0% deri 31.12.2029; neni 41: 15% mbi kufirin; 2025/2026"

/-- Ligji për tatimin mbi të ardhurat (withholding on non-residents) -/
def p8wht2 : Wht :=
  { name := "Withholding tax (services)", rules := [
    { kind := .services, toCompany := none, minStakeBp := 0, rateBp := 1500, statute := "Law on income tax: 15 % of the gross fee for technical or managerial services, installation, assembly or supervision" }] }

-- provenance: property (well-formedness of the parameter record)
theorem p8wht2_valid : TaxKernel.Global.Wht.wf p8wht2 = true := by decide

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "1200 Tatimi mbi fitimin", covers := [.cit],
     run := fun args g prev =>
       (if g.entity == .company then [cit.citCharge g.company citStatute] else [])
       ++ (if g.entity == .company then wht.charges g.company else []) },
   { name := "1200 Withholding tax (services) (pass 8)", covers := [.cit],
     run := fun args g prev =>
       (if g.entity == .company then p8wht2.charges g.company else []) }]

def absent : List Absent :=
  []

def notes : List String := ["AL 1200: PwC, last reviewed 30 June 2025", "AL 1200 withholding pass 8 (services): 2026-11-21 (grade B)"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if g.entity == .company && g.company.interestExpense > 0 then ["interest limitation (ATAD art. 4 transposition) not modelled"] else [])
  ++ (if g.entity == .company then ["group regimes, CFC, transfer pricing and treaties out of scope"] else [])
  ++ (if g.entity == .company && g.company.paymentsAbroad.any (·.kind == .services) then ["1200 withholding: services are taken as technical or management services; others not separated"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard cit.citTax { profit := 100000, turnover := 10000000 } == 0
#guard cit.citTax { profit := 1000000, turnover := 10000000 } == 0
#guard cit.citTax { profit := 1000000, turnover := 14000000 } == 0
#guard cit.citTax { profit := 1000000, turnover := 14000001 } == 150000
#guard wht.amount { kind := .dividend, amount := 100000, toCompany := true, stakeBp := 0 } == 8000
#guard wht.amount { kind := .interest, amount := 100000, toCompany := true, stakeBp := 0 } == 15000
#guard wht.amount { kind := .royalty, amount := 100000, toCompany := true, stakeBp := 0 } == 15000
#guard p8wht2.amount { kind := .services, amount := 100000, toCompany := true, stakeBp := 0 } == 15000
#guard p8wht2.amount { kind := .services, amount := 100000, toCompany := false, stakeBp := 0 } == 15000

end AlGlobal.Corporate
