import MkGlobal.Pit
import TaxKernel.Global2
import TaxKernel.WellFormed

/-!
# MK 2025: Данок на добивка (1200) and withholding on payments abroad

Source: PwC Worldwide Tax Summaries, North Macedonia, Corporate - Taxes on corporate income, accessed 2025-05-21 (an archived copy; `mk/law/pwc_cit_wb2025.html`); Corporate - Withholding taxes, accessed 2025-05-14 (an archived copy; `mk/law/pwc_wht_wb2025.html`); sha256 in `law/SHA256SUMS`.
* CIT 10 % (PwC page reviewed 18 February 2025)
* WHT 10 % on listed income paid abroad (dividends, interest, royalties, ...)


## 1200 Данок по одбивка (технички услуги): services (pass 8, grade B)
Source: PwC Worldwide Tax Summaries, North Macedonia, Corporate - Withholding taxes, accessed 2025-05-14 (an archived copy; `law/pwc_wht_wb2025.txt`).
* 10 % on gross income from royalties and from technical services (managerial, technical, consulting)


## 1200 данок на добивка и данок по одбивка: 2025 text read (чл. 2, 21-22), A (gap pass, grade C)
Source: Службен весник на РСМ, Закон за данокот на добивка (112/2014 и измени) чл. 2 и 21-22, acts as published read from lexifina/north-macedonia-law (commit 214405c00).
* чл. 2: profit tax 10 %
* чл. 21-22: 10 % withheld on dividends, interest, royalties and management, consulting and technical services paid to foreign legal persons
-/

namespace MkGlobal.Corporate
open TaxKernel TaxKernel.Global

def cit : CorpRegime :=
  { name := "Данок на добивка",   sched := Schedule.flat 1000 }

-- provenance: property (well-formedness of the parameter record)
theorem cit_valid : TaxKernel.Global.CorpRegime.wf cit = true := by decide

def wht : Wht :=
  { name := "withholding tax on payments abroad", rules := [
    { kind := .dividend, toCompany := none, minStakeBp := 0, rateBp := 1000, statute := "Закон за данокот на добивка: 10 % (statute read, gap pass)" },   { kind := .interest, toCompany := none, minStakeBp := 0, rateBp := 1000, statute := "10 % (statute read, gap pass)" },   { kind := .royalty, toCompany := none, minStakeBp := 0, rateBp := 1000, statute := "10 % (statute read, gap pass)" }] }

-- provenance: property (well-formedness of the parameter record)
theorem wht_valid : TaxKernel.Global.Wht.wf wht = true := by decide

def citStatute : String := "Закон за данокот на добивка (10 %)"

/-- Закон за данокот на добивка (withholding on non-residents) -/
def p8wht2 : Wht :=
  { name := "Данок по одбивка (технички услуги)", rules := [
    { kind := .services, toCompany := none, minStakeBp := 0, rateBp := 1000, statute := "Закон за данокот на добивка: 10 % on fees for managerial, technical and consulting services" }] }

-- provenance: property (well-formedness of the parameter record)
theorem p8wht2_valid : TaxKernel.Global.Wht.wf p8wht2 = true := by decide

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "1200 Данок на добивка", covers := [.cit],
     run := fun args g prev =>
       (if g.entity == .company then [cit.citCharge g.company citStatute] else [])
       ++ (if g.entity == .company then wht.charges g.company else []) },
   { name := "1200 Данок по одбивка (технички услуги) (pass 8)", covers := [.cit],
     run := fun args g prev =>
       (if g.entity == .company then p8wht2.charges g.company else []) }]

def absent : List Absent :=
  []

def notes : List String := ["MK 1200: PwC, last reviewed 18 February 2025", "MK 1200 withholding pass 8 (services): 2025-05-14 (grade B)", "MK gap pass: 1200 данок на добивка и данок по одбивка: 2025 text read (чл. 2, 21-22), A"]

def serviceNotes (g : CanonGlobal) : List String :=
  if g.entity != .company then [] else
    (if g.company.paymentsAbroad.any (fun payment => payment.kind == .services && payment.amount > 0 && payment.toCompany) then
      ["1200 national withholding on company service payments (чл. 21–23): indicative amount; service class, payment by an MK resident or borne by an MK permanent establishment, recipient and treaty relief conditions are not established"] else [])
    ++ (if g.company.paymentsAbroad.any (fun payment => payment.kind == .services && payment.amount > 0 && !payment.toCompany) then
      ["1100 withholding on individual service payments: indicative amount; the recipient's personal income tax classification and treaty conditions are not established"] else [])

def interestNotes (g : CanonGlobal) : List String :=
  if g.entity == .company && g.company.interestExpense > 0 then
    ["1200 interest deductibility (Закон за данокот на добивка, чл. 15): adjustment for qualifying nonresident shareholder loans is not computed by the standalone model"] else []

def datedNotes (model : DatedModel) : DatedModel :=
  { model with years := model.years.map fun yearModel =>
    { yearModel with unsupported := fun args g => yearModel.unsupported args g ++ serviceNotes g ++ interestNotes g } }

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  interestNotes g
  ++ (if g.entity == .company then ["group regimes, CFC, transfer pricing and treaties out of scope"] else [])
  ++ serviceNotes g

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard cit.citTax { profit := 100000, turnover := 10000000 } == 10000
#guard cit.citTax { profit := 1000000, turnover := 10000000 } == 100000
#guard wht.amount { kind := .dividend, amount := 100000, toCompany := true, stakeBp := 0 } == 10000
#guard wht.amount { kind := .interest, amount := 100000, toCompany := true, stakeBp := 0 } == 10000
#guard wht.amount { kind := .royalty, amount := 100000, toCompany := true, stakeBp := 0 } == 10000
#guard p8wht2.amount { kind := .services, amount := 100000, toCompany := true, stakeBp := 0 } == 10000
#guard p8wht2.amount { kind := .services, amount := 100000, toCompany := false, stakeBp := 0 } == 10000

end MkGlobal.Corporate
