import HrGlobal.Pit
import TaxKernel.WellFormed

/-!
# HR 2025: Porez na dobit (1200) and withholding on payments abroad

Source: official Narodne novine acts NN115/2016 art.9, NN121/2019 art.10, NN138/2020 art.4, NN114/2022 art.7 and NN114/2023 art.8; official PU amendment list through NN151/2025 (effective 1 January 2026, no change to art.28). Original pages, hashes, dated operative words and conditions: SG1/HR_rate_boundary_20261127/evidence.json.
* NN115/2016 art.9 (effective 2017): "12% ... prihodi do 3.000.000,00 kuna" and "18% ... prihodi jednaki ili veći od 3.000.000,01 kuna".
* NN121/2019 art.10 (effective 2020): 3.000.000,00/3.000.000,01 -> 7.500.000,00/7.500.000,01 kuna.
* NN138/2020 art.4 (effective 2021): "12%" -> "10%".
* NN114/2022 art.7 (euro commencement): "prihodi do" 995.421,06 eura; upper limb "veći od 995.421,06 eura".
* NN114/2023 art.8 (periods from 1 January 2024): both 995.421,06 amounts -> "1.000.000,00 eura".
* 2025 and 2026: 10% through EUR1,000,000 inclusive; 18% above. Existing integer-euro input convention retained; fractional revenue, fiscal revenue classification, exempt entities and special regimes are not certified by this boundary change.


## 1200 withholding on payments abroad (pass 6)
Source: PwC Worldwide Tax Summaries, Croatia, Corporate - Withholding taxes, accessed 2025-05-14 (an archived copy; `law/pwc_wht_wb2025.txt`).
* non-treaty WHT to foreign legal entities: dividends 10 %; interest 15 %; royalties / IP fees 15 %


## 1200 Porez po odbitku (usluge): services (pass 8, grade B)
Source: Zakon o izmjenama Zakona o porezu na dobit, NN 114/2023 (`hr/law/nn2023_114_1613_dobit.txt`); PwC Worldwide Tax Summaries, Croatia, Corporate - Withholding taxes, accessed 2025-05-14 (an archived copy; `law/pwc_wht_wb2025.txt`).
* NN 114/2023 čl. 31 st. 12: 25 % on market research, tax and business consulting and audit services when paid to persons in states listed by the EU as non-cooperative and without a treaty
* PwC: these services are within Croatian withholding only in that case
-/

namespace HrGlobal.Corporate
open TaxKernel TaxKernel.Global

def cit : CorpRegime :=
  { name := "Porez na dobit",   sched := Schedule.flat 1800,   smallTurnover := 1000000,   smallSched := Schedule.flat 1000 }

-- provenance: property (well-formedness of the parameter record)
theorem cit_valid : TaxKernel.Global.CorpRegime.wf cit = true := by decide

def citStatute : String := "Zakon o porezu na dobit čl. 28 st. 1: 10 % za prihode do 1.000.000,00 eura; 18 % za prihode veće od 1.000.000,00 eura; NN115/2016 čl.9, NN121/2019 čl.10, NN138/2020 čl.4, NN114/2022 čl.7, NN114/2023 čl.8 (razdoblja od 1.1.2024); NN151/2025 ne mijenja čl.28, od 1.1.2026"

/-- Zakon o porezu na dobit čl. 31 (dividends 10 %, interest and royalties 15 %) -/
def p6wht : Wht :=
  { name := "withholding tax on payments abroad", rules := [
    { kind := .dividend, toCompany := none, minStakeBp := 0, rateBp := 1000, statute := "Zakon o porezu na dobit čl. 31 (dividends 10 %, interest and royalties 15 %)" },   { kind := .interest, toCompany := none, minStakeBp := 0, rateBp := 1500, statute := "Zakon o porezu na dobit čl. 31 (dividends 10 %, interest and royalties 15 %)" },   { kind := .royalty, toCompany := none, minStakeBp := 0, rateBp := 1500, statute := "Zakon o porezu na dobit čl. 31 (dividends 10 %, interest and royalties 15 %)" }] }

-- provenance: property (well-formedness of the parameter record)
theorem p6wht_valid : TaxKernel.Global.Wht.wf p6wht = true := by decide

/-- Zakon o porezu na dobit čl. 31 (izmjena NN 114/2023, st. 12) -/
def p8wht2 : Wht :=
  { name := "Porez po odbitku (usluge)", rules := [
    { kind := .services, toCompany := none, minStakeBp := 0, rateBp := 0, statute := "Zakon o porezu na dobit čl. 31 (NN 114/2023): consulting, market research and audit services bear withholding (25 %) only when paid to EU non-cooperative jurisdictions; none otherwise" }] }

-- provenance: property (well-formedness of the parameter record)
theorem p8wht2_valid : TaxKernel.Global.Wht.wf p8wht2 = true := by decide

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "1200 Porez na dobit", covers := [.cit],
     run := fun args g prev =>
       (if g.entity == .company then [cit.citCharge g.company citStatute] else []) },
   { name := "1200 withholding on payments abroad (pass 6)", covers := [.cit],
     run := fun args g prev =>
       (if g.entity == .company then p6wht.charges g.company else []) },
   { name := "1200 Porez po odbitku (usluge) (pass 8)", covers := [.cit],
     run := fun args g prev =>
       (if g.entity == .company then p8wht2.charges g.company else []) }]

def absent : List Absent :=
  []

def notes : List String := ["HR 1200: NN 114/2023 (tax periods from 1.1.2024); full article via the unofficial consolidation", "HR 1200 withholding: PwC WWTS Corporate - Withholding taxes, 2025-05-14 (an archived copy) (grade B)", "HR 1200 withholding pass 8 (services): NN 114/2023; 2025-05-14 (grade B)"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if g.entity == .company && g.company.interestExpense > 0 then ["interest limitation (ATAD art. 4 transposition) not modelled"] else [])
  ++ (if g.entity == .company then ["group regimes, CFC, transfer pricing and treaties out of scope"] else [])
  ++ (if g.entity == .company then ["1200 withholding: EU parent-subsidiary / interest-royalty exemptions and the higher tax-haven rates not modelled"] else [])
  ++ (if g.entity == .company && g.company.paymentsAbroad.any (·.kind == .services) then ["1200 withholding: services are taken as paid to a cooperative jurisdiction (0); 25 % for EU-listed non-cooperative jurisdictions not applied"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard cit.citTax { profit := 100000, turnover := 10000000 } == 18000
#guard cit.citTax { profit := 1000000, turnover := 10000000 } == 180000
#guard cit.citTax { profit := 100000, turnover := 999999 } == 10000
#guard cit.citTax { profit := 100000, turnover := 1000000 } == 10000
#guard cit.citTax { profit := 100000, turnover := 1000001 } == 18000
#guard p6wht.amount { kind := .dividend, amount := 100000, toCompany := true, stakeBp := 0 } == 10000
#guard p6wht.amount { kind := .interest, amount := 100000, toCompany := true, stakeBp := 0 } == 15000
#guard p6wht.amount { kind := .royalty, amount := 100000, toCompany := true, stakeBp := 0 } == 15000
#guard p8wht2.amount { kind := .services, amount := 100000, toCompany := true, stakeBp := 0 } == 0
#guard p8wht2.amount { kind := .services, amount := 100000, toCompany := false, stakeBp := 0 } == 0

end HrGlobal.Corporate
