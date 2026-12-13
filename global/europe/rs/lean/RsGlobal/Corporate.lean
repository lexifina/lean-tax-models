import RsGlobal.Pit
import TaxKernel.WellFormed

/-!
# RS 2025: Porez na dobit pravnih lica (1200) and withholding on payments abroad

Source: Zakon o porezu na dobit pravnih lica, consolidated text published by Paragraf (private publisher; the official Pravno-informacioni sistem is script-only), `rs/law/pdpl.html`; sha256 in `law/SHA256SUMS`.
* čl. 39: "Stopa poreza na dobit pravnih lica je proporcionalna i jednoobrazna. Stopa poreza na dobit pravnih lica iznosi 15%."


## 1200 withholding on payments abroad (pass 6)
Source: PwC Worldwide Tax Summaries, Serbia, Corporate - Withholding taxes, accessed 2025-07-15 (an archived copy; `law/pwc_wht_wb2025.txt`).
* non-treaty WHT 20 %: dividends, interest, royalties, some services, rents; 25 %: interest, royalties to listed tax havens


## 1200 Porez po odbitku (usluge): services (pass 8, grade B)
Source: PwC Worldwide Tax Summaries, Serbia, Corporate - Withholding taxes, accessed 2025-07-15 (an archived copy; `law/pwc_wht_wb2025.txt`).
* 20 % on dividends, royalties, interest and on market research, accounting, audit and legal/business consulting fees; 25 % to tax havens


## 1200 porez na dobit and porez po odbitku: 2025 text read (čl. 39-40), A (gap pass, grade C)
Source: Službeni glasnik RS, official consolidations (pravno-informacioni-sistem.rs) read from lexifina/serbia-law: Zakon o porezu na dodatu vrednost `zakon/2004/84-25/clan-023.md` (version of 1.7.2018, unchanged to 2026), Zakon o porezu na dobit pravnih lica čl. 39-40 (commit a90dae4616).
* čl. 39: the rate of corporate income tax is 15 %
* čl. 40: 20 % withheld on dividends, shares in profit, royalties, interest, rents and market-research, accounting, audit and consulting services paid to non-residents; 25 % on payments to preferential-tax jurisdictions
-/

namespace RsGlobal.Corporate
open TaxKernel TaxKernel.Global

def cit : CorpRegime :=
  { name := "Porez na dobit pravnih lica",   sched := Schedule.flat 1500 }

-- provenance: property (well-formedness of the parameter record)
theorem cit_valid : TaxKernel.Global.CorpRegime.wf cit = true := by decide

def citStatute : String := "Zakon o porezu na dobit pravnih lica čl. 39 (15 %)"

/-- Zakon o porezu na dobit pravnih lica čl. 40 (20 %; 25 % to listed tax havens) -/
def p6wht : Wht :=
  { name := "withholding tax on payments abroad", rules := [
    { kind := .dividend, toCompany := some true, minStakeBp := 0, rateBp := 2000, statute := "Zakon o porezu na dobit pravnih lica čl. 40 st. 1 t. 1 (20 % WHT on dividends paid to non-resident legal entity)" },
    { kind := .dividend, toCompany := some false, minStakeBp := 0, rateBp := 1500, statute := "Zakon o porezu na dohodak građana čl. 8, 61, 64, 99 st. 1 t. 3 (15 % WHT on dividends paid to non-resident individual)" },
    { kind := .interest, toCompany := some true, minStakeBp := 0, rateBp := 2000, statute := "Zakon o porezu na dobit pravnih lica čl. 40 st. 1 t. 3 (20 % WHT on interest paid to non-resident legal entity; 25 % to preferential tax jurisdictions per st. 4)" },
    { kind := .interest, toCompany := some false, minStakeBp := 0, rateBp := 1500, statute := "Zakon o porezu na dohodak građana čl. 8, 61, 64, 99 st. 1 t. 3 (15 % WHT on interest paid to non-resident individual; dinar deposits & state/NBS bonds exempt per čl. 65)" },
    { kind := .royalty, toCompany := none, minStakeBp := 0, rateBp := 2000, statute := "Zakon o porezu na dobit pravnih lica čl. 40 (20 %; 25 % to listed tax havens)" },
    { kind := .rent, toCompany := some true, minStakeBp := 0, rateBp := 2000, statute := "Zakon o porezu na dobit pravnih lica čl. 40 st. 1 t. 4 (20 % WHT on rent/sublease of immovable & movable property in RS paid to non-resident legal entity; 25 % to preferential tax jurisdictions per st. 4)" },
    { kind := .rent, toCompany := some false, minStakeBp := 0, rateBp := 1500, statute := "Zakon o porezu na dohodak građana čl. 65v, 65g (20 % on 75 % = 15 % effective WHT on rental income paid to non-resident individual)" }] }

-- provenance: property (well-formedness of the parameter record)
theorem p6wht_valid : TaxKernel.Global.Wht.wf p6wht = true := by decide

/-- Zakon o porezu na dobit pravnih lica čl. 40 (withholding) -/
def p8wht2 : Wht :=
  { name := "Porez po odbitku (usluge)", rules := [
    { kind := .services, toCompany := none, minStakeBp := 0, rateBp := 2000, statute := "Zakon o porezu na dobit pravnih lica: 20 % on market research, accounting, audit and legal or business consulting services" }] }

-- provenance: property (well-formedness of the parameter record)
theorem p8wht2_valid : TaxKernel.Global.Wht.wf p8wht2 = true := by decide

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "1200 Porez na dobit pravnih lica", covers := [.cit],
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

def notes : List String := ["RS 1200: Paragraf consolidated text, current at fetch (2026-11)", "RS 1200 withholding: PwC WWTS Corporate - Withholding taxes, 2025-07-15 (an archived copy) (grade B)", "RS 1200 withholding pass 8 (services): 2025-07-15 (grade B)", "RS gap pass: 1200 porez na dobit and porez po odbitku: 2025 text read (čl. 39-40), A"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if g.entity == .company && g.company.interestExpense > 0 then ["thin capitalization (Zakon o porezu na dobit pravnih lica čl. 62: 4:1 related-party debt-to-equity limit, 10:1 for banks/financial leasing) not modelled"] else [])
  ++ (if g.entity == .company then ["group regimes, CFC, transfer pricing and treaties out of scope"] else [])
  ++ (if g.entity == .company then ["1200 withholding: EU parent-subsidiary / interest-royalty exemptions and the higher tax-haven rates not modelled"] else [])
  ++ (if g.entity == .company && g.company.paymentsAbroad.any (·.kind == .services) then ["1200 withholding: services are taken as the listed consulting/audit services; the 25 % tax-haven rate is not applied"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard cit.citTax { profit := 100000, turnover := 10000000 } == 15000
#guard cit.citTax { profit := 1000000, turnover := 10000000 } == 150000
#guard p6wht.amount { kind := .dividend, amount := 100000, toCompany := true, stakeBp := 0 } == 20000
#guard p6wht.amount { kind := .interest, amount := 100000, toCompany := true, stakeBp := 0 } == 20000
#guard p6wht.amount { kind := .royalty, amount := 100000, toCompany := true, stakeBp := 0 } == 20000
#guard p8wht2.amount { kind := .services, amount := 100000, toCompany := true, stakeBp := 0 } == 20000
#guard p8wht2.amount { kind := .services, amount := 100000, toCompany := false, stakeBp := 0 } == 20000
#guard p6wht.amount { kind := .rent, amount := 100000, toCompany := true, stakeBp := 0 } == 20000
#guard p6wht.amount { kind := .rent, amount := 100000, toCompany := false, stakeBp := 0 } == 15000
#guard p6wht.amount { kind := .dividend, amount := 100000, toCompany := false, stakeBp := 0 } == 15000
#guard p6wht.amount { kind := .interest, amount := 100000, toCompany := false, stakeBp := 0 } == 15000

-- O5B statute tests: begin
/- ZPDPL čl. 40 st. 1 (law/zpdpl_cl40_gl_20250101.txt, in force 2026): "порез на добит по одбитку по стопи од 20%" on
   dividends (t. 1), royalties (t. 2), interest (t. 3), rent (t. 4), market research / accounting / audit / legal and
   business consulting services (t. 5). 1 234 560 x 20 % = 246 912.
   ZPDG čl. 64 (law/rs_zpdg_mfin_consolidation_sg80-2026_20261127.txt): "Стопа пореза на приходе од капитала износи 15%":
   1 234 560 x 15 % = 185 184.
   ZPDG čl. 65v (25 % normed costs) and čl. 65g ("Стопа пореза на приходе од непокретности износи 20%"):
   1 234 560 x 75 % = 925 920; x 20 % = 185 184. -/
-- provenance: statute (ZPDPL čl. 40 st. 1 t. 1-5 20 %; ZPDG čl. 64 15 %; ZPDG čl. 65v-65g 20 % of 75 %)
#guard p6wht.amount { kind := .dividend, amount := 1234560, toCompany := true, stakeBp := 0 } == 246912
#guard p6wht.amount { kind := .dividend, amount := 1234560, toCompany := false, stakeBp := 0 } == 185184
#guard p6wht.amount { kind := .interest, amount := 1234560, toCompany := true, stakeBp := 0 } == 246912
#guard p6wht.amount { kind := .interest, amount := 1234560, toCompany := false, stakeBp := 0 } == 185184
#guard p6wht.amount { kind := .royalty, amount := 1234560, toCompany := true, stakeBp := 0 } == 246912
#guard p6wht.amount { kind := .rent, amount := 1234560, toCompany := true, stakeBp := 0 } == 246912
#guard p6wht.amount { kind := .rent, amount := 1234560, toCompany := false, stakeBp := 0 } == 185184
#guard p8wht2.amount { kind := .services, amount := 1234560, toCompany := true, stakeBp := 0 } == 246912
-- O5B statute tests: end

end RsGlobal.Corporate

-- B3 statute tests: begin (expected values: arithmetic on the rates printed in the saved official text, found by the build tools and reviewed by B3; not the model's output)
-- provenance: statute (law/pdpl_wb20250624.txt: "tečaja. Deo peti PORESKA STOPA Član 39 Stopa poreza na dobit pravnih lica je proporcionalna i jednoobrazna. Stopa poreza na dobit pravnih lica iznosi 15%. Član 40 Ukoliko međunarodnim ugovor", quoted): 15 % of the profit; a company with profit 1,000,000 / 10,000,000 and no other item owes 150,000 / 1,500,000
#guard RsGlobal.Corporate.cit.citTax { profit := 1000000, turnover := 0 } == 150000
#guard RsGlobal.Corporate.cit.citTax { profit := 10000000, turnover := 0 } == 1500000
-- B3 statute tests: end
