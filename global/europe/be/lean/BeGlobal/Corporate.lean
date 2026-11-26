import BeGlobal.Pit

/-!
# BE 2025: Impôt des sociétés (1200) and withholding on payments abroad

Source: Loi du 25 décembre 2017 portant réforme de l'impôt des sociétés (MB 29.12.2017, numac 2017014414), eTaamb (etaamb.openjustice.be).
* art. 54, 1°: "Art. 215. Le taux de l'impôt des sociétés est fixé à 29 p.c. Pour les sociétés qui ... sont considérées comme des petites sociétés, le taux de l'impôt sur la première tranche de 0 à 100 000 euros est toutefois fixé à 20 p.c."
* art. 54, 3°: "dans l'alinéa 1er, remplacé par le 1°, les mots \"29 p.c.\" sont remplacés par les mots \"25 p.c.\""
* art. 86 B2: "Les articles ... 54, 3° ... entrent en vigueur le 1er janvier 2020 et sont applicables à partir de l'exercice d'imposition 2021"


## 1200 Précompte mobilier: dividend, interest, royalty
Source: PwC Worldwide Tax Summaries, Belgium, Corporate - Withholding taxes, accessed 2025-08-02 (archived copy).
* non-treaty rates: dividends 30 %, interest 30 %, royalties and certain rentals 30 %


## 1200 withholding still incomplete
* no Belgian provision on service fees paid to non-residents is on disk (CIR 92 art. 228 § 3 and the précompte professionnel on non-residents' service income, art. 248, 270)
* would unlock: CIR 92 art. 228 § 3, 248 and 270 (Justel / Fisconetplus text)
-/

namespace BeGlobal.Corporate
open TaxKernel TaxKernel.Global

def cit : CorpRegime :=
  { name := "Impôt des sociétés", sched := Schedule.flat 2500,
    lossFull := 1000000, lossExcessBp := 7000 }

def citStatute : String := "CIR 92 art. 215, al. 1 (25 p.c.), as replaced by the Loi du 25 décembre 2017 art. 54, 1° and 3° (in force for exercice d'imposition 2021 onwards, art. 86 B2)"

/-- CIR92 art215, al2:20% on the firstEUR100000 for a qualifying small company.
The flag asserts the full eligibility for the assessment period, including the
director-remuneration and exclusion conditions. Turnover alone does not establish it. -/
/- CIR92 art207 al3/5 (FY2025/2026): «les pertes antérieures visées à l'article206»;
«limité ... 1.000.000 euros, majorés de70% de la quotité qui excède1.000.000euros».
The historical official consolidation includes the minister's notice28December2023:
«la condition ... est accomplie», effective1January2024 / AI2025 for periods from1January2024.
Art207 al6: «petite société ... pendant les quatre premières périodes imposables».
Official SPF Fisconet document28a72d3e-397f-416e-b8d9-f44eb9abd156,
version22December2023,lastModified2April2025,SHA4b9f5bbf6c1522532c14f44360314d7cfb4917cc20d0af29c1cae202af7a0022.
Ordinary calendar-year company contract: supplied profit after priority deductions;
lossesForward is the allowable unused statutory art206 balance. Other basket deductions,
protected bases, foreign-loss/reorganisation/control restrictions are not computed.
A separate full-eligibility flag establishes the new-small-company loss exception;
it does not establish eligibility for the art215 reduced CIT rate. -/
def citFor (co : Company) : CorpRegime :=
  let r := if co.flags.contains "qualifiedSmallCompany" then
    { cit with sched := Schedule.ofList [(0, 2000), (100000, 2500)] }
    else cit
  if co.flags.contains "qualifiedNewSmallCompanyLossException" then
    { r with lossFull := -1 }
  else r

def citStatuteFor (co : Company) : String :=
  let rate := if co.flags.contains "qualifiedSmallCompany" then
    "CIR92 art215 al1-3; Loi25December2017 art54/86: qualified small company20% firstEUR100000,25% balance"
    else citStatute
  if co.lossesForward <= 0 then rate else
    rate ++ (if co.flags.contains "qualifiedNewSmallCompanyLossException" then
      "; CIR92 art207 al6: confirmed small company, first four taxable periods, loss cap exception"
      else "; CIR92 art207 al3/5, official ministerial notice28December2023: prior-loss basket EUR1000000+70% excess, FY2025/2026; supplied allowable loss balance/post-priority profit")

#guard (citFor { profit := 100000, flags := ["qualifiedSmallCompany"] }).citTax
  { profit := 100000, flags := ["qualifiedSmallCompany"] } == 20000
#guard (citFor { profit := 150000, flags := ["qualifiedSmallCompany"] }).citTax
  { profit := 150000, flags := ["qualifiedSmallCompany"] } == 32500


/-- CIR 92 art. 261, 269 (précompte mobilier) -/
def p8wht : Wht :=
  { name := "Précompte mobilier", rules := [
    { kind := .dividend, toCompany := none, minStakeBp := 0, rateBp := 3000, statute := "CIR 92 art. 269: précompte mobilier 30 % on dividends" },   { kind := .interest, toCompany := none, minStakeBp := 0, rateBp := 3000, statute := "CIR 92 art. 269: précompte mobilier 30 % on interest" },   { kind := .royalty, toCompany := none, minStakeBp := 0, rateBp := 3000, statute := "CIR 92 art. 269: précompte mobilier 30 % on royalties" }] }

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "1200 Impôt des sociétés", covers := [.cit],
     run := fun args g prev =>
       (if g.entity == .company then [(citFor g.company).citCharge g.company (citStatuteFor g.company)] else []) },
   { name := "1200 Précompte mobilier (8)", covers := [.cit],
     run := fun args g prev =>
       (if g.entity == .company then p8wht.charges g.company else []) }]

def absent : List Absent :=
  []

def notes : List String := ["BE 1200: amending act of 25.12.2017 read (25 % from exercice d'imposition 2021); the consolidated CIR 92 text as in force in 2025 not reached (later amendments of art. 215 not checked)", "BE 1200 withholding (dividend, interest, royalty): 2025-08-02"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if g.entity == .company && g.company.interestExpense > 0 then ["interest limitation (ATAD art. 4 transposition) not modelled"] else [])
  ++ (if g.entity == .company then ["group regimes, CFC, transfer pricing and treaties out of scope"] else [])

#guard (citFor { profit := 2000000, lossesForward := 2000000 }).citTax
  { profit := 2000000, lossesForward := 2000000 } == 75000
#guard (citFor { profit := 1000000, lossesForward := 2000000 }).citTax
  { profit := 1000000, lossesForward := 2000000 } == 0
#guard (citFor { profit := 2000000, lossesForward := 2000000, flags := ["qualifiedNewSmallCompanyLossException"] }).citTax
  { profit := 2000000, lossesForward := 2000000 } == 0
#guard cit.citTax { profit := 100000, turnover := 10000000 } == 25000
#guard cit.citTax { profit := 1000000, turnover := 10000000 } == 250000
#guard p8wht.amount { kind := .dividend, amount := 100000, toCompany := true, stakeBp := 0 } == 30000
#guard p8wht.amount { kind := .dividend, amount := 100000, toCompany := false, stakeBp := 0 } == 30000
#guard p8wht.amount { kind := .interest, amount := 100000, toCompany := true, stakeBp := 0 } == 30000
#guard p8wht.amount { kind := .interest, amount := 100000, toCompany := false, stakeBp := 0 } == 30000
#guard p8wht.amount { kind := .royalty, amount := 100000, toCompany := true, stakeBp := 0 } == 30000
#guard p8wht.amount { kind := .royalty, amount := 100000, toCompany := false, stakeBp := 0 } == 30000

end BeGlobal.Corporate
