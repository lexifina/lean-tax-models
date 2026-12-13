import BeGlobal.Pit
import BeGlobal.CxeConcepts
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed
import BeGlobal.ChargeIds

/-!
# BE 2025: Impôt des sociétés (1200) and withholding on payments abroad

Source: Loi du 25 décembre 2017 portant réforme de l'impôt des sociétés (MB 29.12.2017, numac 2017014414), eTaamb (etaamb.openjustice.be, `be/law/loi20171225_reforme_isoc_n2017014414.html`); sha256 in `law/SHA256SUMS`.
* art. 54, 1°: "Art. 215. Le taux de l'impôt des sociétés est fixé à 29 p.c. Pour les sociétés qui ... sont considérées comme des petites sociétés, le taux de l'impôt sur la première tranche de 0 à 100 000 euros est toutefois fixé à 20 p.c."
* art. 54, 3°: "dans l'alinéa 1er, remplacé par le 1°, les mots \"29 p.c.\" sont remplacés par les mots \"25 p.c.\""
* art. 86 B2: "Les articles ... 54, 3° ... entrent en vigueur le 1er janvier 2020 et sont applicables à partir de l'exercice d'imposition 2021"


## 1200 Précompte mobilier: dividend, interest, royalty (pass 8, grade B)
Source: PwC Worldwide Tax Summaries, Belgium, Corporate - Withholding taxes, accessed 2025-08-02 (an archived copy; `law/pwc_wht_wb2025.txt`).
* non-treaty rates: dividends 30 %, interest 30 %, royalties and certain rentals 30 %


## 1200 withholding still grade C (pass 9)
* no Belgian provision on service fees paid to non-residents is on disk (CIR 92 art. 228 § 3 and the précompte professionnel on non-residents' service income, art. 248, 270)
* would unlock: CIR 92 art. 228 § 3, 248 and 270 (Justel / Fisconetplus text)
-/

namespace BeGlobal.Corporate
open TaxKernel TaxKernel.Global

def cit : CorpRegime :=
  { name := "Impôt des sociétés", chargeId := some BeGlobal.ChargeIds.ImpotDesSocietes, sched := Schedule.flat 2500,
    lossFull := 1000000, lossExcessBp := 7000 }

-- provenance: property (well-formedness of the parameter record)
theorem cit_valid : TaxKernel.Global.CorpRegime.wf cit = true := by decide

def citStatute : String := "CIR 92 art. 215, al. 1 (25 p.c.), as replaced by the Loi du 25 décembre 2017 art. 54, 1° and 3° (in force for exercice d'imposition 2021 onwards, art. 86 B2)"

/-- CIR92 art215, al2: 20% on the first EUR 100,000 for a qualifying small company.
Source: SPF Fisconet, CIR92 art.215 historical (document 16fad994-5297-4eb2-849b-1a0e1adf3c77,
modified 10 August 2026, SHA256 78b6a13d2aa66b8f4b365eaf2de4b2554caaab0af6de329b6329d8294f1afb00),
held global/owners/BE/fisconet_art215.json; operative French (AI2026 and AI2027):
«Pour les sociétés qui sont considérées comme des petites sociétés, le taux de l'impôt
sur la première tranche de 0 à 100.000 euros est toutefois fixé à 20 %».
Small company (petite société) is defined in CSA art.1:24 (Code des sociétés et des
associations): annual turnover (excl. VAT) ≤ EUR 11,250,000; balance sheet ≤ EUR
6,000,000; average employees ≤ 50; at most one criterion may be exceeded.
Turnover alone does not establish small-company status because the other two CSA
criteria and the art. 215 exclusions must also be satisfied. The explicit flag
"qualifiedSmallCompany" asserts full eligibility (all conditions).
The conditions of art.215 al.3 (exclusions) are separately flagged or default to
not applying for an ordinary trading company (no investment vehicles, no subsidiary
majority, no director-remuneration shortfall, no excess benefit allocation).
Art207 al3/5 (FY2025/2026): loss basket EUR 1,000,000 + 70% excess; al6: new small
company exception, first four taxable periods. Official notice 28December2023. -/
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
-- CIR 92 art. 215 al. 2: «Pour les sociétés qui sont considérées comme des petites sociétés».
-- A supplied turnover by itself does not establish the statutory qualification.
def isSmallCo (co : Company) : Bool :=
  co.flags.contains "qualifiedSmallCompany" && !co.flags.contains "notSmallCompany"

def citFor (co : Company) : CorpRegime :=
  let r := if isSmallCo co then
    { cit with sched := Schedule.ofList [(0, 2000), (100000, 2500)] }
    else cit
  if co.flags.contains "qualifiedNewSmallCompanyLossException" then
    { r with lossFull := -1 }
  else r

def citStatuteFor (co : Company) : String :=
  let rate := if isSmallCo co then
    "CIR92 art215 al1-3; Loi25December2017 art54/86: qualified small company (explicit qualifiedSmallCompany flag) — 20% first EUR 100,000, 25% balance"
    else citStatute
  if co.lossesForward <= 0 then rate else
    rate ++ (if co.flags.contains "qualifiedNewSmallCompanyLossException" then
      "; CIR92 art207 al6: confirmed small company, first four taxable periods, loss cap exception"
      else "; CIR92 art207 al3/5, official ministerial notice28December2023: prior-loss basket EUR1000000+70% excess, FY2025/2026; supplied allowable loss balance/post-priority profit")


/- Federal Belgium, ordinary calendar FY2025/2026: CIR92 art192§1
«réalisées, ou constatées à l'occasion du partage de l'avoir social d'une
société dissoute ... intégralement exonérées ... articles202,§§1er et2,et203».
Official SPF historical art192 document52249c23-a31b-40ae-be52-55086d5c8970,
30October2025/modified25November2025, SHA256
53493902ced1cfdb5f7ec50d8c2a2b3a4fa7eb7b27d3b5164fca34a500890bf1.
Art202§2, AI2026 onwards: «participation de10%au moins ou ... valeur
d'investissement ...2.500.000euros ... si ... n'est pas une petite société,
a la nature d'immobilisations financières»; «pleine propriété ... période
ininterrompue d'au moins un an». Document18July2025/modified4August2025,
SHA481cee347b9e7fce0f1d1e6eff80e1f51b8b97e69566a45670f943b92f1b21c0.
Art203§1 exclusions: ordinary taxed source and genuine commercial holding
are default assumptions; the resolved exclusion input blocks this bucket.
Document21December2022/modified20March2025, SHA
357481e712fdd25119b1c4fac8fa80e6f495ef083a811c1911a39553148c27e8.
This country-local fallback runs only while the generated liquidation option
is absent. It adds only the net eligible liquidation gain to exemptIncome;
existing dividend/share-sale concept relief is applied upstream exactly as before.
The raw gain is supplied in profit, net of tax basis, and net of any art192
exchange-value restriction. Prior deductible write-downs less previously taxed
gains are supplied separately. Special investment/insurance/CFC branches are
outside this ordinary-company calculation. No annual indexation of thresholds. -/
def liquidationRelief (g : CanonGlobal) : Int :=
  let j := g.raw.getObjValD TaxKernel.K.«company».name
  let generated := if g.year == 2026 then BeGlobal.CxeConcepts.params26.liq
    else BeGlobal.CxeConcepts.params.liq
  let stake := TaxKernel.K.«participationBp».int j
  let cost := TaxKernel.K.«participationCost».int j
  let small := TaxKernel.K.«participationSmallCompany».bool j
  let financial := TaxKernel.K.«participationFinancialFixedAsset».bool j
  let eligibleStake := stake >= 1000 || (cost >= 2500000 && (small || financial))
  let exclusions := ["participationIncomeExcluded203", "participationTradingPortfolio",
    "participationSecuritiesLoan", "participationSpecialCompany"]
  let fullOwnership := match j.getObjVal? TaxKernel.K.«participationFullOwnership».name with
    | .error _ => true
    | .ok x => x == Lean.Json.bool true
  if g.entity != .company || !(g.year == 2025 || g.year == 2026) ||
    generated.isSome || !eligibleStake || TaxKernel.K.«participationHeldDays».int j < 365 ||
    !fullOwnership || exclusions.any (boolField j ·) then 0 else
    pos (TaxKernel.K.«liquidationGain».int j - pos (TaxKernel.K.«participationNetPriorWriteDown».int j))

def liquidationCompany (g : CanonGlobal) : Company :=
  let relief := liquidationRelief g
  if relief == 0 then g.company else
    { g.company with exemptIncome := g.company.exemptIncome + relief }

def countryCitStatute (g : CanonGlobal) : String :=
  citStatuteFor g.company ++ (if TaxKernel.K.«liquidationGain».int (g.raw.getObjValD TaxKernel.K.«company».name) <= 0 then "" else
    "; CIR92 arts192§1,202§1/2,203: ordinary liquidation share gain, full relief on eligible net amount; 10% or EUR2500000 qualifying financial/small-company holding, full ownership one year; FY2025/2026")

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (citFor { profit := 100000, flags := ["qualifiedSmallCompany"] }).citTax
  { profit := 100000, flags := ["qualifiedSmallCompany"] } == 20000
#guard (citFor { profit := 150000, flags := ["qualifiedSmallCompany"] }).citTax
  { profit := 150000, flags := ["qualifiedSmallCompany"] } == 32500


/-- CIR 92 art. 261, 269 (précompte mobilier) -/
def p8wht : Wht :=
  { name := "Précompte mobilier", rules := [
    { kind := .dividend, toCompany := none, minStakeBp := 0, rateBp := 3000, statute := "CIR 92 art. 269: précompte mobilier 30 % on dividends" },   { kind := .interest, toCompany := none, minStakeBp := 0, rateBp := 3000, statute := "CIR 92 art. 269: précompte mobilier 30 % on interest" },   { kind := .royalty, toCompany := none, minStakeBp := 0, rateBp := 3000, statute := "CIR 92 art. 269: précompte mobilier 30 % on royalties" }] }

-- provenance: property (well-formedness of the parameter record)
theorem p8wht_valid : TaxKernel.Global.Wht.wf p8wht = true := by decide

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "1200 Impôt des sociétés", covers := [.cit],
     run := fun args g prev =>
       (if g.entity == .company then [(citFor g.company).citCharge (liquidationCompany g) (countryCitStatute g)] else []) },
   { name := "1200 Précompte mobilier (pass 8)", covers := [.cit],
     run := fun args g prev =>
       (if g.entity == .company then p8wht.charges g.company else []) }]

def absent : List Absent :=
  []

def notes : List String := ["BE 1200: CIR 92 art. 215 historical Fisconet document 16fad994, AI2026/AI2027: ordinary 25%; 20% on first EUR 100000 only with explicit small-company qualification", "BE 1200 withholding pass 8 (dividend, interest, royalty): 2025-08-02 (grade B)"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if g.entity == .company && g.company.interestExpense > 0 then ["interest limitation (ATAD art. 4 transposition) not modelled"] else [])
  ++ (if g.entity == .company then ["group regimes, CFC, transfer pricing and treaties out of scope"] else [])
  ++ (if g.entity == .company && TaxKernel.K.«liquidationGain».int (g.raw.getObjValD TaxKernel.K.«company».name) > 0 then
    ["BE liquidation art192: supplied gain included in profit, net of tax basis and exchange-value restrictions; ordinary taxed source and full ownership assumed unless contradicted; participationIncomeExcluded203 blocks resolved source/hybrid/commercial exclusions; trading/securities-loan/special-company inputs exclude unsupported branches; supplied net prior write-down reduces relief; holding days required; cost route requires explicit small-company or financial-fixed-asset fact; insurance, investment-fund and CFC alternatives not computed"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (citFor { profit := 2000000, lossesForward := 2000000 }).citTax
  { profit := 2000000, lossesForward := 2000000 } == 75000
#guard (citFor { profit := 1000000, lossesForward := 2000000 }).citTax
  { profit := 1000000, lossesForward := 2000000 } == 0
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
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
