import GdGlobal.Pit

/-!
# GD 2025: corporate income tax (1200)

Income Tax Act Cap149 s56/FifthSchedule as amended by SRO25of2018 section3:
30% is replaced wherever it occurs by28%, effective1January2019 (section1).
Official GovernmentPrinter text read on the public legislation portal:
https://laws.gov.gd/index.php/s-r-o/363-sr-o-25-of-2018-income-tax-amendment-order-1/download .
The official Act/SRO2015-25 indexes were screened; later2026index coverage remains unread.

**Revision of 2026-11-21, withholding on payments abroad:** Income Tax Act Cap. 149 s. 50 (1) as substituted by Act 27 of 2015 s. 11: a resident payer deducts tax at the Third Schedule rate on a payment of a kind it lists; para 1 (1) (Act 27 of 2015 s. 18): (a) interest or discount, (c) royalty, (d) technical assistance fee, management charge, director's fee or similar commission or fee; para 3: 15 % of every dollar, final. Dividends are not listed: a cited 0. The shared `services` kind includes payments outside paragraph 1(1)(d); without the statutory payment class, its withholding is uncomputed on both year keys.
-/

namespace GdGlobal.Corporate
open TaxKernel TaxKernel.Global AmerCommon GdGlobal

def regime : CorpRegime :=
  { name := "Income tax (companies)", sched := Schedule.flat 2800 }

def citStatute : String := "Income Tax Act Cap149 s56/FifthSchedule; SRO25of2018 s1/3 replaces30%with28%, effective1January2019"

def wht : Wht :=
  { name := "Withholding tax (non-residents)", rules := [{ kind := .interest, rateBp := 1500, statute := "ITA Cap. 149 s. 50 (1) (Act 27 of 2015 s. 11), Third Sched. para 1 (1) (Act 27 of 2015 s. 18), para 3: 15 %, final" }, { kind := .royalty, rateBp := 1500, statute := "ITA Cap. 149 s. 50 (1) (Act 27 of 2015 s. 11), Third Sched. para 1 (1) (Act 27 of 2015 s. 18), para 3: 15 %, final" }, { kind := .rent, rateBp := 1500, statute := "ITA Cap. 149 s. 50(1) as substituted by Act 27/2015 s. 11; Third Schedule para. 1(1)(b) as substituted by Act 27/2015 s. 18: rental; para. 3: 15% of every dollar, final" }, { kind := .dividend, rateBp := 0, statute := "ITA Cap. 149 Third Sched. para 1 (1) as substituted by Act 27 of 2015 s. 18: dividends are not a listed payment: none withheld" }] }

def citF : Family := corpFamily "1200 Income tax (companies)" (fun _ => regime) (fun _ => citStatute) wht (fun _ => [])

def families : List Family := [citF]

def absent : List Absent :=
  []

def notes : List String := []

def serviceUnsupported (g : CanonGlobal) : List String :=
  when (g.entity == .company && g.company.paymentsAbroad.any (·.kind == .services)) "Withholding on a generic services payment: not computed without the Third Schedule payment class (technical assistance, management, director fee or similar commission/fee); Income Tax Act Cap. 149 s. 50(1), Third Schedule para. 1(1)(d) as amended by Act 27/2015"

def paymentClassUnsupported (g : CanonGlobal) : List String :=
  when (g.entity == .company && g.company.paymentsAbroad.any (fun p => p.kind == .other || p.kind == .pension))
    "withholding on an unclassified other or pension payment to a non-resident left uncomputed: Income Tax Act Cap. 149 s. 50(1), Third Schedule para. 1(1)(b),(e) as amended by Act 27/2015 list lease premium, franchise fee, licence, annuity or similar periodic payment; the statutory payment class is unavailable"

/-- The Act 8/2016 commencement order and qualifying investment facts have not been established. -/
def waiverStatusUnsupported (g : CanonGlobal) : List String :=
  when (g.entity == .company && g.company.paymentsAbroad.any
    (fun p => p.kind == .interest || p.kind == .royalty)) "Act 8/2016 s. 4 inserts Cap. 149 s. 50(4A)-(4C) for qualifying tourism-accommodation or health-and-wellness investment interest/royalty payments; commencement under s. 1(2) and investment, cost, financing and unrelated-party facts are not established; no waiver computed"

/-- A stated assessed loss needs origin and age before it can reduce the charge.
Official Income Tax (Amendment) Act 27/2015 s. 7, in force for basis periods
starting on or after 4 September 2015 under s. 1(2):
https://laws.gov.gd/index.php/acts/818-act-no-27-of-2015-income-tax-amendment/download,
SHA-256 720d7d108a2b51c7ce15a7d6371e370c333852be7e4193cb58f5aafb0965b5d0.
It substitutes Cap. 149 s. 39(2): “but only to the extent of the business and
rental income” in the subsequent year and “the next following six years of
assessment”; s. 39(3) uses the earliest loss first; s. 39(4) excludes a loss
arising during a tax holiday. No allowance is inferred from one aggregate. -/
def hasStatedAssessedLoss (g : CanonGlobal) : Bool :=
  if g.entity != .company then false else
    match g.raw.getObjVal? "company" with
    | .ok c => (c.getObjValAs? Int "lossBroughtForward").toOption.getD 0 > 0
    | .error _ => false

def lossUnsupported (g : CanonGlobal) : List String :=
  when (hasStatedAssessedLoss g)
    "assessed business or rental loss brought forward not computed: Income Tax (Amendment) Act 27/2015 s. 7 substitutes Cap. 149 s. 39(2)-(4); current-year business or rental base, loss vintage, earliest-first ordering and tax-holiday status are not established by one aggregate loss amount"

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  when (g.entity == .company) "losses brought forward, interest limitation and participation exemptions not modelled: taxable profit = profit + add-backs − exempt income"
  ++ waiverStatusUnsupported g
  ++ serviceUnsupported g
  ++ paymentClassUnsupported g
  ++ lossUnsupported g

#guard regime.citTax { profit := 1000000 } == 280000
#guard wht.amount { kind := .interest, amount := 1000000 } == 150000
#guard wht.amount { kind := .royalty, amount := 1000000 } == 150000
#guard wht.amount { kind := .rent, amount := 1000000 } == 150000
#guard wht.amount { kind := .services, amount := 1000000 } == 0
#guard wht.amount { kind := .dividend, amount := 1000000 } == 0

end GdGlobal.Corporate
