import GdGlobal.Pit
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# GD 2025: corporate income tax (1200)

Income Tax Act Cap149 s56/FifthSchedule as amended by SRO25of2018 section3:
30% is replaced wherever it occurs by28%, effective1January2019 (section1).
Official GovernmentPrinter text read on the public legislation portal:
https://laws.gov.gd/index.php/s-r-o/363-sr-o-25-of-2018-income-tax-amendment-order-1/download .
The official Act/SRO2015-25 indexes were screened; later2026index coverage remains unread.

**Pass 7 (2026-11-21), withholding on payments abroad:** Income Tax Act Cap. 149 s. 50 (1) as substituted by Act 27 of 2015 s. 11: a resident payer deducts tax at the Third Schedule rate on a payment of a kind it lists; para 1 (1) (Act 27 of 2015 s. 18): (a) interest or discount, (c) royalty, (d) technical assistance fee, management charge, director's fee or similar commission or fee; para 3: 15 % of every dollar, final. Dividends are not listed: a cited 0. Grade A. The shared `services` kind includes payments outside paragraph 1(1)(d); without the statutory payment class, its withholding is uncomputed on both year keys.
-/

namespace GdGlobal.Corporate
open TaxKernel TaxKernel.Global AmerCommon GdGlobal

def regime : CorpRegime :=
  { name := "Income tax (companies)", sched := Schedule.flat 2800 }

-- provenance: property (well-formedness of the parameter record)
theorem regime_valid : TaxKernel.Global.CorpRegime.wf regime = true := by decide

def citStatute : String := "Income Tax Act Cap149 s56/FifthSchedule; SRO25of2018 s1/3 replaces30%with28%, effective1January2019"

/-! Domestic dividend withholding, 2025 and carried to the 2026 key.
Held official Income Tax (Amendment) Act 27/2015, ss. 11 and 18,
https://laws.gov.gd/index.php/acts/818-act-no-27-of-2015-income-tax-amendment/download,
SHA-256 720d7d108a2b51c7ce15a7d6371e370c333852be7e4193cb58f5aafb0965b5d0.
Section 50(1) requires a payment "of a kind described in the Third Schedule";
Third Schedule para. 1(1) begins "This Schedule applies to any payment by way
of" and names interest/discount, rental/lease premium/franchise fee/licence,
royalty, specified assistance/management/director/similar fees, and annuity or
similar periodic payment. Dividend is not named, hence the cited 0% rule.
The payer and non-resident recipient conditions are modelled by the company
payment record. The later 2026 amendment index has not been certified; the
2026 family-year note records the carried rule as unverified for that year.
-/
def wht : Wht :=
  { name := "Withholding tax (non-residents)", rules := [{ kind := .interest, rateBp := 1500, statute := "ITA Cap. 149 s. 50 (1) (Act 27 of 2015 s. 11), Third Sched. para 1 (1) (Act 27 of 2015 s. 18), para 3: 15 %, final" }, { kind := .royalty, rateBp := 1500, statute := "ITA Cap. 149 s. 50 (1) (Act 27 of 2015 s. 11), Third Sched. para 1 (1) (Act 27 of 2015 s. 18), para 3: 15 %, final" }, { kind := .rent, rateBp := 1500, statute := "ITA Cap. 149 s. 50(1) as substituted by Act 27/2015 s. 11; Third Schedule para. 1(1)(b) as substituted by Act 27/2015 s. 18: rental; para. 3: 15% of every dollar, final" }, { kind := .dividend, rateBp := 0, statute := "ITA Cap. 149 s. 50(1), Third Sched. para. 1(1), substituted by Act 27/2015 ss. 11, 18: 'This Schedule applies to any payment by way of' interest, rental/lease/franchise/licence, royalty, stated fees or annuity; dividends are absent from the exhaustive list, so no deduction on dividends" }] }

-- provenance: property (well-formedness of the parameter record)
theorem wht_valid : TaxKernel.Global.Wht.wf wht = true := by decide

/-! 2025 and 2026, Switzerland–Grenada treaty. Held official Swiss Fedlex
SR 0.672.936.711, version 1 January 2021:
https://www.fedlex.admin.ch/eli/cc/1964/698_698_698/de
SHA-256 618f41f3b16f51cb0bf8a4f839cc3277320d2f6341d56497461ec21ac1577997.
The 1963 exchange of notes, Annex Parts I-II, extends the 1954 agreement to
Grenada; Part III(c): "die in Artikel VII enthaltenen Bezugnahmen auf Zinsen
als gestrichen". Thus interest keeps the domestic 15% (Act 27/2015 s. 18).
Article VII(1): "Lizenzgebühren, die einem Bewohner des einen Landes, der dafür
dort der Steuer unterliegt, aus im andern Lande gelegenen Quellen zufliessen,
sollen in dem anderen Lande von der Steuer befreit sein" (0% for a qualifying
Swiss royalty). Article VII(4),(6) exclude an excessive related-party amount
and an amount attributable to a source-state permanent establishment.
Conditions: Swiss residence is modelled by recipientState; treaty status,
subjectToTax, armLength and articleVIIRoyalty must be stated. articleVIIRoyalty
classifies Article VII(2)(b) income, excluding natural-resource payments.
PE attribution true is resolved first under Cap. 149 s. 50(1), substituted by
Act 27/2015 s. 11: "unless the amount paid or credited represents income of the
non-resident attributable to a permanent establishment of the non-resident in
Grenada". For otherwise qualifying income, withholding is zero in either case:
non-PE income has treaty relief; PE income has the domestic withholding
exclusion. An unstated PE flag therefore leaves this component at zero without
presuming PE status. Tax on PE profits is a separate component.
-/
def swissRoyaltyEligible (g : CanonGlobal) (i : Nat) : Bool :=
  let x := paymentXOf g i
  let cj := match g.raw.getObjVal? TaxKernel.K.«company».name with
    | .ok c => c
    | .error _ => Lean.Json.null
  let p := (TaxKernel.K.«paymentsAbroad».arr cj).toList.getD i Lean.Json.null
  x.recipientState == (TaxKernel.Global.CountryIn.code TaxKernel.Global.Iso3166.CH) && x.treaty == some true &&
    (p.getObjValAs? Bool "subjectToTax").toOption == some true &&
    -- Art. VII(6) / Cap. 149 s. 50(1): explicit PE income is resolved first.
    (p.getObjValAs? Bool "attributableToPE").toOption != some true &&
    (p.getObjValAs? Bool "armLength").toOption == some true &&
    (p.getObjValAs? Bool "articleVIIRoyalty").toOption == some true

def swissRoyaltyWht : Wht :=
  { name := wht.name, rules := [WhtRule.zero .royalty
      "1954 Switzerland–UK Convention Art. VII(1),(2),(4),(6), extended to Grenada by 1963 exchange of notes Annex Parts I-III, and Cap. 149 s. 50(1) (Act 27/2015 s. 11): otherwise qualifying Swiss royalty has zero withholding in either case, treaty relief without PE attribution or domestic withholding exclusion with it; Annex III(c) removes interest"] }

-- provenance: property (well-formedness of the parameter record)
theorem swissRoyaltyWht_valid : TaxKernel.Global.Wht.wf swissRoyaltyWht = true := by decide

/-! The same held Fedlex text, 1954 Convention Art. III(2), as extended by
1963 Annex Part II(1)(a), covers a Swiss enterprise's commercial profits. The
operative German words are "Die von einem schweizerischen Unternehmen erzielten
Gewinne aus gewerblicher oder kaufmännischer Tätigkeit sollen keiner Steuer ...
unterworfen werden, es sei denn" it has a source-state permanent establishment;
only profits attributable to that establishment may be taxed. This yields 0%
on a stated qualifying technical-assistance business receipt in both 2025 and
2026. The payment must be classified as a Third Schedule technical fee and
commercial profit by input flags. Swiss residence and company status are
modelled. Cap. 149 s. 50(1), substituted by Act 27/2015 s. 11, excludes
PE-attributed income from withholding. With the other qualifications stated,
withholding is zero for either PE attribution state, including an unstated
flag; no PE status is presumed. Generic services remain uncomputed, while
classified technical fees without the treaty qualifications use domestic law.
-/
def swissBusinessProfitEligible (g : CanonGlobal) (i : Nat) : Bool :=
  let x := paymentXOf g i
  let cj := match g.raw.getObjVal? TaxKernel.K.«company».name with
    | .ok c => c
    | .error _ => Lean.Json.null
  let p := (TaxKernel.K.«paymentsAbroad».arr cj).toList.getD i Lean.Json.null
  x.recipientState == (TaxKernel.Global.CountryIn.code TaxKernel.Global.Iso3166.CH) && x.treaty == some true &&
    (p.getObjValAs? Bool "thirdScheduleTechnicalFee").toOption == some true &&
    (p.getObjValAs? Bool "commercialProfit").toOption == some true &&
    -- Art. III(2) / Cap. 149 s. 50(1): explicit PE income is resolved first.
    (p.getObjValAs? Bool "attributableToPE").toOption != some true

def swissBusinessProfitWht : Wht :=
  { name := wht.name, rules := [WhtRule.zero .services
      "1954 Switzerland–UK Convention Art. III(2), extended to Grenada by 1963 exchange of notes Annex Parts I-II, and Cap. 149 s. 50(1) (Act 27/2015 s. 11): stated Swiss enterprise commercial technical-fee receipt has zero withholding in either case, treaty relief without PE attribution or domestic withholding exclusion with it"] }

-- provenance: property (well-formedness of the parameter record)
theorem swissBusinessProfitWht_valid : TaxKernel.Global.Wht.wf swissBusinessProfitWht = true := by decide

/-! Domestic technical-assistance withholding in 2025 and 2026.
Official Act 27/2015, dated 4 September 2015, ss. 11 and 18:
https://laws.gov.gd/index.php/acts/818-act-no-27-of-2015-income-tax-amendment/download
SHA-256 720d7d108a2b51c7ce15a7d6371e370c333852be7e4193cb58f5aafb0965b5d0.
Third Schedule para. 1(1)(d) includes "technical assistance fee, management
charge, director’s fee, or similar commission or fee, not being in respect of
an employment to which section 51 or 54 applies". Section 50(1) excludes
income attributable to the non-resident's permanent establishment in Grenada.
Official Cap. 149 Third Schedule para. 3 (held chapter lists amendments through
Act 2/2010; PDF creation date 13 January 2016, not a 2016 law consolidation):
https://laws.gov.gd/index.php/chapters/i-144-155/1240-cap149-income-tax-act/download
SHA-256 6c0ddb7be452ece394912123d37858d80cc9049036779f1aaef9f1ad7abd80d5.
It sets "fifteen per cent of every dollar of such payment" (1500 bp).
The Grenada payer and non-resident recipient are the paymentsAbroad scope;
company recipient and non-employment are modelled by toCompany. Technical-fee
class is an explicit input flag; PE attribution and treaty qualification establish exceptions.
Generic services without a statutory fee classification remain uncomputed.
Section 50(1): "the payer shall deduct tax ... unless" PE attribution applies.
The domestic rule needs no confirmation that relief is absent: the preceding
PE and treaty branches apply established relief first. The 2026 key carries
this standing provision; its later amendment coverage remains unverified. -/
def technicalFeeDomesticEligible (g : CanonGlobal) (i : Nat) : Bool :=
  let cj := match g.raw.getObjVal? TaxKernel.K.«company».name with
    | .ok c => c
    | .error _ => Lean.Json.null
  let p := (TaxKernel.K.«paymentsAbroad».arr cj).toList.getD i Lean.Json.null
  -- Cap. 149 s. 50(1), Act 27/2015 s. 11: deduct unless PE attribution applies.
  (p.getObjValAs? Bool "thirdScheduleTechnicalFee").toOption == some true &&
    (p.getObjValAs? Bool "attributableToPE").toOption != some true

def technicalFeeDomesticWht : Wht :=
  { name := wht.name, rules := [{ kind := .services, rateBp := 1500, statute := "Income Tax Act Cap. 149 s. 50(1), as substituted by Act 27/2015 s. 11; Third Schedule para. 1(1)(d), as substituted by Act 27/2015 s. 18, includes technical assistance fees; para. 3: fifteen per cent of every dollar, final (held Cap. 149 chapter lists amendments through Act 2/2010; later payment classes read separately from Act 27/2015)" }] }

-- provenance: property (well-formedness of the parameter record)
theorem technicalFeeDomesticWht_valid : TaxKernel.Global.Wht.wf technicalFeeDomesticWht = true := by decide

/-! 2025 and 2026: Cap. 149 s. 50(1), substituted by Act 27/2015 s. 11.
Official Act dated 4 September 2015:
https://laws.gov.gd/index.php/acts/818-act-no-27-of-2015-income-tax-amendment/download
SHA-256 720d7d108a2b51c7ce15a7d6371e370c333852be7e4193cb58f5aafb0965b5d0.
The payer deducts tax on a Third Schedule kind "unless the amount paid or
credited represents income of the non-resident attributable to a permanent
establishment of the non-resident in Grenada." Payment kind and non-resident
recipient are modelled by paymentsAbroad; company recipient/non-employment
for services is modelled by toCompany. Technical-fee class and Grenada PE
attribution are explicit input flags. No PE status is presumed. -/
def peAttributedWhtEligible (g : CanonGlobal) (i : Nat) (kind : IncomeKind) (toCompany : Bool) : Bool :=
  let cj := match g.raw.getObjVal? TaxKernel.K.«company».name with
    | .ok c => c
    | .error _ => Lean.Json.null
  let p := (TaxKernel.K.«paymentsAbroad».arr cj).toList.getD i Lean.Json.null
  let listed := kind == .interest || kind == .royalty || kind == .rent ||
    (kind == .services && toCompany && (p.getObjValAs? Bool "thirdScheduleTechnicalFee").toOption == some true)
  listed && (p.getObjValAs? Bool "attributableToPE").toOption == some true

def peAttributedWht : Wht :=
  { name := wht.name, rules := Wht.zeroOn [.interest, .royalty, .rent, .services] "Income Tax Act Cap. 149 s. 50(1), as substituted by Act 27/2015 s. 11: income attributable to the non-resident's Grenada permanent establishment is excluded from withholding" }

-- provenance: property (well-formedness of the parameter record)
theorem peAttributedWht_valid : TaxKernel.Global.Wht.wf peAttributedWht = true := by decide

def whtCharges (g : CanonGlobal) : List Charge :=
  g.company.paymentsAbroad.zipIdx.map fun (p, i) =>
    if peAttributedWhtEligible g i p.kind p.toCompany then peAttributedWht.chargeOf p i
    else if p.kind == .royalty && swissRoyaltyEligible g i then swissRoyaltyWht.chargeOf p i
    else if p.kind == .services && p.toCompany && swissBusinessProfitEligible g i then swissBusinessProfitWht.chargeOf p i
    else if p.kind == .services && p.toCompany && technicalFeeDomesticEligible g i then technicalFeeDomesticWht.chargeOf p i
    else wht.chargeOf p i

def citF : Family :=
  { name := "1200 Income tax (companies)", covers := [.cit, .incomeOther],
    run := fun _ g _ =>
      if g.entity != .company then [] else
      [regime.citCharge g.company citStatute] ++ whtCharges g }

def families : List Family := [citF]

def absent : List Absent :=
  []

def notes : List String := []

def serviceUnsupported (g : CanonGlobal) : List String :=
  when (g.entity == .company && g.company.paymentsAbroad.zipIdx.any
    (fun (p, i) => p.kind == .services && !(peAttributedWhtEligible g i p.kind p.toCompany) && !(p.toCompany && swissBusinessProfitEligible g i) && !(p.toCompany && technicalFeeDomesticEligible g i)))
    "Withholding on a services payment is not computed unless the Third Schedule technical-fee class, treaty relief and Grenada permanent-establishment facts establish an applicable rule; Income Tax Act Cap. 149 s. 50(1), Third Schedule para. 1(1)(d) as amended by Act 27/2015 ss. 11, 18"

def paymentClassUnsupported (g : CanonGlobal) : List String :=
  when (g.entity == .company && g.company.paymentsAbroad.any (fun p => p.kind == .other || p.kind == .pension))
    "withholding on an unclassified other or pension payment to a non-resident left uncomputed: Income Tax Act Cap. 149 s. 50(1), Third Schedule para. 1(1)(b),(e) as amended by Act 27/2015 list lease premium, franchise fee, licence, annuity or similar periodic payment; the statutory payment class is unavailable"

/-- Act 8/2016 s. 4 inserts Cap. 149 s. 50(4A)-(4C), effective for 2025 and 2026.
Official Act: https://laws.gov.gd/index.php/acts/842-act-no-8-of-2016-income-tax-amendment/download
SHA-256 041894329334769e4f86dfe49f847a56d3fb1828841f209c81aad86fe6aa1a66.
Official commencement order, gazetted 27 April 2016:
https://laws.gov.gd/index.php/s-r-o/252-sr-o-26-of-2016-income-tax-amendment-act-commencment-order/download
SHA-256 7c67c4727dce03a0d9bb8f73158dc04a16f763e3dd65b946a97a8b4e39684c2d.
Order s. 2: "The Income Tax (Amendment) Act No. 8 of 2016 shall come
into force on the 1st day of May, 2016."
Payment kind and company entity are modelled. Qualifying investment and sector,
qualifying cost, financing purpose, unrelated-party status, and later recovery
conditions are not modelled; the statutory relief is not computed. -/
def waiverStatusUnsupported (g : CanonGlobal) : List String :=
  when (g.entity == .company && g.company.paymentsAbroad.any
    (fun p => p.kind == .interest || p.kind == .royalty)) "Act 8/2016 s. 4 inserts Cap. 149 s. 50(4A)-(4C), effective 1 May 2016 under SRO 26/2016 s. 2, for qualifying tourism-accommodation or health-and-wellness investment interest/royalty payments; investment, cost, financing and unrelated-party facts are not established; no waiver computed"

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
    match g.raw.getObjVal? TaxKernel.K.«company».name with
    | .ok c => (c.getObjValAs? Int "lossBroughtForward").toOption.getD 0 > 0
    | .error _ => false

def lossUnsupported (g : CanonGlobal) : List String :=
  when (hasStatedAssessedLoss g)
    "assessed business or rental loss brought forward not computed: Income Tax (Amendment) Act 27/2015 s. 7 substitutes Cap. 149 s. 39(2)-(4); current-year business or rental base, loss vintage, earliest-first ordering and tax-holiday status are not established by one aggregate loss amount"

def swissRoyaltyStatus (g : CanonGlobal) : List String :=
  if g.entity != .company then [] else
  g.company.paymentsAbroad.zipIdx.flatMap fun (p, i) =>
    let x := paymentXOf g i
    when (p.kind == .royalty && x.recipientState == (TaxKernel.Global.CountryIn.code TaxKernel.Global.Iso3166.CH) && x.treaty == some true &&
      !peAttributedWhtEligible g i p.kind p.toCompany && !swissRoyaltyEligible g i)
      "Swiss treaty royalty exemption under Art. VII(1),(2),(4),(6) is not applied: subjectToTax, armLength or articleVIIRoyalty is absent or does not meet the provision; domestic withholding booked"

def swissBusinessProfitStatus (g : CanonGlobal) : List String :=
  if g.entity != .company then [] else
  g.company.paymentsAbroad.zipIdx.flatMap fun (p, i) =>
    let x := paymentXOf g i
    when (p.kind == .services && p.toCompany && x.recipientState == (TaxKernel.Global.CountryIn.code TaxKernel.Global.Iso3166.CH) &&
      x.treaty == some true && !peAttributedWhtEligible g i p.kind p.toCompany &&
      !swissBusinessProfitEligible g i)
      "Swiss treaty business-profit treatment under Art. III(2) is not applied: Third Schedule technical-fee class or commercial-profit class is absent or does not meet the provision"

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  when (g.entity == .company) "losses brought forward, interest limitation and participation exemptions not modelled: taxable profit = profit + add-backs − exempt income"
  ++ swissRoyaltyStatus g
  ++ swissBusinessProfitStatus g
  ++ waiverStatusUnsupported g
  ++ serviceUnsupported g
  ++ paymentClassUnsupported g
  ++ lossUnsupported g

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard regime.citTax { profit := 1000000 } == 280000
#guard wht.amount { kind := .interest, amount := 1000000 } == 150000
#guard wht.amount { kind := .royalty, amount := 1000000 } == 150000
#guard wht.amount { kind := .rent, amount := 1000000 } == 150000
#guard wht.amount { kind := .services, amount := 1000000 } == 0
#guard wht.amount { kind := .dividend, amount := 1000000 } == 0

end GdGlobal.Corporate
