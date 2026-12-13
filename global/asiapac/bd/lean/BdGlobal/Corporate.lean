import BdGlobal.Pit
import BdGlobal.ChargeIds
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# Bangladesh: annual company income assessment and nonresident withholding

FA2026 s160(1), Schedule2 Part1 paragraph ঘ applies to assessment years2026-27
through2030-31. The normal income-year keys2025/2026 represent2025-26/2026-27;
use the table's annual rates, without a calendar2025 blend with an older year.
ITA2023 s2(15)/(24) defines these periods. The declared bank/insurer/finance
company class uses calendar income-year keys2025/2026. Subsidiaries, short periods
and approved alternative accounting years remain unmodelled.

`listed` denotes the qualifying ordinary publicly traded category with at least
10% paid-up capital transferred through the listed offering/listing methods;
public-company declarations assume Bangladesh registration under CompaniesAct1994
and exchange listing before the income-year end (Schedule2 definition).
`bank` denotes bank/insurer/finance company (publicly traded when also listed).
`listedBelow10` declares the separate ordinary publicly traded category whose
qualifying transferred paid-up capital is below 10%; it excludes bank/tobacco/
mobile categories and cannot coexist with `listed` or `bank`.
`tobaccoManufacturer` declares the tobacco-products manufacturing company class;
its sector rate does not receive the ordinary listing/bank-transfer reductions.
`mobileOperator` declares the mobile-phone operator company class;
`mobileQualifiedListing` declares its full special listing/transfer eligibility,
including operator status. Generic `listed` does not establish this concession.
`privateUniversity`, `privateMedicalCollege`, `privateDentalCollege`,
`privateEngineeringCollege`, and `privateITOnlyCollege` declare the institution
itself in the specified private-education class; the last teaches IT only.
The flag does not classify an owner, subsidiary or customer of an institution.
`cashless` declares that all transactions in the relevant income year use bank
transfers. Remaining company categories, including ordinary one-person companies,
use the residual company rate; no older OPC concession is carried into these keys.

Official FinanceAct2026, Gazette30June2026, s160 and pp20427-20428:
https://nbr.gov.bd/uploads/acts/Finance_Act_2026.pdf
SHA2563063c8b4958d611e8bcaef4557b606167f3b38048ada4ccfa341d1207ab19f11.
Original operative words, both-year mapping and conditions:
global/owners/BD/COMPANY_PERIOD.md. Source-tax/sector/period limitations remain.
Nonresident deductions: ITA2023 s119 and WithholdingRules2024 SRO161 rule5.
-/

namespace BdGlobal.Corporate
open TaxKernel TaxKernel.Global

def wht : Wht :=
  { name := "Tax deducted from payments to non-residents (ITA 2023 s. 119)", rules := [
      { kind := .dividend, toCompany := some true, rateBp := 2000, statute := "ITA 2023 s. 119 (1); উৎসে কর কর্তন বিধিমালা, ২০২৪ (SRO 161) rule 5 (1) Table item 20 (1): dividend to a company, fund or trust 20 %" },
      { kind := .dividend, toCompany := some false, rateBp := 3000, statute := "ITA 2023 s. 119 (1); Withholding Rules 2024 (SRO 161) rule 5 (1) Table item 20 (2): dividend to other persons 30 %" },
      { kind := .interest, rateBp := 2000, statute := "ITA 2023 s. 119 (1); Withholding Rules 2024 (SRO 161) rule 5 (1) Table item 11 (20 %)" },
      { kind := .royalty, rateBp := 2000, statute := "ITA 2023 s. 119 (1); Withholding Rules 2024 (SRO 161) rule 5 (1) Table item 10: royalty, licence fee, intangibles (20 %)" },
      { kind := .services, rateBp := 2000, statute := "ITA 2023 s. 119 (1); Withholding Rules 2024 (SRO 161) rule 5 (1) Table items 1, 3, 8: advisory, professional and technical services, management services (20 %)" }] }

-- provenance: property (well-formedness of the parameter record)
theorem wht_valid : TaxKernel.Global.Wht.wf wht = true := by decide



/-- FA2026 s160(1)-(2), Schedule2 Part1 ঘ(6), AY2026-27/2027-28:
"বেসরকারি বিশ্ববিদ্যালয়, বেসরকারি মেডিক্যাল কলেজ, বেসরকারি ডেন্টাল কলেজ,
বেসরকারি ইঞ্জিনিয়ারিং কলেজ বা কেবলমাত্র তথ্যপ্রযুক্তি বিষয়ে শিক্ষাদানে
নিয়োজিত বেসরকারি কলেজ"; "উক্ত আয়ের ৫%". Both standard income-year keys.
This class is the institution itself, not every education-related business.
Part2 খ(2) separately charges "অর্জিত আয়ের উপর ২.৫%" where legally required
disability access is absent; that compliance/base assessment remains unmodelled.
Official FA2026 Gazette30June2026 pp125/147/148, URL/version/hash and all
conditions: owners/BD/PRIVATE_EDUCATION.md. -/
def privateEducation (co : Company) : Bool :=
  co.flags.contains "privateUniversity" || co.flags.contains "privateMedicalCollege" ||
  co.flags.contains "privateDentalCollege" || co.flags.contains "privateEngineeringCollege" ||
  co.flags.contains "privateITOnlyCollege"

def privateEducationConflict (co : Company) : Bool :=
  privateEducation co && (co.flags.contains "bank" || co.flags.contains "tobaccoManufacturer" ||
    co.flags.contains "mobileOperator" || co.flags.contains "mobileQualifiedListing" ||
    co.flags.contains "listedBelow10")

/-- Income years 2025-26 and 2026-27: FA 2026 s. 160(1), Schedule 2 Part 1 ঘ(1)(ক)(ই).
Ordinary companies: "উক্ত আয়ের ২৭.৫%"; when all transactions in the income year use bank transfers,
"উক্ত আয়ের ২৫% হইবে". `cashless` declares the full statutory condition is satisfied. -/
def rateOf (co : Company) : Int :=
  if privateEducation co then 500
  else if co.flags.contains "mobileQualifiedListing" then 4000
  else if co.flags.contains "mobileOperator" then 4500
  else if co.flags.contains "tobaccoManufacturer" then 4500
  else if co.flags.contains "bank" then (if co.flags.contains "listed" then 3750 else 4000)
  else if co.flags.contains "listed" then (if co.flags.contains "cashless" then 2000 else 2250)
  else if co.flags.contains "listedBelow10" then (if co.flags.contains "cashless" then 2250 else 2500)
  else (if co.flags.contains "cashless" then 2500 else 2750)
def cit (co : Company) : CorpRegime :=
  { name := "Income tax on companies",
    sched := Schedule.flat (rateOf co) }

def citStatute : String := "ITA2023; FA2026 s160(1)-(2), Schedule2 Part1 ঘ(1)(ক)-(ঘ): ordinary/public, bank/finance, tobacco-manufacturing and mobile-operator company classes; assessment years2026-27 through2030-31; annual declared taxable profit"

/- G-gft2-BD (30 Nov 2026). Finance Act 2026 (Act 96 of 2026, 30 June 2026) s. 91 substitutes ITA 2023 s. 163
("অগ্রিম কর, চূড়ান্ত কর এবং টার্নওভার ট্যাক্স"; bdlaws.minlaw.gov.bd, held `exchange/law/BD/bd_fa2026_s91_adj23.html`).
s. 163 (6): "যেকোনো ব্যক্তির ব্যবসা বা পেশা হইতে আয়ের উপর প্রদেয় কর, নিম্নবর্ণিত সারণিতে উল্লিখিত টার্নওভার কর (turnover tax)
অপেক্ষা কম হইলে, মুনাফা বা লোকসান নির্বিশেষে, ব্যবসা বা পেশার গ্রস প্রাপ্তির উপর, নিম্নবর্ণিত সারণিতে উল্লিখিত হারে টার্নওভার কর
(turnover tax) প্রযোজ্য হইবে": tobacco products manufacturer 3 %, carbonated or sweetened beverage manufacturer 2.5 %,
mobile phone operator 1.5 %, other cases "গ্রস প্রাপ্তির ১ % ( এক শতাংশ )". Gross receipts (ব্যাখ্যা): receipts from goods
sold or services rendered excluding VAT and supplementary duty: read as `company.turnover`. Applied on both keys, as
the Schedule 2 rates of the same Act (assessment years 2026-27 and 2027-28). Not distinguished: the excluded businesses
(commission, delivery order, money exchange, gold and jewellery trade, state imports of fertiliser, seed or essentials),
0.2 % for a manufacturer's first 3 years, the carry-forward of the excess against later years' tax, and the
proportionate reduction for exempt receipts. Flags: tobaccoManufacturer, beverageManufacturer, mobileOperator. -/
def turnoverTaxBp (co : Company) : Int :=
  if co.flags.contains "tobaccoManufacturer" then 300
  else if co.flags.contains "beverageManufacturer" then 250
  else if co.flags.contains "mobileOperator" then 150
  else 100

def turnoverTax (co : Company) : Int := divR .halfUp (turnoverTaxBp co * pos co.turnover) BP

def turnoverTaxStatute : String :=
  "ITA2023 s163(6) as substituted by FA2026 (Act 96 of 2026) s91: turnover tax on gross receipts (other cases 1 %; tobacco 3 %, beverages 2.5 %, mobile operator 1.5 %) where the tax on business income is lower, irrespective of profit or loss"

/-- Annual company assessment on declared taxable profit; both dated year keys. -/
def citAnnual (co : Company) : Charge :=
  let ti := (cit co).taxableProfit co
  charge .cit "Income tax on companies: annual assessment" ti id
    (fun x => max (divR .halfUp (rateOf co * pos x) BP) (turnoverTax co))
    (statute := if decide (divR .halfUp (rateOf co * pos ti) BP < turnoverTax co) then turnoverTaxStatute
      else if privateEducation co then "FA2026 s160(1)-(2), Schedule2 Part1 ঘ(6): specified private university/college income5%; IT college must teach only information technology; assessment years2026-27 through2030-31; separate ITA income schedules retained" else citStatute)

/-- FA2026 s160(1), Schedule2 Part1 ঘ(1)(ক)(আ), AY2026-27/2027-28:
"১০% এর কম শেয়ার" through IPO/Direct Listing/Right Issue/RPO, "উক্ত আয়ের ২৫%";
all transactions by bank transfer: "উক্ত আয়ের ২২.৫% হইবে". `listedBelow10`
declares the full ordinary-company category, excluding paragraph (খ)/(গ)/(ঘ).
Source URL/version/hash and conditions: owners/BD/LOW_FLOAT_INPUT.md.
Mutually exclusive ordinary listed classes cannot also declare bank status.

FA2026 s160(1)/(2), Schedule2 Part1 ঘ(1)(গ), AY2026-27/2027-28:
"তামাকজাত পণ্য প্রস্তুতকারক কোম্পানি"; "উক্ত আয়ের ৪৫%". The declared tobacco
manufacturer class does not inherit ordinary listing/cashless reductions.
Part2 খ(1): "উক্ত ব্যবসায় হইতে অর্জিত আয়ের উপর ২.৫%" is a separate surcharge
on tobacco-business income, unmodelled without its own assessed-base allocation.
Official source/version/hash and every condition: owners/BD/TOBACCO_COMPANY.md.
Mobile companies, sameyears: Part1 ঘ(1)(ঘ), "উক্ত আয়ের ৪৫%"; complete special
listing/transfer condition "করের হার হইবে ৪০%". The separate "ন্যূনতম ২০%" IPO
transfer-year "১০%" income-tax rebate remains unmodelled; never a permanent
rate reduction. Exact original words and all conditions: owners/BD/MOBILE_COMPANY.md. -/
def classConflict (co : Company) : Bool :=
  let mobile := co.flags.contains "mobileOperator" || co.flags.contains "mobileQualifiedListing"
  privateEducationConflict co ||
  (co.flags.contains "listedBelow10" &&
    (co.flags.contains "listed" || co.flags.contains "bank")) ||
  (co.flags.contains "tobaccoManufacturer" &&
    (co.flags.contains "bank" || co.flags.contains "listedBelow10")) ||
  (mobile && (co.flags.contains "bank" || co.flags.contains "tobaccoManufacturer" ||
    co.flags.contains "listedBelow10"))

def ordinaryCharges (co : Company) : List Charge :=
  if classConflict co then [] else [citAnnual co]

/-- An omitted adjustment is zero; malformed supplied values remain unsupported. -/
def optionalInt (co : Lean.Json) (key : String) : Option Int :=
  match co.getObjVal? key with
  | .error _ => some 0
  | .ok _ => match co.getObjValAs? Int key with
    | .ok value => some value
    | .error _ => none

def companyNonresident (g : CanonGlobal) : Bool :=
  match g.raw.getObjValAs? Bool "resident" with
  | .ok false => true
  | _ => false

/-- Company capital gains use the declared realised shareGain head without an election.
Seventh Schedule 1(a), both years: "কোম্পানি, ব্যক্তিসংঘ ও ট্রাস্ট কর্তৃক অর্জিত মূলধনি আয়ের উপর
১৫% (পনেরো শতাংশ)". Section 70(2) separates business and capital losses.
An explicit confirmed assessed-base override handles tax/book valuation, eligible losses
and exemptions; it is not a condition for the ordinary 15% rate. Raw disposal valuation
is not derived. Source/year/condition evidence: owners/BD/CAPITAL_GAIN_INPUT.md and
AUDIT_RESPONSE.md; official schedule 27 August 2026 p55, SHA256
76e80c2dc0b0eb08938a464df97eb3eed7ddbfde011dd53b465a7c8277f3f95a. -/
def shareCapitalInput (g : CanonGlobal) : Option (Int × Int) :=
  let co := g.raw.getObjValD TaxKernel.K.«company».name
  match optionalInt co "shareGain" with
  | none => none
  | some bookGain =>
    if companyNonresident g && bookGain != 0 then none else
    if TaxKernel.K.«bdCapitalGainBaseConfirmed».bool co then
      match co.getObjValAs? Int "shareGain", co.getObjValAs? Int "bdTaxableShareGain" with
      | .ok book, .ok taxBase => if taxBase < 0 then none else some (book, taxBase)
      | _, _ => none
    else some (bookGain, pos bookGain)

/-- FA2026 s23(জ)/(ড)/(ঢ), ITA s2(31)/(69)/(69ক), distinguishes
statutory companies, artificial juridical persons and associations of persons.
"সকল ধরনের বেসরকারি ইনস্টিটিউট ... কৃত্রিমসত্তার অন্তর্ভুক্ত হইবে".
An institution flag and the two-kind technical envelope do not establish the
company/AOP/trust scope of SeventhSchedule1(a). The institution's capital
assessment remains unsupported on both keys until the taxpayer class and its
year-specific schedule are established. No capital exemption is inferred.
Ordinary assessed income and non-individual dividends remain separate.
Official FA2026 Gazette30June2026 pp53-55/124; source/hash, year limits and
conditions: owners/BD/ENTITY_TYPES.md. -/
def institutionCapitalUnsupported (g : CanonGlobal) : Bool :=
  privateEducation g.company && match shareCapitalInput g with
    | some (bookGain, taxBase) => bookGain != 0 || taxBase != 0
    | none => false

def businessAndShareCharges (g : CanonGlobal) : List Charge :=
  match shareCapitalInput g with
  | none => []
  | some (bookGain, taxBase) =>
    if bookGain == 0 && taxBase == 0 then ordinaryCharges g.company else
    ordinaryCharges { g.company with profit := g.company.profit - bookGain } ++
    (if privateEducation g.company then [] else [charge .cit "Tax on declared company share capital gains" taxBase id
       (fun b => divR .halfUp (1500 * b) BP) (event := "share capital gains")
       (statute := "ITA2023 ss57-60,70(2), Seventh Schedule1(a): company capital gains15%; assessed base and book component supplied; income years for assessments2026-27/2027-28")])

/-- Resident-company dividends use the general rate without a confirmation flag.
Absent expense and redistribution adjustments are zero declared amounts.
ITA2023 Seventh Schedule2, both years: company dividends20%; current Bengali:
"স্বাভাবিক ব্যক্তি ব্যতীত অন্যান্য করদাতা কর্তৃক অর্জিত লভ্যাংশের উপর ২০% (বিশ শতাংশ)".
Sixth ScheduleI(32) excludes only previously taxed dividend redistributed by a
company keeping the separate taxed-dividend account; s2(28) defines that income.
Sections62-65 govern the declared financial-income base; s70 keeps business losses
with business income. Book expenses are restored before separating this head.
Official schedule27Aug2026 pp49/56, SHA256
76e80c2dc0b0eb08938a464df97eb3eed7ddbfde011dd53b465a7c8277f3f95a.
Sources, year checks, required facts and limitations: owners/BD/DIVIDEND_INPUT.md. -/
def dividendInput (g : CanonGlobal) : Option (Int × Int × Int) :=
  let co := g.raw.getObjValD TaxKernel.K.«company».name
  let gross := g.company.dividendsReceived
  if companyNonresident g || gross <= 0 then none else
  match optionalInt co "bdDividendBookExpenses",
        optionalInt co "bdDividendAllowableExpenses",
        optionalInt co "bdTaxedDividendRedistribution" with
  | some bookExpenses, some allowedExpenses, some redistributed =>
    if bookExpenses < 0 || allowedExpenses < 0 || redistributed < 0 || redistributed > gross then none else
    let exempt := if TaxKernel.K.«bdDistributorSeparateDividendAccount».bool co then redistributed else 0
    let base := gross - exempt - allowedExpenses
    if base < 0 then none else some (gross, bookExpenses, base)
  | _, _, _ => none

def incomeCharges (g : CanonGlobal) : List Charge :=
  if (shareCapitalInput g).isNone then [] else
  match dividendInput g with
  | none => if g.company.dividendsReceived == 0 then businessAndShareCharges g else []
  | some (gross, bookExpenses, base) =>
    businessAndShareCharges { g with company :=
      { g.company with profit := g.company.profit - gross + bookExpenses } } ++
    [charge .cit "Tax on company dividend income" base id
       (fun b => divR .halfUp (2000 * b) BP) (event := "dividend income")
       (statute := "ITA2023 ss2(28),62-65,70(2), Sixth ScheduleI(32), Seventh Schedule2: company dividend income20%; separate-account taxed-dividend redistribution excluded on declared facts; years2025/2026")]

/-- ITA2023 s2(15)(চ): "জানুয়ারি মাসের প্রথম দিন" / "১২ (বারো) মাস";
s2(24): assessment year starts "জুলাই মাসের প্রথম দিন". Bank calendar income
2025/2026 maps to assessments2026-27/2027-28. Only own annual income heads use
this family selector; payment deductions keep their existing periods.
The existing bank flag declares the taxpayer itself, not a subsidiary.
Original Gazette22June2023 pp3-4/6, SHA256
548be948985991919d9f85bd31a9551664961cecbf578e839b23f42d1e99032e,
https://www.dpp.gov.bd/upload_file/gazettes/49182_84425.pdf.
Both-year amendment chain, annual rate table and full conditions:
owners/BD/BANK_PERIODS.md. Periods generated from BD results/summary.json. -/
def annualIncomeCharges (g : CanonGlobal) : List Charge :=
  (incomeCharges g).map fun c =>
    if g.company.flags.contains "bank" then
      { c with tax := "Financial-institution income tax: " ++ c.tax,
               chargeId := some BdGlobal.ChargeIds.FinancialInstitutionIncomeTax }
    else c

def families : List Family :=
  [{ name := "1200 corporate income tax and withholding", covers := [.cit],
     run := fun _ g _ => if g.entity != .company then [] else
       wht.charges g.company
       ++ annualIncomeCharges g }]

def absent : List Absent :=
  []

def notes : List String := []

def assessmentUnsupported (g : CanonGlobal) : List String :=
  if g.entity != .company then [] else
  (if privateEducationConflict g.company then ["ordinary company assessment unsupported: specified private education institution conflicts with a declared bank, tobacco, mobile or ordinary listedBelow10 tax class; valid dividends remain assessed and institution capital treatment remains unresolved"] else if classConflict g.company then ["ordinary company assessment unsupported: incompatible declared tax categories (listedBelow10 with listed/bank; tobaccoManufacturer with bank/listedBelow10; mobileOperator/mobileQualifiedListing with bank/tobaccoManufacturer/listedBelow10); separate capital and dividend heads remain assessed when their facts are valid"] else []) ++
  (if institutionCapitalUnsupported g then ["specified private education institution capital income is not assessed: statutory taxpayer class and the applicable Seventh Schedule treatment are unresolved; the reported total is partial"] else []) ++
  (if (shareCapitalInput g).isNone then
    ["company capital-income assessment unsupported: malformed or incomplete assessed-base adjustment, or nonresident share gain; no corporate income assessment returned"] else []) ++
  (if g.company.dividendsReceived != 0 && (dividendInput g).isNone then
    ["company dividend-income assessment unsupported: nonresident, negative income, invalid expense/redistribution amounts or financial loss; no corporate income assessment returned"] else [])

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  if g.entity != .company then [] else
  assessmentUnsupported g ++
  (if privateEducation g.company then ["specified private education institution: Part2 খ(2) accessibility surcharge is not modelled; legal accessibility compliance and its separate income base are not established; no complete institutional tax liability is claimed"] else []) ++
  (if decide (0 < g.company.turnover) then ["s163(6) turnover tax (FA2026 s91): turnover read as gross receipts; the excluded businesses, the 0.2 % rate for a manufacturer's first 3 years, the carry-forward of the excess and the reduction for exempt receipts are not distinguished"] else []) ++
  ["annual company rates applied to declared taxable profit; merchant-bank rates, mobile-operator transfer-year IPO rebate, and sector surcharges including the separate tobacco-business-income surcharge not modelled; the declared bank/insurer/finance-company class uses calendar income years; subsidiary status, short accounting periods and approved alternative accounting years are not modelled"]

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard wht.amount { kind := .dividend, amount := 1000, toCompany := false } == 300
#guard wht.amount { kind := .interest, amount := 1000 } == 200
#guard (citAnnual { profit := 1000000 }).due == 275000
#guard (citAnnual { profit := 1000000, flags := ["cashless"] }).due == 250000
#guard (citAnnual { profit := 1000000, flags := ["listed"] }).due == 225000
#guard (citAnnual { profit := 1000000, flags := ["listed", "cashless"] }).due == 200000
#guard (citAnnual { profit := 1000000, flags := ["bank"] }).due == 400000
#guard (citAnnual { profit := 1000000, flags := ["bank", "listed"] }).due == 375000
#guard (citAnnual { profit := 1000000, turnover := 10000000 }).due == 275000
#guard (citAnnual { profit := 100000, turnover := 50000000 }).due == 500000

end BdGlobal.Corporate
