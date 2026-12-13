import InGlobal.Pit
import TaxKernel.Global2.WhtState
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed
import InGlobal.FamilyIds

/-!
# India 2025-26: income-tax on companies and on non-residents' dividends, interest and royalties (1200)

Income-tax Act 1961 and the Finance Act 2025 (Part I and the First Schedule): rates from the Act as read by the registry
(B; `world/B02-g20/in/law/finance_bill_2025.txt` not re-read for this package).
* **s. 115BAA**: domestic companies opting out of exemptions: 22 %, surcharge 10 % of the tax, health and education cess
  4 % of tax + surcharge (25.168 %): `inTax`. Other domestic companies 30 % / 25 % (turnover ≤ Rs 400 crore) + surcharge
  7/12 % not modelled.
* **s. 115A (1) (a)**: foreign companies' dividends, interest and royalties / fees for technical services 20 % + cess 4 %
  (20.8 %; the 2 %/5 % surcharge above Rs 1/10 crore not modelled).
-/

namespace InGlobal.Corporate
open TaxKernel TaxKernel.Global

def wht : Wht :=
  { name := "Withholding tax on payments to non-residents", rules := [
      { kind := .dividend, rateBp := 2080, statute := "ITA s. 115A (1) (a) (i), s. 195; cess 4 %" },
      { kind := .interest, rateBp := 2080, statute := "s. 115A (1) (a) (ii)" },
      { kind := .royalty, rateBp := 2080, statute := "s. 115A (1) (b)" },
      { kind := .services, rateBp := 2080, statute := "s. 115A (1) (b) (fees for technical services)" }] }

-- provenance: property (well-formedness of the parameter record)
theorem wht_valid : TaxKernel.Global.Wht.wf wht = true := by decide

/-- India--Albania agreement signed 2013-07-08, Article 12(2):
"tatimi i vendosur nuk do të tejkalojë 10 për qind të shumës bruto".
Official Albanian Tax Administration in-force list and authenticated Albanian text:
https://tatime.gov.al/legjislacioni/marreveshje-nderkombetare/
https://tatime.gov.al/wp-content/uploads/2026/01/Indi.pdf
PDF SHA256 68a47381300057b4afb12a0219c8de169dd1b80eb3e6215062cb2b9902b7b15b.
The complete-facts flag states that the agreement is in force for the supplied
year and the recipient is the beneficial owner,
Article 12(3) classifies the payment, Article 12(4) effective connection to a
source-state permanent establishment/fixed base is absent, and the supplied
amount excludes any Article 12(6) related-party excess. Recipient residence
is separately supplied through recipientState = AL. No rate is inferred when
these treaty facts are not supplied. The non-indexed treaty rate is the same
on the 2025 and 2026 model keys. -/
def albaniaArticle12 : StateWht :=
  { name := wht.name, rules := [
      { rule := { kind := .royalty, rateBp := 1000, statute := "India-Albania agreement Article 12(2)-(6), complete stated treaty facts" }, tests := [.inStates [TaxKernel.Global.Iso3166.AL]], ifUnknown := .general },
      { rule := { kind := .services, rateBp := 1000, statute := "India-Albania agreement Article 12(2)-(6), managerial/technical/consultancy services, complete stated treaty facts" }, tests := [.inStates [TaxKernel.Global.Iso3166.AL]], ifUnknown := .general }]
      ++ wht.rules.map StateRule.plain }

/- India-Chile Agreement signed9March2020, Article10(2):
"the tax so charged shall not exceed 10 per cent of the gross amount of the dividends".
Authentic English prevails under the signature clause; official Chilean SII copy:
https://www.sii.cl/pagina/jurisprudencia/convenios/doble_imposicion_chile_india_ing.pdf
SHA25654cc7488944e2be7dedb9d3c0d1a68b220e4e81afc584c986a1139e9d9a473ac.
Current SII in-force list, India row: Chile application1January2023; Article30(2)
India application is the April following entry. Both2025/2026 keys are within the period.
https://www.sii.cl/normativa_legislacion/convenios_internacionales.html
fetched27November2026,SHA256f9cf5f99b7d2b490853047cd48eab558bfbd5704cdf29c62e9e7a9a04182ac5e.
Caller supplies inChileArticle10CompleteFacts: Indian-resident payer, Chile-resident
beneficial owner, Article10(3) dividend classification, no Article10(4) effective
connection to an Indian permanent establishment/fixed base, and final Article28
entitlement (including third-jurisdiction, purpose, domestic-law and effective-taxation conditions).
The flag attests these final assessed facts; Article28 qualification is not derived.
RecipientState CL is checked separately; the cap covers source tax on the gross dividend. -/
def chileArticle10 : StateWht :=
  { name := wht.name, rules := [
      { rule := { kind := .dividend, rateBp := 1000, statute := "India-Chile agreement Article10(2)-(4), Article28 entitlement, complete stated treaty facts" }, tests := [.inStates [TaxKernel.Global.Iso3166.CL]], ifUnknown := .general }]
      ++ wht.rules.map StateRule.plain }

/- India-Chile Article11(2), authentic English official SII treaty PDFpp14-15:
"the tax so charged shall not exceed 10 per cent of the gross amount of the interest".
10% is 1000 basis points; this non-indexed cap is in force for both2025 and2026 keys.
Signed9March2020; current force/source URLs and hashes are recorded above for Article10.
Caller inChileArticle11CompleteFacts attests every supplied CL-interest payment has:
Chile-resident beneficial owner; Indian source under Article11(5); ordinary debt-claim
interest under Article11(3), excluding Articles8/10 income; no effective Indian PE/fixed-base
connection under Article11(4); no Article11(6) related-party excess (only the arm's-length
amount is supplied); final Article28 entitlement; ordinary domestic tax higher than the cap.
These are assessed input facts; the model does not independently infer these classifications.
https://www.sii.cl/pagina/jurisprudencia/convenios/doble_imposicion_chile_india_ing.pdf
SHA25654cc7488944e2be7dedb9d3c0d1a68b220e4e81afc584c986a1139e9d9a473ac. -/
def chileArticle11 : StateWht :=
  { name := wht.name, rules := [
      { rule := { kind := .interest, rateBp := 1000, statute := "India-Chile agreement Article11(2)-(6), Article28 entitlement, complete stated treaty facts" }, tests := [.inStates [TaxKernel.Global.Iso3166.CL]], ifUnknown := .general }]
      ++ wht.rules.map StateRule.plain }

/- India-Chile Article12(2), official authentic English treaty PDFpp15-16:
"the tax so charged shall not exceed 10 per cent of the gross amount of the royalties".
10% is 1000 basis points, non-indexed and in force on both2025/2026 keys; force evidence
and source URLs/hashes are recorded above for Article10, agreement signed9March2020.
https://www.sii.cl/pagina/jurisprudencia/convenios/doble_imposicion_chile_india_ing.pdf
SHA25654cc7488944e2be7dedb9d3c0d1a68b220e4e81afc584c986a1139e9d9a473ac.
inChileArticle12CompleteFacts attests every CL royalty is Article12(3) consideration
for covered intellectual-property rights/equipment/information; Chile-resident beneficial owner;
Indian source under12(5); no12(4)effective IndianPE/fixed-base connection;
only12(6)arm's-length amount, with related-party excess excluded; finalArticle28 entitlement;
and ordinary domestic withholding above this cap. These are assessed input facts.
Services are governed separately; no service classification is inferred from this flag. -/
def chileArticle12 : StateWht :=
  { name := wht.name, rules := [
      { rule := { kind := .royalty, rateBp := 1000, statute := "India-Chile agreement Article12(2)-(6), Article28 entitlement, complete stated treaty facts" }, tests := [.inStates [TaxKernel.Global.Iso3166.CL]], ifUnknown := .general }]
      ++ wht.rules.map StateRule.plain }

/- India-Chile Article12A(2), authentic English official SII PDFpp16-17:
"the tax so charged shall not exceed 10 percent of the gross amount of the fees".
10% =1000bp, non-indexed, in force on both2025/2026keys; signed9March2020,
current force evidence above in Article10 and official SII treaty list (India application2023).
https://www.sii.cl/pagina/jurisprudencia/convenios/doble_imposicion_chile_india_ing.pdf
SHA25654cc7488944e2be7dedb9d3c0d1a68b220e4e81afc584c986a1139e9d9a473ac.
inChileArticle12ACompleteFacts attests every CL service payment is managerial, technical
or consultancy consideration under12A(3), excludes employee payments, degree-program
teaching and individual personal-use services, and is not an Article8/16/17 payment;
Chile-resident beneficial owner; Indian source under12A(5), not12A(6)foreignPE/fixed-base
borne fees; no12A(4)effective IndianPE/fixed-base connection; only12A(7)arm's-length
amount, excluding related-party excess; finalArticle28 entitlement; ordinary domestic
withholding above this cap. Classification and final eligibility are assessed input facts. -/
def chileArticle12A : StateWht :=
  { name := wht.name, rules := [
      { rule := { kind := .services, rateBp := 1000, statute := "India-Chile agreement Article12A(2)-(7), Article28 entitlement, complete stated treaty facts" }, tests := [.inStates [TaxKernel.Global.Iso3166.CL]], ifUnknown := .general }]
      ++ wht.rules.map StateRule.plain }

def withholdingCharges (g : CanonGlobal) : List Charge :=
  let inYear := g.year == 2025 || g.year == 2026
  let al := inYear && TaxKernel.K.«inAlbaniaArticle12CompleteFacts».bool g.raw
  let cl := inYear && TaxKernel.K.«inChileArticle10CompleteFacts».bool g.raw
  let cli := inYear && TaxKernel.K.«inChileArticle11CompleteFacts».bool g.raw
  let clr := inYear && TaxKernel.K.«inChileArticle12CompleteFacts».bool g.raw
  let cls := inYear && TaxKernel.K.«inChileArticle12ACompleteFacts».bool g.raw
  if al || cl || cli || clr || cls then
    let rules := (if cl then chileArticle10.rules.take 1 else []) ++
      (if cli then chileArticle11.rules.take 1 else []) ++
      (if clr then chileArticle12.rules.take 1 else []) ++
      (if cls then chileArticle12A.rules.take 1 else []) ++
      (if al then albaniaArticle12.rules.take 2 else []) ++ wht.rules.map StateRule.plain
    let treatyWht : StateWht := { name := wht.name, rules := rules }
    treatyWht.charges g
  else wht.charges g.company

def cit : CorpRegime := { name := "Income-tax on domestic companies (s. 115BAA)", sched := Schedule.flat 2200 }

-- provenance: property (well-formedness of the parameter record)
theorem cit_valid : TaxKernel.Global.CorpRegime.wf cit = true := by decide
/-- s. 115BAA 22 %, surcharge 10 % of it, cess 4 % of tax + surcharge. -/
def inTax (x : Int) : Int := let t := divR .down (2200 * x) BP; let s := t / 10; t + s + (t + s) * 4 / 100
def citIn (co : Company) : Charge :=
  charge .cit "Income-tax (s. 115BAA) + surcharge + cess" (cit.beforeLosses co) (fun _ => cit.taxableProfit co) inTax (statute := "ITA 1961 s. 115BAA (2); Finance Act 2025 (surcharge 10 %, cess 4 %)")

/-- OWN2 2026-11-29. Income-tax Act 1961 s. 80M (1) (CBDT site, Year 2025 page, held in loopholes/cover/ENG57/law/IN): "a deduction of
 an amount equal to so much of the amount of income by way of dividends received from such other domestic company or foreign company
 or business trust as does not exceed the amount of dividend distributed by it on or before the due date"; s. 115BAA (2) (i) denies
 Chapter VI-A deductions "other than the provisions of section 80JJAA or section 80M". Tax year 2025 only: from 2026 the shared kernel
 Rule 2 gives the Income-tax Act 2025 deduction, so it is never given twice. `dividendsPaid` is taken as distributed by the due date
 (as Rule 2 does); dividends received are `dividendsReceived` plus `company.foreignDividendsReceived`; the deduction never exceeds
 the total income. Not modelled: s. 80M (2), an amount already deducted in an earlier year (the line does not state it). -/
def s80M (g : CanonGlobal) : Int :=
  if g.year ≥ 2026 then 0 else
  let foreign := TaxKernel.K.«foreignDividendsReceived».int (g.raw.getObjValD TaxKernel.K.«company».name) 0
  min (pos (g.company.dividendsReceived + foreign)) (pos g.company.dividendsPaid)

def citIn80M (g : CanonGlobal) : Charge :=
  let co := g.company
  let d := s80M g
  if d == 0 then citIn co else
  charge .cit "Income-tax (s. 115BAA) + surcharge + cess" (cit.beforeLosses co) (fun _ => pos (cit.taxableProfit co - d)) inTax
    (statute := "ITA 1961 s. 115BAA (2); Finance Act 2025 (surcharge 10 %, cess 4 %); s. 80M (1): dividends received deducted up to the dividends distributed")

def familiesBase0 : List Family :=
  [{ name := "1200 corporate income tax and withholding", id := some InGlobal.FamilyIds.fam1200CorporateIncomeTaxAndWithholding, covers := [.cit],
     run := fun _ g _ => if g.entity != .company then [] else
       withholdingCharges g
       ++ [citIn80M g] }]

def absent : List Absent :=
  []

def notes : List String := []

/-- India-Albania Article 12(2)-(6): report the unasserted conditional treaty scope. -/
def albaniaArticle12MissingFacts (g : CanonGlobal) : List String :=
  if g.entity == .company && (g.year == 2025 || g.year == 2026) &&
      !TaxKernel.K.«inAlbaniaArticle12CompleteFacts».bool g.raw &&
      g.company.paymentsAbroad.zipIdx.any (fun (p, i) =>
        (paymentXOf g i).recipientState == (TaxKernel.Global.CountryIn.code TaxKernel.Global.Iso3166.AL) && (p.kind == .royalty || p.kind == .services)) then
        ["India-Albania Article 12 eligibility not asserted: beneficial ownership, payment classification, source, effective connection and related-party limits require complete stated facts; domestic withholding applied"]
  else []

/-- Article10/28: report unasserted final entitlement on both year wrappers. -/
def chileArticle10MissingFacts (g : CanonGlobal) : List String :=
  if g.entity != .company then [] else
  (if (g.year == 2025 || g.year == 2026) &&
      !TaxKernel.K.«inChileArticle10CompleteFacts».bool g.raw &&
      g.company.paymentsAbroad.zipIdx.any (fun (p, i) =>
        (paymentXOf g i).recipientState == (TaxKernel.Global.CountryIn.code TaxKernel.Global.Iso3166.CL) && p.kind == .dividend) then
      ["India-Chile Article10/28 eligibility not asserted: residence, beneficial ownership, dividend classification, effective connection and final treaty entitlement require complete stated facts; domestic withholding applied"]
    else [])

/-- Article11/28: unasserted interest entitlement retains the domestic calculation. -/
def chileArticle11MissingFacts (g : CanonGlobal) : List String :=
  if g.entity != .company then [] else
  (if (g.year == 2025 || g.year == 2026) &&
      !TaxKernel.K.«inChileArticle11CompleteFacts».bool g.raw &&
      g.company.paymentsAbroad.zipIdx.any (fun (p, i) =>
        (paymentXOf g i).recipientState == (TaxKernel.Global.CountryIn.code TaxKernel.Global.Iso3166.CL) && p.kind == .interest) then
      ["India-Chile Article11/28 eligibility not asserted: beneficial ownership, debt-claim classification, source, effective connection, related-party limits and final entitlement require complete stated facts; domestic withholding applied"]
    else [])

/-- Article12/28 final royalty entitlement must be supplied. -/
def chileArticle12MissingFacts (g : CanonGlobal) : List String :=
  if g.entity != .company then [] else
  (if (g.year == 2025 || g.year == 2026) &&
      !TaxKernel.K.«inChileArticle12CompleteFacts».bool g.raw &&
      g.company.paymentsAbroad.zipIdx.any (fun (p, i) =>
        (paymentXOf g i).recipientState == (TaxKernel.Global.CountryIn.code TaxKernel.Global.Iso3166.CL) && p.kind == .royalty) then
      ["India-Chile Article12/28 eligibility not asserted: royalty classification, beneficial ownership, source, effective connection, related-party limits and final entitlement require complete stated facts; domestic withholding applied"]
    else [])

/-- Article12A/28: require final technical-service classification and treaty entitlement. -/
def chileArticle12AMissingFacts (g : CanonGlobal) : List String :=
  if g.entity != .company then [] else
  (if (g.year == 2025 || g.year == 2026) &&
      !TaxKernel.K.«inChileArticle12ACompleteFacts».bool g.raw &&
      g.company.paymentsAbroad.zipIdx.any (fun (p, i) =>
        (paymentXOf g i).recipientState == (TaxKernel.Global.CountryIn.code TaxKernel.Global.Iso3166.CL) && p.kind == .services) then
      ["India-Chile Article12A/28 eligibility not asserted: managerial/technical/consultancy classification, excluded services, beneficial ownership, source, effective connection, related-party limits and final entitlement require complete stated facts; domestic withholding applied"]
    else [])

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  if g.entity != .company then [] else
  (if true then ["companies not opting for s. 115BAA (30 %/25 % + 7/12 % surcharge), s. 115BAB, MAT (s. 115JB) not modelled"] else [])
  ++ albaniaArticle12MissingFacts g
  ++ chileArticle10MissingFacts g
  ++ chileArticle11MissingFacts g
  ++ chileArticle12MissingFacts g
  ++ chileArticle12AMissingFacts g

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard inTax 1000000 == 251680
#guard wht.amount { kind := .dividend, amount := 1000, toCompany := true } == 208
#guard wht.amount { kind := .interest, amount := 1000, toCompany := true } == 208
#guard wht.amount { kind := .royalty, amount := 1000, toCompany := true } == 208
#guard wht.amount { kind := .services, amount := 1000, toCompany := true } == 208
#guard wht.amount { kind := .dividend, amount := 10000, toCompany := false } == 2080

/-- Income-tax Act, 2025 s. 36 (2) (held text of Act 30 of 2025): "If the assessee incurs any expenditure for which payment
has been or is to be made to any “specified person”, which in the opinion of the Assessing Officer is excessive or
unreasonable having regard to the— (a) fair market value of the goods, services or facilities ... so much of the
expenditure as considered excessive or unreasonable by him shall not be allowed as a deduction." Interest on a loan from
a director, a substantial shareholder or their relative above the fair market rate is such expenditure.
Company keys: `relatedLoanInterest` (interest paid to the owner or a related party, as deducted in the stated profit),
`relatedLoanPrincipal` and `marketInterestRateBp` (the ceiling rate the provision names, basis points a year).
The part not deductible is added back to the profit. Without the keys nothing changes. -/
def relatedInterestExcess (g : CanonGlobal) : Int :=
  if g.entity != .company then 0 else
  let co := match g.raw.getObjVal? TaxKernel.K.«company».name with | .ok j => j | _ => Lean.Json.null
  let interest := max (TaxKernel.K.«relatedLoanInterest».int co) 0
  let principal := max (TaxKernel.K.«relatedLoanPrincipal».int co) 0
  if interest == 0 then 0 else
  let overRate : Int := match co.getObjVal? TaxKernel.K.«marketInterestRateBp».name with
    | .ok _ => if principal > 0 then max (interest - principal * max (TaxKernel.K.«marketInterestRateBp».int co) 0 / 10000) 0 else 0
    | _ => 0
  let thin : Int := 0
  min interest (overRate + thin)

def withRelatedInterest (g : CanonGlobal) : CanonGlobal :=
  if relatedInterestExcess g == 0 then g
  else { g with company := { g.company with addBacks := g.company.addBacks + relatedInterestExcess g } }

def families : List Family :=
  familiesBase0.map fun f => { f with run := fun args g prev => f.run args (withRelatedInterest g) prev }

end InGlobal.Corporate
