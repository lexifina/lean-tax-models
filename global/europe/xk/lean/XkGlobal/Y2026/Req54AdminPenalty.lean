import TaxKernel.Global
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# XK 2026: 6000 Administrative tax penalties and Art. 110 prompt-settlement reductions (Law No. 08/L-257 arts. 97–110)



## Official primary sources (in force for tax year 2026)
1. **Law No. 08/L-257 on the Administration of Tax Procedures**
   (`LIGJI NR. 08/L-257 PËR ADMINISTRIMIN E PROCEDURAVE TATIMORE` /
    `ZAKON BR. 08/L-257 O UPRAVLJANJU PORESKIM POSTUPCIMA`),
   Official Gazette of the Republic of Kosovo No. 5 / 12 January 2024 (in force 27 January 2024, Art. 123).
   URL: `https://gzk.rks-gov.net/ActDetail.aspx?ActID=85269` (checked live HTTP 200; unamended in 2026).
   - Held Albanian PDF (`global/owners/XK/tax-admin-08-l-257.pdf`):
     sha256 `2b8de966a3753629abcb1cab72e2456d3f25a56be79cc0e7e9f7f0ba6400c685`
   - Held English PDF (`global/owners/XK/tax-admin-08-l-257-en.pdf`):
     sha256 `d68c347517a072b7620e11d3b94086e54ea4b8f690b17f59d6850d6e3ee292a8`
   - Held Serbian PDF (`global/owners/XK/tax-admin-08-l-257-sr.pdf`):
     sha256 `1cb3c5962674e9be1d018ea8490d51933f2fb70dbda976608d99b8646753b231`
2. **Constitutional Court Judgment KO159/24** (published 08.05.2025):
   - Held PDF (`global/owners/XK/tax-admin-ko159-24.pdf`):
     sha256 `ff6056614698eba20fc00a3723f705d02e6e536c3686b822f07d1550fc682064`
   - Confirmed: does not alter Arts. 97–110. No ministerial by-law under Art. 110(9) is published on GZK.

## Verbatim statutory basis and 2026 figures
All figures below are enacted in Law No. 08/L-257 (effective 27 Jan 2024) and remain in force for tax year 2026
(no annual indexation mechanism applies):

- **Art. 97(1)** (tax liability status):
  *"Çdo sanksion i vënë për kundërvajtjet e parapara në nenet 98 deri 109 të këtij ligji konsiderohet detyrim tatimor ndaj ATK dhe i mbledhshëm si tatim."*
- **Art. 98(1)** (unregistered activity / no fiscal certificate): **EUR 500**
  (*"gjobës në shumë të barabartë me pesëqind euro (500.00€)"*).
- **Art. 99(1)** (failure to file mandatory tax declaration resulting in tax liability):
  - Art. 99(1.1) natural business person: **EUR 50** (*"pesëdhjetë euro (50.00€) për personin fizik afarist, për çdo deklaratë të pa deklaruar"*);
  - Art. 99(1.2) legal entity: **EUR 150** (*"njëqindepesëdhjetë euro (150.00€) për personin juridik, për çdo deklaratë të pa deklaruar"*);
  - Art. 99(1.3) non-business natural person: **EUR 20** (*"njëzet euro (20.00€) për personin fizik jo afarist, për çdo deklaratë të pa deklaruar"*).
- **Art. 100(1)-(3)** (tax understatement / refund or credit overstatement):
  - Art. 100(1.1): **15%** (*"pesëmbëdhjetë përqind (15%) të diferencës"*) where understatement is <= **10%** (*"deri në dhjetë përqind (10%) apo më pak"*) of correct tax;
  - Art. 100(1.2): **25%** (*"njëzetepesë përqind (25%) e ndryshimit"*) where understatement is > **10%** (*"më shumë se dhjetë përqind (10%)"*) of correct tax;
  - Art. 100(2): failure to submit a return is deemed a declared amount of 0;
  - Art. 100(3): **25%** (*"njëzetepesë përqind (25%) të vlerës së nën-deklaruar"*) on under-declared turnover under Art. 15(17).
- **Art. 103(1)-(2)** (failure to withhold or pay over withholding tax or KPSF/other contributions): **25%**
  (*"një gjobe prej njëzetepesë përqind (25%) në dallimin në mes të shumës së saktë ... dhe shumës ... që në të vërtetë është paguar"*).
- **Art. 104(1)-(2)** (enforcement non-compliance):
  - Art. 104(1) failure to surrender property subject to seizure: **50%** (*"pesëdhjetë përqind (50%) të shumës së identifikuar sipas paragrafit 3 të nenit 31"*);
  - Art. 104(2) failure to set aside money under Art. 35(1): **100%** (*"të barabartë me shumën e parave në fjalë"*).
- **Art. 105** (representative/advisor return error): **EUR 150** (*"njëqindepesëdhjetë euro (150.00€)"*).
- **Art. 109(1)** (goods without purchase documentation): **30%** (*"tridhjetëpërqind (30%) të vlerës së tregut të atyre mallrave"*).
- **Art. 110(1)** (voluntary disclosure before first notice of inspection, Arts. 97–108): **25% payable** (75% reduction)
  (*"gjobat e mundshme janë njëzetepesë përqind (25%) e gjobave që do të zbatoheshin"*).
- **Art. 110(2)** (voluntary disclosure after first notice, before inspection begins, Arts. 97–108): **50% payable** (50% reduction)
  (*"gjobat maksimale janë pesëdhjetë përqind (50%) e gjobave që do zbatoheshin"*).
- **Art. 110(3)** (lump-sum settlement of unpaid tax liability + interest):
  - Albanian: *"Aty ku tatimpaguesi me detyrim tatimor të pashlyer, paguan detyrimin tatimor së bashku me interesin me një pagesë të njëhershme, gjobat e aplikuara sipas këtij ligji, përveç gjobave sipas nenit 104, do të zbriten në tridhjetëpërqind (30%)."*
  - Serbian: *"Kada poreski obveznik sa neizmerenom poreskom obavezom plaća poresku obavezu zajedno sa kamatom u jednokratnoj uplati, novčane kazne koje se primenjuju prema ovom zakonu, osim novčanih kazni iz člana 104. smanjuju se na trideset (30%)."*
  - English: *"Where the taxpayer with an unpaid tax liability pays the tax liability with a one-time payment, the penalties applied under this Law, except the penalties under Article 104, shall be deducted to thirty percent (30%)."*
  - Literal Albanian/Serbian: **30% payable** (70% reduction), excludes **Art. 104** (leaving Art. 103 eligible).
- **Art. 110(4)** (written installment agreement for unpaid tax, fulfilled with timely compliance on all other taxes):
  - Albanian: *"Aty ku tatimpaguesi me detyrim tatimor të pashlyer, hyn në marrëveshje me shkrim për të paguar tatimin e pashlyer me dy ose më tepër këste, i përmbush kushtet e marrëveshjes me shkrim, dhe i kryen në kohë të gjitha detyrimet e tjera tatimore gjatë kohës së asaj marrëveshjeje, gjobat e aplikuara sipas këtij Ligji, përveç gjobave sipas nenit 103, do të zbriten në pesëdhjetë përqind (50%)."*
  - Serbian: *"u dve ili više rata ... osim novčanih kazni iz člana 103. smanjuju se na pedeset odsto (50%)."*
  - English: *"in one lump sum or in two or more installments ... except the fines under Article 103, will be reduced by fifty percent (50%)."*
  - Payable: **50% payable** (50% reduction), excludes **Art. 103** (leaving Art. 104 eligible).
- **Art. 110(7)** (payment of applied fine within 15 calendar days from notification):
  - Albanian: *"Çdo ndëshkim i aplikuar sipas këtij Ligji, përveç gjobave sipas nenit 103, nëse paguhet brenda afatit pesëmbëdhjetë (15) ditë kalendarike nga data e njoftimit për aplikim të gjobës, paguhet vetëm pesëdhjetë përqind (50%) e vlerës së gjobës të aplikuar."*
  - Payable: **50% payable** (50% reduction), excludes **Art. 103** (leaving Art. 104 eligible).

## Statutory cross-reference and textual divergences modelled
1. **Art. 104 vs Art. 103 exclusion mismatch** (`crossRefMode`):
   - `literal` (default): applies enacted statutory text verbatim — Art. 110(3) excludes **Art. 104** (so Art. 103 penalties qualify for the 30%-payable lump-sum reduction), whereas Art. 110(4) and Art. 110(7) exclude **Art. 103** (so Art. 104 penalties qualify for the 50%-payable installment/15-day reductions).
   - `harmonized_103`: treats Art. 110(3) as excluding **Art. 103** uniformly with Art. 110(4) and Art. 110(7).
2. **"Reduced to 30%" vs "reduced by 30%"** (`reductionReading` for Art. 110(3)):
   - `reduced_to` (default): Albanian *"zbriten në 30%"* / Serbian *"smanjuju se na 30%"* -> **30% payable** (70% reduction).
   - `reduced_by`: alternative reading -> **70% payable** (30% reduction).
3. **Albanian/Serbian vs English text** (`textLanguage`):
   - `sq` (default, Albanian/Serbian): Art. 110(3) requires `interestPaid = true`; Art. 110(4) requires `installments >= 2`.
   - `en` (English text): Art. 110(3) omits interest payment requirement; Art. 110(4) allows `installments >= 1` (*"in one lump sum or in two or more installments"*).

## Statutory conditions status
| Condition | Citation | Status |
|---|---|---|
| Underlying penalty under Arts. 98–109 (direct amount or formula) | Arts. 97(1), 98–109 | modelled |
| Non-filing declaration results in tax liability | Art. 99(1) | input flag (`resultsInTaxLiability`, default `true`) |
| Understatement <= 10% vs > 10% of correct tax | Art. 100(1.1)–(1.2) | modelled |
| Failure to submit return treated as 0 declared | Art. 100(2) | input flag (`failedToFile`, default `false`) |
| Law on Minor Offences statutory penalty cap | Art. 97(2) | not modelled (noted) |
| Voluntary disclosure before / after first notice (Arts. 97–108 only) | Art. 110(1)–(2) | modelled via route / input flags |
| Unpaid tax liability paid in one-time payment | Art. 110(3) | input flags (`settlementMode = "lump_sum"`, `hasUnpaidTaxLiability`) |
| Interest paid together with unpaid tax liability | Art. 110(3) (SQ/SR) | input flag (`interestPaid`, default `true`) |
| Written installment agreement (`>= 2` installments SQ/SR) | Art. 110(4) | input flags (`writtenAgreement`, `installments`) |
| Agreement terms fulfilled & all other taxes paid on time | Art. 110(4) | input flags (`agreementTermsFulfilled`, `otherTaxesTimely`) |
| Fine paid within 15 calendar days of notification | Art. 110(7) | modelled (`daysToPayPenalty <= 15`) |
| Article 104 vs Article 103 exclusion | Art. 110(3), (4), (7) | modelled (`crossRefMode`) |
| Discretionary TAK reduction/removal (reasonable cause/hardship) | Art. 110(5)–(6) | not modelled (input flag `discretionaryReliefRequested` emits note) |
| Official misconduct 3-month penalty-free return correction | Art. 110(8) | not modelled (input flag `officialMisconductReported` emits note) |
| Implementing ministerial by-law | Art. 110(9) | not modelled (not published on GZK) |

## New JSON input keys (read from `company` for `.company`, with fallback to top-level; top-level for `.household`)
- Multi-item array: `adminPenalties` (array of penalty objects accepting the keys below).
- Flat activation / penalty keys:
  - `adminPenalty` (Bool), `penaltyArticle` (String: `"98"`..`"109"`, or sub-article e.g. `"100(1)"`, `"103(1)"`, `"104(1)"`, `"104(2)"`),
  - `assessedPenalty` / `unreducedPenalty` (Int, EUR: direct assessed fine amount before Art. 110 reduction),
  - `correctTax` (Int), `declaredTax` (Int), `paidTax` (Int), `unpaidTax` (Int), `understatedTax` (Int),
  - `understatementOver10Pct` (Bool), `failedToFile` (Bool), `turnoverUnderstatement` (Int),
  - `unpaidWithholdingTax` (Int), `unpaidContributions` (Int),
  - `levyAmount` (Int), `setAsideAmount` (Int), `undocumentedGoodsValue` / `marketValue` (Int),
  - `taxpayerCategory` (String: `"legal_entity"` | `"business_individual"` | `"non_business_individual"`),
  - `unfiledDeclarations` (Int, default `1`), `resultsInTaxLiability` (Bool, default `true`).
- Art. 110 reduction keys:
  - `settlementMode` / `reductionRoute` (String: `"none"` | `"lump_sum"` | `"installment"` | `"prompt_15d"` | `"voluntary_pre_notice"` | `"voluntary_post_notice"`),
  - Boolean shorthands: `lumpSumPayment`, `installmentAgreement`, `paidWithin15Days`, `voluntaryDisclosureBeforeNotice`, `voluntaryDisclosureAfterNotice`,
  - `daysToPayPenalty` (Int, default `15` when `prompt_15d` / `paidWithin15Days` is set),
  - `hasUnpaidTaxLiability` (Bool, default `true`), `interestPaid` (Bool, default `true`),
  - `writtenAgreement` (Bool, default `true`), `installments` (Int, default `2`),
  - `agreementTermsFulfilled` (Bool, default `true`), `otherTaxesTimely` (Bool, default `true`),
  - `crossRefMode` (String: `"literal"` default | `"harmonized_103"`),
  - `reductionReading` (String: `"reduced_to"` default | `"reduced_by"`),
  - `textLanguage` (String: `"sq"` default | `"en"`),
  - `discretionaryReliefRequested` (Bool, default `false`), `officialMisconductReported` (Bool, default `false`).
-/

namespace XkGlobal.Y2026.Req54AdminPenalty
open TaxKernel TaxKernel.Global Lean

def familyName : String :=
  "6000 Gjobat administrative tatimore dhe zbritja sipas nenit 110 (Law 08/L-257 arts. 97–110)"

def taxLabel : String :=
  "Gjoba administrative tatimore (Ligji 08/L-257, neni 110)"

private def hasKey (j : Json) (k : String) : Bool :=
  match j.getObjVal? k with
  | .ok .null => false
  | .ok _ => true
  | .error _ => false

private def strField2 (p s : Json) (k : String) (dflt : String := "") : String :=
  if hasKey p k then strField p k
  else if hasKey s k then strField s k
  else dflt

private def intField2 (p s : Json) (k : String) (dflt : Int := 0) : Int :=
  if hasKey p k then intField p k dflt
  else if hasKey s k then intField s k dflt
  else dflt

private def boolField2 (p s : Json) (k : String) (dflt : Bool := false) : Bool :=
  if hasKey p k then boolField p k dflt
  else if hasKey s k then boolField s k dflt
  else dflt

private def arrField2 (p s : Json) (k : String) : Array Json :=
  if hasKey p k then arrField p k
  else arrField s k

/-- Extract the base article number (e.g. "103(1)" -> "103", "Art. 104(2)" -> "104"). -/
def baseArticle (raw : String) : String :=
  let digits := raw.toList.dropWhile (fun c => !c.isDigit) |>.takeWhile (fun c => c.isDigit)
  String.ofList digits

structure PenaltyItem where
  articleRaw : String := ""
  article : String := ""
  assessedPenalty : Int := 0
  correctTax : Int := 0
  declaredTax : Int := 0
  hasDeclaredTax : Bool := false
  paidTax : Int := 0
  unpaidTax : Int := 0
  understatedTax : Int := 0
  understatementOver10Pct : Bool := false
  failedToFile : Bool := false
  turnoverUnderstatement : Int := 0
  unpaidWithholdingTax : Int := 0
  unpaidContributions : Int := 0
  levyAmount : Int := 0
  setAsideAmount : Int := 0
  undocumentedGoodsValue : Int := 0
  taxpayerCategory : String := "legal_entity"
  unfiledDeclarations : Int := 1
  resultsInTaxLiability : Bool := true
  route : String := "none"
  daysToPayPenalty : Int := 15
  hasDaysToPay : Bool := false
  hasUnpaidTaxLiability : Bool := true
  interestPaid : Bool := true
  writtenAgreement : Bool := true
  installments : Int := 2
  agreementTermsFulfilled : Bool := true
  otherTaxesTimely : Bool := true
  crossRefMode : String := "literal"
  reductionReading : String := "reduced_to"
  textLanguage : String := "sq"
  discretionaryReliefRequested : Bool := false
  officialMisconductReported : Bool := false
  deriving Repr, Inhabited

structure PenaltyInput where
  active : Bool := false
  items : List PenaltyItem := []
  deriving Repr, Inhabited

structure PenaltyOutcome where
  article : String
  route : String
  taxBase : Int
  unreduced : Int
  reduction : Int
  payable : Int
  statute : String
  excludedByCrossRef : Bool
  art103LumpSumLiteralApplied : Bool
  art104InstallmentOr15dApplied : Bool
  reducedByReadingUsed : Bool
  interestBlockedSq : Bool
  interestAllowedEn : Bool
  singleInstallmentBlockedSq : Bool
  singleInstallmentAllowedEn : Bool
  art109ExcludedFromVoluntary : Bool
  discretionaryFlag : Bool
  misconductFlag : Bool
  deriving Repr, Inhabited

private def resolveRoute (j parent : Json) (defaultRoute : String) : String :=
  let r1 := TaxKernel.K.«settlementMode».str j
  let r2 := TaxKernel.K.«reductionRoute».str j
  if r1 != "" then r1
  else if r2 != "" then r2
  else if TaxKernel.K.«voluntaryDisclosureBeforeNotice».bool j false then "voluntary_pre_notice"
  else if TaxKernel.K.«voluntaryDisclosureAfterNotice».bool j false then "voluntary_post_notice"
  else if TaxKernel.K.«lumpSumPayment».bool j false then "lump_sum"
  else if TaxKernel.K.«installmentAgreement».bool j false then "installment"
  else if TaxKernel.K.«paidWithin15Days».bool j false then "prompt_15d"
  else if TaxKernel.K.«daysToPayPenalty».has j then "prompt_15d"
  else if defaultRoute != "" then defaultRoute
  else
    let pr1 := TaxKernel.K.«settlementMode».str parent
    let pr2 := TaxKernel.K.«reductionRoute».str parent
    if pr1 != "" then pr1
    else if pr2 != "" then pr2
    else if TaxKernel.K.«voluntaryDisclosureBeforeNotice».bool parent false then "voluntary_pre_notice"
    else if TaxKernel.K.«voluntaryDisclosureAfterNotice».bool parent false then "voluntary_post_notice"
    else if TaxKernel.K.«lumpSumPayment».bool parent false then "lump_sum"
    else if TaxKernel.K.«installmentAgreement».bool parent false then "installment"
    else if TaxKernel.K.«paidWithin15Days».bool parent false then "prompt_15d"
    else if TaxKernel.K.«daysToPayPenalty».has parent then "prompt_15d"
    else "none"

private def inferArticle (j : Json) (rawArt : String) : String :=
  let b := baseArticle rawArt
  if b != "" then b
  else if TaxKernel.K.«unpaidWithholdingTax».int j 0 > 0 || TaxKernel.K.«unpaidContributions».int j 0 > 0 then "103"
  else if TaxKernel.K.«levyAmount».int j 0 > 0 || TaxKernel.K.«setAsideAmount».int j 0 > 0 then "104"
  else if TaxKernel.K.«undocumentedGoodsValue».int j 0 > 0 || TaxKernel.K.«marketValue».int j 0 > 0 then "109"
  else if TaxKernel.K.«understatedTax».int j 0 > 0 || TaxKernel.K.«turnoverUnderstatement».int j 0 > 0 ||
          TaxKernel.K.«correctTax».int j 0 > 0 || TaxKernel.K.«unpaidTax».int j 0 > 0 then "100"
  else ""

private def parseItem (j parent : Json) (defaultCat : String) (parentRoute parentCrossRef parentReading parentLang : String) : PenaltyItem :=
  let articleRaw :=
    if TaxKernel.K.«penaltyArticle».has j then TaxKernel.K.«penaltyArticle».str j
    else if TaxKernel.K.«article».has j then TaxKernel.K.«article».str j
    else TaxKernel.K.«penaltyArticle».str parent
  let article := inferArticle j articleRaw
  let assessedPenalty :=
    if TaxKernel.K.«assessedPenalty».has j then max 0 (TaxKernel.K.«assessedPenalty».int j 0)
    else if TaxKernel.K.«unreducedPenalty».has j then max 0 (TaxKernel.K.«unreducedPenalty».int j 0)
    else 0
  let correctTax := max 0 (TaxKernel.K.«correctTax».int j 0)
  let hasDeclaredTax := TaxKernel.K.«declaredTax».has j
  let declaredTax := max 0 (TaxKernel.K.«declaredTax».int j 0)
  let paidTax := max 0 (TaxKernel.K.«paidTax».int j 0)
  let unpaidTax := max 0 (TaxKernel.K.«unpaidTax».int j 0)
  let understatedTax := max 0 (TaxKernel.K.«understatedTax».int j 0)
  let understatementOver10Pct := TaxKernel.K.«understatementOver10Pct».bool j false
  let failedToFile := TaxKernel.K.«failedToFile».bool j false
  let turnoverUnderstatement := max 0 (TaxKernel.K.«turnoverUnderstatement».int j 0)
  let unpaidWithholdingTax := max 0 (TaxKernel.K.«unpaidWithholdingTax».int j 0)
  let unpaidContributions := max 0 (TaxKernel.K.«unpaidContributions».int j 0)
  let levyAmount := max 0 (TaxKernel.K.«levyAmount».int j 0)
  let setAsideAmount := max 0 (TaxKernel.K.«setAsideAmount».int j 0)
  let undocumentedGoodsValue :=
    if TaxKernel.K.«undocumentedGoodsValue».has j then max 0 (TaxKernel.K.«undocumentedGoodsValue».int j 0)
    else max 0 (TaxKernel.K.«marketValue».int j 0)
  let taxpayerCategory :=
    let c := TaxKernel.K.«taxpayerCategory».str j
    if c != "" then c else defaultCat
  let unfiledDeclarations := max 0 (TaxKernel.K.«unfiledDeclarations».int j 1)
  let resultsInTaxLiability := TaxKernel.K.«resultsInTaxLiability».bool j true
  let route := resolveRoute j parent parentRoute
  let hasDaysToPay := TaxKernel.K.«daysToPayPenalty».has j || TaxKernel.K.«daysToPayPenalty».has parent
  let daysToPayPenalty :=
    if TaxKernel.K.«daysToPayPenalty».has j then TaxKernel.K.«daysToPayPenalty».int j 15
    else if TaxKernel.K.«daysToPayPenalty».has parent then TaxKernel.K.«daysToPayPenalty».int parent 15
    else 15
  let hasUnpaidTaxLiability := TaxKernel.K.«hasUnpaidTaxLiability».bool j (TaxKernel.K.«hasUnpaidTaxLiability».bool parent true)
  let interestPaid := TaxKernel.K.«interestPaid».bool j (TaxKernel.K.«interestPaid».bool parent true)
  let writtenAgreement := TaxKernel.K.«writtenAgreement».bool j (TaxKernel.K.«writtenAgreement».bool parent true)
  let installments :=
    if TaxKernel.K.«installments».has j then TaxKernel.K.«installments».int j 2
    else TaxKernel.K.«installments».int parent 2
  let agreementTermsFulfilled := TaxKernel.K.«agreementTermsFulfilled».bool j (TaxKernel.K.«agreementTermsFulfilled».bool parent true)
  let otherTaxesTimely := TaxKernel.K.«otherTaxesTimely».bool j (TaxKernel.K.«otherTaxesTimely».bool parent true)
  let crossRefMode :=
    let m := TaxKernel.K.«crossRefMode».str j
    if m != "" then m else parentCrossRef
  let reductionReading :=
    let r := TaxKernel.K.«reductionReading».str j
    if r != "" then r else parentReading
  let textLanguage :=
    let l := TaxKernel.K.«textLanguage».str j
    if l != "" then l else parentLang
  let discretionaryReliefRequested := TaxKernel.K.«discretionaryReliefRequested».bool j (TaxKernel.K.«discretionaryReliefRequested».bool parent false)
  let officialMisconductReported := TaxKernel.K.«officialMisconductReported».bool j (TaxKernel.K.«officialMisconductReported».bool parent false)
  { articleRaw, article, assessedPenalty, correctTax, declaredTax, hasDeclaredTax, paidTax, unpaidTax,
    understatedTax, understatementOver10Pct, failedToFile, turnoverUnderstatement,
    unpaidWithholdingTax, unpaidContributions, levyAmount, setAsideAmount, undocumentedGoodsValue,
    taxpayerCategory, unfiledDeclarations, resultsInTaxLiability, route, daysToPayPenalty, hasDaysToPay,
    hasUnpaidTaxLiability, interestPaid, writtenAgreement, installments, agreementTermsFulfilled,
    otherTaxesTimely, crossRefMode, reductionReading, textLanguage,
    discretionaryReliefRequested, officialMisconductReported }

private def hasActivationKey (j : Json) : Bool :=
  !((TaxKernel.K.«adminPenalties».arr j).isEmpty) ||
  TaxKernel.K.«adminPenalty».bool j false ||
  TaxKernel.K.«assessedPenalty».int j 0 > 0 ||
  TaxKernel.K.«unreducedPenalty».int j 0 > 0 ||
  TaxKernel.K.«penaltyArticle».str j != "" ||
  TaxKernel.K.«unpaidTax».int j 0 > 0 ||
  TaxKernel.K.«understatedTax».int j 0 > 0 ||
  TaxKernel.K.«turnoverUnderstatement».int j 0 > 0 ||
  TaxKernel.K.«unpaidWithholdingTax».int j 0 > 0 ||
  TaxKernel.K.«unpaidContributions».int j 0 > 0 ||
  TaxKernel.K.«levyAmount».int j 0 > 0 ||
  TaxKernel.K.«setAsideAmount».int j 0 > 0 ||
  TaxKernel.K.«undocumentedGoodsValue».int j 0 > 0 ||
  TaxKernel.K.«settlementMode».str j != "" ||
  TaxKernel.K.«reductionRoute».str j != "" ||
  TaxKernel.K.«lumpSumPayment».bool j false ||
  TaxKernel.K.«installmentAgreement».bool j false ||
  TaxKernel.K.«paidWithin15Days».bool j false ||
  TaxKernel.K.«voluntaryDisclosureBeforeNotice».bool j false ||
  TaxKernel.K.«voluntaryDisclosureAfterNotice».bool j false ||
  TaxKernel.K.«discretionaryReliefRequested».bool j false ||
  TaxKernel.K.«officialMisconductReported».bool j false

def readInput (g : CanonGlobal) : PenaltyInput :=
  let comp := if g.entity == .company then g.raw.getObjValD TaxKernel.K.«company».name else Json.null
  let p := if g.entity == .company then comp else g.raw
  let s := g.raw
  let active := hasActivationKey p || hasActivationKey s
  if !active then
    {}
  else
    let defaultCat := if g.entity == .company then "legal_entity" else "non_business_individual"
    let parentCrossRef :=
      let m := strField2 p s "crossRefMode" ""
      if m != "" then m else "literal"
    let parentReading :=
      let r := strField2 p s "reductionReading" ""
      if r != "" then r else "reduced_to"
    let parentLang :=
      let l := strField2 p s "textLanguage" ""
      if l != "" then l else "sq"
    let parentRoute :=
      let r := resolveRoute p s ""
      if r != "none" then r else ""
    let arr := arrField2 p s "adminPenalties"
    let items : List PenaltyItem :=
      if !arr.isEmpty then
        arr.toList.map (fun item => parseItem item p defaultCat parentRoute parentCrossRef parentReading parentLang)
      else
        let flatObj := if hasActivationKey p then p else s
        let fallbackObj := if hasActivationKey p then s else p
        [parseItem flatObj fallbackObj defaultCat "" parentCrossRef parentReading parentLang]
    { active := true, items }

/-- Compute the statutory underlying penalty (base, unreduced fine, base citation) before Art. 110 reductions. -/
def computeUnderlying (it : PenaltyItem) (fallbackTax : Int) : Int × Int × String :=
  if it.assessedPenalty > 0 then
    let artRef := if it.article != "" then s!"art. {it.article}" else "arts. 98–109"
    let base :=
      if it.unpaidTax > 0 then it.unpaidTax
      else if it.unpaidWithholdingTax + it.unpaidContributions > 0 then it.unpaidWithholdingTax + it.unpaidContributions
      else if it.levyAmount > 0 then it.levyAmount
      else if it.setAsideAmount > 0 then it.setAsideAmount
      else if it.correctTax > 0 then it.correctTax
      else it.assessedPenalty
    (base, it.assessedPenalty, artRef)
  else
    match it.article with
    | "98" =>
      (500, 500, "art. 98(1)")
    | "99" =>
      if !it.resultsInTaxLiability then (0, 0, "art. 99(1)")
      else
        let perDecl : Int :=
          if it.taxpayerCategory == "business_individual" then 50
          else if it.taxpayerCategory == "non_business_individual" then 20
          else 150
        let fine := perDecl * it.unfiledDeclarations
        (fine, fine, "art. 99(1)")
    | "100" =>
      if it.turnoverUnderstatement > 0 then
        let fine := divR .down (it.turnoverUnderstatement * 25) 100
        (it.turnoverUnderstatement, fine, "art. 100(3)")
      else
        let correct :=
          if it.correctTax > 0 then it.correctTax
          else if it.unpaidTax > 0 then it.unpaidTax
          else if it.understatedTax > 0 then it.understatedTax
          else fallbackTax
        let declared := if it.failedToFile then 0 else if it.hasDeclaredTax then it.declaredTax else 0
        let diff :=
          if it.understatedTax > 0 then it.understatedTax
          else if it.hasDeclaredTax || it.failedToFile then max 0 (correct - declared)
          else correct
        let over10 :=
          if it.correctTax > 0 then 10 * diff > it.correctTax
          else if it.hasDeclaredTax then 10 * diff > correct
          else if it.understatementOver10Pct then true
          else if correct > 0 then 10 * diff > correct
          else false
        let ratePct := if over10 then 25 else 15
        let sub := if over10 then "art. 100(1.2)" else "art. 100(1.1)"
        let fine := divR .down (diff * ratePct) 100
        (diff, fine, sub)
    | "103" =>
      let diff :=
        let wht := it.unpaidWithholdingTax + it.unpaidContributions
        if wht > 0 then wht
        else if it.unpaidTax > 0 then it.unpaidTax
        else if it.correctTax > 0 then max 0 (it.correctTax - it.paidTax)
        else fallbackTax
      let fine := divR .down (diff * 25) 100
      (diff, fine, "art. 103(1)-(2)")
    | "104" =>
      let isPara2 := it.articleRaw.contains '2' && it.articleRaw != "104" || it.setAsideAmount > 0
      if isPara2 then
        let amt :=
          if it.setAsideAmount > 0 then it.setAsideAmount
          else if it.levyAmount > 0 then it.levyAmount
          else if it.unpaidTax > 0 then it.unpaidTax
          else fallbackTax
        (amt, amt, "art. 104(2)")
      else
        let amt :=
          if it.levyAmount > 0 then it.levyAmount
          else if it.unpaidTax > 0 then it.unpaidTax
          else if it.correctTax > 0 then it.correctTax
          else fallbackTax
        let fine := divR .down (amt * 50) 100
        (amt, fine, "art. 104(1)")
    | "105" =>
      (150, 150, "art. 105")
    | "109" =>
      let mv := it.undocumentedGoodsValue
      let fine := divR .down (mv * 30) 100
      (mv, fine, "art. 109(1)")
    | _ =>
      -- Fallback when settlement route is set on an entity with unpaid/assessed tax but no article specified:
      -- treat as Art. 100 understatement penalty on unpaid/fallback tax.
      if it.unpaidTax > 0 || fallbackTax > 0 then
        let diff := if it.unpaidTax > 0 then it.unpaidTax else fallbackTax
        let ratePct := if it.understatementOver10Pct || it.correctTax == 0 then 25 else 15
        let fine := divR .down (diff * ratePct) 100
        (diff, fine, "art. 100(1)")
      else
        (0, 0, "arts. 98–109")

def evalItem (it : PenaltyItem) (fallbackTax : Int) : PenaltyOutcome :=
  let (taxBase, unreduced, baseRef) := computeUnderlying it fallbackTax
  let isEn := it.textLanguage == "en"
  let isHarmonized := it.crossRefMode == "harmonized_103"
  let isReducedBy := it.reductionReading == "reduced_by"
  let art := it.article
  let (payablePct, routeRef, exclCross, art103Lit, art104Inst15, redByUsed, intBlkSq, intAlwEn, instBlkSq, instAlwEn, art109Vol) :=
    match it.route with
    | "voluntary_pre_notice" =>
      if art == "109" then
        (100, "art. 110(1) (art. 109 excluded)", false, false, false, false, false, false, false, false, true)
      else
        (25, "art. 110(1) (25% payable)", false, false, false, false, false, false, false, false, false)
    | "voluntary_post_notice" =>
      if art == "109" then
        (100, "art. 110(2) (art. 109 excluded)", false, false, false, false, false, false, false, false, true)
      else
        (50, "art. 110(2) (50% payable)", false, false, false, false, false, false, false, false, false)
    | "lump_sum" =>
      let excluded := if isHarmonized then art == "103" else art == "104"
      if excluded then
        let ref := if isHarmonized then "art. 110(3) (harmonized: art. 103 excluded)" else "art. 110(3) (literal: art. 104 excluded)"
        (100, ref, true, false, false, false, false, false, false, false, false)
      else if !it.hasUnpaidTaxLiability then
        (100, "art. 110(3) (no unpaid tax liability)", false, false, false, false, false, false, false, false, false)
      else if !it.interestPaid && !isEn then
        (100, "art. 110(3) (SQ/SR: interest unpaid)", false, false, false, false, true, false, false, false, false)
      else
        let pct := if isReducedBy then 70 else 30
        let ref :=
          if isReducedBy then "art. 110(3) (reduced by 30%: 70% payable)"
          else "art. 110(3) (reduced to 30%: 30% payable)"
        (pct, ref, false, !isHarmonized && art == "103", false, isReducedBy, false, !it.interestPaid && isEn, false, false, false)
    | "installment" =>
      if art == "103" then
        (100, "art. 110(4) (art. 103 excluded)", true, false, false, false, false, false, false, false, false)
      else if !it.hasUnpaidTaxLiability || !it.writtenAgreement || !it.agreementTermsFulfilled || !it.otherTaxesTimely then
        (100, "art. 110(4) (statutory conditions unmet)", false, false, false, false, false, false, false, false, false)
      else if it.installments < 2 && !isEn then
        (100, "art. 110(4) (SQ/SR: requires >= 2 installments)", false, false, false, false, false, false, true, false, false)
      else if it.installments < 1 then
        (100, "art. 110(4) (invalid installment count)", false, false, false, false, false, false, false, false, false)
      else
        (50, "art. 110(4) (50% payable)", false, false, art == "104", false, false, false, false, it.installments == 1 && isEn, false)
    | "prompt_15d" =>
      if art == "103" then
        (100, "art. 110(7) (art. 103 excluded)", true, false, false, false, false, false, false, false, false)
      else if it.daysToPayPenalty < 0 || it.daysToPayPenalty > 15 then
        (100, "art. 110(7) (paid after 15 calendar days)", false, false, false, false, false, false, false, false, false)
      else
        (50, "art. 110(7) (50% payable within 15 days)", false, false, art == "104", false, false, false, false, false, false)
    | _ =>
      (100, "no art. 110 reduction", false, false, false, false, false, false, false, false, false)
  let payable := divR .down (unreduced * payablePct) 100
  let reduction := unreduced - payable
  let statute := s!"Law 08/L-257 {baseRef}; {routeRef}"
  { article := art, route := it.route, taxBase, unreduced, reduction, payable, statute,
    excludedByCrossRef := exclCross,
    art103LumpSumLiteralApplied := art103Lit,
    art104InstallmentOr15dApplied := art104Inst15,
    reducedByReadingUsed := redByUsed,
    interestBlockedSq := intBlkSq,
    interestAllowedEn := intAlwEn,
    singleInstallmentBlockedSq := instBlkSq,
    singleInstallmentAllowedEn := instAlwEn,
    art109ExcludedFromVoluntary := art109Vol,
    discretionaryFlag := it.discretionaryReliefRequested,
    misconductFlag := it.officialMisconductReported }

def evalCharge (g : CanonGlobal) (prevTaxDue : Int := 0) : Option (Charge × PenaltyInput × List PenaltyOutcome) :=
  let inp := readInput g
  if !inp.active then none
  else
    let fallbackTax :=
      if prevTaxDue > 0 then prevTaxDue
      else if g.entity == .company then divR .down (max 0 g.company.profit * 10) 100
      else 0
    let outcomes := inp.items.map (fun it => evalItem it fallbackTax)
    let totalBase := isum (outcomes.map (·.taxBase))
    let totalGross := isum (outcomes.map (·.unreduced))
    let totalReduction := isum (outcomes.map (·.reduction))
    let statute :=
      match outcomes with
      | [o] => o.statute
      | _ => "Law 08/L-257 arts. 97–110 (administrative penalties and art. 110 reductions)"
    let eventLabel :=
      match outcomes with
      | [o] => s!"admin penalty ({o.route})"
      | _ => "admin penalties"
    let c := charge .other taxLabel totalBase (fun _ => totalBase) (fun _ => totalGross)
      (credit := totalReduction) (refundable := false)
      (event := eventLabel) (level := .central) (bearer := .entity) (statute := statute)
    some (c, inp, outcomes)

set_option linter.unusedVariables false in
def family : Family :=
  { name := familyName,
    covers := [],
    run := fun args g prev =>
      let prevDue := isum (prev.map (·.due))
      match evalCharge g prevDue with
      | some (c, _, _) => [c]
      | none => [] }

def notes (g : CanonGlobal) : List String :=
  match evalCharge g 0 with
  | none => []
  | some (_, _, outcomes) =>
    let crossRefNote :=
      if outcomes.any (·.art103LumpSumLiteralApplied) then
        ["6000 XK Law 08/L-257 art. 110(3): literal enacted text excludes art. 104 (not art. 103), so art. 103 withholding/contribution penalty qualifies for 30%-payable lump-sum settlement (compare art. 110(4) and 110(7), which exclude art. 103; set crossRefMode='harmonized_103' to exclude art. 103)"]
      else if outcomes.any (·.art104InstallmentOr15dApplied) then
        ["6000 XK Law 08/L-257 art. 110(4)/(7): literal enacted text excludes art. 103 (not art. 104), so art. 104 enforcement penalty qualifies for 50%-payable reduction (compare art. 110(3), which excludes art. 104)"]
      else if outcomes.any (·.excludedByCrossRef) then
        ["6000 XK Law 08/L-257 art. 110(3)/(4)/(7): penalty excluded from reduction under applicable article cross-reference (art. 110(3) literal excludes art. 104; art. 110(4) and 110(7) exclude art. 103)"]
      else []
    let readingNote :=
      if outcomes.any (·.reducedByReadingUsed) then
        ["6000 XK Law 08/L-257 art. 110(3): 'reduced_by' reading applied (70% payable / 30% reduction); literal Albanian ('zbriten në 30%') and Serbian ('smanjuju se na 30%') state reduction to 30% (30% payable / 70% reduction)"]
      else if outcomes.any (fun o => o.route == "lump_sum" && o.reduction > 0) then
        ["6000 XK Law 08/L-257 art. 110(3): literal Albanian ('zbriten në 30%') and Serbian ('smanjuju se na 30%') applied (30% payable / 70% reduction; set reductionReading='reduced_by' for 70% payable)"]
      else []
    let langNote :=
      if outcomes.any (·.interestBlockedSq) then
        ["6000 XK Law 08/L-257 art. 110(3): reduction denied under Albanian/Serbian text because interest was not paid with principal ('së bashku me interesin'); English text omits the interest requirement"]
      else if outcomes.any (·.interestAllowedEn) then
        ["6000 XK Law 08/L-257 art. 110(3): reduction allowed under English text without interest payment; Albanian/Serbian texts require principal together with interest ('së bashku me interesin')"]
      else if outcomes.any (·.singleInstallmentBlockedSq) then
        ["6000 XK Law 08/L-257 art. 110(4): reduction denied under Albanian/Serbian text because agreement has fewer than two installments ('me dy ose më tepër këste'); English text adds 'in one lump sum or'"]
      else if outcomes.any (·.singleInstallmentAllowedEn) then
        ["6000 XK Law 08/L-257 art. 110(4): single-payment written agreement allowed under English text ('in one lump sum or in two or more installments'); Albanian/Serbian texts specify two or more installments"]
      else []
    let vol109Note :=
      if outcomes.any (·.art109ExcludedFromVoluntary) then
        ["6000 XK Law 08/L-257 art. 110(1)-(2): voluntary disclosure reduction applies only to arts. 97–108 and excludes art. 109 (goods without purchase documentation)"]
      else []
    let discNote :=
      if outcomes.any (·.discretionaryFlag) then
        ["6000 XK Law 08/L-257 art. 110(5)-(6): discretionary case-by-case TAK reduction/removal (reasonable cause, good faith, hardship) is not modelled"]
      else []
    let miscNote :=
      if outcomes.any (·.misconductFlag) then
        ["6000 XK Law 08/L-257 art. 110(8): discretionary TAK Director 3-month return correction following reported official misconduct is not modelled"]
      else []
    let capNote :=
      ["6000 XK Law 08/L-257 art. 97(2) & art. 110(9): Law on Minor Offences statutory upper limits and unissued ministerial by-law are not modelled"]
    crossRefNote ++ readingNote ++ langNote ++ vol109Note ++ discNote ++ miscNote ++ capNote

-- Unit tests (#guard)
private def mkPenCompany (extra : List (String × Json)) : CanonGlobal :=
  let comp := Json.mkObj ([("id", Json.str "XK_pen110"), ("revenue", Json.num 100000), ("profit", Json.num 50000)] ++ extra)
  let raw := Json.mkObj [("entity", Json.str "company"), ("year", Json.num 2026), ("company", comp)]
  { id := "XK_pen110", year := 2026, entity := .company, household := { id := "XK_pen110" },
    company := { profit := 50000 }, raw := raw }

-- 1. Inactive on bare XK_pen110 (no penalty keys)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (evalCharge (mkPenCompany [])).isNone

-- 2. Art. 100(1.1) boundary: 10% exact understatement (correctTax=10000, declaredTax=9000 -> diff=1000 -> 15% = 150)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard match evalCharge (mkPenCompany [
    ("penaltyArticle", Json.str "100"), ("correctTax", Json.num 10000), ("declaredTax", Json.num 9000)]) with
  | some (c, _, _) => c.gross == 150 && c.credit == 0 && c.due == 150
  | none => false

-- 3. Art. 100(1.2) boundary: >10% understatement (correctTax=10000, declaredTax=8999 -> diff=1001 -> 25% = 250)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard match evalCharge (mkPenCompany [
    ("penaltyArticle", Json.str "100"), ("correctTax", Json.num 10000), ("declaredTax", Json.num 8999)]) with
  | some (c, _, _) => c.gross == 250 && c.credit == 0 && c.due == 250
  | none => false

-- 4. Art. 103 WHT penalty (25% of 40,000 = 10,000) + Art. 110(3) literal lump sum:
--    Literal art. 110(3) excludes art. 104 (not art. 103) -> reduced to 30% (3,000 due, 7,000 relief)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard match evalCharge (mkPenCompany [
    ("penaltyArticle", Json.str "103"), ("unpaidWithholdingTax", Json.num 40000),
    ("settlementMode", Json.str "lump_sum")]) with
  | some (c, _, _) => c.gross == 10000 && c.credit == 7000 && c.due == 3000
  | none => false

-- 5. Same Art. 103 penalty under Art. 110(3) harmonized_103: excluded -> 10,000 due, 0 relief
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard match evalCharge (mkPenCompany [
    ("penaltyArticle", Json.str "103"), ("unpaidWithholdingTax", Json.num 40000),
    ("settlementMode", Json.str "lump_sum"), ("crossRefMode", Json.str "harmonized_103")]) with
  | some (c, _, _) => c.gross == 10000 && c.credit == 0 && c.due == 10000
  | none => false

-- 5a. Where the art. 110(3) readings part (readings.json XK-1): the same penalty under the alternative 'reduced_by'
--     reading -> 70 % payable (7,000 due, 3,000 relief) against the default 'reduced_to' 3,000 due (guard 4)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard match evalCharge (mkPenCompany [
    ("penaltyArticle", Json.str "103"), ("unpaidWithholdingTax", Json.num 40000),
    ("settlementMode", Json.str "lump_sum"), ("reductionReading", Json.str "reduced_by")]) with
  | some (c, _, _) => c.gross == 10000 && c.credit == 3000 && c.due == 7000
  | none => false

-- 5b. Where the language readings part (readings.json XK-3): interest not paid with the lump sum; the Albanian/Serbian
--     text requires it (no art. 110(3) relief, 10,000 due), the English text does not (3,000 due)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard match evalCharge (mkPenCompany [
    ("penaltyArticle", Json.str "103"), ("unpaidWithholdingTax", Json.num 40000),
    ("settlementMode", Json.str "lump_sum"), ("interestPaid", Json.bool false)]) with
  | some (c, _, _) => c.gross == 10000 && c.credit == 0 && c.due == 10000
  | none => false
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard match evalCharge (mkPenCompany [
    ("penaltyArticle", Json.str "103"), ("unpaidWithholdingTax", Json.num 40000),
    ("settlementMode", Json.str "lump_sum"), ("interestPaid", Json.bool false), ("textLanguage", Json.str "en")]) with
  | some (c, _, _) => c.gross == 10000 && c.credit == 7000 && c.due == 3000
  | none => false

-- 6. Same Art. 103 penalty under Art. 110(4) installment agreement: excluded -> 10,000 due
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard match evalCharge (mkPenCompany [
    ("penaltyArticle", Json.str "103"), ("unpaidWithholdingTax", Json.num 40000),
    ("settlementMode", Json.str "installment")]) with
  | some (c, _, _) => c.gross == 10000 && c.credit == 0 && c.due == 10000
  | none => false

-- 7. Same Art. 103 penalty under Art. 110(7) 15-day payment: excluded -> 10,000 due
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard match evalCharge (mkPenCompany [
    ("penaltyArticle", Json.str "103"), ("unpaidWithholdingTax", Json.num 40000),
    ("settlementMode", Json.str "prompt_15d"), ("daysToPayPenalty", Json.num 10)]) with
  | some (c, _, _) => c.gross == 10000 && c.credit == 0 && c.due == 10000
  | none => false

-- 8. Art. 104(1) levy penalty (50% of 20,000 = 10,000):
--    Art. 110(3) literal excludes art. 104 -> 10,000 due
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard match evalCharge (mkPenCompany [
    ("penaltyArticle", Json.str "104"), ("levyAmount", Json.num 20000),
    ("settlementMode", Json.str "lump_sum")]) with
  | some (c, _, _) => c.gross == 10000 && c.credit == 0 && c.due == 10000
  | none => false

-- 9. Art. 104(1) levy penalty under Art. 110(4) installment agreement:
--    Art. 110(4) excludes art. 103 (NOT art. 104) -> reduced to 50% (5,000 due, 5,000 relief)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard match evalCharge (mkPenCompany [
    ("penaltyArticle", Json.str "104"), ("levyAmount", Json.num 20000),
    ("settlementMode", Json.str "installment")]) with
  | some (c, _, _) => c.gross == 10000 && c.credit == 5000 && c.due == 5000
  | none => false

-- 10. Art. 104(2) set-aside penalty (100% of 10,000 = 10,000) under Art. 110(7) within 15 days -> 5,000 due
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard match evalCharge (mkPenCompany [
    ("penaltyArticle", Json.str "104(2)"), ("setAsideAmount", Json.num 10000),
    ("settlementMode", Json.str "prompt_15d"), ("daysToPayPenalty", Json.num 15)]) with
  | some (c, _, _) => c.gross == 10000 && c.credit == 5000 && c.due == 5000
  | none => false

-- 11. Art. 110(7) day 16 boundary: no reduction -> 10,000 due
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard match evalCharge (mkPenCompany [
    ("penaltyArticle", Json.str "104(2)"), ("setAsideAmount", Json.num 10000),
    ("settlementMode", Json.str "prompt_15d"), ("daysToPayPenalty", Json.num 16)]) with
  | some (c, _, _) => c.gross == 10000 && c.credit == 0 && c.due == 10000
  | none => false

-- 12. Art. 110(3) reduced_by reading (70% payable / 30% relief)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard match evalCharge (mkPenCompany [
    ("penaltyArticle", Json.str "100"), ("unpaidTax", Json.num 40000),
    ("settlementMode", Json.str "lump_sum"), ("reductionReading", Json.str "reduced_by")]) with
  | some (c, _, _) => c.gross == 10000 && c.credit == 3000 && c.due == 7000
  | none => false

-- 13. Art. 110(3) unpaid interest: denied under SQ/SR, allowed under EN
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard match evalCharge (mkPenCompany [
    ("penaltyArticle", Json.str "100"), ("unpaidTax", Json.num 40000),
    ("settlementMode", Json.str "lump_sum"), ("interestPaid", Json.bool false)]) with
  | some (c, _, _) => c.gross == 10000 && c.credit == 0 && c.due == 10000
  | none => false

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard match evalCharge (mkPenCompany [
    ("penaltyArticle", Json.str "100"), ("unpaidTax", Json.num 40000),
    ("settlementMode", Json.str "lump_sum"), ("interestPaid", Json.bool false),
    ("textLanguage", Json.str "en")]) with
  | some (c, _, _) => c.gross == 10000 && c.credit == 7000 && c.due == 3000
  | none => false

-- 14. Art. 110(4) single installment: denied under SQ/SR, allowed under EN; otherTaxesTimely=false denies
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard match evalCharge (mkPenCompany [
    ("penaltyArticle", Json.str "100"), ("unpaidTax", Json.num 40000),
    ("settlementMode", Json.str "installment"), ("installments", Json.num 1)]) with
  | some (c, _, _) => c.gross == 10000 && c.credit == 0 && c.due == 10000
  | none => false

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard match evalCharge (mkPenCompany [
    ("penaltyArticle", Json.str "100"), ("unpaidTax", Json.num 40000),
    ("settlementMode", Json.str "installment"), ("installments", Json.num 1),
    ("textLanguage", Json.str "en")]) with
  | some (c, _, _) => c.gross == 10000 && c.credit == 5000 && c.due == 5000
  | none => false

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard match evalCharge (mkPenCompany [
    ("penaltyArticle", Json.str "100"), ("unpaidTax", Json.num 40000),
    ("settlementMode", Json.str "installment"), ("otherTaxesTimely", Json.bool false)]) with
  | some (c, _, _) => c.gross == 10000 && c.credit == 0 && c.due == 10000
  | none => false

-- 15. Art. 110(1) voluntary disclosure before notice: 25% payable on Art. 100, excluded on Art. 109
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard match evalCharge (mkPenCompany [
    ("penaltyArticle", Json.str "100"), ("unpaidTax", Json.num 40000),
    ("settlementMode", Json.str "voluntary_pre_notice")]) with
  | some (c, _, _) => c.gross == 10000 && c.credit == 7500 && c.due == 2500
  | none => false

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard match evalCharge (mkPenCompany [
    ("penaltyArticle", Json.str "109"), ("undocumentedGoodsValue", Json.num 10000),
    ("settlementMode", Json.str "voluntary_pre_notice")]) with
  | some (c, _, _) => c.gross == 3000 && c.credit == 0 && c.due == 3000
  | none => false

-- 16. Art. 99(1.2) legal entity non-filing (2 returns * 150 = 300) + Art. 110(7) 15-day -> 150 due
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard match evalCharge (mkPenCompany [
    ("penaltyArticle", Json.str "99"), ("unfiledDeclarations", Json.num 2),
    ("settlementMode", Json.str "prompt_15d")]) with
  | some (c, _, _) => c.gross == 300 && c.credit == 150 && c.due == 150
  | none => false

end XkGlobal.Y2026.Req54AdminPenalty
