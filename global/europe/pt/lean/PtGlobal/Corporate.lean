import PtGlobal.Pit
import TaxKernel.Global2.WhtState
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed
import PtGlobal.ChargeIds

/-!
# PT 2025: Imposto sobre o Rendimento das Pessoas Coletivas (1200) and withholding on payments abroad

Source: Lei n.º 45-A/2024 (Orçamento do Estado para 2025), Diário da República PDF kept by the 1.x model (`pt/law/Lei_45_A_2024.pdf`), which restates CIRC art. 87.º; sha256 in `law/SHA256SUMS`.
* CIRC art. 87.º: "1 - A taxa do IRC é de 20 %, exceto nos casos previstos nos números seguintes. 2 - No caso de sujeitos passivos que ... sejam qualificados como pequena ou média empresa ... a taxa de IRC aplicável aos primeiros 50 000 € de matéria coletável é de 16 %, aplicando-se a taxa prevista no número anterior ao excedente"

## FT review (2026-11-21, second pass): derrama estadual (CIRC art. 87.º-A)
Source: Portal das Finanças, CIRC art. 87.º-A, an archived copy 2025-04-19
(`https://info.portaldasfinancas.gov.pt/pt/informacao_fiscal/codigos_tributarios/CIRC_2R/Pages/irc87a.aspx`,
saved as `pt/law/circ87a_2025-04-19.html`; the same wording live in 2026):
* n.º 1: "Sobre a parte do lucro tributável superior a (euro) 1 500 000 ... incidem as taxas adicionais constantes da
  tabela seguinte: (Redação da Lei n.º 114/2017 ...) De mais de 1500 000 até 7 500 000 ... 3; De mais de 7 500 000 até
  35 000 000 ... 5; Superior a 35 000 000 ... 9"; n.º 2 b) (in our words): above EUR 1 500 000 the profit is split into a slice of EUR 6 000 000 at 3 %, a slice of EUR 27 500 000 at 5 % and the rest above EUR 35 000 000 at 9 %
* The base is the *lucro tributável* (before the deduction of tax losses, which gives the matéria coletável): the
  charge's base and relieved base are the profit before losses. A central-government tax (level central).


## 1200 Retenção na fonte de IRC (não residentes): dividend, interest, royalty, services (pass 8, grade A)
Source: Código do IRC art. 4.º, 87.º, 94.º, Portal das Finanças (`pt/law/irc4.txt`, `pt/law/irc87.txt`, `pt/law/irc94.txt`).
* art. 87.º n.º 4: for entities without seat, management or PE in Portugal "a taxa do IRC é de 25%"
* art. 94.º n.º 1: withholding on industrial/intellectual property income (a), capital income (c) and "outras prestações de serviços realizados ou utilizados em território português" (g); n.º 3 b): definitive for non-residents without a PE
* art. 4.º n.º 3 c) 7): services performed or used in Portugal, except transport, communications and financial activities


## 1200 Retenção na fonte de IRS (não residentes): dividend, interest, royalty, services (pass 9, grade A)
Source: Código do IRS art. 71.º, Portal das Finanças (`pt/law/cirs71.txt`).
* n.º 1: "Estão sujeitos a retenção na fonte a título definitivo, à taxa liberatória de 28 %: a) Os rendimentos de capitais obtidos em território português, por residentes ou não residentes" paid by entities with organised accounts
* n.º 4: "à taxa liberatória de 25 %" for non-residents: a) employment income and all business and professional income, even from isolated acts
* n.º 4 b): 25 % on capital income within art. 5.º n.º 2 m) and n); n.º 17 b): 35 % on qualifying listed-state recipients without a Portuguese establishment.
-/

namespace PtGlobal.Corporate
open TaxKernel TaxKernel.Global

def cit : CorpRegime :=
  { name := "Imposto sobre o Rendimento das Pessoas Coletivas", chargeId := some PtGlobal.ChargeIds.ImpostoSobreORendimentoDasPessoasColetiv,   sched := Schedule.flat 2000,   smallTurnover := 50000000,   smallSched := Schedule.ofList [(0, 1600), (50000, 2000)] }

-- provenance: property (well-formedness of the parameter record)
theorem cit_valid : TaxKernel.Global.CorpRegime.wf cit = true := by decide

def citStatute : String := "CIRC art. 87.º n.º 1 (20 %), n.º 2 (16 % sobre os primeiros 50 000 €, PME), na redação da Lei n.º 45-A/2024 (OE 2025)"

/-- CIRC art. 87.º-A (derrama estadual): 3 % / 5 % / 9 % on the lucro tributável above 1.5 m / 7.5 m / 35 m €. -/
def derramaEstadual : Schedule := Schedule.ofList [(0, 0), (1500000, 300), (7500000, 500), (35000000, 900)]

-- provenance: property (well-formedness of the parameter record)
theorem derramaEstadual_valid : TaxKernel.Schedule.wf derramaEstadual = true := by decide

def derramaStatute : String := "CIRC art. 87.º-A n.º 1, 2 (derrama estadual: 3 % de 1 500 000 a 7 500 000 €, 5 % até 35 000 000 €, 9 % acima; Lei n.º 114/2017)"

def derramaCharge (co : Company) : Charge :=
  charge .cit "Derrama estadual" (chargeId := some PtGlobal.ChargeIds.DerramaEstadual) (cit.beforeLosses co) id (fun b => derramaEstadual.tax {} b) (statute := derramaStatute)

/-- Lei73/2013 Art18: municipal tax on taxable profit before carried losses, at the annually declared rate.
Default jurisdiction is Lisbon. Deliberation602/AML/2025 adopted16December2025 sets1.5% forturnover aboveEUR150000.
Lei51/2018 Art2 amendedLei73/2013 Art18(1): the rate remains in force until another decision.
The knownLisbondecision therefore continues as the2026default; an explicitannualrate supplies a subsequentdecision.
A positive company.municipalRateBp (at most150) supplies another annual declaration; zero is neutral.
company.flags municipalExempt asserts an applicable annual exemption. -/
def municipalCharges (year : Int) (g : CanonGlobal) : List Charge :=
  let cj := g.raw.getObjValD TaxKernel.K.«company».name
  let place := match cj.getObjVal? TaxKernel.K.«municipality».name with
    | .ok (.str s) => s
    | _ => "Lisboa"
  let declared := TaxKernel.K.«municipalRateBp».int cj 0
  let lisbon := place == "Lisboa" || place == "Lisbon" || place == ""
  let defaultRate := if (year == 2025 || year == 2026) && lisbon then 150 else 0
  let rate := if declared > 0 && declared <= 150 then declared else if declared == 0 then defaultRate else 0
  let defaultExempt := declared == 0 && lisbon &&
    (match cj.getObjValAs? Int "turnover" with
     | .ok t => t >= 0 && t <= 150000
     | _ => false)
  if rate == 0 || defaultExempt || g.company.flags.contains "municipalExempt" then [] else
    [charge .cit "Derrama municipal" (cit.beforeLosses g.company) id (fun b => divR .down (rate * pos b) BP)
       (level := .local) (statute := "Lei73/2013 Art18(1), amendedLei51/2018 Art2 effective1January2019: ratecontinuesuntilnewdecision; LisbonDeliberation602/AML/2025 adoptsProposal609/CM/2025,1.5% ifturnover>EUR150000, continuingdefault2026; positive declaredrate asserts applicableannualdecision; https://www.am-lisboa.pt/301000/1/027328,000908/index.htm")]


/-- CIRC art. 4.º n.º 3 c) 7), art. 87.º n.º 4, art. 94.º n.º 1 a), c), g), n.º 3 b) -/
def p8wht : Wht :=
  { name := "Retenção na fonte de IRC (não residentes)", rules := [
    { kind := .dividend, toCompany := some true, minStakeBp := 0, rateBp := 2500, statute := "CIRC art. 94.º n.º 1 c), n.º 3 b), art. 87.º n.º 4: 25 % (definitive) on dividends" },   { kind := .interest, toCompany := some true, minStakeBp := 0, rateBp := 2500, statute := "CIRC art. 94.º n.º 1 c), n.º 3 b), art. 87.º n.º 4: 25 % (definitive) on interest" },   { kind := .royalty, toCompany := some true, minStakeBp := 0, rateBp := 2500, statute := "CIRC art. 94.º n.º 1 a), n.º 3 b), art. 87.º n.º 4: 25 % (definitive) on royalties" },   { kind := .services, toCompany := some true, minStakeBp := 0, rateBp := 2500, statute := "CIRC art. 94.º n.º 1 g), n.º 3 b), art. 87.º n.º 4: 25 % (definitive) on services performed or used in Portugal" }] }

-- provenance: property (well-formedness of the parameter record)
theorem p8wht_valid : TaxKernel.Global.Wht.wf p8wht = true := by decide

/-- Portaria 150/2004, lista; Portaria 292/2025/1 arts. 1.º–2.º: “produz efeitos a partir de 1 de janeiro de 2026”. -/
def listedRecipientStates (year : Nat) : List TaxKernel.Global.Iso3166 :=
  if year != 2025 && year != 2026 then [] else
    [TaxKernel.Global.Iso3166.AI, TaxKernel.Global.Iso3166.AG, TaxKernel.Global.Iso3166.AW, TaxKernel.Global.Iso3166.SH, TaxKernel.Global.Iso3166.BS, TaxKernel.Global.Iso3166.BH, TaxKernel.Global.Iso3166.BB, TaxKernel.Global.Iso3166.BZ, TaxKernel.Global.Iso3166.BM, TaxKernel.Global.Iso3166.BO, TaxKernel.Global.Iso3166.BN, TaxKernel.Global.Iso3166.GG, TaxKernel.Global.Iso3166.JE, TaxKernel.Global.Iso3166.KY, TaxKernel.Global.Iso3166.CC,
     TaxKernel.Global.Iso3166.CK, TaxKernel.Global.Iso3166.CR, TaxKernel.Global.Iso3166.DJ, TaxKernel.Global.Iso3166.DM, TaxKernel.Global.Iso3166.AE, TaxKernel.Global.Iso3166.FK, TaxKernel.Global.Iso3166.FJ, TaxKernel.Global.Iso3166.GM, TaxKernel.Global.Iso3166.GD, TaxKernel.Global.Iso3166.GI, TaxKernel.Global.Iso3166.GU, TaxKernel.Global.Iso3166.GY, TaxKernel.Global.Iso3166.HN, TaxKernel.Global.Iso3166.JM, TaxKernel.Global.Iso3166.JO,
     TaxKernel.Global.Iso3166.KI, TaxKernel.Global.Iso3166.KW, TaxKernel.Global.Iso3166.LB, TaxKernel.Global.Iso3166.LR, TaxKernel.Global.Iso3166.MV, TaxKernel.Global.Iso3166.IM, TaxKernel.Global.Iso3166.MP, TaxKernel.Global.Iso3166.MH, TaxKernel.Global.Iso3166.MU, TaxKernel.Global.Iso3166.MC, TaxKernel.Global.Iso3166.MS, TaxKernel.Global.Iso3166.NR, TaxKernel.Global.Iso3166.CX, TaxKernel.Global.Iso3166.NU, TaxKernel.Global.Iso3166.NF,
     TaxKernel.Global.Iso3166.OM, TaxKernel.Global.Iso3166.PW, TaxKernel.Global.Iso3166.PA, TaxKernel.Global.Iso3166.PN, TaxKernel.Global.Iso3166.PF, TaxKernel.Global.Iso3166.PR, TaxKernel.Global.Iso3166.QA, TaxKernel.Global.Iso3166.SB, TaxKernel.Global.Iso3166.AS, TaxKernel.Global.Iso3166.WS, TaxKernel.Global.Iso3166.LC, TaxKernel.Global.Iso3166.KN, TaxKernel.Global.Iso3166.SM, TaxKernel.Global.Iso3166.PM, TaxKernel.Global.Iso3166.VC,
     TaxKernel.Global.Iso3166.SC, TaxKernel.Global.Iso3166.SZ, TaxKernel.Global.Iso3166.TK, TaxKernel.Global.Iso3166.TO, TaxKernel.Global.Iso3166.TT, TaxKernel.Global.Iso3166.TC, TaxKernel.Global.Iso3166.TV, TaxKernel.Global.Iso3166.VU, TaxKernel.Global.Iso3166.VG, TaxKernel.Global.Iso3166.VI] ++
    (if year == 2025 then [TaxKernel.Global.Iso3166.HK, TaxKernel.Global.Iso3166.LI, TaxKernel.Global.Iso3166.UY] else [])

def corporatePaymentWht (year : Nat) : StateWht :=
  let ordinary := StateWht.ofWht p8wht
  let statute := "CIRC arts. 87.º(4)(i), 94.º(1)(c),(3)(b); CIRS art. 5.º: rendimentos de capitais … em que a taxa é de 35%. Portaria 150/2004; Portaria 292/2025/1 arts. 1.º–2.º"
  let listed := ([IncomeKind.dividend, .interest] : List IncomeKind).map fun kind =>
    { rule := { kind := kind, toCompany := some true, rateBp := 3500, statute := statute }
      tests := [.inStates (listedRecipientStates year)]
      ifUnknown := .general : StateRule }
  { ordinary with rules := listed ++ ordinary.rules }

private def smallBranchDispensation (year : Nat) (lineDate : Option String) (raw : Lean.Json) (amount : Int) : Option Bool := do
  if amount ≤ 0 || 25 * amount ≥ 2500 then return false  -- CIRC arts. 94.º(4), 97.º(1)(j): “25 %”; “cada retenção seja inferior a € 25”.
  let stated := (raw.getObjVal? TaxKernel.K.«date».name).toOption.map (fun value => value.getStr?.toOption.getD "")
  match stated.orElse (fun _ => lineDate) with
  | none => if year == 2026 then some true else none
  | some text =>
    let key ← dateKey? text
    let month := key / 100 % 100
    let lastDay := if month == 2 then 28 else if [4, 6, 9, 11].contains month then 30 else 31
    guard (key / 10000 == year && key % 100 ≤ lastDay)
    return decide (key ≥ 20250701)

def branchCapitalRule (year : Nat) (lineDate : Option String) (raw : Lean.Json) (payment : Payment) : Option StateRule := do
  guard (payment.kind == .dividend || payment.kind == .interest)
  guard (!TaxKernel.K.«recipientIRCDefinitiveCapitalException».bool raw)  -- CIRC art. 94.º(3)(a),(c): exceptions to “imposto por conta”.
  let rule (rate : Int) (source : String) := StateRule.plain
    { kind := payment.kind, toCompany := some true, rateBp := rate, final := false, statute := source }
  let bankInterest := payment.kind == .interest && TaxKernel.K.«recipientIsFinancialInstitution».bool raw
  let subject := TaxKernel.K.«recipientSubjectToIRCOnPayment».optBool raw
  guard (subject != some false)
  let participation := payment.kind == .dividend && TaxKernel.K.«recipientArticle51AppliesToDistribution».bool raw
  let fullYear := TaxKernel.K.«recipientHeldUninterruptedPriorYear».optBool raw
  if bankInterest && subject == some true then return rule 0 "CIRC art. 97.º(1)(a): juros de instituições financeiras sujeitas, em relação aos mesmos, a IRC."
  if participation && fullYear == some true then return rule 0 "CIRC art. 97.º(1)(c): art. 51.º(1), de modo ininterrupto, durante o ano anterior."
  let small := smallBranchDispensation year lineDate raw payment.amount
  if small == some true then return rule 0 "CIRC art. 97.º(1)(j), DL 49/2025: retenção inferior a € 25; desde 1 de julho de 2025."
  guard (small.isSome && !(bankInterest && subject.isNone) && !(participation && fullYear.isNone) &&
    !TaxKernel.K.«recipientClaimsOtherIRCWithholdingRelief».bool raw)
  return rule 2500 "CIRC art. 94.º(1)(c),(3)(b),(4),(5): imposto por conta, à taxa de 25 %; rendimento imputável a estabelecimento estável português."

def corporatePaymentCharges (g : CanonGlobal) : List Charge :=
  let ordinary := corporatePaymentWht g.year
  let residences := listedRecipientStates g.year
  let payments := TaxKernel.K.«paymentsAbroad».arr (g.raw.getObjValD TaxKernel.K.«company».name)
  g.company.paymentsAbroad.zipIdx.map fun (payment, index) =>
    let facts := paymentXOf g index
    let raw := payments[index]?.getD Lean.Json.null
    let establishment := TaxKernel.K.«recipientHasPortuguesePE».optBool raw
    let attributed := TaxKernel.K.«recipientPaymentAttributedToPortuguesePE».optBool raw
    let schedule := if !payment.toCompany || (g.year != 2025 && g.year != 2026) then ordinary
      else if attributed == some true then
        let rules := if establishment == some false then [] else (branchCapitalRule g.year (g.str? "date") raw payment).toList
        { ordinary with rules, name := "Retenção na fonte de IRC: estabelecimento estável" }
      else if establishment == some true && attributed.isNone then { ordinary with rules := [] }
      else if payment.kind == .royalty && (match facts.recipientState with | .code c => residences.contains c | _ => false) &&
          ["intellectualProperty", "industrialProperty", "industrialKnowHow", "commercialKnowHow", "scientificKnowHow"].contains
            ((raw.getObjValAs? String "royaltyAssetClass").toOption.getD "") then
        match TaxKernel.K.«recipientIsAuthor».optBool raw, TaxKernel.K.«recipientIsOriginalHolder».optBool raw with
        | some true, _ | _, some true => ordinary
        | some false, some false => -- CIRC 87.º(4)(i): “a taxa é de 35%”; CIRS 5.º(2)(m): “quando não auferidos pelo respetivo autor ou titular originário”.
          { ordinary with rules := [StateRule.plain { kind := .royalty, toCompany := some true, rateBp := 3500, statute := "CIRC arts. 87.º(4)(i), 94.º(1)(a),(3)(b),(5); CIRS art. 5.º(2)(m): quando não auferidos pelo respetivo autor ou titular originário. Portarias 150/2004 e 292/2025/1." }] }
        | _, _ => { ordinary with rules := [] }
      else ordinary
    schedule.chargeOf payment facts index

/-- CIRS art. 71.º n.º 1 a), n.º 4 a)–b), n.º 8. -/
def p9whti : Wht :=
  { name := "Retenção na fonte de IRS (não residentes)", rules := [
    { kind := .dividend, toCompany := some false, minStakeBp := 0, rateBp := 2800, statute := "CIRS art. 71.º n.º 1 a): taxa liberatória 28 % on capital income obtained in Portugal" },
    { kind := .interest, toCompany := some false, minStakeBp := 0, rateBp := 2800, statute := "CIRS art. 71.º n.º 1 a): taxa liberatória 28 % on capital income obtained in Portugal" },
    { kind := .royalty, toCompany := some false, minStakeBp := 0, rateBp := 2500, statute := "CIRS arts. 3.º(1)(c), 5.º(2)(m),(n), 71.º(4)(a),(b),(8): taxa liberatória de 25 % on ordinary nonresident royalties" },
    { kind := .services, toCompany := some false, minStakeBp := 0, rateBp := 2500, statute := "CIRS art. 71.º n.º 4 a): taxa liberatória 25 % on business and professional income of non-residents, even from isolated acts" }] }

-- provenance: property (well-formedness of the parameter record)
theorem p9whti_valid : TaxKernel.Global.Wht.wf p9whti = true := by decide

def individualPaymentCharges (g : CanonGlobal) : List Charge :=
  let ordinary := StateWht.ofWht p9whti
  let residences := listedRecipientStates g.year
  let payments := TaxKernel.K.«paymentsAbroad».arr (g.raw.getObjValD TaxKernel.K.«company».name)
  g.company.paymentsAbroad.zipIdx.map fun (payment, index) =>
    let facts := paymentXOf g index
    let raw := payments[index]?.getD Lean.Json.null
    let establishment := (raw.getObjValAs? Bool "recipientHasPortuguesePE").toOption
    let listed := !payment.toCompany && (match facts.recipientState with | .code c => residences.contains c | _ => false)
    let attributed := (raw.getObjValAs? Bool "recipientPaymentAttributedToPortuguesePE").toOption
    let schedule := if !payment.toCompany && (attributed == some true || (establishment == some true && attributed != some false)) then
      { ordinary with rules := [] }
    else if listed && establishment == some false && (payment.kind == .dividend || payment.kind == .interest) then
      { ordinary with rules := [StateRule.plain { kind := payment.kind, toCompany := some false, rateBp := 3500, statute := "CIRS art. 71.º(1)(a),(17)(b): taxa liberatória de 35 %; sem estabelecimento estável em território português. Portarias 150/2004 and 292/2025/1." }] }
    else if listed && payment.kind == .royalty && establishment != some true && (raw.getObjValAs? Bool "recipientIsOriginalHolder").toOption != some true then
      { ordinary with rules := [] } -- CIRS art. 71.º(4)(b) and (17)(b): listed non-original-holder rate not established.
    else ordinary
    schedule.chargeOf payment facts index

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "1200 Imposto sobre o Rendimento das Pessoas Coletivas", covers := [.cit],
     run := fun args g prev =>
       (if g.entity == .company then [cit.citCharge g.company citStatute, derramaCharge g.company] ++ municipalCharges 2025 g else []) },
   { name := "1200 Retenção na fonte de IRC (não residentes) (pass 8)", covers := [.cit],
     run := fun args g prev =>
       (if g.entity == .company then corporatePaymentCharges g else []) },
   { name := "1200 Retenção na fonte de IRS (não residentes) (pass 9)", covers := [.cit],
     run := fun args g prev =>
       (if g.entity == .company then individualPaymentCharges g else []) }]

def absent : List Absent :=
  []

def notes : List String := ["PT 1200: Lei 45-A/2024 (in force 1.1.2025)", "PT 1200 withholding pass 8 (dividend, interest, royalty, services): Portal das Finanças, código consolidado fetched 2026-11-21 (`pt/law/irc87.txt`, `irc94.txt`, `irc4.txt`) (grade A)", "PT 1200 withholding pass 9 (dividend, interest, royalty, services; individuals): Portal das Finanças, código consolidado fetched 2026-11-21 (`pt/law/cirs71.txt`) (grade A)"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if g.entity == .company && g.company.interestExpense > 0 then ["interest limitation (ATAD art. 4 transposition) not modelled"] else [])
  ++ (if g.entity == .company then ["group regimes, CFC, transfer pricing and treaties out of scope"] else [])
  ++ (if g.entity == .company then ["Municipal tax: knownLisbonDeliberation602/AML/2025 remains effective until another decision underLei73/2013Art18(1), giving2025/2026default1.5%; the default does not charge explicitturnover<=EUR150000. A positive company.municipalRateBp<=150 asserts another applicableannualdecision; annualexemptions usemunicipalExempt. Missingturnover books the ordinarydefault. Multi-municipality allocation is not modelled; principalcommercial/industrial/agricultural activity is assumed"] else [])
  ++ (if g.entity == .company && g.company.paymentsAbroad.any (·.kind == .services) then ["1200 withholding: services are taken as performed or used in Portugal and not transport, communications or financial"] else [])
  ++ (if g.entity == .company && g.company.paymentsAbroad.any (fun p => p.toCompany && p.kind == .royalty) then
    ["1200 corporate royalties: a listed recipient's IP licence or industrial, commercial or scientific know-how is capital income under CIRS art. 5(2)(m) when received by neither the author nor the original holder. For these royaltyAssetClass values, unresolved recipientIsAuthor and recipientIsOriginalHolder status is not priced. Royalties of unspecified class show the ordinary rate, not a finding of eligibility. Equipment and technical assistance are not classified here."] else [])
  ++ (if g.entity == .company && !g.company.paymentsAbroad.isEmpty then
    ["1200 withholding: ordinary corporate dividends and interest attributable to a Portuguese establishment are payments on account under art. 94, not final art. 87(4) tax. Art. 97(1)(a),(c) requires the stated recipient facts; other claimed relief is not computed. For a positive payment below EUR 100 the 2025 change requires a dated transaction. Unresolved PE attribution and connected non-capital payments are not priced. No branch-profit assessment or credit is computed here."] else [])
  ++ (if g.entity == .company && g.company.paymentsAbroad.any (fun p => !p.toCompany) then ["1100 withholding: CIRS art. 71(17)(b) on ordinary dividends and interest requires identified listed domicile and recipientHasPortuguesePE=false. Without the establishment fact the ordinary rate is shown. A listed non-original-holder royalty potentially within arts. 71(4)(b) and (17)(b) is unpriced; recipientIsOriginalHolder=true identifies art. 3(1)(c) income. Portuguese establishment assessments, personal reliefs and unidentified third-party accounts are not calculated here."] else [])
  ++ (if g.entity == .company && g.company.paymentsAbroad.any (fun p => p.kind == .services && !p.toCompany) then ["1200 withholding: services are taken as performed or used in Portugal (CIRS art. 18.º)"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard cit.citTax { profit := 100000, turnover := 150000000 } == 20000
#guard cit.citTax { profit := 1000000, turnover := 150000000 } == 200000
#guard cit.citTax { profit := 100000, turnover := 50000000 } == 18000
#guard cit.citTax { profit := 100000, turnover := 50000001 } == 20000
#guard (derramaCharge { profit := 1500000 }).due == 0
#guard (derramaCharge { profit := 7500000 }).due == 180000
#guard (derramaCharge { profit := 35000000 }).due == 1555000
#guard (derramaCharge { profit := 40000000 }).due == 2005000
#guard (derramaCharge { profit := 40000000, lossesForward := 40000000 }).due == 2005000
#guard p8wht.amount { kind := .dividend, amount := 100000, toCompany := true, stakeBp := 0 } == 25000
#guard p8wht.amount { kind := .interest, amount := 100000, toCompany := true, stakeBp := 0 } == 25000
#guard p8wht.amount { kind := .royalty, amount := 100000, toCompany := true, stakeBp := 0 } == 25000
#guard p8wht.amount { kind := .services, amount := 100000, toCompany := true, stakeBp := 0 } == 25000
#guard p9whti.amount { kind := .dividend, amount := 100000, toCompany := false, stakeBp := 0 } == 28000
#guard p9whti.amount { kind := .interest, amount := 100000, toCompany := false, stakeBp := 0 } == 28000
#guard p9whti.amount { kind := .royalty, amount := 100000, toCompany := false, stakeBp := 0 } == 25000
#guard p9whti.amount { kind := .services, amount := 100000, toCompany := false, stakeBp := 0 } == 25000

end PtGlobal.Corporate

-- B3 band statute tests: begin (expected values: marginal-band arithmetic on the band starts and rates printed in the saved official text, found by the build tools and reviewed by B3; not the model's output)
-- provenance: statute (law/circ87a_2025-04-19.html: "la e por não residentes com estabelecimento estável em território português, incidem as taxas adicionais constantes da tabela seguinte: (Redação da Lei n.º 114/2017, de 29 de dezembro) Rendimento tributável (euros) Taxa (em percentagem) De mais de 1500 000 até 7 500 000 . . . . . . . . . . . . . . . . 3 De mais de 7 500 000 até 35 000 000 . . . . . . . . . . . . . . . . . . 5 Su perior a", quoted; bands as printed: from 0: 0 %; from 1,500,000: 3 %; from 7,500,000: 5 %; from 35,000,000: 9 %): exact ticks (rate x amount) at each band start - 1, the start, + 1 and 10 % above the top start
#guard PtGlobal.Corporate.derramaEstadual.ticks 1499999 == 0
#guard PtGlobal.Corporate.derramaEstadual.ticks 1500000 == 0
#guard PtGlobal.Corporate.derramaEstadual.ticks 1500001 == 300
#guard PtGlobal.Corporate.derramaEstadual.ticks 7499999 == 1799999700
#guard PtGlobal.Corporate.derramaEstadual.ticks 7500000 == 1800000000
#guard PtGlobal.Corporate.derramaEstadual.ticks 7500001 == 1800000500
#guard PtGlobal.Corporate.derramaEstadual.ticks 34999999 == 15549999500
#guard PtGlobal.Corporate.derramaEstadual.ticks 35000000 == 15550000000
#guard PtGlobal.Corporate.derramaEstadual.ticks 35000001 == 15550000900
#guard PtGlobal.Corporate.derramaEstadual.ticks 38500000 == 18700000000
-- B3 band statute tests: end
